import Mathlib

/-!
# A54 (`A-18` | NEW Level-2 Frontier: Simplicial Hodge Decomposition & Euler–Poincaré, Finite-Group Representation Theory for `G`-CNNs, Forman/Ollivier–Ricci Graph Curvature & Bonnet–Myers, and Linear SSM Kalman Controllability)

Opens brand-new Level-2 frontier **`A-18`** (**240th Lean file**!), uniting four geometric,
topological, representation-theoretic, and control-theoretic pillars of modern neural architectures:

1. **Discrete Simplicial Hodge Decomposition & Euler–Poincaré (`hodge_decomp_and_euler_poincare`)**:
   - Foundation of **Topological Deep Learning / Simplicial Neural Networks** (separating edge
     signals into gradient, curl, and harmonic global-hole channels!).
   - For ANY chain complex `B₁ : Matrix (Fin n₀) (Fin n₁) ℝ`, `B₂ : Matrix (Fin n₁) (Fin n₂) ℝ`
     with `B₁ * B₂ = 0`:
     - `L_down = B₁ᵀ B₁`, `L_up = B₂ B₂ᵀ`, `Δ₁ = L_down + L_up` is symmetric PSD with
       `L_down * L_up = 0 = L_up * L_down`.
     - Exact kernel law `ker Δ₁ = ker B₁ ∩ ker B₂ᵀ`, `ker Δ₀ = ker B₁ᵀ`, `ker Δ₂ = ker B₂`.
     - Exact unique 3-way orthogonal decomposition `x = B₁ᵀ p + B₂ q + h` (`h ∈ ker Δ₁`) and
       Pythagorean norm identity `‖x‖² = ‖B₁ᵀ p‖² + ‖B₂ q‖² + ‖h‖²`.
     - **Discrete Hodge Theorem**: `β₁ = dim(ker Δ₁) = dim(ker B₁) - rank(B₂)`.
     - **Full Euler–Poincaré Formula**: `n₀ - n₁ + n₂ = β₀ - β₁ + β₂`, generalized to ANY
       finite `L`-term chain complex `∑_{k=0}^L (-1)^k n_k = ∑_{k=0}^L (-1)^k β_k`!

2. **Finite-Group Representation Theory for `G`-CNNs (`group_equivariant_maschke_schur_and_dim`)**:
   - Foundation of **Group-Equivariant & Steerable CNNs** (Cohen & Welling 2016).
   - **Real Weyl Unitarization & Maschke's Theorem**: every real finite-group representation
     `ρ : G →* Matrix (Fin d) (Fin d) ℝ` admits a `G`-invariant SPD metric
     `M_G = (1/|G|) ∑_g ρ(g)ᵀ ρ(g)`, and every `G`-invariant subspace has a `G`-invariant
     complement `W ⊕ W' = ⊤`.
   - **Complex Schur's Lemma**: any `G`-equivariant linear map `T` between complex irreps is
     either `0` or invertible (`d₁ = d₂`); any self-intertwiner is a scalar `c • 1`.
   - **Schur Matrix-Element & Character Orthogonality**: for unitary complex irreps,
     `(1/|G|) ∑_g σ(g)_{ai} conj(ρ(g)_{bj}) = 0` (non-isomorphic) or `(1/d) δ_{ab} δ_{ij}` (same),
     and `(1/|G|) ∑_g χ_σ(g) conj(χ_ρ(g)) = δ_{ρ, σ}`.
   - **Exact Steerable Parameter Count**: for ANY unitary finite-group representations `ρ, σ`
     (not necessarily irreducible!), `dim_ℂ Hom_G(ρ, σ) = (1/|G|) ∑_g χ_σ(g) conj(χ_ρ(g))`!

3. **Graph Curvature & GNN Over-Squashing (`forman_ollivier_ricci_and_bonnet_myers`)**:
   - Foundation of **Curvature-Based GNN Rewiring** (Topping et al. 2022; Ollivier 2009).
   - **Triangle-Augmented Forman–Ricci Curvature**: `Ric_F^Δ(u, v) = 4 - deg u - deg v + 3 |N(u)∩N(v)|`.
     Exact `K_n` value `= n > 0`, triangle-free nonpositivity for `deg ≥ 2`, and exact `K_d + K_d`
     dumbbell separation (bridge `= 4 - 2d < 0` for `d ≥ 3`, vs intra-clique `(0, 1)` `= d - 1 > 0`!).
   - **Ollivier–Ricci Curvature & Discrete Bonnet–Myers Theorem**: weak Kantorovich `1`-Lipschitz
     duality, general diameter bound `κ₀ > 0 ⇒ d(x, y) ≤ 2 J_max / κ₀` (giving `2(1-α)/κ₀` for
     `α`-lazy walks!), exact `W₁` & `κ` on `K_n` (`κ = (n-2)/(n-1)`) and on the `d`-regular tree
     2-neighborhood (`W₁ = 3 - 4/d`, `κ = 4/d - 2 < 0` for `d ≥ 3`, `0` on the path `d = 2`!).

4. **Linear SSM Kalman Controllability, Observability & Minimum-Energy Steering (`kalman_controllability_and_cayley_hamilton`)**:
   - Via **Cayley–Hamilton** (`Matrix.aeval_self_charpoly`), `A^k ∈ span {I, A, ..., A^{n-1}}`,
     so the reachable subspace stabilizes at horizon `n` (`R_T = R_n` for all `T ≥ n`).
   - Exact **Kalman Gramian `iff`**: `R_T = ⊤ ↔ W_c(T) = ∑_{k<T} A^k B Bᵀ (Aᵀ)^k ≻ 0`.
   - **Minimum-Energy Optimal Steering**: `u*_k = (A^{T-1-k} B)ᵀ W_c⁻¹ x_f` achieves `x_T = x_f`
     and uniquely minimizes `∑ ‖u_k‖₂²` at `x_fᵀ W_c⁻¹ x_f`.
   - **Dual Observability Theorem** via `(Aᵀ, Cᵀ)` and concrete witnesses across all 4 sections
     (`hodge_schur_curvature_kalman_a54_witness`)!
-/

namespace TheoryLab.NNSubRiemannian.A54

open scoped BigOperators Matrix

/-! ## Section 1: Discrete Simplicial Hodge Decomposition & Euler–Poincaré Formula -/

/-- Down-Laplacian `L_down = B₁ᵀ B₁` on 1-cochains. -/
def hodgeDown {n₀ n₁ : ℕ} (B₁ : Matrix (Fin n₀) (Fin n₁) ℝ) : Matrix (Fin n₁) (Fin n₁) ℝ :=
  B₁ᵀ * B₁

/-- Up-Laplacian `L_up = B₂ B₂ᵀ` on 1-cochains. -/
def hodgeUp {n₁ n₂ : ℕ} (B₂ : Matrix (Fin n₁) (Fin n₂) ℝ) : Matrix (Fin n₁) (Fin n₁) ℝ :=
  B₂ * B₂ᵀ

/-- Hodge 1-Laplacian `Δ₁ = B₁ᵀ B₁ + B₂ B₂ᵀ`. -/
def hodgeLap1 {n₀ n₁ n₂ : ℕ} (B₁ : Matrix (Fin n₀) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₁) (Fin n₂) ℝ) : Matrix (Fin n₁) (Fin n₁) ℝ :=
  hodgeDown B₁ + hodgeUp B₂

/-- Fundamental theorem of linear algebra in matrix form:
every `y : Fin b → ℝ` splits orthogonally as `y = Mᵀ *ᵥ p + h` with `M *ᵥ h = 0`. -/
lemma mat_orth_decomp {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (y : Fin b → ℝ) :
    ∃ (p : Fin a → ℝ) (h : Fin b → ℝ), y = Mᵀ.mulVec p + h ∧ M.mulVec h = 0 := by
  let e := EuclideanSpace.equiv (Fin b) ℝ
  let T : (Fin a → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin b) :=
    e.symm.toLinearEquiv.toLinearMap.comp Mᵀ.mulVecLin
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin b)) := LinearMap.range T
  haveI : CompleteSpace S := FiniteDimensional.complete ℝ S
  let yE : EuclideanSpace ℝ (Fin b) := e.symm y
  let uE : EuclideanSpace ℝ (Fin b) := S.starProjection yE
  let hE : EuclideanSpace ℝ (Fin b) := yE - uE
  have hu_mem : uE ∈ S := Submodule.starProjection_apply_mem S yE
  have hh_orth : hE ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal yE
  obtain ⟨p, hp⟩ := hu_mem
  refine ⟨p, e hE, ?_, ?_⟩
  · funext i
    have hsplit : yE = uE + hE := by simp [hE]
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin b) => e z i) hsplit
    simp only [map_add, Pi.add_apply, ← hp, T, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply] at h1
    exact h1
  · have hdot : ∀ q : Fin a → ℝ, dotProduct q (M.mulVec (e hE)) = 0 := by
      intro q
      have hq_mem : T q ∈ S := ⟨q, rfl⟩
      have h0 : inner ℝ (T q) hE = 0 := (Submodule.mem_orthogonal S hE).mp hh_orth (T q) hq_mem
      have hinner : inner ℝ (T q) hE = dotProduct (Mᵀ.mulVec q) (e hE) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          ContinuousLinearEquiv.coe_toLinearEquiv, star_trivial, dotProduct_comm]
        rfl
      rw [hinner, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec] at h0
      exact h0
    have hself := hdot (M.mulVec (e hE))
    exact dotProduct_self_eq_zero.mp hself

/-- Exact Hodge decomposition & Betti-number identity on any 3-term complex `B₁ * B₂ = 0`. -/
lemma hodge_middle_dim {n₀ n₁ n₂ : ℕ} (B₁ : Matrix (Fin n₀) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (hcomp : B₁ * B₂ = 0) :
    (∀ x : Fin n₁ → ℝ, (hodgeLap1 B₁ B₂).mulVec x = 0 ↔ B₁.mulVec x = 0 ∧ B₂ᵀ.mulVec x = 0) ∧
    (Module.finrank ℝ (LinearMap.ker B₁.mulVecLin) =
      Module.finrank ℝ (LinearMap.range B₂.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker (hodgeLap1 B₁ B₂).mulVecLin)) ∧
    n₁ = B₁.rank + B₂.rank + Module.finrank ℝ (LinearMap.ker (hodgeLap1 B₁ B₂).mulVecLin) := by
  have hquad_eq : ∀ x : Fin n₁ → ℝ,
      dotProduct x ((hodgeLap1 B₁ B₂).mulVec x) =
        dotProduct (B₁.mulVec x) (B₁.mulVec x) + dotProduct (B₂ᵀ.mulVec x) (B₂ᵀ.mulVec x) := by
    intro x
    rw [hodgeLap1, hodgeDown, hodgeUp, Matrix.add_mulVec, dotProduct_add,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hker : ∀ x : Fin n₁ → ℝ,
      (hodgeLap1 B₁ B₂).mulVec x = 0 ↔ B₁.mulVec x = 0 ∧ B₂ᵀ.mulVec x = 0 := by
    intro x
    constructor
    · intro h0
      have hdot : dotProduct (B₁.mulVec x) (B₁.mulVec x) + dotProduct (B₂ᵀ.mulVec x) (B₂ᵀ.mulVec x) = 0 := by
        rw [← hquad_eq x, h0, dotProduct_zero]
      have h1 : 0 ≤ dotProduct (B₁.mulVec x) (B₁.mulVec x) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have h2 : 0 ≤ dotProduct (B₂ᵀ.mulVec x) (B₂ᵀ.mulVec x) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      exact ⟨dotProduct_self_eq_zero.mp (by linarith), dotProduct_self_eq_zero.mp (by linarith)⟩
    · rintro ⟨h1, h2⟩
      simp [hodgeLap1, hodgeDown, hodgeUp, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h1, h2]
  have hsub : LinearMap.range B₂.mulVecLin ≤ LinearMap.ker B₁.mulVecLin := by
    rintro _ ⟨q, rfl⟩
    change B₁.mulVec (B₂.mulVec q) = 0
    rw [Matrix.mulVec_mulVec, hcomp, Matrix.zero_mulVec]
  have hdisj : Disjoint (LinearMap.range B₂.mulVecLin) (LinearMap.ker (hodgeLap1 B₁ B₂).mulVecLin) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨q, rfl⟩ hx
    have hx2 : B₂ᵀ.mulVec (B₂.mulVec q) = 0 := ((hker _).mp hx).2
    have hdot : dotProduct (B₂.mulVec q) (B₂.mulVec q) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [hx2]
    exact dotProduct_self_eq_zero.mp hdot
  have hsup : LinearMap.range B₂.mulVecLin ⊔ LinearMap.ker (hodgeLap1 B₁ B₂).mulVecLin =
      LinearMap.ker B₁.mulVecLin := by
    refine le_antisymm (sup_le hsub ?_) ?_
    · intro x hx
      exact ((hker x).mp hx).1
    · intro x hx1
      obtain ⟨q, h, hxh, hh2⟩ := mat_orth_decomp B₂ᵀ x
      rw [Matrix.transpose_transpose] at hxh
      have hh1 : B₁.mulVec h = 0 := by
        have hx0 : B₁.mulVec x = 0 := hx1
        rw [hxh, Matrix.mulVec_add, Matrix.mulVec_mulVec, hcomp, Matrix.zero_mulVec, zero_add] at hx0
        exact hx0
      have hh_ker : h ∈ LinearMap.ker (hodgeLap1 B₁ B₂).mulVecLin := (hker h).mpr ⟨hh1, hh2⟩
      rw [hxh]
      exact Submodule.add_mem_sup ⟨q, rfl⟩ hh_ker
  have hdim_ker : Module.finrank ℝ (LinearMap.ker B₁.mulVecLin) =
      Module.finrank ℝ (LinearMap.range B₂.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker (hodgeLap1 B₁ B₂).mulVecLin) := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range B₂.mulVecLin) (LinearMap.ker (hodgeLap1 B₁ B₂).mulVecLin)
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hmod
    exact hmod
  have hrank_null : Module.finrank ℝ (LinearMap.range B₁.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker B₁.mulVecLin) = n₁ := by
    simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_range_add_finrank_ker B₁.mulVecLin
  refine ⟨hker, hdim_ker, ?_⟩
  rw [hdim_ker] at hrank_null
  change n₁ = Module.finrank ℝ (LinearMap.range B₁.mulVecLin) +
    Module.finrank ℝ (LinearMap.range B₂.mulVecLin) +
    Module.finrank ℝ (LinearMap.ker (hodgeLap1 B₁ B₂).mulVecLin)
  omega

/-- **Full Discrete Simplicial Hodge Decomposition & Euler–Poincaré Formula**:
(1) `Δ₁` is symmetric PSD with `L_down * L_up = 0 = L_up * L_down`;
(2) exact unique 3-way orthogonal decomposition `x = u + v + h` (`u ∈ range B₁ᵀ`, `v ∈ range B₂`,
    `h ∈ ker Δ₁`) with Pythagorean norm law `‖x‖² = ‖u‖² + ‖v‖² + ‖h‖²`;
(3) `n₀ - n₁ + n₂ = β₀ - β₁ + β₂` (3-term Euler–Poincaré);
(4) arbitrary `L`-term chain-complex Euler–Poincaré `∑_{k=0}^L (-1)^k n_k = ∑_{k=0}^L (-1)^k β_k`! -/
theorem hodge_decomp_and_euler_poincare :
    -- (1)-(3) Complete 3-term Hodge package
    (∀ {n₀ n₁ n₂ : ℕ} (B₁ : Matrix (Fin n₀) (Fin n₁) ℝ) (B₂ : Matrix (Fin n₁) (Fin n₂) ℝ),
      B₁ * B₂ = 0 →
      (hodgeLap1 B₁ B₂).IsSymm ∧
      (∀ x, 0 ≤ dotProduct x ((hodgeLap1 B₁ B₂).mulVec x)) ∧
      hodgeDown B₁ * hodgeUp B₂ = 0 ∧
      hodgeUp B₂ * hodgeDown B₁ = 0 ∧
      (∀ x, (hodgeLap1 B₁ B₂).mulVec x = 0 ↔ B₁.mulVec x = 0 ∧ B₂ᵀ.mulVec x = 0) ∧
      (∀ x : Fin n₁ → ℝ,
        ∃ (u v h : Fin n₁ → ℝ),
          u ∈ LinearMap.range B₁ᵀ.mulVecLin ∧
          v ∈ LinearMap.range B₂.mulVecLin ∧
          (hodgeLap1 B₁ B₂).mulVec h = 0 ∧
          x = u + v + h ∧
          dotProduct u v = 0 ∧ dotProduct u h = 0 ∧ dotProduct v h = 0 ∧
          dotProduct x x = dotProduct u u + dotProduct v v + dotProduct h h ∧
          ∀ u' v' h', u' ∈ LinearMap.range B₁ᵀ.mulVecLin → v' ∈ LinearMap.range B₂.mulVecLin →
            (hodgeLap1 B₁ B₂).mulVec h' = 0 → x = u' + v' + h' → u' = u ∧ v' = v ∧ h' = h) ∧
      ((n₀ : ℤ) - (n₁ : ℤ) + (n₂ : ℤ) =
        (Module.finrank ℝ (LinearMap.ker (B₁ * B₁ᵀ).mulVecLin) : ℤ) -
        (Module.finrank ℝ (LinearMap.ker (hodgeLap1 B₁ B₂).mulVecLin) : ℤ) +
        (Module.finrank ℝ (LinearMap.ker (B₂ᵀ * B₂).mulVecLin) : ℤ))) ∧
    -- (4) Arbitrary `L`-term chain-complex Euler–Poincaré formula
    (∀ {L : ℕ} (dims : ℕ → ℕ) (r β : ℕ → ℕ),
      r 0 = 0 → r (L + 1) = 0 →
      (∀ k ≤ L, dims k = r k + r (k + 1) + β k) →
      ∑ k ∈ Finset.range (L + 1), (-1 : ℤ) ^ k * (dims k : ℤ) =
      ∑ k ∈ Finset.range (L + 1), (-1 : ℤ) ^ k * (β k : ℤ)) := by
  refine ⟨?_, ?_⟩
  · intro n₀ n₁ n₂ B₁ B₂ hcomp
    obtain ⟨hker, _, hn1⟩ := hodge_middle_dim B₁ B₂ hcomp
    have hsym : (hodgeLap1 B₁ B₂).IsSymm := by
      simp [Matrix.IsSymm, hodgeLap1, hodgeDown, hodgeUp, Matrix.transpose_add,
        Matrix.transpose_mul]
    have hpsd : ∀ x, 0 ≤ dotProduct x ((hodgeLap1 B₁ B₂).mulVec x) := by
      intro x
      have heq : dotProduct x ((hodgeLap1 B₁ B₂).mulVec x) =
          dotProduct (B₁.mulVec x) (B₁.mulVec x) + dotProduct (B₂ᵀ.mulVec x) (B₂ᵀ.mulVec x) := by
        rw [hodgeLap1, hodgeDown, hodgeUp, Matrix.add_mulVec, dotProduct_add,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        congr 1
        · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [heq]
      exact add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have hdu : hodgeDown B₁ * hodgeUp B₂ = 0 := by
      calc B₁ᵀ * B₁ * (B₂ * B₂ᵀ) = B₁ᵀ * (B₁ * B₂) * B₂ᵀ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hcomp]; simp
    have hud : hodgeUp B₂ * hodgeDown B₁ = 0 := by
      have ht : B₂ᵀ * B₁ᵀ = 0 := by rw [← Matrix.transpose_mul, hcomp, Matrix.transpose_zero]
      calc B₂ * B₂ᵀ * (B₁ᵀ * B₁) = B₂ * (B₂ᵀ * B₁ᵀ) * B₁ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [ht]; simp
    have hdecomp : ∀ x : Fin n₁ → ℝ,
        ∃ (u v h : Fin n₁ → ℝ),
          u ∈ LinearMap.range B₁ᵀ.mulVecLin ∧
          v ∈ LinearMap.range B₂.mulVecLin ∧
          (hodgeLap1 B₁ B₂).mulVec h = 0 ∧
          x = u + v + h ∧
          dotProduct u v = 0 ∧ dotProduct u h = 0 ∧ dotProduct v h = 0 ∧
          dotProduct x x = dotProduct u u + dotProduct v v + dotProduct h h ∧
          ∀ u' v' h', u' ∈ LinearMap.range B₁ᵀ.mulVecLin → v' ∈ LinearMap.range B₂.mulVecLin →
            (hodgeLap1 B₁ B₂).mulVec h' = 0 → x = u' + v' + h' → u' = u ∧ v' = v ∧ h' = h := by
      intro x
      obtain ⟨p, r, hxr, hr1⟩ := mat_orth_decomp B₁ x
      obtain ⟨q, h, hrh, hh2⟩ := mat_orth_decomp B₂ᵀ r
      rw [Matrix.transpose_transpose] at hrh
      have hh1 : B₁.mulVec h = 0 := by
        have := hr1
        rw [hrh, Matrix.mulVec_add, Matrix.mulVec_mulVec, hcomp, Matrix.zero_mulVec, zero_add] at this
        exact this
      have horth_gv : ∀ u v, u ∈ LinearMap.range B₁ᵀ.mulVecLin → v ∈ LinearMap.range B₂.mulVecLin →
          dotProduct u v = 0 := by
        rintro _ _ ⟨p', rfl⟩ ⟨q', rfl⟩
        change dotProduct (B₁ᵀ.mulVec p') (B₂.mulVec q') = 0
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hcomp,
          Matrix.zero_mulVec, dotProduct_zero]
      have horth_gh : ∀ u w, u ∈ LinearMap.range B₁ᵀ.mulVecLin → (hodgeLap1 B₁ B₂).mulVec w = 0 →
          dotProduct u w = 0 := by
        rintro _ w ⟨p', rfl⟩ hw
        change dotProduct (B₁ᵀ.mulVec p') w = 0
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ((hker w).mp hw).1, dotProduct_zero]
      have horth_ch : ∀ v w, v ∈ LinearMap.range B₂.mulVecLin → (hodgeLap1 B₁ B₂).mulVec w = 0 →
          dotProduct v w = 0 := by
        rintro _ w ⟨q', rfl⟩ hw
        change dotProduct (B₂.mulVec q') w = 0
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          ((hker w).mp hw).2, zero_dotProduct]
      let u := B₁ᵀ.mulVec p
      let v := B₂.mulVec q
      have hu : u ∈ LinearMap.range B₁ᵀ.mulVecLin := ⟨p, rfl⟩
      have hv : v ∈ LinearMap.range B₂.mulVecLin := ⟨q, rfl⟩
      have hh : (hodgeLap1 B₁ B₂).mulVec h = 0 := (hker h).mpr ⟨hh1, hh2⟩
      have hsum : x = u + v + h := by rw [hxr, hrh, add_assoc]
      have huv := horth_gv u v hu hv
      have huh := horth_gh u h hu hh
      have hvh := horth_ch v h hv hh
      have hpyth : dotProduct x x = dotProduct u u + dotProduct v v + dotProduct h h := by
        rw [hsum]
        simp only [dotProduct_add, add_dotProduct]
        rw [huv, huh, hvh, dotProduct_comm v u, huv, dotProduct_comm h u, huh,
          dotProduct_comm h v, hvh]
        ring
      refine ⟨u, v, h, hu, hv, hh, hsum, huv, huh, hvh, hpyth, ?_⟩
      intro u' v' h' hu' hv' hh' hsum'
      have hdiff : (u' - u) + (v' - v) + (h' - h) = 0 := by
        have := hsum'.symm.trans hsum
        abel_nf at this ⊢
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using congrArg (· - (u + v + h)) this
      have hdu' : u' - u ∈ LinearMap.range B₁ᵀ.mulVecLin := Submodule.sub_mem _ hu' hu
      have hdv' : v' - v ∈ LinearMap.range B₂.mulVecLin := Submodule.sub_mem _ hv' hv
      have hdh' : (hodgeLap1 B₁ B₂).mulVec (h' - h) = 0 := by
        rw [Matrix.mulVec_sub, hh', hh, sub_zero]
      have h0u : dotProduct (u' - u) (u' - u) = 0 := by
        have := congrArg (dotProduct (u' - u)) hdiff
        simp only [dotProduct_add, dotProduct_zero, horth_gv _ _ hdu' hdv',
          horth_gh _ _ hdu' hdh', add_zero] at this
        exact this
      have h0v : dotProduct (v' - v) (v' - v) = 0 := by
        have := congrArg (dotProduct (v' - v)) hdiff
        have hvu : dotProduct (v' - v) (u' - u) = 0 := by rw [dotProduct_comm]; exact horth_gv _ _ hdu' hdv'
        simp only [dotProduct_add, dotProduct_zero, hvu, horth_ch _ _ hdv' hdh',
          zero_add, add_zero] at this
        exact this
      have h0h : dotProduct (h' - h) (h' - h) = 0 := by
        have := congrArg (dotProduct (h' - h)) hdiff
        have hhu : dotProduct (h' - h) (u' - u) = 0 := by rw [dotProduct_comm]; exact horth_gh _ _ hdu' hdh'
        have hhv : dotProduct (h' - h) (v' - v) = 0 := by rw [dotProduct_comm]; exact horth_ch _ _ hdv' hdh'
        simp only [dotProduct_add, dotProduct_zero, hhu, hhv, zero_add] at this
        exact this
      exact ⟨sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0u),
             sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0v),
             sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0h)⟩
    have hker0 : LinearMap.ker (B₁ * B₁ᵀ).mulVecLin = LinearMap.ker B₁ᵀ.mulVecLin := by
      ext p; constructor
      · intro hp
        have hdot : dotProduct p ((B₁ * B₁ᵀ).mulVec p) = 0 := by rw [show (B₁ * B₁ᵀ).mulVec p = 0 from hp, dotProduct_zero]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hdot
        exact dotProduct_self_eq_zero.mp hdot
      · intro hp
        change (B₁ * B₁ᵀ).mulVec p = 0
        rw [← Matrix.mulVec_mulVec, show B₁ᵀ.mulVec p = 0 from hp, Matrix.mulVec_zero]
    have hker2 : LinearMap.ker (B₂ᵀ * B₂).mulVecLin = LinearMap.ker B₂.mulVecLin := by
      ext q; constructor
      · intro hq
        have hdot : dotProduct q ((B₂ᵀ * B₂).mulVec q) = 0 := by rw [show (B₂ᵀ * B₂).mulVec q = 0 from hq, dotProduct_zero]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose] at hdot
        exact dotProduct_self_eq_zero.mp hdot
      · intro hq
        change (B₂ᵀ * B₂).mulVec q = 0
        rw [← Matrix.mulVec_mulVec, show B₂.mulVec q = 0 from hq, Matrix.mulVec_zero]
    have hn0 : n₀ = B₁.rank + Module.finrank ℝ (LinearMap.ker B₁ᵀ.mulVecLin) := by
      have h := LinearMap.finrank_range_add_finrank_ker B₁ᵀ.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      have hrt : Module.finrank ℝ (LinearMap.range B₁ᵀ.mulVecLin) = B₁.rank := by
        change B₁ᵀ.rank = B₁.rank; exact Matrix.rank_transpose B₁
      omega
    have hn2 : n₂ = B₂.rank + Module.finrank ℝ (LinearMap.ker B₂.mulVecLin) := by
      have h := LinearMap.finrank_range_add_finrank_ker B₂.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      exact h.symm
    refine ⟨hsym, hpsd, hdu, hud, hker, hdecomp, ?_⟩
    rw [hker0, hker2]
    omega
  · intro L dims r β hr0 hrL hrec
    have htele : ∀ t : ℕ, t ≤ L + 1 →
        ∑ k ∈ Finset.range t, (-1 : ℤ) ^ k * ((r k : ℤ) + (r (k + 1) : ℤ)) =
          (r 0 : ℤ) + (-1 : ℤ) ^ (t - 1) * (r t : ℤ) := by
      intro t _
      induction t with
      | zero => simp [hr0]
      | succ t ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        cases t with
        | zero => simp [hr0]
        | succ m =>
          have : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by ring
          simp only [Nat.add_sub_cancel]
          ring
    have hsplit : ∑ k ∈ Finset.range (L + 1), (-1 : ℤ) ^ k * (dims k : ℤ) =
        (∑ k ∈ Finset.range (L + 1), (-1 : ℤ) ^ k * ((r k : ℤ) + (r (k + 1) : ℤ))) +
        (∑ k ∈ Finset.range (L + 1), (-1 : ℤ) ^ k * (β k : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hrec k hkL]; push_cast; ring
    rw [hsplit, htele (L + 1) (le_refl _), hr0, hrL]; simp

/-! ## Section 2: Finite-Group Representation Theory for `G`-CNNs -/

/-- Irreducibility predicate for a complex matrix representation of a group `G`. -/
def IsComplexIrrep {G : Type*} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Prop :=
  0 < d ∧ ∀ W : Submodule ℂ (Fin d → ℂ), (∀ g : G, ∀ w ∈ W, (ρ g).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤

/-- Unitarity predicate for a complex matrix representation. -/
def IsUnitaryRep {G : Type*} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ g : G, (ρ g)ᴴ * ρ g = 1

/-- Reynolds intertwiner average `P(A) = (1/|G|) ∑_g σ(g) A ρ(g)ᴴ`. -/
noncomputable def reynoldsIntertwiner {G : Type*} [Group G] [Fintype G] {d₁ d₂ : ℕ}
    (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ)
    (A : Matrix (Fin d₂) (Fin d₁) ℂ) : Matrix (Fin d₂) (Fin d₁) ℂ :=
  ((1 : ℂ) / (Fintype.card G : ℂ)) • ∑ g : G, σ g * A * (ρ g)ᴴ

/-- Linear-map wrapper for the Reynolds intertwiner projection. -/
noncomputable def reynoldsLin {G : Type*} [Group G] [Fintype G] {d₁ d₂ : ℕ}
    (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix (Fin d₂) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₁) ℂ where
  toFun := reynoldsIntertwiner ρ σ
  map_add' A B := by
    simp only [reynoldsIntertwiner, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c A := by
    simp only [reynoldsIntertwiner, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, smul_comm c]

/-- For an idempotent endomorphism `P : V →ₗ[ℂ] V`, `dim(range P) = trace P`. -/
lemma trace_eq_finrank_range_of_idem {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (P : V →ₗ[ℂ] V) (hidem : P.comp P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro x ⟨y, rfl⟩ hx
      have : P (P y) = P y := congrArg (fun f => f y) hidem
      exact this.symm.trans hx
    · rw [codisjoint_iff]
      ext x; simp only [Submodule.mem_top, iff_true]
      have hx : x = P x + (x - P x) := by abel
      rw [hx]
      refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      change P (x - P x) = 0
      have : P (P x) = P x := congrArg (fun f => f x) hidem
      rw [map_sub, this, sub_self]
  let b1 := Module.finBasis ℂ (LinearMap.range P)
  let b2 := Module.finBasis ℂ (LinearMap.ker P)
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  let b := (b1.prod b2).map e
  rw [LinearMap.trace_eq_matrix_trace ℂ b P, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Fintype.sum_sum_type]
  have h1 : ∀ i, LinearMap.toMatrix b b P (Sum.inl i) (Sum.inl i) = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hbi : b (Sum.inl i) = (b1 i : V) := by
      simp [b, e, Module.Basis.map_apply, Module.Basis.prod_apply]
    have hPbi : P (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hbi]
      obtain ⟨y, hy⟩ := (b1 i).property
      have hpp : P (P y) = P y := congrArg (fun f => f y) hidem
      exact (congrArg P hy.symm).trans (hpp.trans hy)
    rw [hPbi, b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j, LinearMap.toMatrix b b P (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hbj : b (Sum.inr j) = (b2 j : V) := by
      simp [b, e, Module.Basis.map_apply, Module.Basis.prod_apply]
    have hPbj : P (b (Sum.inr j)) = 0 := by rw [hbj]; exact (b2 j).property
    rw [hPbj, map_zero, Finsupp.zero_apply]
  simp [h1, h2]

/-- **Maschke's Theorem, Complex Schur's Lemma, Character Orthogonality & `G`-CNN Parameter Count**:
1. **Real Weyl Unitarization & Maschke's Theorem** for ANY finite group `G` and real rep `ρ`;
2. **Complex Schur's Lemma** (isomorphism dichotomy + scalar self-intertwiner);
3. **Schur Matrix-Element & Character Orthogonality** for unitary complex irreps;
4. **Exact Equivariant Layer Dimension**: `dim_ℂ Hom_G(ρ, σ) = (1/|G|) ∑_g χ_σ(g) conj(χ_ρ(g))`
   for ANY unitary representations `ρ, σ`! -/
theorem group_equivariant_maschke_schur_and_dim.{u} {G : Type u} [Group G] [Fintype G] :
    -- (1) Real Weyl Unitarization & Maschke's Theorem
    (∀ {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℝ),
      let MG : Matrix (Fin d) (Fin d) ℝ :=
        ((1 : ℝ) / (Fintype.card G : ℝ)) • ∑ g : G, (ρ g)ᵀ * ρ g
      MG.IsSymm ∧
      (∀ v : Fin d → ℝ, v ≠ 0 → 0 < dotProduct v (MG.mulVec v)) ∧
      (∀ g : G, (ρ g)ᵀ * MG * ρ g = MG) ∧
      (∀ W : Submodule ℝ (Fin d → ℝ), (∀ g : G, ∀ w ∈ W, (ρ g).mulVec w ∈ W) →
        ∃ W' : Submodule ℝ (Fin d → ℝ),
          (∀ g : G, ∀ v ∈ W', (ρ g).mulVec v ∈ W') ∧ IsCompl W W')) ∧
    -- (2) Complex Schur's Lemma
    (∀ {d₁ d₂ : ℕ}
      (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ),
      IsComplexIrrep ρ → IsComplexIrrep σ →
      ∀ T : Matrix (Fin d₂) (Fin d₁) ℂ, (∀ g : G, T * ρ g = σ g * T) →
      T = 0 ∨ (Function.Bijective T.mulVecLin ∧ d₁ = d₂)) ∧
    (∀ {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ),
      IsComplexIrrep ρ →
      ∀ T : Matrix (Fin d) (Fin d) ℂ, (∀ g : G, T * ρ g = ρ g * T) →
      ∃ c : ℂ, T = c • 1) ∧
    -- (3) Schur Matrix-Element & Character Orthogonality
    (∀ {d₁ d₂ : ℕ}
      (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ),
      IsComplexIrrep ρ → IsComplexIrrep σ → IsUnitaryRep ρ → IsUnitaryRep σ →
      (¬∃ S : Matrix (Fin d₂) (Fin d₁) ℂ, Function.Bijective S.mulVecLin ∧ ∀ g, S * ρ g = σ g * S) →
      (∀ a i : Fin d₂, ∀ b j : Fin d₁, ∑ g : G, σ g a i * star (ρ g b j) = 0) ∧
      ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, (σ g).trace * star (ρ g).trace = 0) ∧
    (∀ {d : ℕ}
      (ρ : G →* Matrix (Fin d) (Fin d) ℂ),
      IsComplexIrrep ρ → IsUnitaryRep ρ →
      (∀ a i b j : Fin d,
        ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, ρ g a i * star (ρ g b j) =
          if a = b ∧ i = j then (1 : ℂ) / (d : ℂ) else 0) ∧
      ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, (ρ g).trace * star (ρ g).trace = 1) ∧
    -- (4) Exact `G`-CNN Equivariant Layer Parameter Dimension (arbitrary unitary reps!)
    (∀ {d₁ d₂ : ℕ}
      (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ),
      IsUnitaryRep ρ → IsUnitaryRep σ →
      (Module.finrank ℂ (LinearMap.range (reynoldsLin ρ σ)) : ℂ) =
        ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, (σ g).trace * star (ρ g).trace ∧
      ∀ T : Matrix (Fin d₂) (Fin d₁) ℂ,
        T ∈ LinearMap.range (reynoldsLin ρ σ) ↔ (∀ g : G, T * ρ g = σ g * T)) := by
  have hcard_pos : (0 : ℕ) < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hrey_int : ∀ {d₁ d₂ : ℕ}
      (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ),
      IsUnitaryRep ρ → ∀ A g₀,
        reynoldsIntertwiner ρ σ A * ρ g₀ = σ g₀ * reynoldsIntertwiner ρ σ A := by
    intro d₁ d₂ ρ σ hρ A g₀
    have hρ_inv : ∀ g : G, (ρ g)ᴴ = ρ g⁻¹ := fun g => by
      have h1 : (ρ g)ᴴ * ρ g = 1 := hρ g
      calc (ρ g)ᴴ = (ρ g)ᴴ * 1 := (Matrix.mul_one _).symm
        _ = (ρ g)ᴴ * (ρ g * ρ g⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one]
        _ = ((ρ g)ᴴ * ρ g) * ρ g⁻¹ := by rw [Matrix.mul_assoc]
        _ = ρ g⁻¹ := by rw [h1, Matrix.one_mul]
    change (((1 : ℂ) / (Fintype.card G : ℂ)) • ∑ g : G, σ g * A * (ρ g)ᴴ) * ρ g₀ =
      σ g₀ * (((1 : ℂ) / (Fintype.card G : ℂ)) • ∑ g : G, σ g * A * (ρ g)ᴴ)
    rw [Matrix.smul_mul, show σ g₀ * (((1 : ℂ) / (Fintype.card G : ℂ)) • ∑ g : G, σ g * A * (ρ g)ᴴ) =
      ((1 : ℂ) / (Fintype.card G : ℂ)) • (σ g₀ * ∑ g : G, σ g * A * (ρ g)ᴴ) from by
      ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring]
    congr 1
    rw [Matrix.sum_mul, Matrix.mul_sum]
    have hrew : ∀ g : G, σ g * A * (ρ g)ᴴ * ρ g₀ = σ g₀ * (σ (g₀⁻¹ * g) * A * (ρ (g₀⁻¹ * g))ᴴ) := by
      intro g
      rw [hρ_inv g, hρ_inv (g₀⁻¹ * g), mul_inv_rev, inv_inv, map_mul, map_mul]
      calc σ g * A * ρ g⁻¹ * ρ g₀
          = (σ g₀ * σ g₀⁻¹) * (σ g * A * (ρ g⁻¹ * ρ g₀)) := by
              rw [← map_mul, mul_inv_cancel, map_one, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = σ g₀ * (σ g₀⁻¹ * σ g * A * (ρ g⁻¹ * ρ g₀)) := by simp only [Matrix.mul_assoc]
    simp_rw [hrew]
    exact Fintype.sum_equiv (Equiv.mulLeft g₀⁻¹) _ _ fun _ => rfl
  have hrey_fix : ∀ {d₁ d₂ : ℕ}
      (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ),
      IsUnitaryRep ρ → ∀ T, (∀ g : G, T * ρ g = σ g * T) → reynoldsIntertwiner ρ σ T = T := by
    intro d₁ d₂ ρ σ hρ T hT
    have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
    simp only [reynoldsIntertwiner]
    have hterm : ∀ g : G, σ g * T * (ρ g)ᴴ = T := fun g => by
      rw [← hT g, Matrix.mul_assoc]
      have h1 : ρ g * (ρ g)ᴴ = 1 := Matrix.mul_eq_one_comm.mp (hρ g)
      rw [h1, Matrix.mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, one_div]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  have hschur1 : ∀ {d₁ d₂ : ℕ}
      (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ),
      IsComplexIrrep ρ → IsComplexIrrep σ →
      ∀ T : Matrix (Fin d₂) (Fin d₁) ℂ, (∀ g : G, T * ρ g = σ g * T) →
      T = 0 ∨ (Function.Bijective T.mulVecLin ∧ d₁ = d₂) := by
    intro d₁ d₂ ρ σ hρ hσ T hT
    have hker_inv : ∀ g : G, ∀ w ∈ LinearMap.ker T.mulVecLin, (ρ g).mulVec w ∈ LinearMap.ker T.mulVecLin := by
      intro g w hw
      change T.mulVec ((ρ g).mulVec w) = 0
      rw [Matrix.mulVec_mulVec, hT g, ← Matrix.mulVec_mulVec,
        show T.mulVec w = 0 from hw, Matrix.mulVec_zero]
    have hrng_inv : ∀ g : G, ∀ y ∈ LinearMap.range T.mulVecLin, (σ g).mulVec y ∈ LinearMap.range T.mulVecLin := by
      rintro g _ ⟨w, rfl⟩
      refine ⟨(ρ g).mulVec w, ?_⟩
      change T.mulVec ((ρ g).mulVec w) = (σ g).mulVec (T.mulVec w)
      rw [Matrix.mulVec_mulVec, hT g, ← Matrix.mulVec_mulVec]
    rcases hρ.2 (LinearMap.ker T.mulVecLin) hker_inv with hker_bot | hker_top
    · rcases hσ.2 (LinearMap.range T.mulVecLin) hrng_inv with hrng_bot | hrng_top
      · left
        ext i j
        have hmem : T.mulVec (Pi.single j 1) ∈ LinearMap.range T.mulVecLin := ⟨Pi.single j 1, rfl⟩
        rw [hrng_bot] at hmem
        simpa [Matrix.mulVec_single_one] using congrFun hmem i
      · right
        have hbij : Function.Bijective T.mulVecLin :=
          ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hrng_top⟩
        have hdim : d₁ = d₂ := by
          have heq := (LinearEquiv.ofBijective T.mulVecLin hbij).finrank_eq
          simpa [Module.finrank_fintype_fun_eq_card] using heq
        exact ⟨hbij, hdim⟩
    · left
      ext i j
      have hmem : Pi.single j (1 : ℂ) ∈ LinearMap.ker T.mulVecLin := hker_top.symm ▸ Submodule.mem_top
      simpa [Matrix.mulVec_single_one] using congrFun (show T.mulVec (Pi.single j 1) = 0 from hmem) i
  have hschur2 : ∀ {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ),
      IsComplexIrrep ρ →
      ∀ T : Matrix (Fin d) (Fin d) ℂ, (∀ g : G, T * ρ g = ρ g * T) →
      ∃ c : ℂ, T = c • 1 := by
    intro d ρ hρ T hT
    haveI : Nontrivial (Fin d → ℂ) :=
      ⟨⟨0, fun _ => 1, fun h => zero_ne_one (congrFun h ⟨0, hρ.1⟩)⟩⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T.mulVecLin
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hTc_int : ∀ g : G, (T - c • 1) * ρ g = ρ g * (T - c • 1) := fun g => by
      simp [sub_mul, mul_sub, hT g]
    rcases hschur1 ρ ρ hρ hρ (T - c • 1) hTc_int with h0 | ⟨hbij, _⟩
    · exact ⟨c, sub_eq_zero.mp h0⟩
    · exfalso
      have hTv : T.mulVec v = c • v := Module.End.mem_eigenspace_iff.mp hv.1
      have hv0 : (T - c • 1).mulVec v = 0 := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hTv, sub_self]
      exact hv.2 (hbij.1 (by change (T - c • 1).mulVec v = (T - c • 1).mulVec 0; rw [hv0, Matrix.mulVec_zero]))
  refine ⟨?_, hschur1, hschur2, ?_, ?_, ?_⟩
  · -- (1) Real Weyl Unitarization & Maschke
    intro d ρ MG
    have hc_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hcard_pos
    have hsym : MG.IsSymm := by
      ext i j
      simp [MG, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.mul_apply, mul_comm]
    have hpd : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dotProduct v (MG.mulVec v) := by
      intro v hv
      have hexp : dotProduct v (MG.mulVec v) =
          ((1 : ℝ) / (Fintype.card G : ℝ)) * ∑ g : G, dotProduct ((ρ g).mulVec v) ((ρ g).mulVec v) := by
        simp only [MG, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
          dotProduct_sum]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose]
      rw [hexp]
      have hterm_nn : ∀ g : G, 0 ≤ dotProduct ((ρ g).mulVec v) ((ρ g).mulVec v) :=
        fun g => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have h1_pos : 0 < dotProduct ((ρ 1).mulVec v) ((ρ 1).mulVec v) := by
        rw [map_one, Matrix.one_mulVec]
        exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
          (Ne.symm (fun h0 => hv (dotProduct_self_eq_zero.mp h0)))
      exact mul_pos (div_pos one_pos hc_pos)
        (lt_of_lt_of_le h1_pos (Finset.single_le_sum (fun g _ => hterm_nn g) (Finset.mem_univ 1)))
    have hinv : ∀ g : G, (ρ g)ᵀ * MG * ρ g = MG := by
      intro g
      simp only [MG, mul_smul_comm, smul_mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      have hterm : ∀ h : G, (ρ g)ᵀ * ((ρ h)ᵀ * ρ h) * ρ g = (ρ (h * g))ᵀ * ρ (h * g) := fun h => by
        rw [map_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl
    refine ⟨hsym, hpd, hinv, ?_⟩
    intro W hW
    let W' : Submodule ℝ (Fin d → ℝ) :=
      { carrier := {v | ∀ w ∈ W, dotProduct w (MG.mulVec v) = 0}
        add_mem' := fun {a b} ha hb w hw => by
          rw [Matrix.mulVec_add, dotProduct_add, ha w hw, hb w hw, add_zero]
        zero_mem' := fun w _ => by simp
        smul_mem' := fun c {a} ha w hw => by
          rw [Matrix.mulVec_smul, dotProduct_smul, ha w hw, smul_zero] }
    have hW'_inv : ∀ g : G, ∀ v ∈ W', (ρ g).mulVec v ∈ W' := by
      intro g v hv w hw
      have h1 : dotProduct w (MG.mulVec ((ρ g).mulVec v)) =
          dotProduct ((ρ g⁻¹).mulVec w) (MG.mulVec v) := by
        have hstep : MG * ρ g = (ρ g⁻¹)ᵀ * MG := by
          have hg := hinv g
          calc MG * ρ g = 1 * (MG * ρ g) := (Matrix.one_mul _).symm
            _ = ((ρ g⁻¹)ᵀ * (ρ g)ᵀ) * (MG * ρ g) := by
                rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
            _ = (ρ g⁻¹)ᵀ * ((ρ g)ᵀ * MG * ρ g) := by simp only [Matrix.mul_assoc]
            _ = (ρ g⁻¹)ᵀ * MG := by rw [hg]
        rw [Matrix.mulVec_mulVec, hstep, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      rw [h1]
      exact hv _ (hW g⁻¹ w hw)
    have hdisj : Disjoint W W' := by
      rw [Submodule.disjoint_def]
      intro v hvW hvW'
      by_contra hne
      have hpos := hpd v hne
      linarith [hvW' v hvW]
    have hMG_inj : Function.Injective MG.mulVecLin := fun a b hab => by
      by_contra hne
      have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
      have hpos := hpd (a - b) hsub
      have h0 : MG.mulVec (a - b) = 0 := by
        rw [Matrix.mulVec_sub, show MG.mulVec a = MG.mulVec b from hab, sub_self]
      rw [h0, dotProduct_zero] at hpos; linarith
    have hMG_bij : Function.Bijective MG.mulVecLin :=
      ⟨hMG_inj, LinearMap.injective_iff_surjective.mp hMG_inj⟩
    let MGe : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofBijective MG.mulVecLin hMG_bij
    -- Define `f : (Fin d → ℝ) →ₗ[ℝ] Module.Dual ℝ W` sending `v ↦ (w ↦ w ⬝ᵥ MG v)`, ker = W'
    let f : (Fin d → ℝ) →ₗ[ℝ] (W →ₗ[ℝ] ℝ) :=
      { toFun := fun v =>
          { toFun := fun w => dotProduct (w : Fin d → ℝ) (MG.mulVec v)
            map_add' := fun a b => by simp [add_dotProduct]
            map_smul' := fun c a => by simp [smul_dotProduct] }
        map_add' := fun a b => by ext w; simp [Matrix.mulVec_add, dotProduct_add]
        map_smul' := fun c a => by ext w; simp [Matrix.mulVec_smul, dotProduct_smul] }
    have hker_f : LinearMap.ker f = W' := by
      ext v; constructor
      · intro hv w hw; exact congrArg (fun g : W →ₗ[ℝ] ℝ => g ⟨w, hw⟩) hv
      · intro hv; ext w; exact hv w w.property
    have hdim_bound : Module.finrank ℝ W + Module.finrank ℝ W' ≥ d := by
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      have hd1 : Module.finrank ℝ (Fin d → ℝ) = d := by
        simp [Module.finrank_fintype_fun_eq_card]
      have hd2 : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ (W →ₗ[ℝ] ℝ) :=
        Submodule.finrank_le _
      have hd3 : Module.finrank ℝ (W →ₗ[ℝ] ℝ) = Module.finrank ℝ W := by
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
      rw [hker_f, hd1] at hrn
      omega
    have htop : W ⊔ W' = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq W W'
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hmod
      have hle : Module.finrank ℝ ↥(W ⊔ W') ≤ d := by
        simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (W ⊔ W')
      have hd1 : Module.finrank ℝ (Fin d → ℝ) = d := by
        simp [Module.finrank_fintype_fun_eq_card]
      omega
    exact ⟨W', hW'_inv, ⟨hdisj, codisjoint_iff.mpr htop⟩⟩
  · -- (3a) Non-isomorphic irreps orthogonality
    intro d₁ d₂ ρ σ hρ hσ hρu _ hnoniso
    have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
    have hzero : ∀ A : Matrix (Fin d₂) (Fin d₁) ℂ, reynoldsIntertwiner ρ σ A = 0 := fun A => by
      rcases hschur1 ρ σ hρ hσ (reynoldsIntertwiner ρ σ A) (hrey_int ρ σ hρu A) with h0 | ⟨hbij, _⟩
      · exact h0
      · exact absurd ⟨reynoldsIntertwiner ρ σ A, hbij, hrey_int ρ σ hρu A⟩ hnoniso
    have hsingle : ∀ (i y : Fin d₂) (j x : Fin d₁),
        Matrix.single i j (1 : ℂ) y x = if y = i ∧ x = j then 1 else 0 := fun i y j x => by
      unfold Matrix.single
      by_cases hy : y = i <;> by_cases hx : x = j <;> simp [hy, hx, Ne.symm]
    have hmat : ∀ a i : Fin d₂, ∀ b j : Fin d₁, ∑ g : G, σ g a i * star (ρ g b j) = 0 := by
      intro a i b j
      have h := congrFun (congrFun (hzero (Matrix.single i j (1 : ℂ))) a) b
      simp only [reynoldsIntertwiner, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
        Matrix.mul_apply, hsingle, Matrix.conjTranspose_apply, Matrix.zero_apply] at h
      have hsimp : ∑ g : G, ∑ x : Fin d₁, (∑ y : Fin d₂, σ g a y * (if y = i ∧ x = j then 1 else 0)) *
          star (ρ g b x) = ∑ g : G, σ g a i * star (ρ g b j) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        have h1 : ∀ x : Fin d₁, (∑ y : Fin d₂, σ g a y * (if y = i ∧ x = j then 1 else 0)) =
            if x = j then σ g a i else 0 := fun x => by
          by_cases hx : x = j <;> simp [hx]
        simp_rw [h1]; simp
      rw [hsimp] at h
      exact (mul_eq_zero.mp h).resolve_left (div_ne_zero one_ne_zero hcard_ne)
    refine ⟨hmat, ?_⟩
    have htr : ∑ g : G, (σ g).trace * star (ρ g).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext g; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun a _ => hmat b b a a
    rw [htr, mul_zero]
  · -- (3b) Self-irrep Schur orthogonality
    intro d ρ hρ hρu
    have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρ.1)
    have hval : ∀ A : Matrix (Fin d) (Fin d) ℂ,
        reynoldsIntertwiner ρ ρ A = (A.trace / (d : ℂ)) • 1 := by
      intro A
      obtain ⟨c, hc⟩ := hschur2 ρ hρ (reynoldsIntertwiner ρ ρ A) (hrey_int ρ ρ hρu A)
      have htr_eq : (reynoldsIntertwiner ρ ρ A).trace = A.trace := by
        simp only [reynoldsIntertwiner, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
        have hterm : ∀ g : G, (ρ g * A * (ρ g)ᴴ).trace = A.trace := fun g => by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hρu g, Matrix.one_mul]
        simp [hterm, hcard_ne]
      rw [hc, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at htr_eq
      rw [hc, show c = A.trace / (d : ℂ) from eq_div_of_mul_eq hd_ne htr_eq]
    have hsingle : ∀ (i y j x : Fin d),
        Matrix.single i j (1 : ℂ) y x = if y = i ∧ x = j then 1 else 0 := fun i y j x => by
      unfold Matrix.single
      by_cases hy : y = i <;> by_cases hx : x = j <;> simp [hy, hx, Ne.symm]
    have hmat : ∀ a i b j : Fin d,
        ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, ρ g a i * star (ρ g b j) =
          if a = b ∧ i = j then (1 : ℂ) / (d : ℂ) else 0 := by
      intro a i b j
      have h := congrFun (congrFun (hval (Matrix.single i j (1 : ℂ))) a) b
      simp only [reynoldsIntertwiner, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
        Matrix.mul_apply, hsingle, Matrix.conjTranspose_apply, Matrix.one_apply] at h
      have hsimp : ∑ g : G, ∑ x : Fin d, (∑ y : Fin d, ρ g a y * (if y = i ∧ x = j then 1 else 0)) *
          star (ρ g b x) = ∑ g : G, ρ g a i * star (ρ g b j) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        have h1 : ∀ x : Fin d, (∑ y : Fin d, ρ g a y * (if y = i ∧ x = j then 1 else 0)) =
            if x = j then ρ g a i else 0 := fun x => by
          by_cases hx : x = j <;> simp [hx]
        simp_rw [h1]; simp
      rw [hsimp] at h
      have htr_s : (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, hsingle]
        by_cases hij : i = j <;> simp [hij]
      rw [htr_s] at h
      by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij] at h ⊢ <;> exact h
    refine ⟨hmat, ?_⟩
    have htr : ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, (ρ g).trace * star (ρ g).trace =
        ∑ a : Fin d, ∑ b : Fin d,
          ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, ρ g a a * star (ρ g b b) := by
      have hrhs : ∑ a : Fin d, ∑ b : Fin d,
          ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, ρ g a a * star (ρ g b b) =
          ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ a : Fin d, ∑ b : Fin d, ∑ g : G, ρ g a a * star (ρ g b b) := by
        simp_rw [Finset.mul_sum]
      rw [hrhs]; congr 1
      simp only [Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext g; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
    rw [htr]
    simp_rw [hmat]
    simp [hd_ne]
  · -- (4) Exact equivariant parameter dimension for arbitrary unitary representations
    intro d₁ d₂ ρ σ hρu _
    have hidem : (reynoldsLin ρ σ).comp (reynoldsLin ρ σ) = reynoldsLin ρ σ := by
      ext A i j
      exact congrFun (congrFun (hrey_fix ρ σ hρu _ (hrey_int ρ σ hρu A)) i) j
    have htr_dim := trace_eq_finrank_range_of_idem (reynoldsLin ρ σ) hidem
    let b := Matrix.stdBasis ℂ (Fin d₂) (Fin d₁)
    have htr_comp : LinearMap.trace ℂ (Matrix (Fin d₂) (Fin d₁) ℂ) (reynoldsLin ρ σ) =
        ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, (σ g).trace * star (ρ g).trace := by
      have hsingle : ∀ (i y : Fin d₂) (j x : Fin d₁),
          Matrix.single i j (1 : ℂ) y x = if y = i ∧ x = j then 1 else 0 := fun i y j x => by
        unfold Matrix.single
        by_cases hy : y = i <;> by_cases hx : x = j <;> simp [hy, hx, Ne.symm]
      rw [LinearMap.trace_eq_matrix_trace ℂ b (reynoldsLin ρ σ)]
      simp only [Matrix.trace, Matrix.diag_apply]
      have hentry : ∀ p : Fin d₂ × Fin d₁,
          LinearMap.toMatrix b b (reynoldsLin ρ σ) p p =
          ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, σ g p.1 p.1 * star (ρ g p.2 p.2) := by
        intro ⟨i, j⟩
        rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
        change (reynoldsIntertwiner ρ σ (Matrix.single i j 1)) i j = _
        simp only [reynoldsIntertwiner, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
          Matrix.mul_apply, hsingle, Matrix.conjTranspose_apply]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        have h1 : ∀ x : Fin d₁, (∑ y : Fin d₂, σ g i y * (if y = i ∧ x = j then 1 else 0)) =
            if x = j then σ g i i else 0 := fun x => by
          by_cases hx : x = j <;> simp [hx]
        simp_rw [h1]; simp
      simp_rw [hentry, ← Finset.mul_sum, Fintype.sum_prod_type]
      congr 1
      simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    refine ⟨htr_dim.symm.trans htr_comp, fun T => ⟨?_, ?_⟩⟩
    · rintro ⟨A, rfl⟩ g; exact hrey_int ρ σ hρu A g
    · intro hT; exact ⟨T, hrey_fix ρ σ hρu T hT⟩

/-! ## Section 3: Forman–Ricci, Ollivier–Ricci & Discrete Bonnet–Myers -/

/-- Vertex degree of a Boolean adjacency matrix. -/
def gdeg {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => adj u w)).card

/-- Number of common neighbors (triangles sharing edge `(u, v)`). -/
def triCount {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => adj u w && adj v w)).card

/-- Triangle-augmented Forman–Ricci curvature `4 - deg u - deg v + 3 |N(u) ∩ N(v)|`. -/
def formanRicciTri {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) : ℤ :=
  4 - (gdeg adj u : ℤ) - (gdeg adj v : ℤ) + 3 * (triCount adj u v : ℤ)

/-- `K_n` adjacency matrix. -/
def knAdj (n : ℕ) (u v : Fin n) : Bool := decide (u ≠ v)

/-- `K_d + K_d` dumbbell graph on `Fin (2 * d)`: cliques `{0..d-1}` and `{d..2d-1}` linked by bridge `(0, d)`. -/
def dumbbellAdj (d : ℕ) (u v : Fin (2 * d)) : Bool :=
  if u = v then false
  else if (u.val < d ∧ v.val < d) ∨ (d ≤ u.val ∧ d ≤ v.val) then true
  else (u.val = 0 ∧ v.val = d) ∨ (u.val = d ∧ v.val = 0)

/-- Coupling predicate between two finite probability distributions. -/
def IsCoupling {V : Type*} [Fintype V] (μ ν : V → ℝ) (π : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ π x y) ∧ (∀ x, ∑ y, π x y = μ x) ∧ (∀ y, ∑ x, π x y = ν y)

/-- Expected 1-step jump length `J(x) = ∑_y μ(x, y) d(x, y)`. -/
def jumpLen {V : Type*} [Fintype V] (d : V → V → ℝ) (μ : V → V → ℝ) (x : V) : ℝ :=
  ∑ y, μ x y * d x y

/-- **Forman–Ricci Curvature, Ollivier–Ricci Weak Duality & Discrete Bonnet–Myers Diameter Bound**:
1. Forman–Ricci: `K_n` has `Ric_F^Δ = n > 0`; any triangle-free edge with `deg ≥ 2` has `≤ 0`;
   on the `K_d + K_d` dumbbell (`d ≥ 3`), the bridge has `Ric_F^Δ = 4 - 2d < 0` while intra-clique
   edge `(0, 1)` has `Ric_F^Δ = d - 1 > 0`!
2. Weak Kantorovich–Rubinstein `1`-Lipschitz duality for arbitrary finite spaces.
3. **Discrete Bonnet–Myers Theorem** (Ollivier 2009): if every step along a shortest path of length
   `L = d(x, y)` admits a coupling of cost `≤ 1 - κ₀` (`κ₀ > 0`) and `jumpLen ≤ Jmax`, then
   **`d(x, y) ≤ 2 Jmax / κ₀`**!
4. Exact Ollivier–Ricci curvature on `K_n` (`W₁ = 1/(n-1)`, `κ = (n-2)/(n-1)`) and on the
   `2d`-vertex local `d`-regular tree neighborhood (`W₁ = 3 - 4/d`, `κ = 4/d - 2`, strictly `< 0`
   for `d ≥ 3`, `= 0` for the path `d = 2`!). -/
lemma weak_kantorovich_dual.{u} {W : Type u} [Fintype W]
    (d : W → W → ℝ) (μ ν : W → ℝ) (π : W → W → ℝ) (f : W → ℝ)
    (hπ : IsCoupling μ ν π) (hlip : ∀ x y, |f x - f y| ≤ d x y) :
    ∑ x, (μ x - ν x) * f x ≤ ∑ x, ∑ y, π x y * d x y := by
  have heq : ∑ x, (μ x - ν x) * f x = ∑ x, ∑ y, π x y * (f x - f y) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ x, μ x * f x = ∑ x, ∑ y, π x y * f x :=
      Finset.sum_congr rfl fun x _ => by rw [← hπ.2.1 x, Finset.sum_mul]
    have h2 : ∑ y, ν y * f y = ∑ x, ∑ y, π x y * f y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => by rw [← hπ.2.2 y, Finset.sum_mul]
    rw [h1, h2]
  rw [heq]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hlip x y)) (hπ.1 x y)

private lemma tree_ollivier_ricci_aux {d : ℕ} (hd : 2 ≤ d) :
    let dT : Fin (2 * d) → Fin (2 * d) → ℝ := fun a b =>
      if a = b then 0
      else if a.val < d ∧ b.val < d then
        if a.val = 0 ∨ b.val = 0 then 1 else 2
      else if d ≤ a.val ∧ d ≤ b.val then
        if a.val = d ∨ b.val = d then 1 else 2
      else
        (if a.val < d then (if a.val = 0 then 0 else 1) else (if a.val = d then 0 else 1)) +
        1 +
        (if b.val < d then (if b.val = 0 then 0 else 1) else (if b.val = d then 0 else 1))
    let μu : Fin (2 * d) → ℝ := fun x =>
      if x.val = d ∨ (0 < x.val ∧ x.val < d) then 1 / (d : ℝ) else 0
    let μv : Fin (2 * d) → ℝ := fun x =>
      if x.val = 0 ∨ (d < x.val ∧ x.val < 2 * d) then 1 / (d : ℝ) else 0
    (∃ π, IsCoupling μu μv π ∧ ∑ a, ∑ b, π a b * dT a b = 3 - 4 / (d : ℝ)) ∧
    (∀ π, IsCoupling μu μv π → 3 - 4 / (d : ℝ) ≤ ∑ a, ∑ b, π a b * dT a b) ∧
    1 - (3 - 4 / (d : ℝ)) = 4 / (d : ℝ) - 2 := by
  intro dT μu μv
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℕ) < d := by omega
  let u0 : Fin (2 * d) := ⟨0, by omega⟩
  let u1 : Fin (2 * d) := ⟨1, by omega⟩
  let v0 : Fin (2 * d) := ⟨d, by omega⟩
  let v1 : Fin (2 * d) := ⟨d + 1, by omega⟩
  -- Coupling: `v0 ↦ v1`, `u1 ↦ u0`, and for `2 ≤ i < d`, `i ↦ d + i` (all mass `1/d`).
  let π : Fin (2 * d) → Fin (2 * d) → ℝ := fun a b =>
    if a.val = d ∧ b.val = d + 1 then 1 / (d : ℝ)
    else if a.val = 1 ∧ b.val = 0 then 1 / (d : ℝ)
    else if 2 ≤ a.val ∧ a.val < d ∧ b.val = d + a.val then 1 / (d : ℝ)
    else 0
  have hπ : IsCoupling μu μv π := by
    refine ⟨fun a b => by dsimp only [π]; split_ifs <;> positivity, ?_, ?_⟩
    · intro a
      by_cases had : a.val = d
      · have : ∑ b : Fin (2 * d), π a b = 1 / (d : ℝ) := by
          rw [Finset.sum_eq_single v1]
          · simp [π, had, v1]
          · intro b _ hb; simp only [π, had, show ¬(d = 1) by omega,
              show ¬(d < d) by omega, false_and, if_false, true_and, and_false,
              ite_eq_right_iff]; intro h; exfalso; exact hb (Fin.ext h)
          · simp
        rw [this]; simp [μu, had]
      · by_cases ha1 : a.val = 1
        · have : ∑ b : Fin (2 * d), π a b = 1 / (d : ℝ) := by
            rw [Finset.sum_eq_single u0]
            · simp [π, ha1, u0, show ¬(1 = d) by omega]
            · intro b _ hb; simp only [π, ha1, show ¬(1 = d) by omega,
                show ¬(2 ≤ 1) by omega, false_and, if_false, true_and,
                ite_eq_right_iff]; intro h; exfalso; exact hb (Fin.ext h)
            · simp
          rw [this]; simp [μu, ha1, h1]
        · by_cases ha2 : 2 ≤ a.val ∧ a.val < d
          · let tgt : Fin (2 * d) := ⟨d + a.val, by omega⟩
            have : ∑ b : Fin (2 * d), π a b = 1 / (d : ℝ) := by
              rw [Finset.sum_eq_single tgt]
              · simp [π, tgt, had, ha1, ha2]
              · intro b _ hb; simp only [π, had, ha1, ha2, false_and, if_false, true_and,
                  ite_eq_right_iff]; intro h; exfalso; exact hb (Fin.ext h)
              · simp
            rw [this]; simp [μu, show 0 < a.val by omega, ha2.2]
          · have : ∑ b : Fin (2 * d), π a b = 0 :=
              Finset.sum_eq_zero fun b _ => by
                dsimp only [π]; split_ifs <;> first | rfl | (exfalso; omega)
            rw [this]; simp [μu, had, show ¬(0 < a.val ∧ a.val < d) by omega]
    · intro b
      by_cases hb0 : b.val = 0
      · have : ∑ a : Fin (2 * d), π a b = 1 / (d : ℝ) := by
          rw [Finset.sum_eq_single u1]
          · simp [π, hb0, u1, show ¬(1 = d) by omega]
          · intro a _ ha; simp only [π, hb0, show ¬(0 = d + 1) by omega,
              show ¬(0 = d + a.val) by omega, and_false, if_false,
              ite_eq_right_iff]; intro h; exfalso; exact ha (Fin.ext h.1)
          · simp
        rw [this]; simp [μv, hb0]
      · by_cases hb1 : b.val = d + 1
        · have : ∑ a : Fin (2 * d), π a b = 1 / (d : ℝ) := by
            rw [Finset.sum_eq_single v0]
            · simp [π, hb1, v0]
            · intro a _ ha; simp only [π, hb1, show ¬(d + 1 = 0) by omega, and_false, if_false]
              split_ifs with h1' h2'
              · exfalso; exact ha (Fin.ext h1'.1)
              · exfalso; omega
              · rfl
            · simp
          rw [this]; simp [μv, hb1, show d < d + 1 ∧ d + 1 < 2 * d by omega]
        · by_cases hbr : d + 2 ≤ b.val ∧ b.val < 2 * d
          · let src : Fin (2 * d) := ⟨b.val - d, by omega⟩
            have : ∑ a : Fin (2 * d), π a b = 1 / (d : ℝ) := by
              rw [Finset.sum_eq_single src]
              · dsimp only [π, src]
                rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              · intro a _ ha; dsimp only [π]
                rw [if_neg (by omega), if_neg (by omega), if_neg]
                rintro ⟨_, _, he⟩; exact ha (Fin.ext (by dsimp only [src]; omega))
              · simp
            rw [this]; simp [μv, show d < b.val by omega]
          · have : ∑ a : Fin (2 * d), π a b = 0 :=
              Finset.sum_eq_zero fun a _ => by
                dsimp only [π]; split_ifs <;> first | rfl | (exfalso; have := b.isLt; omega)
            rw [this]; dsimp only [μv]; rw [if_neg (by have := b.isLt; omega)]
  have hcost : ∑ a, ∑ b, π a b * dT a b = 3 - 4 / (d : ℝ) := by
    have hrow : ∀ a : Fin (2 * d), ∑ b, π a b * dT a b =
        if a.val = d then 1 / (d : ℝ)
        else if a.val = 1 then 1 / (d : ℝ)
        else if 2 ≤ a.val ∧ a.val < d then 3 / (d : ℝ)
        else 0 := fun a => by
      by_cases had : a.val = d
      · rw [if_pos had, Finset.sum_eq_single v1]
        · have hne : a ≠ v1 := fun h => by have := congrArg Fin.val h; dsimp only [v1] at this; omega
          have hdt : dT a v1 = 1 := by
            dsimp only [dT, v1]; rw [if_neg hne, if_neg (by omega), if_pos (by omega), if_pos (by omega)]
          have hpv : π a v1 = 1 / (d : ℝ) := by
            dsimp only [π, v1]; rw [if_pos ⟨had, rfl⟩]
          rw [hpv, hdt, mul_one]
        · intro b _ hb; dsimp only [π]
          rw [if_neg (fun h => hb (Fin.ext (by dsimp only [v1]; exact h.2))),
            if_neg (by omega), if_neg (by omega), zero_mul]
        · simp
      · rw [if_neg had]
        by_cases ha1 : a.val = 1
        · rw [if_pos ha1, Finset.sum_eq_single u0]
          · have hne : a ≠ u0 := fun h => by have := congrArg Fin.val h; dsimp only [u0] at this; omega
            have hdt : dT a u0 = 1 := by
              dsimp only [dT, u0]; rw [if_neg hne, if_pos (by omega), if_pos (by omega)]
            have hpv : π a u0 = 1 / (d : ℝ) := by
              dsimp only [π, u0]; rw [if_neg (by omega), if_pos ⟨ha1, rfl⟩]
            rw [hpv, hdt, mul_one]
          · intro b _ hb; dsimp only [π]
            rw [if_neg (by omega), if_neg (fun h => hb (Fin.ext (by dsimp only [u0]; exact h.2))),
              if_neg (by omega), zero_mul]
          · simp
        · rw [if_neg ha1]
          by_cases ha2 : 2 ≤ a.val ∧ a.val < d
          · rw [if_pos ha2]
            let tgt : Fin (2 * d) := ⟨d + a.val, by omega⟩
            rw [Finset.sum_eq_single tgt]
            · have hne : a ≠ tgt := fun h => by have := congrArg Fin.val h; dsimp only [tgt] at this; omega
              have hdt : dT a tgt = 3 := by
                dsimp only [dT, tgt]; rw [if_neg hne, if_neg (by omega), if_neg (by omega)]
                rw [if_pos ha2.2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                norm_num
              have hpv : π a tgt = 1 / (d : ℝ) := by
                dsimp only [π, tgt]; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨ha2.1, ha2.2, rfl⟩]
              rw [hpv, hdt]; ring
            · intro b _ hb; dsimp only [π]
              rw [if_neg (by omega), if_neg (by omega),
                if_neg (fun h => hb (Fin.ext (by dsimp only [tgt]; exact h.2.2))), zero_mul]
            · simp
          · rw [if_neg ha2]
            refine Finset.sum_eq_zero fun b _ => ?_
            dsimp only [π]; split_ifs <;> first | rw [zero_mul] | (exfalso; omega)
    simp_rw [hrow]
    have hcnt2 : (Finset.univ.filter (fun a : Fin (2 * d) => 2 ≤ a.val ∧ a.val < d)).card = d - 2 := by
      have hbij : Finset.univ.filter (fun a : Fin (2 * d) => 2 ≤ a.val ∧ a.val < d) =
          (Finset.univ : Finset (Fin (d - 2))).image (fun i => (⟨2 + i.val, by omega⟩ : Fin (2 * d))) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        exact ⟨fun ha => ⟨⟨a.val - 2, by omega⟩, by dsimp only; omega⟩,
          fun ⟨i, hi⟩ => by have := i.isLt; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))]
      simp
    have hsplit : ∑ a : Fin (2 * d),
        (if a.val = d then 1 / (d : ℝ) else if a.val = 1 then 1 / (d : ℝ)
         else if 2 ≤ a.val ∧ a.val < d then 3 / (d : ℝ) else 0) =
        1 / (d : ℝ) + 1 / (d : ℝ) + (d - 2 : ℕ) * (3 / (d : ℝ)) := by
      have hs1 : ∑ a : Fin (2 * d), (if a.val = d then 1 / (d : ℝ) else 0) = 1 / (d : ℝ) := by
        rw [Finset.sum_eq_single v0]
        · simp [v0]
        · intro a _ ha; exact if_neg (fun h => ha (Fin.ext h))
        · simp
      have hs2 : ∑ a : Fin (2 * d), (if a.val = 1 then 1 / (d : ℝ) else 0) = 1 / (d : ℝ) := by
        rw [Finset.sum_eq_single u1]
        · simp [u1]
        · intro a _ ha; exact if_neg (fun h => ha (Fin.ext h))
        · simp
      have hs3 : ∑ a : Fin (2 * d), (if 2 ≤ a.val ∧ a.val < d then 3 / (d : ℝ) else 0) =
          (d - 2 : ℕ) * (3 / (d : ℝ)) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, hcnt2]
      trans ((∑ a : Fin (2 * d), if a.val = d then 1 / (d : ℝ) else 0) +
        (∑ a : Fin (2 * d), if a.val = 1 then 1 / (d : ℝ) else 0) +
        (∑ a : Fin (2 * d), if 2 ≤ a.val ∧ a.val < d then 3 / (d : ℝ) else 0))
      · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases had : a.val = d
        · rw [if_pos had, if_pos had, if_neg (by omega), if_neg (by omega)]; ring
        · by_cases ha1 : a.val = 1
          · rw [if_neg had, if_neg had, if_pos ha1, if_pos ha1, if_neg (by omega)]; ring
          · by_cases ha2 : 2 ≤ a.val ∧ a.val < d
            · simp [had, ha1, ha2]
            · simp [had, ha1, ha2]
      · rw [hs1, hs2, hs3]
    rw [hsplit, Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; field_simp; ring
  refine ⟨⟨π, hπ, hcost⟩, ?_, by ring⟩
  intro π' hπ'
  -- Dual 1-Lipschitz witness: `f(u's leaves) = 0, f(u) = 1, f(v) = 2, f(v's leaves) = 3`!
  let f : Fin (2 * d) → ℝ := fun x =>
    if x.val < d then (if x.val = 0 then 1 else 0) else (if x.val = d then 2 else 3)
  have hlip : ∀ x y, |f x - f y| ≤ dT x y := fun x y => by
    by_cases hxy : x = y
    · subst hxy; simp [dT]
    · dsimp only [f, dT]
      rw [if_neg hxy]
      by_cases hx : x.val < d <;> by_cases hy : y.val < d
      · simp only [hx, hy, true_and, if_true]
        by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
        · exfalso; exact hxy (Fin.ext (by omega))
        · simp [hx0, hy0]
        · simp [hx0, hy0]
        · simp [hx0, hy0]
      · have hdy : d ≤ y.val := by omega
        simp only [hx, hy, hdy, show ¬(d ≤ x.val) by omega, and_false, false_and, if_true, if_false]
        by_cases hx0 : x.val = 0 <;> by_cases hyd : y.val = d <;> simp [hx0, hyd] <;> norm_num
      · have hdx : d ≤ x.val := by omega
        simp only [hx, hy, hdx, show ¬(d ≤ y.val) by omega, and_false, false_and, if_true, if_false]
        by_cases hxd : x.val = d <;> by_cases hy0 : y.val = 0 <;> simp [hxd, hy0] <;> norm_num
      · have hdx : d ≤ x.val := by omega
        have hdy : d ≤ y.val := by omega
        simp only [hx, hy, hdx, hdy, and_false, true_and, if_true, if_false]
        by_cases hxd : x.val = d <;> by_cases hyd : y.val = d
        · exfalso; exact hxy (Fin.ext (by omega))
        · simp [hxd, hyd]; norm_num
        · simp [hxd, hyd]; norm_num
        · simp [hxd, hyd]
  have hπs : IsCoupling μv μu (fun a b => π' b a) := ⟨fun a b => hπ'.1 b a, hπ'.2.2, hπ'.2.1⟩
  have hlb := weak_kantorovich_dual (W := Fin (2 * d)) dT μv μu _ f hπs hlip
  have hrhs : ∑ a, ∑ b, π' b a * dT a b = ∑ a, ∑ b, π' a b * dT a b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hsym : dT b a = dT a b := by
      dsimp only [dT]
      by_cases h : a = b
      · subst h; rfl
      · by_cases ha : a.val < d <;> by_cases hb : b.val < d
        · simp only [if_neg h, if_neg (Ne.symm h), ha, hb, and_self, if_true]
          by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0 <;>
            simp only [ha0, hb0, or_true, true_or, or_self, if_true, if_false]
        · have hna : ¬(d ≤ a.val) := by omega
          simp only [if_neg h, if_neg (Ne.symm h), ha, hb, hna, and_false, false_and, if_false]; ring
        · have hnb : ¬(d ≤ b.val) := by omega
          simp only [if_neg h, if_neg (Ne.symm h), ha, hb, hnb, and_false, false_and, if_false]; ring
        · have hda : d ≤ a.val := by omega
          have hdb : d ≤ b.val := by omega
          simp only [if_neg h, if_neg (Ne.symm h), ha, hb, hda, hdb, and_false, false_and, and_self,
            if_false, if_true]
          by_cases had : a.val = d <;> by_cases hbd : b.val = d <;>
            simp only [had, hbd, or_true, true_or, or_self, if_true, if_false]
    rw [hsym]
  have hcntv : (Finset.univ.filter (fun x : Fin (2 * d) => d < x.val ∧ x.val < 2 * d)).card = d - 1 := by
    have hbij : Finset.univ.filter (fun x : Fin (2 * d) => d < x.val ∧ x.val < 2 * d) =
        (Finset.univ : Finset (Fin (d - 1))).image (fun i => (⟨d + 1 + i.val, by omega⟩ : Fin (2 * d))) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      exact ⟨fun hx => ⟨⟨x.val - d - 1, by omega⟩, by dsimp only; omega⟩,
        fun ⟨i, hi⟩ => by have := i.isLt; omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))]
    simp
  have hvalv : ∑ x, μv x * f x = 1 / (d : ℝ) + (d - 1 : ℕ) * (3 / (d : ℝ)) := by
    have h1' : ∑ x, μv x * f x = ∑ x : Fin (2 * d),
        ((if x.val = 0 then 1 / (d : ℝ) else 0) +
         (if d < x.val ∧ x.val < 2 * d then 3 / (d : ℝ) else 0)) :=
      Finset.sum_congr rfl fun x _ => by
        dsimp only [μv, f]
        by_cases h0 : x.val = 0
        · simp [h0, show 0 < d by omega, show ¬(d < 0) by omega]
        · by_cases hr : d < x.val ∧ x.val < 2 * d
          · simp [h0, hr, show ¬(x.val < d) by omega, show ¬(x.val = d) by omega]; ring
          · rw [if_neg (by tauto), zero_mul, if_neg h0, if_neg hr, add_zero]
    rw [h1', Finset.sum_add_distrib]
    have ha : ∑ x : Fin (2 * d), (if x.val = 0 then 1 / (d : ℝ) else 0) = 1 / (d : ℝ) := by
      rw [Finset.sum_eq_single u0]
      · simp [u0]
      · intro x _ hx; exact if_neg (fun h => hx (Fin.ext h))
      · simp
    have hb : ∑ x : Fin (2 * d), (if d < x.val ∧ x.val < 2 * d then 3 / (d : ℝ) else 0) =
        (d - 1 : ℕ) * (3 / (d : ℝ)) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, hcntv]
    rw [ha, hb]
  have hvalu : ∑ x, μu x * f x = 2 / (d : ℝ) := by
    rw [Finset.sum_eq_single v0]
    · simp [μu, f, v0]; ring
    · intro x _ hx; dsimp only [μu, f]
      by_cases hxd : x.val = d
      · exfalso; exact hx (Fin.ext hxd)
      · by_cases hr : 0 < x.val ∧ x.val < d
        · simp [hxd, hr, show x.val ≠ 0 by omega]
        · simp [hxd, hr]
    · simp
  have hdiff : ∑ x, (μv x - μu x) * f x = 3 - 4 / (d : ℝ) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hvalv, hvalu, Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast; field_simp; ring
  linarith

theorem forman_ollivier_ricci_and_bonnet_myers.{u} {V : Type u} [Fintype V] :
    -- (1) Forman–Ricci exact laws
    (∀ {n : ℕ}, 2 ≤ n → ∀ u v : Fin n, u ≠ v → formanRicciTri (knAdj n) u v = (n : ℤ)) ∧
    (∀ {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n),
      triCount adj u v = 0 → 2 ≤ gdeg adj u → 2 ≤ gdeg adj v → formanRicciTri adj u v ≤ 0) ∧
    (∀ {d : ℕ} (hd : 3 ≤ d),
      formanRicciTri (dumbbellAdj d) ⟨0, by omega⟩ ⟨d, by omega⟩ = 4 - 2 * (d : ℤ) ∧
      formanRicciTri (dumbbellAdj d) ⟨0, by omega⟩ ⟨1, by omega⟩ = (d : ℤ) - 1) ∧
    -- (2) Weak Kantorovich duality for `1`-Lipschitz functions
    (∀ (d : V → V → ℝ) (μ ν : V → ℝ) (π : V → V → ℝ) (f : V → ℝ),
      IsCoupling μ ν π → (∀ x y, |f x - f y| ≤ d x y) →
      ∑ x, (μ x - ν x) * f x ≤ ∑ x, ∑ y, π x y * d x y) ∧
    -- (3) Discrete Bonnet–Myers Diameter Bound (Ollivier 2009)
    (∀ (d : V → V → ℝ) (μ : V → V → ℝ)
      (κ₀ Jmax : ℝ) (L : ℕ) (v : Fin (L + 1) → V),
      0 < κ₀ →
      (∀ x, d x x = 0) → (∀ x y, d x y = d y x) → (∀ x y z, d x z ≤ d x y + d y z) →
      (∀ x y, 0 ≤ μ x y) → (∀ x, ∑ y, μ x y = 1) →
      (∀ x, jumpLen d μ x ≤ Jmax) →
      d (v 0) (v (Fin.last L)) = (L : ℝ) →
      (∀ i : Fin L, ∃ π, IsCoupling (μ (v i.castSucc)) (μ (v i.succ)) π ∧
        ∑ a, ∑ b, π a b * d a b ≤ 1 - κ₀) →
      d (v 0) (v (Fin.last L)) ≤ 2 * Jmax / κ₀) ∧
    -- (4a) Exact `K_n` Ollivier–Ricci: `W₁ = 1/(n-1)`, `κ = (n-2)/(n-1)`
    (∀ {n : ℕ}, 2 ≤ n → ∀ u v : Fin n, u ≠ v →
      let dK : Fin n → Fin n → ℝ := fun a b => if a = b then 0 else 1
      let μK : Fin n → Fin n → ℝ := fun a b => if a = b then 0 else 1 / ((n : ℝ) - 1)
      (∃ π, IsCoupling (μK u) (μK v) π ∧ ∑ a, ∑ b, π a b * dK a b = 1 / ((n : ℝ) - 1)) ∧
      (∀ π, IsCoupling (μK u) (μK v) π → 1 / ((n : ℝ) - 1) ≤ ∑ a, ∑ b, π a b * dK a b) ∧
      1 - (1 / ((n : ℝ) - 1)) = ((n : ℝ) - 2) / ((n : ℝ) - 1)) ∧
    -- (4b) Exact `d`-regular tree neighborhood Ollivier–Ricci: `W₁ = 3 - 4/d`, `κ = 4/d - 2`
    (∀ {d : ℕ}, 2 ≤ d →
      let dT : Fin (2 * d) → Fin (2 * d) → ℝ := fun a b =>
        if a = b then 0
        else if a.val < d ∧ b.val < d then
          if a.val = 0 ∨ b.val = 0 then 1 else 2
        else if d ≤ a.val ∧ d ≤ b.val then
          if a.val = d ∨ b.val = d then 1 else 2
        else
          (if a.val < d then (if a.val = 0 then 0 else 1) else (if a.val = d then 0 else 1)) +
          1 +
          (if b.val < d then (if b.val = 0 then 0 else 1) else (if b.val = d then 0 else 1))
      let μu : Fin (2 * d) → ℝ := fun x =>
        if x.val = d ∨ (0 < x.val ∧ x.val < d) then 1 / (d : ℝ) else 0
      let μv : Fin (2 * d) → ℝ := fun x =>
        if x.val = 0 ∨ (d < x.val ∧ x.val < 2 * d) then 1 / (d : ℝ) else 0
      (∃ π, IsCoupling μu μv π ∧ ∑ a, ∑ b, π a b * dT a b = 3 - 4 / (d : ℝ)) ∧
      (∀ π, IsCoupling μu μv π → 3 - 4 / (d : ℝ) ≤ ∑ a, ∑ b, π a b * dT a b) ∧
      1 - (3 - 4 / (d : ℝ)) = 4 / (d : ℝ) - 2) := by
  have hweak := fun d μ ν π f => weak_kantorovich_dual (W := V) d μ ν π f
  have hweak_gen := fun {W : Type} [Fintype W] d μ ν π f => weak_kantorovich_dual (W := W) d μ ν π f
  refine ⟨?_, ?_, ?_, hweak, ?_, ?_, ?_⟩
  · -- (1a) `K_n`
    intro n hn u v huv
    have hd : ∀ x : Fin n, gdeg (knAdj n) x = n - 1 := fun x => by
      have : Finset.univ.filter (fun w : Fin n => knAdj n x w) = Finset.univ.erase x := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true, knAdj, decide_eq_true_eq, ne_comm]
      rw [gdeg, this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have ht : triCount (knAdj n) u v = n - 2 := by
      have : Finset.univ.filter (fun w : Fin n => knAdj n u w && knAdj n v w) =
          (Finset.univ.erase u).erase v := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          knAdj, Bool.and_eq_true, decide_eq_true_eq, ne_comm, and_comm]
      rw [triCount, this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [formanRicciTri, hd u, hd v, ht]; omega
  · -- (1b) triangle-free
    intro n adj u v ht hdu hdv
    rw [formanRicciTri, ht]; omega
  · -- (1c) `K_d + K_d` dumbbell
    intro d hd
    let u0 : Fin (2 * d) := ⟨0, by omega⟩
    let u1 : Fin (2 * d) := ⟨1, by omega⟩
    let ud : Fin (2 * d) := ⟨d, by omega⟩
    have hcard_lt : (Finset.univ.filter (fun w : Fin (2 * d) => w.val < d)).card = d := by
      have hbij : Finset.univ.filter (fun w : Fin (2 * d) => w.val < d) =
          Finset.univ.image (fun i : Fin d => (⟨i.val, by omega⟩ : Fin (2 * d))) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        exact ⟨fun hw => ⟨⟨w.val, hw⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp only at this; exact this))]
      simp
    have hcard_ge : (Finset.univ.filter (fun w : Fin (2 * d) => d ≤ w.val)).card = d := by
      have hbij : Finset.univ.filter (fun w : Fin (2 * d) => d ≤ w.val) =
          Finset.univ.image (fun i : Fin d => (⟨d + i.val, by omega⟩ : Fin (2 * d))) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        exact ⟨fun hw => ⟨⟨w.val - d, by have := w.isLt; omega⟩, by dsimp only; omega⟩,
          fun ⟨i, hi⟩ => by omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp only at this; omega))]
      simp
    have hdb_iff : ∀ a b : Fin (2 * d), dumbbellAdj d a b = true ↔
        a.val ≠ b.val ∧ ((a.val < d ∧ b.val < d) ∨ (d ≤ a.val ∧ d ≤ b.val) ∨
          (a.val = 0 ∧ b.val = d) ∨ (a.val = d ∧ b.val = 0)) := fun a b => by
      dsimp only [dumbbellAdj]
      by_cases h1 : a = b
      · simp [h1]
      · have hv : a.val ≠ b.val := fun h => h1 (Fin.ext h)
        by_cases h2 : (a.val < d ∧ b.val < d) ∨ (d ≤ a.val ∧ d ≤ b.val)
        · rw [if_neg h1, if_pos h2]; simp only [true_iff, hv, ne_eq, not_false_eq_true, true_and]
          rcases h2 with h2l | h2r
          · exact Or.inl h2l
          · exact Or.inr (Or.inl h2r)
        · rw [if_neg h1, if_neg h2]; simp only [hv, ne_eq, not_false_eq_true, true_and, decide_eq_true_eq]
          tauto
    have hu0 : u0.val = 0 := rfl
    have hu1 : u1.val = 1 := rfl
    have hud : ud.val = d := rfl
    have hdeg0 : gdeg (dumbbellAdj d) u0 = d := by
      have : Finset.univ.filter (fun w : Fin (2 * d) => dumbbellAdj d u0 w) =
          insert ud ((Finset.univ.filter (fun w : Fin (2 * d) => w.val < d)).erase u0) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, hdb_iff, Fin.ext_iff, hu0, hud]
        omega
      rw [gdeg, this, Finset.card_insert_of_notMem (by simp [ud, u0])]
      rw [Finset.card_erase_of_mem (by simp [u0]; omega), hcard_lt]; omega
    have hdegd : gdeg (dumbbellAdj d) ud = d := by
      have : Finset.univ.filter (fun w : Fin (2 * d) => dumbbellAdj d ud w) =
          insert u0 ((Finset.univ.filter (fun w : Fin (2 * d) => d ≤ w.val)).erase ud) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, hdb_iff, Fin.ext_iff, hu0, hud]
        omega
      rw [gdeg, this, Finset.card_insert_of_notMem (by simp [ud, u0]; omega)]
      rw [Finset.card_erase_of_mem (by simp [ud]), hcard_ge]; omega
    have hdeg1 : gdeg (dumbbellAdj d) u1 = d - 1 := by
      have : Finset.univ.filter (fun w : Fin (2 * d) => dumbbellAdj d u1 w) =
          (Finset.univ.filter (fun w : Fin (2 * d) => w.val < d)).erase u1 := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          hdb_iff, hu1]
        omega
      rw [gdeg, this, Finset.card_erase_of_mem (by simp [u1]; omega), hcard_lt]
    have htri0d : triCount (dumbbellAdj d) u0 ud = 0 := by
      rw [triCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _
      simp only [Bool.and_eq_true, hdb_iff, hu0, hud]
      omega
    have htri01 : triCount (dumbbellAdj d) u0 u1 = d - 2 := by
      have : Finset.univ.filter (fun w : Fin (2 * d) => dumbbellAdj d u0 w && dumbbellAdj d u1 w) =
          ((Finset.univ.filter (fun w : Fin (2 * d) => w.val < d)).erase u0).erase u1 := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Bool.and_eq_true, hdb_iff, hu0, hu1]
        omega
      rw [triCount, this,
        Finset.card_erase_of_mem (by simp [u1, u0]; omega),
        Finset.card_erase_of_mem (by simp [u0]; omega), hcard_lt]; omega
    constructor
    · rw [formanRicciTri, hdeg0, hdegd, htri0d]; omega
    · rw [formanRicciTri, hdeg0, hdeg1, htri01]; omega
  · -- (3) Discrete Bonnet–Myers
    intro d μ κ₀ Jmax L v hκ hself hsym htri hμ_nn hμ_sum hJ hdL hstep
    let f : V → ℝ := fun z => d (v 0) z
    have hflip : ∀ x y, |f x - f y| ≤ d x y := fun x y => by
      rw [abs_le]
      exact ⟨by linarith [htri (v 0) x y, hsym x y], by linarith [htri (v 0) y x, hsym x y]⟩
    have htel : ∑ z, (μ (v (Fin.last L)) z - μ (v 0) z) * f z ≤ (L : ℝ) * (1 - κ₀) := by
      have hsum_eq : ∑ z, (μ (v (Fin.last L)) z - μ (v 0) z) * f z =
          ∑ i : Fin L, ∑ z, (μ (v i.succ) z - μ (v i.castSucc) z) * f z := by
        have htel_pt : ∀ z, μ (v (Fin.last L)) z - μ (v 0) z =
            ∑ i : Fin L, (μ (v i.succ) z - μ (v i.castSucc) z) := fun z => by
          have hgen : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
              g (Fin.last m) - g 0 = ∑ i : Fin m, (g i.succ - g i.castSucc) := fun m => by
            induction m with
            | zero => intro g; simp
            | succ k ih =>
              intro g
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.succ_castSucc]
              rw [← ih (fun j => g j.castSucc)]
              simp [Fin.last]
          exact hgen L (fun j => μ (v j) z)
        simp_rw [htel_pt, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hsum_eq]
      calc ∑ i : Fin L, ∑ z, (μ (v i.succ) z - μ (v i.castSucc) z) * f z
          ≤ ∑ _i : Fin L, (1 - κ₀) := by
            refine Finset.sum_le_sum fun i _ => ?_
            obtain ⟨π, hπ, hcost⟩ := hstep i
            have hπs : IsCoupling (μ (v i.succ)) (μ (v i.castSucc)) (fun a b => π b a) :=
              ⟨fun a b => hπ.1 b a, hπ.2.2, hπ.2.1⟩
            calc ∑ z, (μ (v i.succ) z - μ (v i.castSucc) z) * f z
                ≤ ∑ a, ∑ b, π b a * d a b := hweak d _ _ _ f hπs hflip
              _ = ∑ b, ∑ a, π b a * d b a := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hsym a b]
              _ ≤ 1 - κ₀ := hcost
        _ = (L : ℝ) * (1 - κ₀) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hend1 : ∑ z, μ (v 0) z * f z ≤ Jmax := by
      have : ∑ z, μ (v 0) z * f z = jumpLen d μ (v 0) := rfl
      linarith [hJ (v 0)]
    have hend2 : d (v 0) (v (Fin.last L)) - ∑ z, μ (v (Fin.last L)) z * f z ≤ Jmax := by
      calc d (v 0) (v (Fin.last L)) - ∑ z, μ (v (Fin.last L)) z * f z
          = ∑ z, μ (v (Fin.last L)) z * (f (v (Fin.last L)) - f z) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ_sum, one_mul]; rfl
        _ ≤ ∑ z, μ (v (Fin.last L)) z * d (v (Fin.last L)) z :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
              (le_trans (le_abs_self _) (hflip _ _)) (hμ_nn _ _)
        _ ≤ Jmax := hJ _
    have hcombine : d (v 0) (v (Fin.last L)) ≤ (L : ℝ) * (1 - κ₀) + 2 * Jmax := by
      have : ∑ z, (μ (v (Fin.last L)) z - μ (v 0) z) * f z =
          (∑ z, μ (v (Fin.last L)) z * f z) - (∑ z, μ (v 0) z * f z) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith
    rw [le_div_iff₀ hκ]; nlinarith [hdL]
  · -- (4a) `K_n` exact `W₁ = 1/(n-1)`
    intro n hn u v huv dK μK
    have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    let π : Fin n → Fin n → ℝ := fun a b =>
      if a = v ∧ b = u then 1 / ((n : ℝ) - 1)
      else if a = b ∧ a ≠ u ∧ a ≠ v then 1 / ((n : ℝ) - 1)
      else 0
    have hπ : IsCoupling (μK u) (μK v) π := by
      refine ⟨fun a b => by dsimp only [π]; split_ifs <;> positivity, ?_, ?_⟩
      · intro a
        by_cases hau : a = u
        · subst hau
          rw [Finset.sum_eq_zero]
          · simp [μK]
          · intro b _; dsimp only [π]; simp [huv]
        · by_cases hav : a = v
          · subst hav
            rw [Finset.sum_eq_single u]
            · simp [π, μK, huv]
            · intro b _ hb; dsimp only [π]; simp [huv.symm, hb]
            · simp
          · rw [Finset.sum_eq_single a]
            · simp [π, μK, hau, hav, Ne.symm hau]
            · intro b _ hb; dsimp only [π]; simp [hau, hav, hb.symm]
            · simp
      · intro b
        by_cases hbu : b = u
        · subst hbu
          rw [Finset.sum_eq_single v]
          · simp [π, μK, huv.symm]
          · intro a _ ha; dsimp only [π]; simp [ha]
          · simp
        · by_cases hbv : b = v
          · subst hbv
            rw [Finset.sum_eq_zero]
            · simp [μK]
            · intro a _; dsimp only [π]
              by_cases ha : a = b <;> simp [ha, huv.symm]
          · rw [Finset.sum_eq_single b]
            · simp [π, μK, hbu, hbv, Ne.symm hbv]
            · intro a _ ha; dsimp only [π]; simp [ha, hbu]
            · simp
    have hcost : ∑ a, ∑ b, π a b * dK a b = 1 / ((n : ℝ) - 1) := by
      have hterm : ∀ a, ∑ b, π a b * dK a b = if a = v then 1 / ((n : ℝ) - 1) else 0 := fun a => by
        by_cases hav : a = v
        · subst hav
          rw [if_pos rfl, Finset.sum_eq_single u]
          · simp [π, dK, huv.symm]
          · intro b _ hb; dsimp only [π]; simp [huv.symm, hb]
          · simp
        · rw [if_neg hav]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hab : a = b
          · subst hab; simp [dK]
          · dsimp only [π]; simp [hav, hab]
      simp_rw [hterm]; simp
    refine ⟨⟨π, hπ, hcost⟩, ?_, by field_simp; ring⟩
    intro π' hπ'
    let f : Fin n → ℝ := fun x => if x = v then 1 else 0
    have hlip : ∀ x y, |f x - f y| ≤ dK x y := fun x y => by
      by_cases hxy : x = y
      · subst hxy; simp [dK]
      · dsimp only [f, dK]; rw [if_neg hxy]
        by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy]
    have hlb := hweak_gen dK (μK u) (μK v) π' f hπ' hlip
    have hval : ∑ x, (μK u x - μK v x) * f x = 1 / ((n : ℝ) - 1) := by
      simp [f, μK, huv]
    linarith
  · -- (4b) `d`-regular tree 2-neighborhood exact `W₁ = 3 - 4/d`
    intro d hd; exact tree_ollivier_ricci_aux hd

/-! ## Section 4: Linear SSM Kalman Controllability, Observability & Minimum-Energy Steering -/

/-- Discrete linear SSM state trajectory `x₀ = 0, x_{t+1} = A x_t + B u_t`. -/
def ssmState {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | t + 1 => A.mulVec (ssmState A B u t) + B.mulVec (u t)

/-- Finite-horizon controllability Gramian `W_c(T) = ∑_{k=0}^{T-1} (A^k B)(A^k B)ᵀ`. -/
def ctrlGramian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin T, (A ^ k.val * B) * (A ^ k.val * B)ᵀ

/-- Finite-horizon observability Gramian `W_o(T) = ∑_{k=0}^{T-1} (C A^k)ᵀ (C A^k)`. -/
def obsGramian {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin T, (C * A ^ k.val)ᵀ * (C * A ^ k.val)

/-- Closed-form convolution identity for `ssmState`. -/
lemma ssmState_eq_sum {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (T : ℕ) :
    ssmState A B u T = ∑ k : Fin T, (A ^ (T - 1 - k.val) * B).mulVec (u k.val) := by
  induction T with
  | zero => simp [ssmState]
  | succ t ih =>
    simp only [ssmState, ih, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
      show t - 1 - k.val + 1 = t - k.val by have := k.isLt; omega]

/-- **Cayley–Hamilton Power Reduction**: every power `A^k` lies in `span {I, A, ..., A^{n-1}}`. -/
lemma mat_pow_mem_span_lt_dim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∃ c : Fin n → ℝ, A ^ k = ∑ j : Fin n, c j • A ^ j.val := by
  by_cases hn : n = 0
  · subst hn; exact ⟨Fin.elim0, by ext i; exact Fin.elim0 i⟩
  have hch : Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
  have hdeg : A.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmon : A.charpoly.coeff n = 1 := by
    have h := (Matrix.charpoly_monic A).coeff_natDegree
    rwa [hdeg] at h
  have hAn : A ^ n = ∑ j : Fin n, (-A.charpoly.coeff j.val) • A ^ j.val := by
    rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hmon, one_smul] at hch
    have h1 : A ^ n = -∑ j ∈ Finset.range n, A.charpoly.coeff j • A ^ j :=
      eq_neg_of_add_eq_zero_right hch
    rw [h1, ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => (neg_smul _ _).symm
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < n
    · refine ⟨fun j => if j.val = k then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; simp [show j.val ≠ k from fun h => hj (Fin.ext h)]
      · simp
    · have hkn : k = (k - n) + n := by omega
      have hpow : A ^ k = ∑ j : Fin n, (-A.charpoly.coeff j.val) • A ^ (k - n + j.val) := by
        conv_lhs => rw [hkn]
        rw [pow_add, hAn, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, ← pow_add]
      have hih : ∀ j : Fin n, ∃ c : Fin n → ℝ, A ^ (k - n + j.val) = ∑ l : Fin n, c l • A ^ l.val :=
        fun j => ih (k - n + j.val) (by omega)
      choose cs hcs using hih
      refine ⟨fun l => ∑ j : Fin n, (-A.charpoly.coeff j.val) * cs j l, ?_⟩
      rw [hpow]
      simp_rw [hcs, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => (Finset.sum_smul).symm

/-- **Linear SSM Kalman Controllability, Observability & Minimum-Energy Steering**:
1. **Cayley–Hamilton Horizon Collapse**: reachable subspace at any `T ≥ n` equals horizon `n`!
2. **Kalman Gramian `iff`**: `W_c(T) ≻ 0` iff every target `x_f ∈ ℝ^n` is reachable in `T` steps.
3. **Minimum-Energy Optimal Steering**: `u*_k = (A^{T-1-k} B)ᵀ W_c⁻¹ x_f` hits `x_f` and uniquely
   minimizes `∑_{k<T} ‖u_k‖₂²` at `x_fᵀ W_c⁻¹ x_f`.
4. **Exact Observability Duality**: `W_o(A, C, T) = W_c(Aᵀ, Cᵀ, T)`, so `W_o ≻ 0 ↔` zero-output
   implies `x₀ = 0`! -/
theorem kalman_controllability_and_cayley_hamilton {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    -- (1) Cayley–Hamilton: reachable subspace stabilizes at horizon `n`
    (∀ T ≥ n, ∀ x : Fin n → ℝ,
      (∃ u : ℕ → Fin m → ℝ, ssmState A B u T = x) ↔
      (∃ u : ℕ → Fin m → ℝ, ssmState A B u n = x)) ∧
    -- (2) Kalman Gramian `iff` (finite-horizon `T`)
    (∀ T : ℕ,
      (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((ctrlGramian A B T).mulVec v)) ↔
      (∀ x : Fin n → ℝ, ∃ u : ℕ → Fin m → ℝ, ssmState A B u T = x)) ∧
    -- (3) Exact Minimum-Energy Optimal Steering when `W_c(T) ≻ 0`
    (∀ T : ℕ,
      let Wc := ctrlGramian A B T
      (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (Wc.mulVec v)) →
      ∀ xf : Fin n → ℝ,
      let uStar : ℕ → Fin m → ℝ := fun k =>
        if k < T then (A ^ (T - 1 - k) * B)ᵀ.mulVec (Wc⁻¹.mulVec xf) else 0
      ssmState A B uStar T = xf ∧
      (∑ k : Fin T, dotProduct (uStar k.val) (uStar k.val)) = dotProduct xf (Wc⁻¹.mulVec xf) ∧
      ∀ u : ℕ → Fin m → ℝ, ssmState A B u T = xf →
        ∑ k : Fin T, dotProduct (u k.val) (u k.val) =
          dotProduct xf (Wc⁻¹.mulVec xf) +
          ∑ k : Fin T, dotProduct (u k.val - uStar k.val) (u k.val - uStar k.val) ∧
        (∑ k : Fin T, dotProduct (u k.val) (u k.val) = dotProduct xf (Wc⁻¹.mulVec xf) ↔
          ∀ k : Fin T, u k.val = uStar k.val)) ∧
    -- (4) Exact Kalman Observability Duality
    (∀ T : ℕ,
      obsGramian A C T = ctrlGramian Aᵀ Cᵀ T ∧
      ((∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((obsGramian A C T).mulVec v)) ↔
       (∀ x₀ : Fin n → ℝ, (∀ k : Fin T, C.mulVec ((A ^ k.val).mulVec x₀) = 0) → x₀ = 0))) := by
  have hgram_quad : ∀ T (v : Fin n → ℝ),
      dotProduct v ((ctrlGramian A B T).mulVec v) =
        ∑ k : Fin T, dotProduct ((A ^ k.val * B)ᵀ.mulVec v) ((A ^ k.val * B)ᵀ.mulVec v) := by
    intro T v
    simp only [ctrlGramian, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hgram_sym : ∀ T, (ctrlGramian A B T).IsSymm := fun T => by
    change (ctrlGramian A B T)ᵀ = ctrlGramian A B T
    simp [ctrlGramian, Matrix.transpose_sum, Matrix.transpose_mul]
  have hreach_span : ∀ T (x : Fin n → ℝ),
      (∃ u : ℕ → Fin m → ℝ, ssmState A B u T = x) ↔
      x ∈ Submodule.span ℝ {y : Fin n → ℝ | ∃ k < T, ∃ j : Fin m, y = (A ^ k * B).mulVec (Pi.single j 1)} := by
    intro T x
    constructor
    · rintro ⟨u, rfl⟩
      rw [ssmState_eq_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      have hu : u k.val = ∑ j : Fin m, (u k.val j) • (Pi.single j 1 : Fin m → ℝ) := by
        ext j; simp [Pi.single_apply]
      rw [hu, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [Matrix.mulVec_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T - 1 - k.val, by have := k.isLt; omega, j, rfl⟩)
    · intro hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, hk, j, rfl⟩
        refine ⟨fun t => if t = T - 1 - k then Pi.single j 1 else 0, ?_⟩
        rw [ssmState_eq_sum, Finset.sum_eq_single ⟨T - 1 - k, by omega⟩]
        · simp [show T - 1 - (T - 1 - k) = k by omega]
        · intro t _ ht; simp [show t.val ≠ T - 1 - k from fun h => ht (Fin.ext h)]
        · simp
      · exact ⟨fun _ _ => 0, by rw [ssmState_eq_sum]; exact Finset.sum_eq_zero fun _ _ => Matrix.mulVec_zero _⟩
      · rintro a b _ _ ⟨ua, rfl⟩ ⟨ub, rfl⟩
        refine ⟨fun t j => ua t j + ub t j, ?_⟩
        simp_rw [ssmState_eq_sum, show ∀ t, (fun j => ua t j + ub t j) = ua t + ub t from fun _ => rfl,
          Matrix.mulVec_add, Finset.sum_add_distrib]
      · rintro c a _ ⟨ua, rfl⟩
        refine ⟨fun t j => c * ua t j, ?_⟩
        simp_rw [ssmState_eq_sum, show ∀ t, (fun j => c * ua t j) = c • ua t from fun _ => rfl,
          Matrix.mulVec_smul, Finset.smul_sum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Cayley–Hamilton stabilization
    intro T hT x
    rw [hreach_span T, hreach_span n]
    have hsp_eq : Submodule.span ℝ {y : Fin n → ℝ | ∃ k < T, ∃ j : Fin m, y = (A ^ k * B).mulVec (Pi.single j 1)} =
        Submodule.span ℝ {y : Fin n → ℝ | ∃ k < n, ∃ j : Fin m, y = (A ^ k * B).mulVec (Pi.single j 1)} := by
      refine le_antisymm ?_ (Submodule.span_mono fun y ⟨k, hk, j, hy⟩ => ⟨k, by omega, j, hy⟩)
      rw [Submodule.span_le]
      rintro _ ⟨k, _, j, rfl⟩
      obtain ⟨c, hc⟩ := mat_pow_mem_span_lt_dim A k
      rw [hc, Matrix.sum_mul, Matrix.sum_mulVec]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [Matrix.smul_mul, Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l.val, l.isLt, j, rfl⟩)
    rw [hsp_eq]
  · -- (2) Kalman Gramian iff
    intro T
    constructor
    · intro hpd x
      have hdet : IsUnit (ctrlGramian A B T).det := by
        rw [isUnit_iff_ne_zero]
        intro h0
        obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        have := hpd v hv; rw [hmv, dotProduct_zero] at this; linarith
      let Wc := ctrlGramian A B T
      let uStar : ℕ → Fin m → ℝ := fun k =>
        if k < T then (A ^ (T - 1 - k) * B)ᵀ.mulVec (Wc⁻¹.mulVec x) else 0
      refine ⟨uStar, ?_⟩
      rw [ssmState_eq_sum]
      calc ∑ k : Fin T, (A ^ (T - 1 - k.val) * B).mulVec (uStar k.val)
          = ∑ k : Fin T, ((A ^ (T - 1 - k.val) * B) * (A ^ (T - 1 - k.val) * B)ᵀ).mulVec (Wc⁻¹.mulVec x) :=
            Finset.sum_congr rfl fun k _ => by
              simp only [uStar, k.isLt, if_true, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (∑ k : Fin T, (A ^ k.val * B) * (A ^ k.val * B)ᵀ).mulVec (Wc⁻¹.mulVec x) := by
            rw [← Matrix.sum_mulVec]
            congr 1
            exact Fintype.sum_equiv Fin.revPerm _ _ fun k => by
              have hval : (Fin.revPerm k).val = T - 1 - k.val := by
                change (Fin.rev k).val = T - 1 - k.val; rw [Fin.val_rev]; have := k.isLt; omega
              rw [hval]
        _ = (Wc * Wc⁻¹).mulVec x := Matrix.mulVec_mulVec _ _ _
        _ = x := by rw [Matrix.mul_nonsing_inv Wc hdet, Matrix.one_mulVec]
    · intro hsurj v hv
      have hnn : 0 ≤ dotProduct v ((ctrlGramian A B T).mulVec v) := by
        rw [hgram_quad]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
      rw [hgram_quad] at h0
      have hall : ∀ k : Fin T, (A ^ k.val * B)ᵀ.mulVec v = 0 := fun k =>
        dotProduct_self_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ =>
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _) |>.mp h0 k (Finset.mem_univ k))
      obtain ⟨u, hu⟩ := hsurj v
      have hv0 : dotProduct v v = 0 := by
        conv_lhs => arg 1; rw [← hu]
        rw [ssmState_eq_sum, sum_dotProduct]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hall ⟨T - 1 - k.val, by have := k.isLt; omega⟩, zero_dotProduct]
      exact hv (dotProduct_self_eq_zero.mp hv0)
  · -- (3) Minimum-energy optimal steering
    intro T Wc hpd xf uStar
    have hdet : IsUnit Wc.det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have := hpd v hv; rw [hmv, dotProduct_zero] at this; linarith
    have hrev_gram : ∑ k : Fin T, (A ^ (T - 1 - k.val) * B) * (A ^ (T - 1 - k.val) * B)ᵀ = Wc :=
      Fintype.sum_equiv Fin.revPerm _ _ fun k => by
        have hval : (Fin.revPerm k).val = T - 1 - k.val := by
          change (Fin.rev k).val = T - 1 - k.val; rw [Fin.val_rev]; have := k.isLt; omega
        rw [hval]
    have hhit : ssmState A B uStar T = xf := by
      rw [ssmState_eq_sum]
      calc ∑ k : Fin T, (A ^ (T - 1 - k.val) * B).mulVec (uStar k.val)
          = (∑ k : Fin T, (A ^ (T - 1 - k.val) * B) * (A ^ (T - 1 - k.val) * B)ᵀ).mulVec (Wc⁻¹.mulVec xf) := by
            rw [Matrix.sum_mulVec]
            exact Finset.sum_congr rfl fun k _ => by
              simp only [uStar, k.isLt, if_true, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (Wc * Wc⁻¹).mulVec xf := by rw [hrev_gram, Matrix.mulVec_mulVec]
        _ = xf := by rw [Matrix.mul_nonsing_inv Wc hdet, Matrix.one_mulVec]
    have hcross : ∀ u : ℕ → Fin m → ℝ, ssmState A B u T = xf →
        ∑ k : Fin T, dotProduct (u k.val - uStar k.val) (uStar k.val) = 0 := by
      intro u hu
      have hdiff : ∑ k : Fin T, (A ^ (T - 1 - k.val) * B).mulVec (u k.val - uStar k.val) = 0 := by
        simp_rw [Matrix.mulVec_sub, Finset.sum_sub_distrib, ← ssmState_eq_sum, hu, hhit, sub_self]
      calc ∑ k : Fin T, dotProduct (u k.val - uStar k.val) (uStar k.val)
          = ∑ k : Fin T, dotProduct (Wc⁻¹.mulVec xf) ((A ^ (T - 1 - k.val) * B).mulVec (u k.val - uStar k.val)) :=
            Finset.sum_congr rfl fun k _ => by
              simp only [uStar, k.isLt, if_true, dotProduct_comm (u k.val - _)]
              rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
        _ = dotProduct (Wc⁻¹.mulVec xf) (∑ k : Fin T, (A ^ (T - 1 - k.val) * B).mulVec (u k.val - uStar k.val)) :=
            (dotProduct_sum _ _ _).symm
        _ = 0 := by rw [hdiff, dotProduct_zero]
    have henergy : ∑ k : Fin T, dotProduct (uStar k.val) (uStar k.val) = dotProduct xf (Wc⁻¹.mulVec xf) := by
      calc ∑ k : Fin T, dotProduct (uStar k.val) (uStar k.val)
          = ∑ k : Fin T, dotProduct (Wc⁻¹.mulVec xf)
              (((A ^ (T - 1 - k.val) * B) * (A ^ (T - 1 - k.val) * B)ᵀ).mulVec (Wc⁻¹.mulVec xf)) :=
            Finset.sum_congr rfl fun k _ => by
              simp only [uStar, k.isLt, if_true]
              symm
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (Wc⁻¹.mulVec xf) (Wc.mulVec (Wc⁻¹.mulVec xf)) := by
            rw [← dotProduct_sum, ← Matrix.sum_mulVec, hrev_gram]
        _ = dotProduct xf (Wc⁻¹.mulVec xf) := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Wc hdet, Matrix.one_mulVec, dotProduct_comm]
    refine ⟨hhit, henergy, fun u hu => ?_⟩
    have hpyth : ∑ k : Fin T, dotProduct (u k.val) (u k.val) =
        dotProduct xf (Wc⁻¹.mulVec xf) +
        ∑ k : Fin T, dotProduct (u k.val - uStar k.val) (u k.val - uStar k.val) := by
      have hc := hcross u hu
      have h1 : ∀ k : Fin T, dotProduct (u k.val) (u k.val) =
          dotProduct (uStar k.val) (uStar k.val) +
          2 * dotProduct (u k.val - uStar k.val) (uStar k.val) +
          dotProduct (u k.val - uStar k.val) (u k.val - uStar k.val) := fun k => by
        have hdecomp : u k.val = uStar k.val + (u k.val - uStar k.val) := by abel
        conv_lhs => rw [hdecomp]
        simp only [dotProduct_add, add_dotProduct, dotProduct_comm (uStar k.val) (u k.val - uStar k.val)]
        ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hc, henergy]; ring
    refine ⟨hpyth, ?_⟩
    rw [hpyth]
    constructor
    · intro heq k
      have h0 : ∑ k' : Fin T, dotProduct (u k'.val - uStar k'.val) (u k'.val - uStar k'.val) = 0 := by linarith
      have hk0 : dotProduct (u k.val - uStar k.val) (u k.val - uStar k.val) = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun k' _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
          |>.mp h0 k (Finset.mem_univ k)
      exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hk0)
    · intro hall; simp [hall]
  · -- (4) Observability duality
    intro T
    have hdual : obsGramian A C T = ctrlGramian Aᵀ Cᵀ T := by
      simp only [obsGramian, ctrlGramian]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← Matrix.transpose_pow, Matrix.transpose_transpose]
    refine ⟨hdual, ?_⟩
    have hquad : ∀ v : Fin n → ℝ,
        dotProduct v ((obsGramian A C T).mulVec v) =
          ∑ k : Fin T, dotProduct (C.mulVec ((A ^ k.val).mulVec v)) (C.mulVec ((A ^ k.val).mulVec v)) := by
      intro v
      simp only [obsGramian, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
    constructor
    · intro hpd x₀ hzero
      by_contra hne
      have hpos := hpd x₀ hne
      rw [hquad] at hpos
      have : ∑ k : Fin T, dotProduct (C.mulVec ((A ^ k.val).mulVec x₀))
          (C.mulVec ((A ^ k.val).mulVec x₀)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hzero k, dotProduct_zero]
      linarith
    · intro hobs v hv
      have hnn : 0 ≤ dotProduct v ((obsGramian A C T).mulVec v) := by
        rw [hquad]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
      rw [hquad] at h0
      exact hv (hobs v fun k => dotProduct_self_eq_zero.mp
        (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ =>
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _) |>.mp h0 k (Finset.mem_univ k)))

/-! ## Section 5: Concrete Quantitative Witnesses Across All Four Pillars -/

/-- Concrete witnesses verifying every section of `A54`! -/
theorem hodge_schur_curvature_kalman_a54_witness :
    -- (1) Hollow `K₃` (`β₁ = 1`, harmonic cycle `h = (1, 1, 1)`) vs Filled `K₃` (`β₁ = 0`)
    (let B₁ : Matrix (Fin 3) (Fin 3) ℝ := ![![-1, 0, 1], ![1, -1, 0], ![0, 1, -1]]
     let B₂_hollow : Matrix (Fin 3) (Fin 0) ℝ := fun _ => Fin.elim0
     let B₂_filled : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![1], ![1]]
     B₁ * B₂_filled = 0 ∧
     (hodgeLap1 B₁ B₂_hollow).mulVec ![1, 1, 1] = 0 ∧
     (hodgeLap1 B₁ B₂_filled).mulVec ![1, 1, 1] ≠ 0 ∧
     Module.finrank ℝ (LinearMap.ker (hodgeLap1 B₁ B₂_hollow).mulVecLin) = 1 ∧
     Module.finrank ℝ (LinearMap.ker (hodgeLap1 B₁ B₂_filled).mulVecLin) = 0) ∧
    -- (2) `ℤ₂` trivial vs sign irreps: `⟨χ_sign, χ_triv⟩ = 0`, `⟨χ_sign, χ_sign⟩ = 1`
    (let ρTriv : Multiplicative (ZMod 2) →* Matrix (Fin 1) (Fin 1) ℂ :=
       { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => by simp }
     let ρSign : Multiplicative (ZMod 2) →* Matrix (Fin 1) (Fin 1) ℂ :=
       { toFun := fun g => if Multiplicative.toAdd g = 0 then 1 else -1
         map_one' := rfl
         map_mul' := fun a b => by
           have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
           rcases hz (Multiplicative.toAdd a) with ha | ha <;>
           rcases hz (Multiplicative.toAdd b) with hb | hb <;>
           simp [toAdd_mul, ha, hb] <;> decide }
     ((1 : ℂ) / (Fintype.card (Multiplicative (ZMod 2)) : ℂ)) *
       ∑ g : Multiplicative (ZMod 2), (ρSign g).trace * star (ρTriv g).trace = 0 ∧
     ((1 : ℂ) / (Fintype.card (Multiplicative (ZMod 2)) : ℂ)) *
       ∑ g : Multiplicative (ZMod 2), (ρSign g).trace * star (ρSign g).trace = 1) ∧
    -- (3) `K₄` positive curvature (`Ric_F^Δ = 4, κ = 2/3`) vs `K₄+K₄` bridge (`-4`) & 3-tree (`-2/3`)
    (formanRicciTri (knAdj 4) 0 1 = 4 ∧
     formanRicciTri (dumbbellAdj 4) ⟨0, by omega⟩ ⟨4, by omega⟩ = -4 ∧
     formanRicciTri (dumbbellAdj 4) ⟨0, by omega⟩ ⟨1, by omega⟩ = 3 ∧
     (1 - (1 / ((4 : ℝ) - 1)) = 2 / 3) ∧
     (1 - (3 - 4 / (3 : ℝ)) = -2 / 3)) ∧
    -- (4) `n = 2` Jordan-shift SSM (`W_c = I₂`, controllable!) vs diagonal collision (cannot reach `(1, -1)`)
    (let Ashift : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
     let Bshift : Matrix (Fin 2) (Fin 1) ℝ := ![![0], ![1]]
     let Acol : Matrix (Fin 2) (Fin 2) ℝ := 1
     let Bcol : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![1]]
     ctrlGramian Ashift Bshift 2 = 1 ∧
     (∀ T : ℕ, ¬∃ u : ℕ → Fin 1 → ℝ, ssmState Acol Bcol u T = ![1, -1])) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B₁ B₂_hollow B₂_filled
    have hcomp : B₁ * B₂_filled = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, B₂_filled, Matrix.mul_apply, Fin.sum_univ_three]
    have hcomp_h : B₁ * B₂_hollow = 0 := by ext i j; exact Fin.elim0 j
    have hhol : (hodgeLap1 B₁ B₂_hollow).mulVec ![1, 1, 1] = 0 := by
      refine ((hodge_middle_dim B₁ B₂_hollow hcomp_h).1 ![1, 1, 1]).mpr ⟨?_, ?_⟩
      · ext i; fin_cases i <;> simp [B₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · ext i; exact Fin.elim0 i
    have hfil : (hodgeLap1 B₁ B₂_filled).mulVec ![1, 1, 1] ≠ 0 := by
      intro h0
      have h2 := ((hodge_middle_dim B₁ B₂_filled hcomp).1 ![1, 1, 1]).mp h0 |>.2
      have hval := congrFun h2 0
      simp [B₂_filled, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hval
      norm_num at hval
    have hker_h : LinearMap.ker (hodgeLap1 B₁ B₂_hollow).mulVecLin = Submodule.span ℝ {![1, 1, 1]} := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      change (hodgeLap1 B₁ B₂_hollow).mulVec x = 0 ↔ _
      rw [(hodge_middle_dim B₁ B₂_hollow hcomp_h).1 x]
      constructor
      · rintro ⟨hx1, _⟩
        have e0 := congrFun hx1 0; have e1 := congrFun hx1 1
        simp [B₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1
        refine ⟨x 0, ?_⟩
        ext i; fin_cases i <;> simp <;> linarith
      · rintro ⟨c, rfl⟩
        refine ⟨?_, funext fun i => Fin.elim0 i⟩
        ext i; fin_cases i <;> simp [B₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    have hker_f : LinearMap.ker (hodgeLap1 B₁ B₂_filled).mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨hx1, hx2⟩ := ((hodge_middle_dim B₁ B₂_filled hcomp).1 x).mp hx
      have e0 := congrFun hx1 0; have e1 := congrFun hx1 1; have e3 := congrFun hx2 0
      simp [B₁, B₂_filled, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e3
      ext i; fin_cases i <;> simp <;> linarith
    refine ⟨hcomp, hhol, hfil, ?_, by rw [hker_f, finrank_bot]⟩
    rw [hker_h, finrank_span_singleton (by intro h; have := congrFun h 0; norm_num at this)]
  · intro ρTriv ρSign
    have hc : Fintype.card (Multiplicative (ZMod 2)) = 2 := by simp [ZMod.card]
    have hsum : ∀ f : Multiplicative (ZMod 2) → ℂ,
        ∑ g : Multiplicative (ZMod 2), f g =
          f (Multiplicative.ofAdd 0) + f (Multiplicative.ofAdd 1) := fun f => by
      have : (Finset.univ : Finset (Multiplicative (ZMod 2))) =
          {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1} := by
        ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases hz (Multiplicative.toAdd g) with hg | hg
        · left; exact congrArg Multiplicative.ofAdd hg
        · right; exact congrArg Multiplicative.ofAdd hg
      rw [this, Finset.sum_pair (fun h => by
        have := congrArg Multiplicative.toAdd h; simp at this)]
    rw [hc, hsum, hsum]
    simp [ρTriv, ρSign, Matrix.trace, Matrix.diag]
    norm_num
  · refine ⟨(forman_ollivier_ricci_and_bonnet_myers (V := Fin 1)).1 (by omega) 0 1 (by decide), ?_, ?_,
      by norm_num, by norm_num⟩
    · simpa using ((forman_ollivier_ricci_and_bonnet_myers (V := Fin 1)).2.2.1 (d := 4) (by omega)).1
    · simpa using ((forman_ollivier_ricci_and_bonnet_myers (V := Fin 1)).2.2.1 (d := 4) (by omega)).2
  · intro Ashift Bshift Acol Bcol
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ctrlGramian, Ashift, Bshift, Fin.sum_univ_two, Matrix.mul_apply,
          Matrix.transpose_apply]
    · intro T ⟨u, hu⟩
      rw [ssmState_eq_sum] at hu
      have h0 := congrFun hu 0; have h1 := congrFun hu 1
      simp only [Acol, Bcol, one_pow, Matrix.one_mul, Finset.sum_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_one] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0 h1
      linarith

end TheoryLab.NNSubRiemannian.A54
