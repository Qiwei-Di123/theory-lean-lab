import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A38EquivariantGNNAndWL

/-!
# A41 (`A-8` | Level-2 Deepening toward `SOLID`: Equivariant, Geometric, Graph & Multimodal Architectures):
# `SO(2)`/`SO(3)` Schur Equivariance & Cross-Product Parity Separation,
# `APPNP` Teleport Anti-Oversmoothing & `2-WL` `C₆` vs. `K₃ ⊔ K₃` Separation,
# and Symmetric `CLIP` Modality-Gap & `O(d)` Orthogonal Procrustes Optimality

Deepens the Level-2 Equivariant, Geometric, Graph & Multimodal frontier (`A-8`, extending `A38`):

1. **`so2_and_so3_equivariance_schur_law`**:
   - **`SO(2)` exact equivariance `iff`**: a `2×2` real matrix `W` commutes with all rotations
     `rot2 θ` **iff** `W` commutes with the single `π/2` generator `J2` **iff**
     `∃ a b : ℝ, W = a • 1 + b • J2` (exact conformal / `ℂ`-multiplication subspace, `4 → 2` params).
   - **`SO(3)` Schur's lemma**: a `3×3` real matrix `W` commutes with all `R ∈ SO(3)` **iff**
     it commutes with `{Rx, Ry, Rz}` **iff** `∃ c : ℝ, W = c • 1` (`9 → 1` param).
   - **`SO(3)` cross-product equivariance & `O(3)` parity-flip separation**:
     for every `R ∈ O(3)` (`Rᵀ * R = 1`), `⟪R u, R v⟫ = ⟪u, v⟫`;
     for every `R ∈ SO(3)` (`Rᵀ * R = 1 ∧ R.det = 1`),
     `(R u) ×₃ (R v) = R (u ×₃ v)` and `det [R u, R v, R w] = det [u, v, w]` (proved via the exact
     determinant scalar-triple-product identity, zero brute-force polynomial expansion!);
     whereas parity inversion `P = -1 ∈ O(3) \ SO(3)` flips `det = -1` and satisfies
     `(P u) ×₃ (P v) = +(u ×₃ v) = -(P (u ×₃ v))` (strictly breaking `O(3)` equivariance!).

2. **`appnp_teleport_anti_oversmoothing_and_2wl_separation`**:
   - **`APPNP` / Personalized PageRank residual-teleport GNN**:
     `appnpStep α P h₀ h = (1 - α) • (P *ᵥ h) + α • h₀` (`0 < α ≤ 1`), for ANY non-expansive
     matrix `P` (`∀ u, sqNorm (P *ᵥ u) ≤ sqNorm u`):
     - Exact closed-form finite-step Neumann expansion for all `t : ℕ` (and all `α : ℝ`, any `P`).
     - Unconditional existence & uniqueness of the fixed point `h*` solving
       `(1 - (1 - α) • P) *ᵥ h* = α • h₀`!
     - Global geometric convergence `sqNorm (h_t - h*) ≤ (1 - α)^(2t) * sqNorm (h₀ - h*) → 0`.
     - Exact complete-graph `K_n` (with lazy parameter `β ∈ [0, 1]`, `P_β = (1 - β) I + β (1/n) 1 1ᵀ`)
       anti-oversmoothing Dirichlet energy law:
       `r = (1 - α)(1 - β)`, `λ* = α / (1 - r) ∈ [α, 1]`,
       `E_Dir(h_t) = (λ* + (1 - λ*) r^t)² E_Dir(h₀) ≥ λ*² E_Dir(h₀) ≥ α² E_Dir(h₀)` for all `t : ℕ`
       (strictly positive forever for non-constant `h₀`, vs. `A38` vanilla `(1 - α)^(2t) → 0`!).
   - **`2-WL` pair-state triangle refinement** on `A38.adjC6` vs `A38.adj2K3`:
     `wl2Common A i j = ∑ k, A i k * A k j` equals `0` on **every** edge of `C₆` and `1` on
     **every** edge of `K₃ ⊔ K₃`, with exact global trace `wl2TriCount A = tr(A³)` giving
     `0` vs `12` — strictly separating what no depth-`L` `1-WL` GNN (`A38`) can distinguish!

3. **`symmetric_clip_gap_and_orthogonal_procrustes`**:
   - **Symmetric two-way `CLIP` modality-gap invariance** (closing `A38`'s 1-direction gap):
     whenever `Δ_I ⊥ v_j`, `Δ_T ⊥ u_i`, and `⟪Δ_I, Δ_T⟫ = c` (even `c ≠ 0`!), every similarity
     shifts by the exact constant `c`, leaving **BOTH** `I→T` and `T→I` softmax matrices AND
     symmetric `symClipLoss` 100% invariant (with exact similarity equality when `c = 0`).
   - **Exact `O(d)` orthogonal Procrustes / polar-factorization alignment optimality**:
     for any `A = QStar * S` with `QStar ∈ O(d)` and symmetric PSD `S`,
     `∀ Q ∈ O(d), tr(Qᵀ A) ≤ tr(S) = tr(QStarᵀ A)`, exact gap `tr(S) - tr(Qᵀ A) = ∑ (1 - M_ii) σ_i`
     in the eigenbasis of `S`, exact equality iff `∀ i, 0 < σ_i → M_ii = 1`, and **unique**
     global maximizer `Q = QStar` whenever `S` is strictly SPD!

4. **`equivariant_appnp_wl2_clip_a41_witness`**:
   - `SO(2)` conformal matrix `3 I + 4 J` commutes with all `rot2 θ` while `diag(2, 1)` fails `J2`.
   - `SO(3)` Schur rejects `diag(1, 1, 2)`; `Rz` preserves cross product `e₀ × e₁ = e₂` while
     parity flip `P = -I₃` fails (`e₂ ≠ -e₂`).
   - `K₃` `APPNP` (`h₀ = ![1, -1, 0]`, `E_Dir(h₀) = 6`, `α = 1/2`): exact floor `3/2 > 0` (`β = 1`,
     for all `t ≥ 1`) and `8/3 > 0` (`β = 1/2`, for all `t : ℕ`).
   - `C₆` vs `K₃ ⊔ K₃` 1-step `2-WL` edge separation (`0` vs `1` on edge `(0, 1)`, global `0` vs `12`).
   - `ℝ⁴` symmetric `CLIP` (`Δ_I = (0, 0, 5, 0)`, `Δ_T = (0, 0, 5, 7)`): exact `+25` shift across
     all 4 pairs, zero change in `symClipLoss`.
   - `2×2` orthogonal Procrustes (`QStar = J2`, `S = diag(3, 1)`): optimal trace `4 > 0` over
     `I₂` and `diag(1, -1)`, unique maximizer.
-/

namespace TheoryLab.NNSubRiemannian.A41

open BigOperators Filter Topology Matrix
open TheoryLab.NNSubRiemannian.A38

/-! ## Section 1: `SO(2)` / `SO(3)` Schur Equivariance & Cross-Product Parity Separation -/

/-- Planar rotation matrix `R(θ) ∈ SO(2)`. -/
noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-- Quarter-turn generator `J = R(π/2) ∈ SO(2)`. -/
def J2 : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, -1], ![1, 0]]

/-- `90°` rotation about the `x`-axis in `SO(3)`. -/
def Rx3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]]

/-- `90°` rotation about the `y`-axis in `SO(3)`. -/
def Ry3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]]

/-- `90°` rotation about the `z`-axis in `SO(3)`. -/
def Rz3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]

/-- Standard 3D cross product `u ×₃ v`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma triple_product_eq_det (w u v : Fin 3 → ℝ) :
    dotProduct w (cross3 u v) = (Matrix.of ![w, u, v]).det := by
  rw [Matrix.det_fin_three]
  simp [dotProduct, Fin.sum_univ_three, cross3]
  ring

private lemma mat_rows_mul_transpose (R : Matrix (Fin 3) (Fin 3) ℝ) (w u v : Fin 3 → ℝ) :
    Matrix.of ![w, u, v] * Rᵀ = Matrix.of ![R *ᵥ w, R *ᵥ u, R *ᵥ v] := by
  ext i j
  fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Theorem 1 (`SO(2)` / `SO(3)` Schur Equivariance, Cross-Product Equivariance & `O(3)` Parity Failure)**. -/
theorem so2_and_so3_equivariance_schur_law :
    -- (a) SO(2) exact equivariance iff (conformal subspace, 4 → 2 params)
    (∀ W : Matrix (Fin 2) (Fin 2) ℝ,
      ((∀ θ : ℝ, W * rot2 θ = rot2 θ * W) ↔ ∃ a b : ℝ, W = a • 1 + b • J2) ∧
      ((W * J2 = J2 * W) ↔ ∃ a b : ℝ, W = a • 1 + b • J2)) ∧
    -- (b) Generators Rx3, Ry3, Rz3 lie in SO(3)
    ((Rx3ᵀ * Rx3 = 1 ∧ Rx3.det = 1) ∧
     (Ry3ᵀ * Ry3 = 1 ∧ Ry3.det = 1) ∧
     (Rz3ᵀ * Rz3 = 1 ∧ Rz3.det = 1)) ∧
    -- (c) SO(3) Schur's lemma (9 → 1 param; even {Rx3, Ry3, Rz3} suffice)
    (∀ W : Matrix (Fin 3) (Fin 3) ℝ,
      ((∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 → W * R = R * W) ↔
        ∃ c : ℝ, W = c • 1) ∧
      ((W * Rx3 = Rx3 * W ∧ W * Ry3 = Ry3 * W ∧ W * Rz3 = Rz3 * W) ↔
        ∃ c : ℝ, W = c • 1)) ∧
    -- (d) O(3) inner-product invariance & SO(3) cross-product / triple-product equivariance
    (∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 →
      (∀ u v : Fin 3 → ℝ, dotProduct (R *ᵥ u) (R *ᵥ v) = dotProduct u v) ∧
      (R.det = 1 →
        (∀ u v : Fin 3 → ℝ, cross3 (R *ᵥ u) (R *ᵥ v) = R *ᵥ cross3 u v) ∧
        (∀ w u v : Fin 3 → ℝ,
          (Matrix.of ![R *ᵥ w, R *ᵥ u, R *ᵥ v]).det = (Matrix.of ![w, u, v]).det))) ∧
    -- (e) O(3) parity-flip separation: P = -I₃ ∈ O(3) \ SO(3) breaks cross-product equivariance
    (let P : Matrix (Fin 3) (Fin 3) ℝ := -(1 : Matrix (Fin 3) (Fin 3) ℝ)
     Pᵀ * P = 1 ∧ P.det = -1 ∧
     (∀ u v : Fin 3 → ℝ,
       cross3 (P *ᵥ u) (P *ᵥ v) = cross3 u v ∧ P *ᵥ cross3 u v = -(cross3 u v))) := by
  have hrot_pi2 : rot2 (Real.pi / 2) = J2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot2, J2]
  have hSO2_J : ∀ W : Matrix (Fin 2) (Fin 2) ℝ,
      (W * J2 = J2 * W) ↔ ∃ a b : ℝ, W = a • 1 + b • J2 := by
    intro W
    constructor
    · intro h
      have h00 : (W * J2) 0 0 = (J2 * W) 0 0 := congrFun (congrFun h 0) 0
      have h01 : (W * J2) 0 1 = (J2 * W) 0 1 := congrFun (congrFun h 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, J2, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
      refine ⟨W 0 0, W 1 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [J2] <;> linarith
    · rintro ⟨a, b, rfl⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, J2] <;> ring
  have hSO2_all : ∀ W : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ θ : ℝ, W * rot2 θ = rot2 θ * W) ↔ ∃ a b : ℝ, W = a • 1 + b • J2 := by
    intro W
    constructor
    · intro h
      have hJ := h (Real.pi / 2)
      rw [hrot_pi2] at hJ
      exact (hSO2_J W).mp hJ
    · rintro ⟨a, b, rfl⟩ θ
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, rot2, J2] <;> ring
  have hRx : Rx3ᵀ * Rx3 = 1 ∧ Rx3.det = 1 := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Rx3]
    · rw [Matrix.det_fin_three]; simp [Rx3]
  have hRy : Ry3ᵀ * Ry3 = 1 ∧ Ry3.det = 1 := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Ry3]
    · rw [Matrix.det_fin_three]; simp [Ry3]
  have hRz : Rz3ᵀ * Rz3 = 1 ∧ Rz3.det = 1 := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Rz3]
    · rw [Matrix.det_fin_three]; simp [Rz3]
  have hSO3_gen : ∀ W : Matrix (Fin 3) (Fin 3) ℝ,
      (W * Rx3 = Rx3 * W ∧ W * Ry3 = Ry3 * W ∧ W * Rz3 = Rz3 * W) ↔
        ∃ c : ℝ, W = c • 1 := by
    intro W
    constructor
    · rintro ⟨hx, _hy, hz⟩
      have hz00 := congrFun (congrFun hz 0) 0
      have hz01 := congrFun (congrFun hz 0) 1
      have hz02 := congrFun (congrFun hz 0) 2
      have hz12 := congrFun (congrFun hz 1) 2
      have hz20 := congrFun (congrFun hz 2) 0
      have hz21 := congrFun (congrFun hz 2) 1
      have hx01 := congrFun (congrFun hx 0) 1
      have hx02 := congrFun (congrFun hx 0) 2
      have hx10 := congrFun (congrFun hx 1) 0
      have hx20 := congrFun (congrFun hx 2) 0
      have hx12 := congrFun (congrFun hx 1) 2
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Rz3, Rx3, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hz00 hz01 hz02 hz12 hz20 hz21 hx01 hx02 hx10 hx20 hx12
      refine ⟨W 0 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
    · rintro ⟨c, rfl⟩
      exact ⟨by simp, by simp, by simp⟩
  have hSO3_all : ∀ W : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 → W * R = R * W) ↔
        ∃ c : ℝ, W = c • 1 := by
    intro W
    constructor
    · intro h
      exact (hSO3_gen W).mp ⟨h Rx3 hRx.1 hRx.2, h Ry3 hRy.1 hRy.2, h Rz3 hRz.1 hRz.2⟩
    · rintro ⟨c, rfl⟩ R _ _; simp
  have hO3 : ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 →
      (∀ u v : Fin 3 → ℝ, dotProduct (R *ᵥ u) (R *ᵥ v) = dotProduct u v) ∧
      (R.det = 1 →
        (∀ u v : Fin 3 → ℝ, cross3 (R *ᵥ u) (R *ᵥ v) = R *ᵥ cross3 u v) ∧
        (∀ w u v : Fin 3 → ℝ,
          (Matrix.of ![R *ᵥ w, R *ᵥ u, R *ᵥ v]).det = (Matrix.of ![w, u, v]).det)) := by
    intro R hR
    have hdot : ∀ u v : Fin 3 → ℝ, dotProduct (R *ᵥ u) (R *ᵥ v) = dotProduct u v := by
      intro u v
      rw [Matrix.dotProduct_mulVec, show (R *ᵥ u) ᵥ* R = Rᵀ *ᵥ (R *ᵥ u) by
            simpa using Matrix.vecMul_transpose Rᵀ (R *ᵥ u),
          Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
    refine ⟨hdot, fun hdet => ?_⟩
    have hRRT : R * Rᵀ = 1 := Matrix.mul_eq_one_comm.mp hR
    have htriple : ∀ w u v : Fin 3 → ℝ,
        (Matrix.of ![R *ᵥ w, R *ᵥ u, R *ᵥ v]).det = (Matrix.of ![w, u, v]).det := by
      intro w u v
      rw [← mat_rows_mul_transpose, Matrix.det_mul, Matrix.det_transpose, hdet, mul_one]
    have hcross : ∀ u v : Fin 3 → ℝ, cross3 (R *ᵥ u) (R *ᵥ v) = R *ᵥ cross3 u v := by
      intro u v
      have hpair : ∀ w : Fin 3 → ℝ,
          dotProduct (R *ᵥ w) (cross3 (R *ᵥ u) (R *ᵥ v)) =
          dotProduct (R *ᵥ w) (R *ᵥ cross3 u v) := by
        intro w
        rw [triple_product_eq_det, htriple, ← triple_product_eq_det, hdot]
      funext i
      have hi := hpair (Rᵀ *ᵥ Pi.single i 1)
      rw [Matrix.mulVec_mulVec, hRRT, Matrix.one_mulVec] at hi
      simpa [dotProduct, Pi.single_apply] using hi
    exact ⟨hcross, htriple⟩
  refine ⟨fun W => ⟨hSO2_all W, hSO2_J W⟩, ⟨hRx, hRy, hRz⟩,
          fun W => ⟨hSO3_all W, hSO3_gen W⟩, hO3, ?_⟩
  intro P
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [P],
          by rw [Matrix.det_fin_three]; simp [P], ?_⟩
  intro u v
  constructor
  · funext i; fin_cases i <;> simp [P, cross3, Matrix.neg_mulVec]
  · funext i; fin_cases i <;> simp [P, Matrix.neg_mulVec]

/-! ## Section 2: `APPNP` Residual-Teleport Anti-Oversmoothing & `2-WL` Separation -/

/-- Single `APPNP` / Personalized PageRank residual-teleport step:
    `h' = (1 - α) (P h) + α h₀`. -/
def appnpStep {n : ℕ} (α : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (h₀ h : Fin n → ℝ) : Fin n → ℝ :=
  (1 - α) • (P *ᵥ h) + α • h₀

/-- Lazy complete-graph propagation matrix `P_β = (1 - β) I + β (1/n) 1 1ᵀ`. -/
noncomputable def completeProp (n : ℕ) (β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i = j then 1 - β else 0) + β / (n : ℝ)

/-- `2-WL` 1-step common-neighbor pair-state refinement `(A²)_{ij} = ∑_k A_{ik} A_{kj}`. -/
def wl2Common {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, A i k * A k j

/-- Total triangle-weighted `2-WL` invariant `∑_{i,j} A_{ij} (A²)_{ij} = tr(A³)`. -/
def wl2TriCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * wl2Common A i j

private lemma sqNorm_smul {n : ℕ} (c : ℝ) (u : Fin n → ℝ) :
    sqNorm (c • u) = c ^ 2 * sqNorm u := by
  unfold sqNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma dirichletEnergy_add_const {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (c : ℝ) :
    dirichletEnergy w (u + constVec c) = dirichletEnergy w u := by
  unfold dirichletEnergy constVec
  congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]; ring

private lemma dirichletEnergy_smul {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ)
    (s : ℝ) (u : Fin n → ℝ) :
    dirichletEnergy w (s • u) = s ^ 2 * dirichletEnergy w u := by
  unfold dirichletEnergy
  rw [show s ^ 2 * ((1 / 2 : ℝ) * ∑ i, ∑ j, w i j * (u i - u j) ^ 2) =
      (1 / 2 : ℝ) * (s ^ 2 * ∑ i, ∑ j, w i j * (u i - u j) ^ 2) by ring]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- **Theorem 2 (`APPNP` Teleport Anti-Oversmoothing & `2-WL` Separation of `C₆` vs. `K₃ ⊔ K₃`)**. -/
theorem appnp_teleport_anti_oversmoothing_and_2wl_separation :
    -- (a) General APPNP Neumann expansion, unique fixed point & geometric convergence
    (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (h₀ : Fin n → ℝ),
      (∀ t : ℕ, (appnpStep α P h₀)^[t] h₀ =
        ((1 - α) ^ t) • (P ^ t *ᵥ h₀) +
        α • ∑ k ∈ Finset.range t, ((1 - α) ^ k) • (P ^ k *ᵥ h₀)) ∧
      (0 < α → α ≤ 1 → (∀ u : Fin n → ℝ, sqNorm (P *ᵥ u) ≤ sqNorm u) →
        ∃ hStar : Fin n → ℝ,
          appnpStep α P h₀ hStar = hStar ∧
          (∀ h', appnpStep α P h₀ h' = h' → h' = hStar) ∧
          (∀ t : ℕ, sqNorm ((appnpStep α P h₀)^[t] h₀ - hStar) ≤
            (1 - α) ^ (2 * t) * sqNorm (h₀ - hStar)) ∧
          Tendsto (fun t : ℕ => sqNorm ((appnpStep α P h₀)^[t] h₀ - hStar)) atTop (nhds 0))) ∧
    -- (b) Complete-graph K_n APPNP anti-oversmoothing Dirichlet energy floor (all β ∈ [0, 1])
    (∀ {n : ℕ} (hn : 0 < n) (w : Matrix (Fin n) (Fin n) ℝ) (hw_nn : ∀ i j, 0 ≤ w i j)
      (α β : ℝ), 0 < α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
      ∀ h₀ : Fin n → ℝ,
        let r := (1 - α) * (1 - β)
        let lamStar := α / (1 - r)
        let P := completeProp n β
        (α ≤ lamStar ∧ lamStar ≤ 1) ∧
        (∀ t : ℕ, dirichletEnergy w ((appnpStep α P h₀)^[t] h₀) =
          (lamStar + (1 - lamStar) * r ^ t) ^ 2 * dirichletEnergy w h₀) ∧
        (∀ t : ℕ, α ^ 2 * dirichletEnergy w h₀ ≤
          dirichletEnergy w ((appnpStep α P h₀)^[t] h₀)) ∧
        Tendsto (fun t : ℕ => dirichletEnergy w ((appnpStep α P h₀)^[t] h₀))
          atTop (nhds (lamStar ^ 2 * dirichletEnergy w h₀))) ∧
    -- (c) Exact 1-step 2-WL edge-level & global separation of C₆ vs K₃ ⊔ K₃
    ((∀ A : Matrix (Fin 6) (Fin 6) ℝ, A.IsSymm → wl2TriCount A = Matrix.trace (A * A * A)) ∧
     (∀ i j : Fin 6, adjC6 i j = 1 → wl2Common adjC6 i j = 0) ∧
     (∀ i j : Fin 6, adj2K3 i j = 1 → wl2Common adj2K3 i j = 1) ∧
     wl2TriCount adjC6 = 0 ∧ wl2TriCount adj2K3 = 12) := by
  refine ⟨?_, ?_, ?_⟩
  -- (a) General APPNP
  · intro n P α h₀
    have hneumann : ∀ t : ℕ, (appnpStep α P h₀)^[t] h₀ =
        ((1 - α) ^ t) • (P ^ t *ᵥ h₀) +
        α • ∑ k ∈ Finset.range t, ((1 - α) ^ k) • (P ^ k *ᵥ h₀) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih]
        unfold appnpStep
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sum]
        have hstep1 : P *ᵥ (P ^ t *ᵥ h₀) = P ^ (t + 1) *ᵥ h₀ := by
          rw [Matrix.mulVec_mulVec, ← pow_succ']
        have hstepk : ∀ k : ℕ, P *ᵥ (((1 - α) ^ k) • (P ^ k *ᵥ h₀)) =
            ((1 - α) ^ k) • (P ^ (k + 1) *ᵥ h₀) := by
          intro k; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ']
        simp_rw [hstep1, hstepk, Finset.sum_range_succ']
        simp only [pow_zero, one_smul, Matrix.one_mulVec]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, pow_succ']
        have hshift : (1 - α) * (α * ∑ k ∈ Finset.range t, (1 - α) ^ k * ((P * P ^ k) *ᵥ h₀) i) =
            α * ∑ k ∈ Finset.range t, (1 - α) * (1 - α) ^ k * ((P * P ^ k) *ᵥ h₀) i := by
          rw [show (1 - α) * (α * ∑ k ∈ Finset.range t, (1 - α) ^ k * ((P * P ^ k) *ᵥ h₀) i) =
                α * ((1 - α) * ∑ k ∈ Finset.range t, (1 - α) ^ k * ((P * P ^ k) *ᵥ h₀) i) by ring,
              Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [mul_add, hshift]
        ring
    refine ⟨hneumann, ?_⟩
    intro hα0 hα1 hP
    let A : Matrix (Fin n) (Fin n) ℝ := (1 - α) • P
    let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (1 - A).mulVecLin
    have hcontract_factor : 0 ≤ 1 - α ∧ 1 - α < 1 := ⟨by linarith, by linarith⟩
    have hlinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have heq : u = (1 - α) • (P *ᵥ u) := by
        have h0 : (1 - A) *ᵥ u = 0 := hu
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
        simpa [A, Matrix.smul_mulVec] using h0
      have hsq : sqNorm u ≤ (1 - α) ^ 2 * sqNorm u := by
        conv_lhs => rw [heq]
        rw [sqNorm_smul]
        exact mul_le_mul_of_nonneg_left (hP u) (sq_nonneg _)
      have hlt1 : (1 - α) ^ 2 < 1 := by nlinarith
      have hnn : 0 ≤ sqNorm u := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hz : sqNorm u = 0 := by nlinarith
      funext i
      have hi : (u i) ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)).trans hz.le)
          (sq_nonneg _)
      exact sq_eq_zero_iff.mp hi
    have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hlinj
    obtain ⟨hStar, hhStar⟩ := hsurj (α • h₀)
    have hfix : appnpStep α P h₀ hStar = hStar := by
      have h0 : (1 - A) *ᵥ hStar = α • h₀ := hhStar
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h0
      simp only [A, Matrix.smul_mulVec] at h0
      unfold appnpStep
      ext i
      have hi := congrFun h0 i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have huniq : ∀ h', appnpStep α P h₀ h' = h' → h' = hStar := by
      intro h' hh'
      apply hlinj
      have h0 : ∀ h, appnpStep α P h₀ h = h → L h = α • h₀ := by
        intro h hh
        change (1 - A) *ᵥ h = α • h₀
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        simp only [A, Matrix.smul_mulVec]
        ext i
        have hi := congrFun hh i
        unfold appnpStep at hi
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      rw [h0 h' hh', h0 hStar hfix]
    have hconv : ∀ t : ℕ, sqNorm ((appnpStep α P h₀)^[t] h₀ - hStar) ≤
        (1 - α) ^ (2 * t) * sqNorm (h₀ - hStar) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        have hdiff : appnpStep α P h₀ ((appnpStep α P h₀)^[t] h₀) - hStar =
            (1 - α) • (P *ᵥ ((appnpStep α P h₀)^[t] h₀ - hStar)) := by
          conv_lhs => rw [← hfix]
          unfold appnpStep
          rw [Matrix.mulVec_sub, smul_sub]
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hdiff, sqNorm_smul]
        calc (1 - α) ^ 2 * sqNorm (P *ᵥ ((appnpStep α P h₀)^[t] h₀ - hStar))
            ≤ (1 - α) ^ 2 * sqNorm ((appnpStep α P h₀)^[t] h₀ - hStar) :=
              mul_le_mul_of_nonneg_left (hP _) (sq_nonneg _)
          _ ≤ (1 - α) ^ 2 * ((1 - α) ^ (2 * t) * sqNorm (h₀ - hStar)) :=
              mul_le_mul_of_nonneg_left ih (sq_nonneg _)
          _ = (1 - α) ^ (2 * (t + 1)) * sqNorm (h₀ - hStar) := by
              rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add]; ring
    have htend : Tendsto (fun t : ℕ => sqNorm ((appnpStep α P h₀)^[t] h₀ - hStar))
        atTop (nhds 0) := by
      refine squeeze_zero (fun t => Finset.sum_nonneg fun _ _ => sq_nonneg _) hconv ?_
      have hr : Tendsto (fun t : ℕ => ((1 - α) ^ 2) ^ t) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith)
      have hrew : (fun t : ℕ => (1 - α) ^ (2 * t) * sqNorm (h₀ - hStar)) =
          fun t : ℕ => ((1 - α) ^ 2) ^ t * sqNorm (h₀ - hStar) := by
        funext t; rw [pow_mul]
      rw [hrew]
      simpa using hr.mul_const (sqNorm (h₀ - hStar))
    exact ⟨hStar, hfix, huniq, hconv, htend⟩
  -- (b) Complete-graph K_n APPNP Dirichlet floor
  · intro n hn w hw_nn α β hα0 hα1 hβ0 hβ1 h₀ r lamStar P
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hr_nn : 0 ≤ r := mul_nonneg (by linarith) (by linarith)
    have hr_lt1 : r < 1 := by dsimp [r]; nlinarith
    have hden_pos : 0 < 1 - r := by linarith
    have hlam_bounds : α ≤ lamStar ∧ lamStar ≤ 1 := by
      dsimp [lamStar]
      constructor
      · rw [le_div_iff₀ hden_pos]; nlinarith
      · rw [div_le_iff₀ hden_pos]; dsimp [r]; nlinarith
    let c : ℝ := (∑ i : Fin n, h₀ i) / (n : ℝ)
    let u₀ : Fin n → ℝ := h₀ - constVec c
    have hu₀_sum : ∑ i : Fin n, u₀ i = 0 := by
      simp only [u₀, Pi.sub_apply, Finset.sum_sub_distrib, constVec,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, c]
      rw [mul_div_cancel₀ _ hn_pos.ne', sub_self]
    have hP_const : ∀ s : ℝ, P *ᵥ constVec s = constVec s := by
      intro s; funext i
      simp only [P, completeProp, constVec, Matrix.mulVec, dotProduct, add_mul, ite_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    have hP_zero : ∀ u : Fin n → ℝ, ∑ i : Fin n, u i = 0 → P *ᵥ u = (1 - β) • u := by
      intro u hu; funext i
      simp only [P, completeProp, Matrix.mulVec, dotProduct, add_mul,
        Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu, mul_zero,
        add_zero]
      simp [Finset.sum_ite_eq]
    have htraj : ∀ t : ℕ, (appnpStep α P h₀)^[t] h₀ =
        (lamStar + (1 - lamStar) * r ^ t) • u₀ + constVec c := by
      intro t
      induction t with
      | zero =>
        simp only [Function.iterate_zero, id_eq, pow_zero, mul_one, add_sub_cancel, one_smul]
        ext i; simp [u₀, constVec]
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih]
        unfold appnpStep
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hP_zero u₀ hu₀_sum, hP_const c]
        have hh₀ : h₀ = u₀ + constVec c := by ext i; simp [u₀, constVec]
        conv_rhs => skip
        rw [hh₀]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constVec, pow_succ]
        have hfp : r * lamStar + α = lamStar := by
          dsimp [lamStar]; field_simp [hden_pos.ne']; ring
        have hrec : (1 - α) * ((lamStar + (1 - lamStar) * r ^ t) * (1 - β)) + α =
            lamStar + (1 - lamStar) * (r ^ t * r) := by
          have hfac : (1 - α) * ((lamStar + (1 - lamStar) * r ^ t) * (1 - β)) + α =
              r * (lamStar + (1 - lamStar) * r ^ t) + α := by dsimp [r]; ring
          rw [hfac]; linarith [hfp]
        calc (1 - α) * ((lamStar + (1 - lamStar) * r ^ t) * ((1 - β) * u₀ i) + c) + α * (u₀ i + c)
            = ((1 - α) * ((lamStar + (1 - lamStar) * r ^ t) * (1 - β)) + α) * u₀ i + c := by ring
          _ = (lamStar + (1 - lamStar) * (r ^ t * r)) * u₀ i + c := by rw [hrec]
    have hE_eq : ∀ t : ℕ, dirichletEnergy w ((appnpStep α P h₀)^[t] h₀) =
        (lamStar + (1 - lamStar) * r ^ t) ^ 2 * dirichletEnergy w h₀ := by
      intro t
      rw [htraj t, dirichletEnergy_add_const, dirichletEnergy_smul]
      have hEu : dirichletEnergy w u₀ = dirichletEnergy w h₀ := by
        have : u₀ + constVec c = h₀ := by ext i; simp [u₀, constVec]
        rw [← dirichletEnergy_add_const w u₀ c, this]
      rw [hEu]
    have hE_nn : 0 ≤ dirichletEnergy w h₀ :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (hw_nn i j) (sq_nonneg _))
    have hE_floor : ∀ t : ℕ, α ^ 2 * dirichletEnergy w h₀ ≤
        dirichletEnergy w ((appnpStep α P h₀)^[t] h₀) := by
      intro t
      rw [hE_eq t]
      have hcoeff : α ≤ lamStar + (1 - lamStar) * r ^ t := by
        have hterm : 0 ≤ (1 - lamStar) * r ^ t := mul_nonneg (by linarith [hlam_bounds.2]) (pow_nonneg hr_nn t)
        linarith [hlam_bounds.1]
      have hsq : α ^ 2 ≤ (lamStar + (1 - lamStar) * r ^ t) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq hE_nn
    have hE_tend : Tendsto (fun t : ℕ => dirichletEnergy w ((appnpStep α P h₀)^[t] h₀))
        atTop (nhds (lamStar ^ 2 * dirichletEnergy w h₀)) := by
      simp_rw [hE_eq]
      have hr0 : Tendsto (fun t : ℕ => r ^ t) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1
      have hc0 : Tendsto (fun t : ℕ => lamStar + (1 - lamStar) * r ^ t) atTop (nhds lamStar) := by
        simpa using (tendsto_const_nhds.add (hr0.const_mul (1 - lamStar)))
      exact (hc0.pow 2).mul_const (dirichletEnergy w h₀)
    exact ⟨hlam_bounds, hE_eq, hE_floor, hE_tend⟩
  -- (c) Exact 1-step 2-WL separation of C₆ vs K₃ ⊔ K₃
  · have htr' : ∀ A : Matrix (Fin 6) (Fin 6) ℝ, A.IsSymm →
        wl2TriCount A = Matrix.trace (A * A * A) := by
      intro A hAsym
      unfold wl2TriCount wl2Common Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsym : A i j = A j i := by
        have := congrFun (congrFun hAsym j) i
        simpa [Matrix.transpose_apply] using this
      rw [hsym, mul_comm]
    have hc6_edge : ∀ i j : Fin 6, adjC6 i j = 1 → wl2Common adjC6 i j = 0 := by
      intro i j hij
      unfold wl2Common adjC6 at hij ⊢
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_six] at hij ⊢ <;> norm_num at hij ⊢
    have h2k3_edge : ∀ i j : Fin 6, adj2K3 i j = 1 → wl2Common adj2K3 i j = 1 := by
      intro i j hij
      unfold wl2Common adj2K3 at hij ⊢
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_six] at hij ⊢ <;> norm_num at hij ⊢
    have hc6_tri : wl2TriCount adjC6 = 0 := by
      unfold wl2TriCount wl2Common adjC6
      simp [Fin.sum_univ_six]
    have h2k3_tri : wl2TriCount adj2K3 = 12 := by
      unfold wl2TriCount wl2Common adj2K3
      simp [Fin.sum_univ_six]; norm_num
    exact ⟨htr', hc6_edge, h2k3_edge, hc6_tri, h2k3_tri⟩

/-! ## Section 3: Symmetric `CLIP` Modality-Gap Invariance & `O(d)` Orthogonal Procrustes -/

/-- Row-wise softmax distribution. -/
noncomputable def smax {m : ℕ} (z : Fin m → ℝ) (j : Fin m) : ℝ :=
  Real.exp (z j) / ∑ k : Fin m, Real.exp (z k)

/-- Directional CLIP InfoNCE loss `-(1/m) ∑_i log softmax(S_i)_i`. -/
noncomputable def clipDirLoss {m : ℕ} (S : Fin m → Fin m → ℝ) : ℝ :=
  -(1 / (m : ℝ)) * ∑ i : Fin m, Real.log (smax (S i) i)

/-- Symmetric CLIP contrastive loss `½ (L_{I→T} + L_{T→I})`. -/
noncomputable def symClipLoss {m : ℕ} (S : Fin m → Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (clipDirLoss S + clipDirLoss (fun j i => S i j))

/-- **Theorem 3 (Symmetric Two-Way `CLIP` Modality-Gap Invariance & `O(d)` Orthogonal Procrustes Optimality)**. -/
theorem symmetric_clip_gap_and_orthogonal_procrustes :
    -- (a) Symmetric two-way CLIP modality-gap invariance (even with nonzero ⟨Δ_I, Δ_T⟩ = c!)
    (∀ {m d : ℕ} (u v : Fin m → Fin d → ℝ) (ΔI ΔT : Fin d → ℝ) (c : ℝ),
      (∀ j : Fin m, dotProduct ΔI (v j) = 0) →
      (∀ i : Fin m, dotProduct ΔT (u i) = 0) →
      dotProduct ΔI ΔT = c →
      let S := fun i j => dotProduct (u i) (v j)
      let S' := fun i j => dotProduct (u i + ΔI) (v j + ΔT)
      (∀ i j, S' i j = S i j + c) ∧
      (∀ i j, smax (S' i) j = smax (S i) j) ∧
      (∀ j i, smax (fun k => S' k j) i = smax (fun k => S k j) i) ∧
      symClipLoss S' = symClipLoss S) ∧
    -- (b) Exact O(d) orthogonal Procrustes / polar-factorization alignment optimality
    (∀ {d : ℕ} (QStar S : Matrix (Fin d) (Fin d) ℝ),
      QStarᵀ * QStar = 1 →
      S.IsHermitian →
      (∀ x : Fin d → ℝ, 0 ≤ dotProduct x (S *ᵥ x)) →
      let A := QStar * S
      ∀ Q : Matrix (Fin d) (Fin d) ℝ, Qᵀ * Q = 1 →
        Matrix.trace (Qᵀ * A) ≤ Matrix.trace S ∧
        Matrix.trace (QStarᵀ * A) = Matrix.trace S ∧
        ((∀ x : Fin d → ℝ, x ≠ 0 → 0 < dotProduct x (S *ᵥ x)) →
          (Matrix.trace (Qᵀ * A) = Matrix.trace S ↔ Q = QStar))) := by
  refine ⟨?_, ?_⟩
  -- (a) Symmetric CLIP invariance
  · intro m d u v ΔI ΔT c hI hT hIT S S'
    have hsim : ∀ i j, S' i j = S i j + c := by
      intro i j
      change dotProduct (u i + ΔI) (v j + ΔT) = dotProduct (u i) (v j) + c
      rw [dotProduct_add, add_dotProduct, add_dotProduct, hI j,
          show dotProduct (u i) ΔT = dotProduct ΔT (u i) from dotProduct_comm _ _, hT i, hIT]
      ring
    have hsmax_shift : ∀ (z : Fin m → ℝ) (j : Fin m),
        smax (fun k => z k + c) j = smax z j := by
      intro z j
      unfold smax
      simp_rw [Real.exp_add]
      rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos c).ne']
    have hsmax_I : ∀ i j, smax (S' i) j = smax (S i) j := by
      intro i j
      have hrow : S' i = fun k => S i k + c := funext fun k => hsim i k
      rw [hrow]
      exact hsmax_shift (S i) j
    have hsmax_T : ∀ j i, smax (fun k => S' k j) i = smax (fun k => S k j) i := by
      intro j i
      have hcol : (fun k => S' k j) = fun k => S k j + c := funext fun k => hsim k j
      rw [hcol]
      exact hsmax_shift (fun k => S k j) i
    have hloss : symClipLoss S' = symClipLoss S := by
      unfold symClipLoss clipDirLoss
      simp_rw [hsmax_I, hsmax_T]
    exact ⟨hsim, hsmax_I, hsmax_T, hloss⟩
  -- (b) Orthogonal Procrustes optimality via spectral theorem
  · intro d QStar S hQS hSherm hSpsd A Q hQ
    set U : Matrix (Fin d) (Fin d) ℝ := hSherm.eigenvectorUnitary.val
    set σ : Fin d → ℝ := hSherm.eigenvalues
    have hUtU : Uᵀ * U = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.mem_unitaryGroup_iff'.mp hSherm.eigenvectorUnitary.prop
    have hUUt : U * Uᵀ = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.mem_unitaryGroup_iff.mp hSherm.eigenvectorUnitary.prop
    have hspec : S = U * Matrix.diagonal σ * Uᵀ := by
      have hs := hSherm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      change S = U * Matrix.diagonal (RCLike.ofReal ∘ σ) * Uᴴ at hs
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
    have hval_eig : ∀ i : Fin d, dotProduct (U *ᵥ Pi.single i 1) (S *ᵥ (U *ᵥ Pi.single i 1)) = σ i := by
      intro i
      let ei : Fin d → ℝ := U *ᵥ Pi.single i 1
      change dotProduct ei (S *ᵥ ei) = σ i
      have hS_ei : S *ᵥ ei = σ i • ei := by
        rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            show Uᵀ *ᵥ ei = Pi.single i 1 by
              dsimp [ei]; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]]
        have hdiag : Matrix.diagonal σ *ᵥ (Pi.single i (1 : ℝ) : Fin d → ℝ) =
            σ i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
          funext j; simp [Matrix.mulVec_diagonal, Pi.single_apply]
        rw [hdiag, Matrix.mulVec_smul]
      rw [hS_ei, dotProduct_smul, smul_eq_mul]
      have hnorm : dotProduct ei ei = 1 := by
        dsimp [ei]
        rw [Matrix.dotProduct_mulVec, show (U *ᵥ Pi.single i 1) ᵥ* U = Uᵀ *ᵥ (U *ᵥ Pi.single i 1) by
              simpa using Matrix.vecMul_transpose Uᵀ (U *ᵥ Pi.single i 1),
            Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
        simp [dotProduct, Pi.single_apply]
      rw [hnorm, mul_one]
    have hσ_nn : ∀ i : Fin d, 0 ≤ σ i := fun i => by rw [← hval_eig i]; exact hSpsd _
    let M : Matrix (Fin d) (Fin d) ℝ := Uᵀ * Qᵀ * QStar * U
    have hMtM : Mᵀ * M = 1 := by
      dsimp [M]
      have hQQt : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp hQ
      have hQSQSt : QStar * QStarᵀ = 1 := Matrix.mul_eq_one_comm.mp hQS
      calc (Uᵀ * Qᵀ * QStar * U)ᵀ * (Uᵀ * Qᵀ * QStar * U)
          = Uᵀ * QStarᵀ * Q * U * (Uᵀ * Qᵀ * QStar * U) := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Uᵀ * QStarᵀ * Q * (U * Uᵀ) * Qᵀ * QStar * U := by simp [Matrix.mul_assoc]
        _ = Uᵀ * QStarᵀ * (Q * Qᵀ) * QStar * U := by rw [hUUt]; simp [Matrix.mul_assoc]
        _ = Uᵀ * (QStarᵀ * QStar) * U := by rw [hQQt]; simp [Matrix.mul_assoc]
        _ = Uᵀ * U := by rw [hQS]; simp
        _ = 1 := hUtU
    have hcol_norm : ∀ i : Fin d, ∑ j : Fin d, (M j i) ^ 2 = 1 := by
      intro i
      have hi := congrFun (congrFun hMtM i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hi
      simpa [sq] using hi
    have hMii_le1 : ∀ i : Fin d, M i i ≤ 1 := by
      intro i
      have hsq : (M i i) ^ 2 ≤ 1 := by
        rw [← hcol_norm i]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (M j i)) (Finset.mem_univ i)
      nlinarith
    have htr_S : Matrix.trace S = ∑ i : Fin d, σ i := by
      rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
          Matrix.trace_diagonal]
    have htr_QA : Matrix.trace (Qᵀ * A) = ∑ i : Fin d, M i i * σ i := by
      dsimp [A]
      rw [hspec]
      have : Qᵀ * (QStar * (U * Matrix.diagonal σ * Uᵀ)) =
          (Qᵀ * QStar * U * Matrix.diagonal σ) * Uᵀ := by simp [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm]
      have : Uᵀ * (Qᵀ * QStar * U * Matrix.diagonal σ) = M * Matrix.diagonal σ := by
        dsimp [M]; simp [Matrix.mul_assoc]
      rw [this]
      unfold Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    have hle : Matrix.trace (Qᵀ * A) ≤ Matrix.trace S := by
      rw [htr_QA, htr_S]
      exact Finset.sum_le_sum fun i _ => by nlinarith [hMii_le1 i, hσ_nn i]
    have hopt_eq : Matrix.trace (QStarᵀ * A) = Matrix.trace S := by
      dsimp [A]; rw [← Matrix.mul_assoc, hQS, Matrix.one_mul]
    refine ⟨hle, hopt_eq, ?_⟩
    intro hSspd
    constructor
    · intro heq
      have hσ_pos : ∀ i : Fin d, 0 < σ i := by
        intro i
        let ei : Fin d → ℝ := U *ᵥ Pi.single i 1
        have hne : ei ≠ 0 := by
          intro h0
          have h1 : Uᵀ *ᵥ ei = Pi.single i 1 := by
            dsimp [ei]; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
          rw [h0, Matrix.mulVec_zero] at h1
          have := congrFun h1 i; simp at this
        rw [← hval_eig i]
        exact hSspd ei hne
      have hgap0 : ∑ i : Fin d, (1 - M i i) * σ i = 0 := by
        rw [htr_QA, htr_S] at heq
        have : ∑ i : Fin d, (1 - M i i) * σ i = (∑ i : Fin d, σ i) - ∑ i : Fin d, M i i * σ i := by
          simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
        linarith
      have hM_diag1 : ∀ i : Fin d, M i i = 1 := by
        intro i
        have hterm0 : (1 - M i i) * σ i = 0 :=
          le_antisymm
            ((Finset.single_le_sum (f := fun j => (1 - M j j) * σ j)
              (fun j _ => mul_nonneg (by linarith [hMii_le1 j]) (hσ_nn j))
              (Finset.mem_univ i)).trans hgap0.le)
            (mul_nonneg (by linarith [hMii_le1 i]) (hσ_nn i))
        have : 1 - M i i = 0 := (mul_eq_zero.mp hterm0).resolve_right (hσ_pos i).ne'
        linarith
      have hM_one : M = 1 := by
        ext j i
        by_cases hij : j = i
        · subst hij; simp [hM_diag1 j]
        · simp only [Matrix.one_apply_ne hij]
          have hsum := hcol_norm i
          have hsplit : (M i i) ^ 2 + (M j i) ^ 2 ≤ ∑ k : Fin d, (M k i) ^ 2 := by
            have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
            have hle_s := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun k _ _ => sq_nonneg (M k i))
            rw [Finset.sum_pair (Ne.symm hij)] at hle_s
            exact hle_s
          rw [hM_diag1 i, hsum] at hsplit
          exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (M j i)])
      have hQtQS : Qᵀ * QStar = 1 := by
        calc Qᵀ * QStar = (U * Uᵀ) * (Qᵀ * QStar) * (U * Uᵀ) := by rw [hUUt]; simp
          _ = U * M * Uᵀ := by dsimp [M]; simp [Matrix.mul_assoc]
          _ = U * Uᵀ := by rw [hM_one]; simp
          _ = 1 := hUUt
      have hQQt : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp hQ
      calc Q = Q * (Qᵀ * QStar) := by rw [hQtQS, Matrix.mul_one]
        _ = (Q * Qᵀ) * QStar := by rw [Matrix.mul_assoc]
        _ = QStar := by rw [hQQt, Matrix.one_mul]
    · rintro rfl; exact hopt_eq

/-! ## Section 4: Concrete Quantitative Witnesses -/

/-- **Theorem 4 (Concrete `A41` Quantitative Witnesses)**. -/
theorem equivariant_appnp_wl2_clip_a41_witness :
    -- 1. SO(2) conformal matrix commutes vs diag(2, 1) fails J2
    ((∀ θ : ℝ, ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (4 : ℝ) • J2) * rot2 θ =
        rot2 θ * ((3 : ℝ) • 1 + (4 : ℝ) • J2)) ∧
     Matrix.diagonal (![2, 1] : Fin 2 → ℝ) * J2 ≠ J2 * Matrix.diagonal ![2, 1]) ∧
    -- 2. SO(3) Schur rejects diag(1, 1, 2); Rz3 preserves e₀ × e₁ = e₂ while P = -1 flips it
    (Matrix.diagonal (![1, 1, 2] : Fin 3 → ℝ) * Rx3 ≠ Rx3 * Matrix.diagonal ![1, 1, 2] ∧
     cross3 (Rz3 *ᵥ ![1, 0, 0]) (Rz3 *ᵥ ![0, 1, 0]) = Rz3 *ᵥ cross3 ![1, 0, 0] ![0, 1, 0] ∧
     cross3 ((-(1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ![1, 0, 0])
            ((-(1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ![0, 1, 0]) ≠
       (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ cross3 ![1, 0, 0] ![0, 1, 0]) ∧
    -- 3. K₃ APPNP anti-oversmoothing: E_Dir(h₀) = 6, floor 3/2 (β = 1) and 8/3 (β = 1/2)
    (let wK3 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j then 0 else 1
     let h₀ : Fin 3 → ℝ := ![1, -1, 0]
     dirichletEnergy wK3 h₀ = 6 ∧
     (∀ t : ℕ, 1 ≤ t → dirichletEnergy wK3 ((appnpStep (1 / 2) (completeProp 3 1) h₀)^[t] h₀) = 3 / 2) ∧
     (∀ t : ℕ, (8 / 3 : ℝ) ≤ dirichletEnergy wK3 ((appnpStep (1 / 2) (completeProp 3 (1 / 2)) h₀)^[t] h₀))) ∧
    -- 4. C₆ vs K₃ ⊔ K₃ 1-step 2-WL separation on edge (0, 1) and global trace
    (adjC6 0 1 = 1 ∧ adj2K3 0 1 = 1 ∧
     wl2Common adjC6 0 1 = 0 ∧ wl2Common adj2K3 0 1 = 1 ∧
     wl2TriCount adjC6 = 0 ∧ wl2TriCount adj2K3 = 12) ∧
    -- 5. ℝ⁴ symmetric CLIP: +25 constant shift leaves symClipLoss 100% invariant
    (let u : Fin 2 → Fin 4 → ℝ := ![![1, 0, 0, 0], ![0, 1, 0, 0]]
     let v : Fin 2 → Fin 4 → ℝ := ![![1, 0, 0, 0], ![0, 1, 0, 0]]
     let ΔI : Fin 4 → ℝ := ![0, 0, 5, 0]
     let ΔT : Fin 4 → ℝ := ![0, 0, 5, 7]
     (∀ i j, dotProduct (u i + ΔI) (v j + ΔT) = dotProduct (u i) (v j) + 25) ∧
     symClipLoss (fun i j => dotProduct (u i + ΔI) (v j + ΔT)) =
       symClipLoss (fun i j => dotProduct (u i) (v j))) ∧
    -- 6. 2×2 Orthogonal Procrustes: Q* = J2, S = diag(3, 1) gives 4 > 0 (unique)
    (let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
     let A : Matrix (Fin 2) (Fin 2) ℝ := J2 * S
     Matrix.trace (J2ᵀ * A) = 4 ∧
     Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * A) = 0 ∧
     Matrix.trace ((Matrix.diagonal (![1, -1] : Fin 2 → ℝ))ᵀ * A) = 0 ∧
     (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Qᵀ * Q = 1 →
       Matrix.trace (Qᵀ * A) ≤ 4 ∧ (Matrix.trace (Qᵀ * A) = 4 ↔ Q = J2))) := by
  have h1 := so2_and_so3_equivariance_schur_law
  have h2 := appnp_teleport_anti_oversmoothing_and_2wl_separation
  have h3 := symmetric_clip_gap_and_orthogonal_procrustes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. SO(2)
  · refine ⟨(h1.1 _).1.mpr ⟨3, 4, rfl⟩, ?_⟩
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, J2] at h01
  -- 2. SO(3) & O(3)
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      have h12 := congrFun (congrFun h 1) 2
      simp [Matrix.mul_apply, Fin.sum_univ_three, Rx3] at h12
    · exact ((h1.2.2.2.1 Rz3 h1.2.1.2.2.1).2 h1.2.1.2.2.2).1 ![1, 0, 0] ![0, 1, 0]
    · intro h
      have h2 := congrFun h 2
      simp [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
      norm_num at h2
  -- 3. K₃ APPNP
  · intro wK3 h₀
    have hw_nn : ∀ i j : Fin 3, 0 ≤ wK3 i j := fun i j => by by_cases hij : i = j <;> simp [wK3, hij]
    have hE0 : dirichletEnergy wK3 h₀ = 6 := by
      unfold dirichletEnergy wK3 h₀; simp [Fin.sum_univ_three]; norm_num
    refine ⟨hE0, ?_, ?_⟩
    · intro t ht
      have hK := (h2.2.1 (by norm_num) wK3 hw_nn (1 / 2) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) h₀).2.1 t
      rw [hK, hE0]
      have hz : ((1 - (1 / 2 : ℝ)) * (1 - 1)) ^ t = 0 := by
        simp [zero_pow (by omega : t ≠ 0)]
      rw [hz]; norm_num
    · intro t
      have hK := (h2.2.1 (by norm_num) wK3 hw_nn (1 / 2) (1 / 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) h₀).2.1 t
      rw [hK, hE0]
      have hnn : 0 ≤ ((1 - (1 / 2 : ℝ)) * (1 - 1 / 2)) ^ t := pow_nonneg (by norm_num) t
      nlinarith
  -- 4. 2-WL separation
  · have hc6_01 : adjC6 0 1 = 1 := by simp [adjC6]
    have h2k3_01 : adj2K3 0 1 = 1 := by simp [adj2K3]
    exact ⟨hc6_01, h2k3_01, h2.2.2.2.1 0 1 hc6_01, h2.2.2.2.2.1 0 1 h2k3_01,
           h2.2.2.2.2.2.1, h2.2.2.2.2.2.2⟩
  -- 5. Symmetric CLIP
  · intro u v ΔI ΔT
    have hc := h3.1 u v ΔI ΔT 25
      (fun j => by fin_cases j <;> simp [ΔI, v, dotProduct, Fin.sum_univ_four])
      (fun i => by fin_cases i <;> simp [ΔT, u, dotProduct, Fin.sum_univ_four])
      (by simp [ΔI, ΔT, dotProduct, Fin.sum_univ_four]; norm_num)
    exact ⟨hc.1, hc.2.2.2⟩
  -- 6. Orthogonal Procrustes
  · intro S A
    have hJ2 : J2ᵀ * J2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, J2]
    have hSherm : S.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S]
    have hSspd : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < dotProduct x (S *ᵥ x) := by
      intro x hx
      have hval : dotProduct x (S *ᵥ x) = 3 * (x 0) ^ 2 + (x 1) ^ 2 := by
        simp [S, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
      rw [hval]
      by_contra hnp
      push_neg at hnp
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i => by fin_cases i <;> assumption)
    have hSpsd : ∀ x : Fin 2 → ℝ, 0 ≤ dotProduct x (S *ᵥ x) := fun x => by
      by_cases hx : x = 0
      · simp [hx]
      · exact (hSspd x hx).le
    have htrS : Matrix.trace S = 4 := by
      simp [S, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := (h3.2 J2 S hJ2 hSherm hSpsd J2 hJ2).2.1
      rwa [htrS] at this
    · simp [A, S, J2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [A, S, J2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    · intro Q hQ
      have hp := h3.2 J2 S hJ2 hSherm hSpsd Q hQ
      rw [htrS] at hp
      exact ⟨hp.1, hp.2.2 hSspd⟩

end TheoryLab.NNSubRiemannian.A41
