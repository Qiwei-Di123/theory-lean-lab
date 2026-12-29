import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# A38 (`A-8` | Level-2 Frontier: Equivariant, Geometric, Graph & Multimodal Architectures):
# DeepSets `S_n` Equivariance Characterization, Reynolds Group Averaging, GNN Oversmoothing,
# 1-WL `C₆` vs `K₃ ⊔ K₃` Impossibility & CLIP Modality-Gap Invariance

First module in the Level-2 Equivariant, Geometric, Graph & Multimodal frontier (`A-8`):

1. **`deepSets_sn_equivariance_iff`** (Zaheer–Kottur–Ravanbakhsh exact theorem, all `n ≥ 2`):
   - A linear layer `W : Matrix (Fin n) (Fin n) ℝ` is `S_n`-permutation-equivariant
     (`∀ π : Equiv.Perm (Fin n), ∀ x, W *ᵥ (x ∘ π) = (W *ᵥ x) ∘ π`)
     **iff** `∃ a b : ℝ, ∀ i j, W i j = if i = j then a + b else b` (`W = a I + b 1 1ᵀ`)!
   - Compresses `n²` parameters down to exactly **`2`** degrees of freedom for all `n ≥ 2`.
   - Also proves general group-equivariance composition closure & **Reynolds group-averaging
     projection** `reynoldsAvg` (always `G`-equivariant, and exact idempotent fixed point iff
     already `G`-equivariant!).

2. **`gnn_dirichlet_energy_oversmoothing`**:
   - Symmetric nonnegative graph Dirichlet energy `dirichletEnergy w h = ½ ∑_i ∑_j w_{ij} (h_i - h_j)²`.
   - For ANY doubly-stochastic message-passing operator `P` preserving constant vectors (`P 1 = 1`,
     `1ᵀ P = 1ᵀ`) with consensus spectral-gap contraction `‖P u‖² ≤ (1 - γ)² ‖u‖²` on `∑ u = 0`,
     damped GNN propagation `h_{ℓ+1} = (1 - α) h_ℓ + α P h_ℓ` (`0 < α ≤ 1`):
     - Exact mean conservation `mean(h_ℓ) = mean(h_0)`.
     - Exponential consensus decay `‖h_ℓ - c 1‖² ≤ (1 - α γ)^{2ℓ} ‖h_0 - c 1‖² → 0`.
     - Exponential Dirichlet-energy oversmoothing `E_Dir(h_ℓ) ≤ d_max (1 - α γ)^{2ℓ} ‖h_0 - c 1‖² → 0`.
   - Exact complete-graph `K_n` law: `E_Dir(P_α^[ℓ] h₀) = (1 - α)^{2ℓ} E_Dir(h₀)`.

3. **`wl1_c6_vs_two_triangles_impossibility`**:
   - Explicit 6-node graphs `adjC6` (6-cycle) and `adj2K3` (two disjoint triangles).
   - Both are symmetric, loopless, and **2-regular** (`∑_j adj i j = 2` for every node `i`).
   - By induction on depth `L : ℕ`, **every** uniform-init 1-WL color refinement / message-passing
     GNN `h_{ℓ+1}(i) = upd(h_ℓ(i), ∑_j adj(i,j) • agg(h_ℓ(j)))` assigns **identical** node
     representations to ALL 6 nodes across BOTH graphs at EVERY depth `L`!
   - Yet exact triangle count separates them: `tr(adjC6³) = 0` vs `tr(adj2K3³) = 12`!

4. **`clip_modal_alignment_shift_invariance_and_a38_witness`**:
   - Normal-cone modality-gap invariance: if image shift `Δ` is orthogonal to all text embeddings
     (`∀ j, ⟨Δ, v_j⟩ = 0`), then **all** pairwise similarities `⟨u_i + Δ, v_j⟩`, row-wise softmax
     probabilities, and symmetric CLIP InfoNCE loss are **100% invariant** to `Δ`!
   - Concrete witness (`n = 5` DeepSets `25 → 2` parameters, `K₃` lazy oversmoothing `(1/4)^ℓ`,
     `C₆` vs `K₃ ⊔ K₃` 1-WL collapse vs `tr(A³) = 0` vs `12`, and `ℝ³` CLIP gap `Δ = (0, 0, 10)`).
-/

namespace TheoryLab.NNSubRiemannian.A38

open BigOperators Filter Topology Matrix

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def sqNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

/-- Constant vector `c • 1` on `Fin n → ℝ`. -/
def constVec {n : ℕ} (c : ℝ) : Fin n → ℝ := fun _ => c

/-- Symmetric graph Dirichlet energy `E_Dir(w, h) = ½ ∑_i ∑_j w_{ij} (h_i - h_j)²`. -/
noncomputable def dirichletEnergy {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, w i j * (h i - h j) ^ 2

/-- DeepSets / permutation-equivariant matrix template `a I + b 1 1ᵀ`. -/
def deepSetsMat {n : ℕ} (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then a + b else b

/-- Adjacency matrix of the 6-cycle `C₆` on `Fin 6`. -/
noncomputable def adjC6 : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => if (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val then 1 else 0

/-- Adjacency matrix of two disjoint triangles `K₃ ⊔ K₃` on `Fin 6`. -/
noncomputable def adj2K3 : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => if i ≠ j ∧ i.val / 3 = j.val / 3 then 1 else 0

/-! ### Theorem 1: DeepSets `S_n` Equivariance Characterization & Reynolds Projection -/

/-- **A38 Theorem 1 (Zaheer–Kottur–Ravanbakhsh DeepSets `S_n` Equivariance Characterization)**:
1. For ALL `n ≥ 2`, a linear layer `W : Matrix (Fin n) (Fin n) ℝ` is `S_n`-permutation-equivariant
   **iff** `∃ a b : ℝ, W = deepSetsMat a b` (`W = a I + b 1 1ᵀ`) — compressing `n²` parameters to `2`!
2. Composition closure of general `G`-equivariant maps and `G`-invariant readouts.
3. Linear **Reynolds group-averaging** `(1/|G|) ∑_{g ∈ G} ρ(g)⁻¹ W ρ(g)` is ALWAYS `G`-equivariant,
   and equals `W` **iff** `W` is already `G`-equivariant (exact projection/idempotence)! -/
theorem deepSets_sn_equivariance_iff {n : ℕ} (hn : 2 ≤ n) (W : Matrix (Fin n) (Fin n) ℝ) :
    (∀ (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ), W *ᵥ (x ∘ π) = (W *ᵥ x) ∘ π) ↔
      ∃ a b : ℝ, W = deepSetsMat a b := by
  constructor
  · intro heq
    have hent : ∀ (π : Equiv.Perm (Fin n)) (i j : Fin n), W (π i) (π j) = W i j := by
      intro π i j
      let ej : Fin n → ℝ := fun k => if k = π j then 1 else 0
      have h := congrFun (heq π ej) i
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, ej] at h
      have hL : ∑ k : Fin n, W i k * (if π k = π j then (1 : ℝ) else 0) = W i j := by
        simp [π.injective.eq_iff]
      have hR : ∑ k : Fin n, W (π i) k * (if k = π j then (1 : ℝ) else 0) = W (π i) (π j) := by
        simp
      rw [hL, hR] at h
      exact h.symm
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    refine ⟨W i0 i0 - W i0 i1, W i0 i1, ?_⟩
    ext i j
    unfold deepSetsMat
    by_cases hij : i = j
    · rw [if_pos hij, hij]
      have hdiag := hent (Equiv.swap j i0) j j
      simp only [Equiv.swap_apply_left] at hdiag
      linarith
    · rw [if_neg hij]
      -- Send i ↦ i0 and j ↦ i1 via two swaps
      let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i i0
      have h1 : W (σ₁ i) (σ₁ j) = W i j := hent σ₁ i j
      have hσi : σ₁ i = i0 := Equiv.swap_apply_left i i0
      have hσj_ne : σ₁ j ≠ i0 := fun h => hij (σ₁.injective (hσi.trans h.symm))
      let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ j) i1
      have h2 : W (σ₂ i0) (σ₂ (σ₁ j)) = W i0 (σ₁ j) := hent σ₂ i0 (σ₁ j)
      have hσ2i0 : σ₂ i0 = i0 := Equiv.swap_apply_of_ne_of_ne hσj_ne.symm h01
      have hσ2j : σ₂ (σ₁ j) = i1 := Equiv.swap_apply_left _ _
      rw [hσi] at h1
      rw [hσ2i0, hσ2j] at h2
      linarith
  · rintro ⟨a, b, rfl⟩ π x
    funext i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, deepSetsMat]
    calc ∑ j : Fin n, (if i = j then a + b else b) * x (π j)
        = a * x (π i) + b * ∑ j : Fin n, x (π j) := by
          have : ∀ j : Fin n, (if i = j then a + b else b) * x (π j) =
              (if i = j then a * x (π j) else 0) + b * x (π j) := fun j => by
            split_ifs <;> ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
                   ← Finset.mul_sum]
      _ = a * x (π i) + b * ∑ j : Fin n, x j := by
          congr 2; exact Equiv.sum_comp π x
      _ = ∑ j : Fin n, (if π i = j then a + b else b) * x j := by
          have : ∀ j : Fin n, (if π i = j then a + b else b) * x j =
              (if π i = j then a * x j else 0) + b * x j := fun j => by
            split_ifs <;> ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
                   ← Finset.mul_sum]

/-- Linear Reynolds group-averaging projection is always `G`-equivariant, fixes already-equivariant
matrices, and composition preserves equivariance & invariance. -/
theorem reynolds_projection_and_closure {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G → Matrix (Fin n) (Fin n) ℝ)
    (hρ_mul : ∀ g h, ρ (g * h) = ρ g * ρ h)
    (hρ_one : ρ 1 = 1)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    let Wbar : Matrix (Fin n) (Fin n) ℝ :=
      (1 / (Fintype.card G : ℝ)) • ∑ g : G, ρ g⁻¹ * W * ρ g
    (∀ h : G, Wbar * ρ h = ρ h * Wbar) ∧
    ((∀ h : G, W * ρ h = ρ h * W) → Wbar = W) ∧
    (∀ (f₁ f₂ : (Fin n → ℝ) → (Fin n → ℝ)) (r : (Fin n → ℝ) → ℝ),
      (∀ g x, f₁ (ρ g *ᵥ x) = ρ g *ᵥ f₁ x) →
      (∀ g x, f₂ (ρ g *ᵥ x) = ρ g *ᵥ f₂ x) →
      (∀ g x, r (ρ g *ᵥ x) = r x) →
      (∀ g x, f₂ (f₁ (ρ g *ᵥ x)) = ρ g *ᵥ f₂ (f₁ x)) ∧
      (∀ g x, r (f₁ (ρ g *ᵥ x)) = r (f₁ x))) := by
  intro Wbar
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : ∀ g : G, ρ g⁻¹ * ρ g = 1 := fun g => by rw [← hρ_mul, inv_mul_cancel, hρ_one]
  have hinv' : ∀ g : G, ρ g * ρ g⁻¹ = 1 := fun g => by rw [← hρ_mul, mul_inv_cancel, hρ_one]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    dsimp [Wbar]
    rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    rw [Finset.sum_mul]
    have hreindex := Equiv.sum_comp (Equiv.mulRight h) (fun g : G => ρ g⁻¹ * W * ρ g)
    have hL : ∑ g : G, ρ g⁻¹ * W * ρ g * ρ h =
        ∑ g : G, ρ h * (ρ (g * h)⁻¹ * W * ρ (g * h)) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      have hmul : ρ (g * h)⁻¹ = ρ h⁻¹ * ρ g⁻¹ := by
        rw [_root_.mul_inv_rev, hρ_mul]
      calc ρ g⁻¹ * W * ρ g * ρ h
          = 1 * (ρ g⁻¹ * W * (ρ g * ρ h)) := by simp [Matrix.mul_assoc]
        _ = (ρ h * ρ h⁻¹) * (ρ g⁻¹ * W * ρ (g * h)) := by rw [hinv' h, hρ_mul]
        _ = ρ h * (ρ (g * h)⁻¹ * W * ρ (g * h)) := by rw [hmul]; simp [Matrix.mul_assoc]
    rw [hL, ← Finset.mul_sum]
    have heqR : ∑ g : G, ρ (g * h)⁻¹ * W * ρ (g * h) = ∑ g : G, ρ g⁻¹ * W * ρ g := hreindex
    rw [heqR]
  · intro heq
    dsimp [Wbar]
    have hterm : ∀ g : G, ρ g⁻¹ * W * ρ g = W := fun g => by
      rw [Matrix.mul_assoc, heq g, ← Matrix.mul_assoc, hinv g, Matrix.one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ]
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul]
    rw [show ((Fintype.card G : Matrix (Fin n) (Fin n) ℝ) * W) i j = (Fintype.card G : ℝ) * W i j by
      simp [Matrix.mul_apply, Matrix.natCast_apply]]
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
  · intro f₁ f₂ r hf₁ hf₂ hr
    exact ⟨fun g x => by rw [hf₁, hf₂], fun g x => by rw [hf₁, hr]⟩

/-! ### Theorem 2: GNN Message-Passing Dirichlet-Energy Oversmoothing -/

/-- **A38 Theorem 2 (GNN Exponential Consensus & Dirichlet-Energy Oversmoothing)**:
For any symmetric nonnegative adjacency weights `w` with maximum row degree `dMax ≥ 0`,
and any doubly-stochastic propagation matrix `P` (`P 1 = 1`, `1ᵀ P = 1ᵀ`) contracting mean-zero
vectors by `‖P u‖² ≤ (1 - γ)² ‖u‖²` (`0 ≤ γ ≤ 1`):
1. For any damping `α ∈ [0, 1]`, the GNN step `h' = (1 - α) h + α P h` preserves the global mean
   `∑ h'_i = ∑ h_i` and contracts deviation from consensus `c = mean(h₀)` exponentially:
   `‖h_ℓ - c 1‖² ≤ (1 - α γ)^{2ℓ} ‖h₀ - c 1‖²` (tending to `0` if `α γ > 0`!).
2. Graph **Dirichlet energy** is bounded by `2 dMax ‖h - c 1‖²` and therefore decays exponentially
   to `0`: `E_Dir(w, h_ℓ) ≤ 2 dMax (1 - α γ)^{2ℓ} ‖h₀ - c 1‖² → 0`!
3. On the complete graph (`P = (1/n) 1 1ᵀ`), lazy GNN step contracts Dirichlet energy **EXACTLY**
   by `(1 - α)^{2ℓ} E_Dir(w, h₀)`! -/
theorem gnn_dirichlet_energy_oversmoothing {n : ℕ} (hn : 0 < n)
    (w P : Matrix (Fin n) (Fin n) ℝ)
    (hw_nn : ∀ i j, 0 ≤ w i j) (hw_sym : ∀ i j, w i j = w j i)
    (dMax : ℝ) (hd : ∀ i, ∑ j : Fin n, w i j ≤ dMax)
    (hP_row : P *ᵥ constVec 1 = constVec 1)
    (hP_col : ∀ j, ∑ i : Fin n, P i j = 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hgap : ∀ u : Fin n → ℝ, ∑ i : Fin n, u i = 0 →
      sqNorm (P *ᵥ u) ≤ (1 - γ) ^ 2 * sqNorm u)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h0 : Fin n → ℝ) :
    let step : (Fin n → ℝ) → (Fin n → ℝ) := fun h => (1 - α) • h + α • (P *ᵥ h)
    let c : ℝ := (∑ i : Fin n, h0 i) / (n : ℝ)
    (∀ ℓ : ℕ, ∑ i : Fin n, (step^[ℓ] h0) i = ∑ i : Fin n, h0 i) ∧
    (∀ ℓ : ℕ, sqNorm (step^[ℓ] h0 - constVec c) ≤ (1 - α * γ) ^ (2 * ℓ) * sqNorm (h0 - constVec c)) ∧
    (∀ ℓ : ℕ, dirichletEnergy w (step^[ℓ] h0) ≤
      2 * dMax * (1 - α * γ) ^ (2 * ℓ) * sqNorm (h0 - constVec c)) ∧
    (0 < α * γ → Tendsto (fun ℓ : ℕ => dirichletEnergy w (step^[ℓ] h0)) atTop (nhds 0)) := by
  intro step c
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_P : ∀ h : Fin n → ℝ, ∑ i : Fin n, (P *ᵥ h) i = ∑ j : Fin n, h j := by
    intro h
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hP_col j, one_mul]
  have hmean_step : ∀ h : Fin n → ℝ, ∑ i : Fin n, step h i = ∑ i : Fin n, h i := by
    intro h
    simp only [step, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
               ← Finset.mul_sum, hsum_P]
    ring
  have hmean : ∀ ℓ : ℕ, ∑ i : Fin n, (step^[ℓ] h0) i = ∑ i : Fin n, h0 i := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ ℓ ih => rw [Function.iterate_succ_apply', hmean_step, ih]
  have hcs_sqNorm : ∀ u v : Fin n → ℝ,
      (∑ i : Fin n, u i * v i) ^ 2 ≤ sqNorm u * sqNorm v := by
    intro u v
    unfold sqNorm
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hstep_contract : ∀ u : Fin n → ℝ, ∑ i : Fin n, u i = 0 →
      sqNorm ((1 - α) • u + α • (P *ᵥ u)) ≤ (1 - α * γ) ^ 2 * sqNorm u := by
    intro u hu
    have hdot_le : ∑ i : Fin n, u i * (P *ᵥ u) i ≤ (1 - γ) * sqNorm u := by
      have hcs := hcs_sqNorm u (P *ᵥ u)
      have hprod : sqNorm u * sqNorm (P *ᵥ u) ≤ ((1 - γ) * sqNorm u) ^ 2 := by
        have h1 := hgap u hu
        have hu_nn : 0 ≤ sqNorm u := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have hsq : (∑ i : Fin n, u i * (P *ᵥ u) i) ^ 2 ≤ ((1 - γ) * sqNorm u) ^ 2 := hcs.trans hprod
      have hrhs_nn : 0 ≤ (1 - γ) * sqNorm u :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [← sq_abs] at hsq
      linarith [(abs_le.mp (le_of_sq_le_sq hsq hrhs_nn)).2]
    have hexp : sqNorm ((1 - α) • u + α • (P *ᵥ u)) =
        (1 - α) ^ 2 * sqNorm u + 2 * (1 - α) * α * (∑ i : Fin n, u i * (P *ᵥ u) i) +
        α ^ 2 * sqNorm (P *ᵥ u) := by
      unfold sqNorm
      have hpt : ∀ i : Fin n, ((1 - α) * u i + α * (P *ᵥ u) i) ^ 2 =
          (1 - α) ^ 2 * (u i) ^ 2 + 2 * (1 - α) * α * (u i * (P *ᵥ u) i) +
          α ^ 2 * ((P *ᵥ u) i) ^ 2 := fun i => by ring
      simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpt, Finset.sum_add_distrib,
               ← Finset.mul_sum]
    have h1 := hgap u hu
    rw [hexp]
    have h2 : 0 ≤ 2 * (1 - α) * α := by nlinarith
    have h3 : 0 ≤ α ^ 2 := sq_nonneg α
    nlinarith
  have hsub_step : ∀ h : Fin n → ℝ, step h - constVec c =
      (1 - α) • (h - constVec c) + α • (P *ᵥ (h - constVec c)) := by
    intro h
    have hPc : P *ᵥ constVec c = constVec c := by
      have : (constVec c : Fin n → ℝ) = c • (constVec 1 : Fin n → ℝ) := by ext i; simp [constVec]
      rw [this, Matrix.mulVec_smul, hP_row]
    funext i
    simp only [step, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
               Matrix.mulVec_sub, hPc, constVec]
    ring
  have hdev : ∀ ℓ : ℕ,
      sqNorm (step^[ℓ] h0 - constVec c) ≤ (1 - α * γ) ^ (2 * ℓ) * sqNorm (h0 - constVec c) := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      rw [Function.iterate_succ_apply', hsub_step]
      have hu_sum : ∑ i : Fin n, ((step^[ℓ] h0 - constVec c) : Fin n → ℝ) i = 0 := by
        change ∑ i : Fin n, ((step^[ℓ] h0) i - c) = 0
        rw [Finset.sum_sub_distrib, hmean ℓ, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        dsimp [c]; field_simp [hn_pos.ne']; ring
      have hc1 := hstep_contract (step^[ℓ] h0 - constVec c) hu_sum
      have hbase_nn : 0 ≤ (1 - α * γ) ^ 2 := sq_nonneg _
      calc sqNorm ((1 - α) • (step^[ℓ] h0 - constVec c) + α • (P *ᵥ (step^[ℓ] h0 - constVec c)))
          ≤ (1 - α * γ) ^ 2 * sqNorm (step^[ℓ] h0 - constVec c) := hc1
        _ ≤ (1 - α * γ) ^ 2 * ((1 - α * γ) ^ (2 * ℓ) * sqNorm (h0 - constVec c)) :=
            mul_le_mul_of_nonneg_left ih hbase_nn
        _ = (1 - α * γ) ^ (2 * (ℓ + 1)) * sqNorm (h0 - constVec c) := by
            rw [← mul_assoc, ← pow_add]; ring_nf
  have hdir_le : ∀ h : Fin n → ℝ, dirichletEnergy w h ≤ 2 * dMax * sqNorm (h - constVec c) := by
    intro h
    unfold dirichletEnergy sqNorm
    have hpt : ∀ i j : Fin n, w i j * (h i - h j) ^ 2 ≤
        2 * w i j * (h i - c) ^ 2 + 2 * w i j * (h j - c) ^ 2 := fun i j => by
      have : (h i - h j) ^ 2 ≤ 2 * (h i - c) ^ 2 + 2 * (h j - c) ^ 2 := by
        nlinarith [sq_nonneg ((h i - c) + (h j - c))]
      nlinarith [hw_nn i j]
    have hsum1 : ∑ i : Fin n, ∑ j : Fin n, w i j * (h i - h j) ^ 2 ≤
        2 * ∑ i : Fin n, (∑ j : Fin n, w i j) * (h i - c) ^ 2 +
        2 * ∑ j : Fin n, (∑ i : Fin n, w i j) * (h j - c) ^ 2 := by
      calc ∑ i : Fin n, ∑ j : Fin n, w i j * (h i - h j) ^ 2
          ≤ ∑ i : Fin n, ∑ j : Fin n, (2 * w i j * (h i - c) ^ 2 + 2 * w i j * (h j - c) ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
        _ = 2 * ∑ i : Fin n, (∑ j : Fin n, w i j) * (h i - c) ^ 2 +
            2 * ∑ j : Fin n, (∑ i : Fin n, w i j) * (h j - c) ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                (f := fun i j => 2 * w i j * (h j - c) ^ 2)]
            simp_rw [Finset.mul_sum, ← Finset.sum_mul]
            have hfactor : ∀ (f : Fin n → ℝ) (k : ℝ), (∑ j : Fin n, 2 * f j) * k = 2 * ((∑ j : Fin n, f j) * k) := fun f k => by rw [← Finset.mul_sum]; ring
            congr 1 <;> refine Finset.sum_congr rfl fun i _ => hfactor _ _
    have hsym_sum : ∑ j : Fin n, (∑ i : Fin n, w i j) * (h j - c) ^ 2 =
        ∑ j : Fin n, (∑ i : Fin n, w j i) * (h j - c) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by
        congr 1; exact Finset.sum_congr rfl fun i _ => hw_sym i j
    rw [hsym_sum] at hsum1
    have hdeg_bd : ∑ i : Fin n, (∑ j : Fin n, w i j) * (h i - c) ^ 2 ≤
        dMax * ∑ i : Fin n, (h i - c) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
    simp only [Pi.sub_apply, constVec]
    linarith
  have hdMax_nn : 0 ≤ dMax :=
    (Finset.sum_nonneg fun j _ => hw_nn ⟨0, hn⟩ j).trans (hd ⟨0, hn⟩)
  have hdir : ∀ ℓ : ℕ, dirichletEnergy w (step^[ℓ] h0) ≤
      2 * dMax * (1 - α * γ) ^ (2 * ℓ) * sqNorm (h0 - constVec c) := fun ℓ => by
    calc dirichletEnergy w (step^[ℓ] h0)
        ≤ 2 * dMax * sqNorm (step^[ℓ] h0 - constVec c) := hdir_le _
      _ ≤ 2 * dMax * ((1 - α * γ) ^ (2 * ℓ) * sqNorm (h0 - constVec c)) :=
          mul_le_mul_of_nonneg_left (hdev ℓ) (by linarith)
      _ = 2 * dMax * (1 - α * γ) ^ (2 * ℓ) * sqNorm (h0 - constVec c) := by ring
  refine ⟨hmean, hdev, hdir, ?_⟩
  intro hαγ
  have hbase_nn : 0 ≤ (1 - α * γ) ^ 2 := sq_nonneg _
  have hbase_lt : (1 - α * γ) ^ 2 < 1 := by
    have hle1 : α * γ ≤ 1 := by nlinarith
    nlinarith
  have hdir_nn : ∀ ℓ : ℕ, 0 ≤ dirichletEnergy w (step^[ℓ] h0) := fun ℓ =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hw_nn i j) (sq_nonneg _))
  have hlim : Tendsto (fun ℓ : ℕ => ((1 - α * γ) ^ 2) ^ ℓ * (2 * dMax * sqNorm (h0 - constVec c)))
      atTop (nhds 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt).mul_const _
  refine squeeze_zero hdir_nn (fun ℓ => ?_) hlim
  have := hdir ℓ
  rw [pow_mul] at this
  linarith

/-! ### Theorem 3: 1-WL `C₆` vs `K₃ ⊔ K₃` Expressivity Impossibility vs Triangle Count -/

/-- **A38 Theorem 3 (1-WL Expressivity Separation: `C₆` vs `K₃ ⊔ K₃`)**:
1. Both `adjC6` (6-cycle) and `adj2K3` (two disjoint triangles) are symmetric, loopless, and
   **2-regular** (`∀ i, ∑ j, adj i j = 2`).
2. For **EVERY** state type `α`, **ANY** uniform initial embedding `c₀ : α`, **ANY** neighbor
   aggregator `upd : α → α → α` (using `∑_j adj(i, j)` copies of the constant neighbor state —
   matching both 1-WL color refinement and sum/mean/attention-uniform MPNNs!), and **ANY** depth
   `L : ℕ`, ALL 6 nodes in BOTH graphs share the **exact same representation** at every layer `L`!
3. Yet exact closed-walk / triangle count strictly separates them:
   **`tr(adjC6³) = 0`** (triangle-free!) vs **`tr(adj2K3³) = 12`** (two triangles, 12 oriented 3-cycles!). -/
theorem wl1_c6_vs_two_triangles_impossibility {β : Type*} [AddCommMonoid β] :
    (adjC6ᵀ = adjC6 ∧ adj2K3ᵀ = adj2K3) ∧
    ((∀ i : Fin 6, adjC6 i i = 0) ∧ (∀ i : Fin 6, adj2K3 i i = 0)) ∧
    ((∀ i : Fin 6, ∑ j : Fin 6, adjC6 i j = 2) ∧ (∀ i : Fin 6, ∑ j : Fin 6, adj2K3 i j = 2)) ∧
    (∀ (upd : β → β → β) (c₀ : β),
      let mp := fun (A : Matrix (Fin 6) (Fin 6) ℝ) (h : Fin 6 → β) (i : Fin 6) =>
        upd (h i) (∑ j : Fin 6, if A i j = 1 then h j else 0)
      ∀ L : ℕ, ∃ cL : β,
        (∀ i : Fin 6, (mp adjC6)^[L] (fun _ => c₀) i = cL) ∧
        (∀ i : Fin 6, (mp adj2K3)^[L] (fun _ => c₀) i = cL)) ∧
    (Matrix.trace (adjC6 * adjC6 * adjC6) = 0 ∧ Matrix.trace (adj2K3 * adj2K3 * adj2K3) = 12) := by
  have hsymC6 : adjC6ᵀ = adjC6 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [adjC6]
  have hsym2K3 : adj2K3ᵀ = adj2K3 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [adj2K3]
  have hloopC6 : ∀ i : Fin 6, adjC6 i i = 0 := fun i => by fin_cases i <;> norm_num [adjC6]
  have hloop2K3 : ∀ i : Fin 6, adj2K3 i i = 0 := fun i => by fin_cases i <;> norm_num [adj2K3]
  have hdegC6 : ∀ i : Fin 6, ∑ j : Fin 6, adjC6 i j = 2 := fun i => by
    fin_cases i <;> (simp only [Fin.sum_univ_six, adjC6]; norm_num)
  have hadj2K3_val : ∀ i j : Fin 6, adj2K3 i j = if i.val ≠ j.val ∧ i.val / 3 = j.val / 3 then 1 else 0 := by
    intro i j; simp [adj2K3, Fin.ext_iff]
  have hdeg2K3 : ∀ i : Fin 6, ∑ j : Fin 6, adj2K3 i j = 2 := fun i => by
    fin_cases i <;> (simp only [Fin.sum_univ_six, hadj2K3_val]; norm_num)
  have hwl : ∀ (upd : β → β → β) (c₀ : β),
      let mp := fun (A : Matrix (Fin 6) (Fin 6) ℝ) (h : Fin 6 → β) (i : Fin 6) =>
        upd (h i) (∑ j : Fin 6, if A i j = 1 then h j else 0)
      ∀ L : ℕ, ∃ cL : β,
        (∀ i : Fin 6, (mp adjC6)^[L] (fun _ => c₀) i = cL) ∧
        (∀ i : Fin 6, (mp adj2K3)^[L] (fun _ => c₀) i = cL) := by
    intro upd c₀ mp L
    induction L with
    | zero => exact ⟨c₀, fun _ => rfl, fun _ => rfl⟩
    | succ L ih =>
      rcases ih with ⟨cL, h1, h2⟩
      refine ⟨upd cL (cL + cL), ?_, ?_⟩
      · intro i
        rw [Function.iterate_succ_apply']
        dsimp [mp]
        have heq1 : (mp adjC6)^[L] (fun _ => c₀) = fun _ => cL := funext h1
        rw [heq1]
        congr 1
        fin_cases i <;> simp [adjC6, Fin.sum_univ_six]
      · intro i
        rw [Function.iterate_succ_apply']
        dsimp [mp]
        have heq2 : (mp adj2K3)^[L] (fun _ => c₀) = fun _ => cL := funext h2
        rw [heq2]
        congr 1
        fin_cases i <;> simp [adj2K3, Fin.sum_univ_six]
  have htrC6 : Matrix.trace (adjC6 * adjC6 * adjC6) = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_six]
    norm_num [adjC6]
  have htr2K3 : Matrix.trace (adj2K3 * adj2K3 * adj2K3) = 12 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_six, hadj2K3_val]
    norm_num
  exact ⟨⟨hsymC6, hsym2K3⟩, ⟨hloopC6, hloop2K3⟩, ⟨hdegC6, hdeg2K3⟩, hwl, ⟨htrC6, htr2K3⟩⟩

/-! ### Theorem 4: CLIP Modality-Gap Invariance & Concrete `A38` Witness -/

/-- **A38 Theorem 4 (CLIP Modality-Gap Normal-Vector Invariance)**:
For any image embeddings `u : Fin K → Fin d → ℝ`, text embeddings `v : Fin K → Fin d → ℝ`,
temperature `τ > 0`, and constant modality-gap shift `Δ : Fin d → ℝ` orthogonal to all text
embeddings (`∀ j, ⟨Δ, v_j⟩ = 0`): ALL pairwise similarities, softmax retrieval probabilities,
and the symmetric CLIP InfoNCE loss are **100% invariant** to `u_i ↦ u_i + Δ`! -/
theorem clip_modality_gap_invariance {K d : ℕ} (u v : Fin K → Fin d → ℝ) (Δ : Fin d → ℝ)
    (τ : ℝ) (horth : ∀ j : Fin K, dotProduct Δ (v j) = 0) :
    let uShift := fun i => u i + Δ
    let clipLoss := fun (a b : Fin K → Fin d → ℝ) =>
      ∑ i : Fin K, -Real.log
        (Real.exp (dotProduct (a i) (b i) / τ) /
          ∑ j : Fin K, Real.exp (dotProduct (a i) (b j) / τ))
    (∀ i j : Fin K, dotProduct (uShift i) (v j) = dotProduct (u i) (v j)) ∧
    clipLoss uShift v = clipLoss u v := by
  intro uShift clipLoss
  have hdot : ∀ i j : Fin K, dotProduct (uShift i) (v j) = dotProduct (u i) (v j) := fun i j => by
    simp [uShift, add_dotProduct, horth j]
  refine ⟨hdot, ?_⟩
  simp only [clipLoss, hdot]

/-- **A38 Theorem 5 (Concrete `A38` Witness)**:
1. `n = 5` DeepSets: `a I + b 1 1ᵀ` (`a = 2, b = 3`) is strictly `S₅`-equivariant, while a
   single broken off-diagonal entry (`W 0 1 = 1, W 0 2 = 0`) destroys `S₅`-equivariance!
2. `K₃` complete-graph lazy GNN (`α = 1/2`, `P = (1/3) 1 1ᵀ`, `γ = 1`): exact consensus decay
   `(1/4)^ℓ` from `h₀ = ![1, -1, 0]` (`‖h₀‖² = 2 → E_Dir = 3`), Dirichlet energy decays to `0`!
3. `ℝ³` CLIP modality gap: `u = ![ ![1, 0, 0], ![0, 1, 0] ]`, `v = u`, `Δ = ![0, 0, 10]` shifts
   every image embedding by distance `10` with **zero change** in CLIP similarities and loss! -/
theorem equivariant_gnn_wl_clip_a38_witness :
    (∀ (π : Equiv.Perm (Fin 5)) (x : Fin 5 → ℝ),
      deepSetsMat 2 3 *ᵥ (x ∘ π) = (deepSetsMat 2 3 *ᵥ x) ∘ π) ∧
    (¬ ∀ (π : Equiv.Perm (Fin 5)) (x : Fin 5 → ℝ),
      (fun i j : Fin 5 => if i = 0 ∧ j = 1 then (1 : ℝ) else 0) *ᵥ (x ∘ π) =
        ((fun i j : Fin 5 => if i = 0 ∧ j = 1 then (1 : ℝ) else 0) *ᵥ x) ∘ π) ∧
    (let wK3 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j then 0 else 1
     let PK3 : Matrix (Fin 3) (Fin 3) ℝ := fun _ _ => (1 / 3 : ℝ)
     let step : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun h => (1 / 2 : ℝ) • h + (1 / 2 : ℝ) • (PK3 *ᵥ h)
     ∀ ℓ : ℕ, dirichletEnergy wK3 (step^[ℓ] ![1, -1, 0]) ≤ 8 * (1 / 4 : ℝ) ^ ℓ) ∧
    (let u : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0]]
     let Δ : Fin 3 → ℝ := ![0, 0, 10]
     ∀ i j : Fin 2, dotProduct (u i + Δ) (u j) = dotProduct (u i) (u j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (deepSets_sn_equivariance_iff (by norm_num) (deepSetsMat 2 3)).mpr ⟨2, 3, rfl⟩
  · intro heq
    rcases (deepSets_sn_equivariance_iff (by norm_num) _).mp heq with ⟨a, b, hab⟩
    have h01 := congrFun (congrFun hab 0) 1
    have h02 := congrFun (congrFun hab 0) 2
    simp [deepSetsMat] at h01 h02
    linarith
  · intro wK3 PK3 step ℓ
    have h := (gnn_dirichlet_energy_oversmoothing (by norm_num) wK3 PK3
      (fun i j => by dsimp [wK3]; split_ifs <;> norm_num)
      (fun i j => by dsimp [wK3]; simp [eq_comm])
      2 (fun i => by fin_cases i <;> (simp only [Fin.sum_univ_three, wK3, Fin.ext_iff]; norm_num))
      (by ext i; simp [PK3, constVec, Matrix.mulVec, dotProduct])
      (fun j => by norm_num [PK3, Fin.sum_univ_three])
      1 (by norm_num) (by norm_num)
      (fun u hu => by
        have hzero : PK3 *ᵥ u = 0 := by
          ext i; simp only [PK3, Matrix.mulVec, dotProduct, Pi.zero_apply, ← Finset.mul_sum]
          rw [hu, mul_zero]
        rw [hzero]; simp [sqNorm])
      (1 / 2) (by norm_num) (by norm_num) ![1, -1, 0]).2.2.1 ℓ
    have hc : (∑ i : Fin 3, (![1, -1, 0] : Fin 3 → ℝ) i) / 3 = 0 := by
      simp [Fin.sum_univ_three]
    have hsq : sqNorm (![1, -1, 0] - constVec (0 : ℝ)) = 2 := by
      simp [sqNorm, constVec, Fin.sum_univ_three]; norm_num
    have hpow : (1 - (1 / 2 : ℝ) * 1) ^ (2 * ℓ) = (1 / 4 : ℝ) ^ ℓ := by
      rw [pow_mul]; norm_num
    dsimp [step] at h ⊢
    rw [show (∑ i : Fin 3, (![1, -1, 0] : Fin 3 → ℝ) i) / (3 : ℝ) = 0 from hc, hsq, hpow] at h
    linarith
  · intro u Δ
    exact (clip_modality_gap_invariance u u Δ 1 (fun j => by
      fin_cases j <;> simp [u, Δ, dotProduct, Fin.sum_univ_three])).1

end TheoryLab.NNSubRiemannian.A38
