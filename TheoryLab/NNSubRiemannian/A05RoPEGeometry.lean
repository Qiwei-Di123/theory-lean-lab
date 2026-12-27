import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import TheoryLab.NNSubRiemannian.A01SoftmaxGeometry

/-!
# A05 (Pillar 4.5): Rotary Position Embedding (RoPE) Geometry, QK-Norm Lock & Conformal Symmetry Breaking

Formalizes Conjecture **A05** advancing Pillar 4 (`FRAMEWORK.md` — modern Transformer attention):

1. **`SO(2)^F` Relative-Position Gauge Symmetry & QK-Norm Compatibility**:
   - Exact group action `ropeRot (α + β) = ropeRot α ∘ ropeRot β`, norm preservation, and
     relative-position invariance `⟨R(m θ) q, R(n θ) k⟩ = ⟨q, R((n - m) θ) k⟩` for ALL `m, n ∈ ℝ`.
   - Exact Softmax attention shift invariance under `(m, n_j) ↦ (m + t, n_j + t)`.
   - Composes directly with `A01.qknorm_temperature_lock_theorem`: RoPE preserves the exact
     QK-Norm floors `p_j ≥ m`, `tr(J_p) ≥ (T - 1) m`, `H(p) ≥ (T - 1) m` uniformly across ALL
     context positions `m, n_j ∈ ℝ` (infinite-context floor invariance!).
2. **Hamiltonian Generator `J`, Harmonic Logit Curvature, Frequency Gradient & Lipschitz Bound**:
   - `sympJ (x, y) = (-y, x)` satisfies `J² = -I`, `⟨v, J v⟩ = 0`, `‖J v‖² = ‖v‖²`.
   - Exact first & second derivatives wrt offset `δ`: harmonic oscillator `s_f'' = -θ_f² s_f`.
   - Exact trainable-frequency derivative scaling linearly with distance `n - m` (explaining why
     long-context fine-tuning destabilizes high RoPE frequencies first!).
   - Exact Lipschitz phase bound `|⟨q, R(δ θ) k⟩ - ⟨q, k⟩| ≤ |δ θ| ‖q‖ ‖k‖` (via 1D MVT).
3. **Multi-Frequency RoPE Toeplitz Kernel, PSDness & Exact Dirichlet Cancellation**:
   - `ropeKernel θ δ = (1/F) ∑_f cos(δ θ_f)` satisfies `K(0) = 1`, `|K(δ)| ≤ 1`, strict peak
     uniqueness, and exact Bochner positive semidefiniteness `∑_{i,j} c_i c_j K(m_j - m_i) ≥ 0`.
   - Exact Dirichlet closed form for arithmetic frequencies `θ_f = f ω`:
     `sin(δ ω / 2) ∑_{f=0}^{F-1} cos(f δ ω) = sin(F δ ω / 2) cos((F - 1) δ ω / 2)`,
     implying `O(1/F)` recency interference decay `|K(δ)| ≤ (F |sin(δ ω / 2)|)⁻¹`.
4. **Anisotropic `W_Qᵀ W_K` Conformal Symmetry Breaking (`[J, M] = 0 ↔ M = a I - b J`)**:
   - Exact Lie/rotation commutator characterization: `M` commutes with `SO(2)` iff `J M = M J` iff
     `m₀₀ = m₁₁ ∧ m₀₁ = -m₁₀` (2D conformal / complex-linear subalgebra).
   - Exact Fourier-mode decomposition of `qᵀ R(m θ)ᵀ M R(n θ) k` into shift-invariant `(n - m)`
     mode + shift-breaking **`(m + n)` second-harmonic mode**!
   - Full `iff`: bilinear RoPE score (`θ ≠ 0`) is shift-invariant for all `m, n, t, q, k` iff
     `M` is conformal (`m₀₀ = m₁₁ ∧ m₀₁ = -m₁₀`).
5. **Concrete Witnesses (`rope_a05_witnesses`)**:
   - `F = 4, ω = π/2, δ = 1`: exact zero Dirichlet cancellation `ropeKernel = 0`;
   - Anisotropic `M = diag(2, 1)`: `(0, 0) → 2` vs shifted `(1, 1) → 1 ≠ 2`;
   - Uniform-in-position QK-Norm + RoPE floor `(1 + exp 2)⁻¹` for ALL `m, n₀, n₁ ∈ ℝ`.
-/

open scoped BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Definitions: 2D RoPE Rotation, Generator `J`, Inner Products & Kernel -/

/-- Standard 2D counterclockwise rotation `R(α) (x, y) = (cos α · x - sin α · y, sin α · x + cos α · y)`. -/
noncomputable def ropeRot (α : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos α * v.1 - Real.sin α * v.2, Real.sin α * v.1 + Real.cos α * v.2)

/-- Skew-symmetric Hamiltonian generator `J (x, y) = (-y, x)`. -/
def sympJ (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

/-- 2D Euclidean inner product on `ℝ × ℝ`. -/
def pairInner (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- 2D Euclidean squared norm on `ℝ × ℝ`. -/
def pairNormSq (v : ℝ × ℝ) : ℝ := pairInner v v

/-- Multi-frequency RoPE action on `F` 2D frequency pairs at position `m`. -/
noncomputable def ropeApply_a05 {F : ℕ} (θ : Fin F → ℝ) (m : ℝ) (x : Fin F → ℝ × ℝ) :
    Fin F → ℝ × ℝ :=
  fun f => ropeRot (m * θ f) (x f)

/-- Euclidean inner product on `F` 2D frequency pairs. -/
def ropeInner_a05 {F : ℕ} (u v : Fin F → ℝ × ℝ) : ℝ :=
  ∑ f : Fin F, pairInner (u f) (v f)

/-- Squared Euclidean norm on `F` 2D frequency pairs. -/
def ropeNormSq {F : ℕ} (x : Fin F → ℝ × ℝ) : ℝ :=
  ropeInner_a05 x x

/-- Normalized multi-frequency RoPE Toeplitz kernel `K_θ(δ) = (1/F) ∑_f cos(δ θ_f)`. -/
noncomputable def ropeKernel {F : ℕ} (θ : Fin F → ℝ) (δ : ℝ) : ℝ :=
  (F : ℝ)⁻¹ * ∑ f : Fin F, Real.cos (δ * θ f)

/-- Linear action of a `2 × 2` real matrix on `ℝ × ℝ`. -/
def mat2Apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

/-- Bilinear RoPE attention score `qᵀ R(m θ)ᵀ M R(n θ) k` for a 2D head block `M = W_Qᵀ W_K`. -/
noncomputable def ropeBilinScore (M : Matrix (Fin 2) (Fin 2) ℝ) (θ m n : ℝ) (q k : ℝ × ℝ) : ℝ :=
  pairInner (ropeRot (m * θ) q) (mat2Apply M (ropeRot (n * θ) k))

/-- Isometric embedding of `Fin F → ℝ × ℝ` into `EuclideanSpace ℝ (Fin F × Fin 2)` (equivalently
`ℝ^{2F}`, indexed cleanly via `Fin (2 * F)` using `div`/`mod` or `finProdFinEquiv`). -/
def ropeToEucl {F : ℕ} (x : Fin F → ℝ × ℝ) : EuclideanSpace ℝ (Fin (2 * F)) :=
  WithLp.toLp 2 (fun idx =>
    let q : Fin F := ⟨idx.val / 2, by omega⟩
    if idx.val % 2 = 0 then (x q).1 else (x q).2)

lemma ropeToEucl_inner {F : ℕ} (u v : Fin F → ℝ × ℝ) :
    inner ℝ (ropeToEucl u) (ropeToEucl v) = ropeInner_a05 u v := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  unfold ropeInner_a05 pairInner
  let e : Fin F × Fin 2 ≃ Fin (2 * F) :=
    { toFun := fun ⟨f, b⟩ => ⟨2 * f.val + b.val, by omega⟩
      invFun := fun idx => (⟨idx.val / 2, by omega⟩, ⟨idx.val % 2, by omega⟩)
      left_inv := fun ⟨f, b⟩ =>
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun idx => by
        ext; simp; omega }
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fin.sum_univ_two]
  have h0 : (e (f, 0)).val = 2 * f.val := by simp [e]
  have h1 : (e (f, 1)).val = 2 * f.val + 1 := by simp [e]
  simp only [ropeToEucl, h0, h1]
  have hd0 : (2 * f.val) / 2 = f.val := by omega
  have hm0 : (2 * f.val) % 2 = 0 := by omega
  have hd1 : (2 * f.val + 1) / 2 = f.val := by omega
  have hm1 : (2 * f.val + 1) % 2 = 1 := by omega
  simp only [hd0, hm0, hd1, hm1, if_true, if_neg (by omega : (1 : ℕ) ≠ 0)]
  ring

lemma ropeToEucl_norm_sq {F : ℕ} (x : Fin F → ℝ × ℝ) :
    ‖ropeToEucl x‖ ^ 2 = ropeNormSq x := by
  rw [← real_inner_self_eq_norm_sq, ropeToEucl_inner]; rfl

/-! ### 2. `SO(2)^F` Relative-Position Gauge Symmetry & QK-Norm Lock -/

/-- **A05 Theorem 1 (RoPE `SO(2)^F` Group Law, Isometry, Relative-Position Invariance & QK-Norm Lock)**:
1. `ropeRot` is an `SO(2)` orthogonal group action preserving `pairNormSq`;
2. `ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ n k) = ropeInner_a05 q (ropeApply_a05 θ (n - m) k)` and is
   strictly invariant under global position shifts `(m, n) ↦ (m + t, n + t)`;
3. Softmax attention weights over RoPE scores are invariant under global shifts `(m, n_j) ↦ (m + t, n_j + t)`;
4. Composing with `A01.qknorm_temperature_lock_theorem`, RoPE preserves the exact QK-Norm floor
   `m_floor = (1 + (T - 1) exp(2 R_q R_k / τ))⁻¹` on probabilities, Jacobian trace, and entropy
   uniformly across ALL positions `m, n_j ∈ ℝ`! -/
theorem rope_group_and_relative_invariance {F : ℕ} (θ : Fin F → ℝ) :
    (∀ α β : ℝ, ∀ v : ℝ × ℝ, ropeRot (α + β) v = ropeRot α (ropeRot β v)) ∧
    (∀ α : ℝ, ∀ v : ℝ × ℝ, pairNormSq (ropeRot α v) = pairNormSq v) ∧
    (∀ (m n : ℝ) (q k : Fin F → ℝ × ℝ),
      ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ n k) =
        ropeInner_a05 q (ropeApply_a05 θ (n - m) k)) ∧
    (∀ (m n t : ℝ) (q k : Fin F → ℝ × ℝ),
      ropeInner_a05 (ropeApply_a05 θ (m + t) q) (ropeApply_a05 θ (n + t) k) =
        ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ n k)) ∧
    (∀ {T : ℕ} (m t τ : ℝ) (n : Fin T → ℝ) (q : Fin F → ℝ × ℝ) (K : Fin T → Fin F → ℝ × ℝ),
      softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ (m + t) q) (ropeApply_a05 θ (n j + t) (K j)) / τ) =
      softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ (n j) (K j)) / τ)) ∧
    (∀ {T : ℕ}, 2 ≤ T → ∀ {τ R_q R_k : ℝ}, 0 < τ → 0 ≤ R_q →
      ∀ (m : ℝ) (n : Fin T → ℝ) (q : Fin F → ℝ × ℝ) (K : Fin T → Fin F → ℝ × ℝ),
        ropeNormSq q ≤ R_q ^ 2 →
        (∀ j : Fin T, ropeNormSq (K j) ≤ R_k ^ 2) →
        0 ≤ R_k →
        let p := softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ (n j) (K j)) / τ)
        let floor := (1 + ((T : ℝ) - 1) * Real.exp (2 * R_q * R_k / τ))⁻¹
        0 < floor ∧
        (∀ j : Fin T, floor ≤ p j) ∧
        ((T : ℝ) - 1) * floor ≤ 1 - ∑ k : Fin T, p k ^ 2 ∧
        ((T : ℝ) - 1) * floor ≤ shannonEntropy p) := by
  have hgroup : ∀ α β : ℝ, ∀ v : ℝ × ℝ, ropeRot (α + β) v = ropeRot α (ropeRot β v) := by
    intro α β v
    apply Prod.ext <;> dsimp only [ropeRot] <;> rw [Real.cos_add, Real.sin_add] <;> ring
  have hnorm : ∀ α : ℝ, ∀ v : ℝ × ℝ, pairNormSq (ropeRot α v) = pairNormSq v := by
    intro α v
    unfold pairNormSq pairInner ropeRot
    have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    nlinarith
  have hpair_rel : ∀ α β : ℝ, ∀ u v : ℝ × ℝ,
      pairInner (ropeRot α u) (ropeRot β v) = pairInner u (ropeRot (β - α) v) := by
    intro α β u v
    unfold pairInner ropeRot
    rw [Real.cos_sub, Real.sin_sub]; ring
  have hrel : ∀ (m n : ℝ) (q k : Fin F → ℝ × ℝ),
      ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ n k) = ropeInner_a05 q (ropeApply_a05 θ (n - m) k) := by
    intro m n q k
    unfold ropeInner_a05 ropeApply_a05
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hpair_rel]
    congr 2; ring
  have hshift : ∀ (m n t : ℝ) (q k : Fin F → ℝ × ℝ),
      ropeInner_a05 (ropeApply_a05 θ (m + t) q) (ropeApply_a05 θ (n + t) k) =
        ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ n k) := by
    intro m n t q k
    rw [hrel, hrel]
    have : (n + t) - (m + t) = n - m := by ring
    rw [this]
  refine ⟨hgroup, hnorm, hrel, hshift, ?_, ?_⟩
  · intro T m t τ n q K
    congr 1; ext j; rw [hshift]
  · intro T hT τ R_q R_k hτ hRq m n q K hqn hKn hRk
    have hnorm_apply : ∀ (pos : ℝ) (x : Fin F → ℝ × ℝ),
        ‖ropeToEucl (ropeApply_a05 θ pos x)‖ ^ 2 = ropeNormSq x := fun pos x => by
      rw [ropeToEucl_norm_sq]
      unfold ropeNormSq ropeInner_a05 ropeApply_a05
      exact Finset.sum_congr rfl fun f _ => hnorm (pos * θ f) (x f)
    have hq_le : ‖ropeToEucl (ropeApply_a05 θ m q)‖ ≤ R_q := by
      have hsq : ‖ropeToEucl (ropeApply_a05 θ m q)‖ ^ 2 ≤ R_q ^ 2 := by
        rw [hnorm_apply]; exact hqn
      nlinarith [norm_nonneg (ropeToEucl (ropeApply_a05 θ m q)), hRq]
    have hK_le : ∀ j : Fin T, ‖ropeToEucl (ropeApply_a05 θ (n j) (K j))‖ ≤ R_k := fun j => by
      have hsq : ‖ropeToEucl (ropeApply_a05 θ (n j) (K j))‖ ^ 2 ≤ R_k ^ 2 := by
        rw [hnorm_apply]; exact hKn j
      nlinarith [norm_nonneg (ropeToEucl (ropeApply_a05 θ (n j) (K j))), hRk]
    have hlock := qknorm_temperature_lock_theorem hT
      (ropeToEucl (ropeApply_a05 θ m q))
      (fun j => ropeToEucl (ropeApply_a05 θ (n j) (K j)))
      hτ hRq hq_le hK_le
    simpa only [ropeToEucl_inner] using hlock

/-! ### 3. Generator `J`, Harmonic Logit Curvature, Frequency Gradient & Lipschitz Bound -/

/-- **A05 Theorem 2 (RoPE Calculus: Harmonic Oscillator Curvature, Distance-Weighted Frequency
Gradient & Exact Lipschitz Position Bound)**:
1. `J² = -I`, `⟨v, J v⟩ = 0`, `‖J v‖² = ‖v‖²`;
2. Along relative offset `δ`, each frequency pair obeys the exact harmonic oscillator ODE
   `s' = θ ⟨q, J R(δ θ) k⟩`, `s'' = -θ² ⟨q, R(δ θ) k⟩`;
3. Derivative wrt trainable frequency `θ_f` equals `(n - m) ⟨q, J R((n - m) θ_f) k⟩` — scaling
   linearly with relative distance `n - m`;
4. Exact Lipschitz phase bound: `|⟨q, R(α) k⟩ - ⟨q, k⟩| ≤ |α| √‖q‖² √‖k‖²`. -/
theorem rope_calculus_and_lipschitz :
    (∀ v : ℝ × ℝ, sympJ (sympJ v) = -v ∧ pairInner v (sympJ v) = 0 ∧
      pairNormSq (sympJ v) = pairNormSq v) ∧
    (∀ (θ : ℝ) (q k : ℝ × ℝ) (δ : ℝ),
      HasDerivAt (fun t : ℝ => pairInner q (ropeRot (t * θ) k))
        (θ * pairInner q (sympJ (ropeRot (δ * θ) k))) δ ∧
      HasDerivAt (fun t : ℝ => θ * pairInner q (sympJ (ropeRot (t * θ) k)))
        (-(θ ^ 2) * pairInner q (ropeRot (δ * θ) k)) δ) ∧
    (∀ (m n : ℝ) (q k : ℝ × ℝ) (θ : ℝ),
      HasDerivAt (fun ω : ℝ => pairInner (ropeRot (m * ω) q) (ropeRot (n * ω) k))
        ((n - m) * pairInner q (sympJ (ropeRot ((n - m) * θ) k))) θ) ∧
    (∀ (α : ℝ) (q k : ℝ × ℝ),
      |pairInner q (ropeRot α k) - pairInner q k| ≤
        |α| * Real.sqrt (pairNormSq q) * Real.sqrt (pairNormSq k)) := by
  have hrot_d : ∀ (a : ℝ) (q k : ℝ × ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ => pairInner q (ropeRot (s * a) k))
        (a * pairInner q (sympJ (ropeRot (t * a) k))) t := fun a q k t => by
    have hlin : HasDerivAt (fun s : ℝ => s * a) a t := by
      simpa only [one_mul] using (hasDerivAt_id t).mul_const a
    have hcos : HasDerivAt (fun s : ℝ => Real.cos (s * a)) (-Real.sin (t * a) * a) t :=
      hlin.cos
    have hsin : HasDerivAt (fun s : ℝ => Real.sin (s * a)) (Real.cos (t * a) * a) t :=
      hlin.sin
    have h1 : HasDerivAt (fun s : ℝ => q.1 * (Real.cos (s * a) * k.1 - Real.sin (s * a) * k.2))
        (q.1 * ((-Real.sin (t * a) * a) * k.1 - (Real.cos (t * a) * a) * k.2)) t :=
      ((hcos.mul_const k.1).sub (hsin.mul_const k.2)).const_mul q.1
    have h2 : HasDerivAt (fun s : ℝ => q.2 * (Real.sin (s * a) * k.1 + Real.cos (s * a) * k.2))
        (q.2 * ((Real.cos (t * a) * a) * k.1 + (-Real.sin (t * a) * a) * k.2)) t :=
      ((hsin.mul_const k.1).add (hcos.mul_const k.2)).const_mul q.2
    convert h1.add h2 using 1
    dsimp only [pairInner, sympJ, ropeRot]; ring
  have hrot_d2 : ∀ (a : ℝ) (q k : ℝ × ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ => a * pairInner q (sympJ (ropeRot (s * a) k)))
        (-(a ^ 2) * pairInner q (ropeRot (t * a) k)) t := fun a q k t => by
    have hlin : HasDerivAt (fun s : ℝ => s * a) a t := by
      simpa only [one_mul] using (hasDerivAt_id t).mul_const a
    have hcos : HasDerivAt (fun s : ℝ => Real.cos (s * a)) (-Real.sin (t * a) * a) t :=
      hlin.cos
    have hsin : HasDerivAt (fun s : ℝ => Real.sin (s * a)) (Real.cos (t * a) * a) t :=
      hlin.sin
    have h1 : HasDerivAt (fun s : ℝ => q.1 * (-(Real.sin (s * a) * k.1 + Real.cos (s * a) * k.2)))
        (q.1 * -((Real.cos (t * a) * a) * k.1 + (-Real.sin (t * a) * a) * k.2)) t :=
      (((hsin.mul_const k.1).add (hcos.mul_const k.2)).neg).const_mul q.1
    have h2 : HasDerivAt (fun s : ℝ => q.2 * (Real.cos (s * a) * k.1 - Real.sin (s * a) * k.2))
        (q.2 * ((-Real.sin (t * a) * a) * k.1 - (Real.cos (t * a) * a) * k.2)) t :=
      ((hcos.mul_const k.1).sub (hsin.mul_const k.2)).const_mul q.2
    convert (h1.add h2).const_mul a using 1
    dsimp only [pairInner, sympJ, ropeRot]; ring
  have hpair_cs : ∀ u v : ℝ × ℝ,
      |pairInner u v| ≤ Real.sqrt (pairNormSq u) * Real.sqrt (pairNormSq v) := fun u v => by
    have hsq : (pairInner u v) ^ 2 ≤ pairNormSq u * pairNormSq v := by
      dsimp only [pairNormSq, pairInner]; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
    have hu : 0 ≤ pairNormSq u := by unfold pairNormSq pairInner; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hv : 0 ≤ pairNormSq v := by unfold pairNormSq pairInner; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    rw [← Real.sqrt_mul hu, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  refine ⟨?_, fun θ q k δ => ⟨hrot_d θ q k δ, hrot_d2 θ q k δ⟩, ?_, ?_⟩
  · intro v
    refine ⟨?_, ?_, ?_⟩
    · apply Prod.ext <;> simp [sympJ]
    · unfold pairInner sympJ; ring
    · unfold pairNormSq pairInner sympJ; ring
  · intro m n q k θ
    have heq : (fun ω : ℝ => pairInner (ropeRot (m * ω) q) (ropeRot (n * ω) k)) =
        (fun ω : ℝ => pairInner q (ropeRot (ω * (n - m)) k)) := by
      ext ω
      unfold pairInner ropeRot
      rw [show ω * (n - m) = n * ω - m * ω by ring, Real.cos_sub, Real.sin_sub]
      ring
    rw [heq]
    have hd := hrot_d (n - m) q k θ
    rw [show θ * (n - m) = (n - m) * θ by ring] at hd
    exact hd
  · intro α q k
    set f : ℝ → ℝ := fun t => pairInner q (ropeRot (t * 1) k)
    set L : ℝ := Real.sqrt (pairNormSq q) * Real.sqrt (pairNormSq k)
    have hderiv_abs : ∀ t : ℝ, |1 * pairInner q (sympJ (ropeRot (t * 1) k))| ≤ L := fun t => by
      rw [one_mul]
      calc |pairInner q (sympJ (ropeRot (t * 1) k))|
          ≤ Real.sqrt (pairNormSq q) * Real.sqrt (pairNormSq (sympJ (ropeRot (t * 1) k))) :=
            hpair_cs _ _
        _ = L := by
            have h1 : pairNormSq (sympJ (ropeRot (t * 1) k)) = pairNormSq (ropeRot (t * 1) k) := by
              unfold pairNormSq pairInner sympJ; ring
            have h2 : pairNormSq (ropeRot (t * 1) k) = pairNormSq k := by
              unfold pairNormSq pairInner ropeRot
              nlinarith [Real.cos_sq_add_sin_sq (t * 1)]
            rw [h1, h2]
    have hlip : ∀ a b : ℝ, a ≤ b → |f b - f a| ≤ L * (b - a) := fun a b hab => by
      let g1 : ℝ → ℝ := fun t => f t - L * t
      let g2 : ℝ → ℝ := fun t => -f t - L * t
      have hg1_d : ∀ t : ℝ, HasDerivAt g1 (1 * pairInner q (sympJ (ropeRot (t * 1) k)) - L) t :=
        fun t => (hrot_d 1 q k t).sub (by simpa only [mul_one] using (hasDerivAt_id t).const_mul L)
      have hg2_d : ∀ t : ℝ, HasDerivAt g2 (-(1 * pairInner q (sympJ (ropeRot (t * 1) k))) - L) t :=
        fun t => (hrot_d 1 q k t).neg.sub (by simpa only [mul_one] using (hasDerivAt_id t).const_mul L)
      have h1_anti : AntitoneOn g1 (Set.Icc a b) :=
        antitoneOn_of_deriv_nonpos (convex_Icc a b)
          (fun t _ => (hg1_d t).continuousAt.continuousWithinAt)
          (fun t _ => (hg1_d t).differentiableAt.differentiableWithinAt)
          (fun t _ => by rw [(hg1_d t).deriv]; linarith [(abs_le.mp (hderiv_abs t)).2])
      have h2_anti : AntitoneOn g2 (Set.Icc a b) :=
        antitoneOn_of_deriv_nonpos (convex_Icc a b)
          (fun t _ => (hg2_d t).continuousAt.continuousWithinAt)
          (fun t _ => (hg2_d t).differentiableAt.differentiableWithinAt)
          (fun t _ => by rw [(hg2_d t).deriv]; linarith [(abs_le.mp (hderiv_abs t)).1])
      have hub := h1_anti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
      have hlb := h2_anti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
      dsimp only [g1, g2] at hub hlb
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have heq_f : pairInner q (ropeRot α k) - pairInner q k = f α - f 0 := by
      simp [f, ropeRot]
    rw [heq_f]
    by_cases hα : 0 ≤ α
    · calc |f α - f 0| ≤ L * (α - 0) := hlip 0 α hα
        _ = |α| * Real.sqrt (pairNormSq q) * Real.sqrt (pairNormSq k) := by
            rw [sub_zero, abs_of_nonneg hα]; dsimp only [L]; ring
    · push_neg at hα
      calc |f α - f 0| = |f 0 - f α| := abs_sub_comm _ _
        _ ≤ L * (0 - α) := hlip α 0 hα.le
        _ = |α| * Real.sqrt (pairNormSq q) * Real.sqrt (pairNormSq k) := by
            rw [zero_sub, abs_of_neg hα]; dsimp only [L]; ring

/-! ### 4. Multi-Frequency RoPE Toeplitz Kernel, PSDness & Exact Dirichlet Law -/

/-- **A05 Theorem 3 (RoPE Toeplitz Kernel: Peak Uniqueness, Bochner PSD & Dirichlet Decay)**:
1. `K_θ(0) = 1`, `|K_θ(δ)| ≤ 1`, `K_θ(-δ) = K_θ(δ)`, and `K_θ(δ) < 1` whenever some `cos(δ θ_f) < 1`;
2. Exact positive semidefiniteness (Bochner Gram identity): for ANY weights `c` and positions `m`,
   `∑_{i,j} c_i c_j K_θ(m_j - m_i) ≥ 0`;
3. Exact Dirichlet closed form for arithmetic frequencies `θ_f = f ω`:
   `sin(δ ω / 2) ∑_{f=0}^{F-1} cos(f δ ω) = sin(F δ ω / 2) cos((F - 1) δ ω / 2)`;
4. Exact `O(1/F)` destructive-interference bound `|K(δ)| ≤ (F |sin(δ ω / 2)|)⁻¹`. -/
theorem rope_kernel_psd_and_dirichlet {F : ℕ} (hF : 0 < F) (θ : Fin F → ℝ) :
    ropeKernel θ 0 = 1 ∧
    (∀ δ : ℝ, |ropeKernel θ δ| ≤ 1 ∧ ropeKernel θ (-δ) = ropeKernel θ δ) ∧
    (∀ δ : ℝ, (∃ f : Fin F, Real.cos (δ * θ f) < 1) → ropeKernel θ δ < 1) ∧
    (∀ {S : ℕ} (c m : Fin S → ℝ),
      0 ≤ ∑ i : Fin S, ∑ j : Fin S, c i * c j * ropeKernel θ (m j - m i)) ∧
    (∀ ω δ : ℝ,
      Real.sin (δ * ω / 2) * (∑ f : Fin F, Real.cos ((f.val : ℝ) * (δ * ω))) =
        Real.sin ((F : ℝ) * (δ * ω) / 2) * Real.cos (((F : ℝ) - 1) * (δ * ω) / 2)) ∧
    (∀ ω δ : ℝ, Real.sin (δ * ω / 2) ≠ 0 →
      |ropeKernel (fun f : Fin F => (f.val : ℝ) * ω) δ| ≤
        ((F : ℝ) * |Real.sin (δ * ω / 2)|)⁻¹) := by
  have hFpos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr hF
  have hdir : ∀ (N : ℕ) (α : ℝ),
      Real.sin (α / 2) * (∑ f : Fin N, Real.cos ((f.val : ℝ) * α)) =
        Real.sin ((N : ℝ) * α / 2) * Real.cos (((N : ℝ) - 1) * α / 2) := fun N α => by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Fin.sum_univ_castSucc, mul_add]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        have hstep : Real.sin (α / 2) * Real.cos ((N : ℝ) * α) =
            (Real.sin (((N : ℝ) + 1 / 2) * α) - Real.sin (((N : ℝ) - 1 / 2) * α)) / 2 := by
          have ha : ((N : ℝ) + 1 / 2) * α = (N : ℝ) * α + α / 2 := by ring
          have hb : ((N : ℝ) - 1 / 2) * α = (N : ℝ) * α - α / 2 := by ring
          rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
        have hprev : Real.sin ((N : ℝ) * α / 2) * Real.cos (((N : ℝ) - 1) * α / 2) =
            (Real.sin (((N : ℝ) - 1 / 2) * α) + Real.sin (α / 2)) / 2 := by
          have ha : ((N : ℝ) - 1 / 2) * α = (N : ℝ) * α / 2 + ((N : ℝ) - 1) * α / 2 := by ring
          have hb : α / 2 = (N : ℝ) * α / 2 - ((N : ℝ) - 1) * α / 2 := by ring
          rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
        have hnext : Real.sin (((N + 1 : ℕ) : ℝ) * α / 2) *
              Real.cos ((((N + 1 : ℕ) : ℝ) - 1) * α / 2) =
            (Real.sin (((N : ℝ) + 1 / 2) * α) + Real.sin (α / 2)) / 2 := by
          push_cast
          rw [show (N : ℝ) + 1 - 1 = (N : ℝ) by ring]
          have ha : ((N : ℝ) + 1 / 2) * α = ((N : ℝ) + 1) * α / 2 + (N : ℝ) * α / 2 := by ring
          have hb : α / 2 = ((N : ℝ) + 1) * α / 2 - (N : ℝ) * α / 2 := by ring
          rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
        rw [hprev, hstep, hnext]; ring
  refine ⟨?_, ?_, ?_, ?_, fun ω δ => hdir F (δ * ω), ?_⟩
  · unfold ropeKernel
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, inv_mul_cancel₀ hFpos.ne']
  · intro δ
    refine ⟨?_, ?_⟩
    · unfold ropeKernel
      rw [abs_mul, abs_of_pos (inv_pos.mpr hFpos)]
      calc (F : ℝ)⁻¹ * |∑ f : Fin F, Real.cos (δ * θ f)|
          ≤ (F : ℝ)⁻¹ * ∑ f : Fin F, |Real.cos (δ * θ f)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hFpos.le)
        _ ≤ (F : ℝ)⁻¹ * ∑ _f : Fin F, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => Real.abs_cos_le_one _)
              (inv_nonneg.mpr hFpos.le)
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hFpos.ne']
    · unfold ropeKernel
      congr 1; refine Finset.sum_congr rfl fun f _ => by rw [neg_mul, Real.cos_neg]
  · intro δ ⟨f₀, hlt⟩
    unfold ropeKernel
    have hsum_lt : ∑ f : Fin F, Real.cos (δ * θ f) < ∑ _f : Fin F, (1 : ℝ) :=
      Finset.sum_lt_sum (fun f _ => Real.cos_le_one _) ⟨f₀, Finset.mem_univ f₀, hlt⟩
    calc (F : ℝ)⁻¹ * ∑ f : Fin F, Real.cos (δ * θ f)
        < (F : ℝ)⁻¹ * ∑ _f : Fin F, (1 : ℝ) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hFpos)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hFpos.ne']
  · intro S c m
    have hgram : ∑ i : Fin S, ∑ j : Fin S, c i * c j * ropeKernel θ (m j - m i) =
        (F : ℝ)⁻¹ * ∑ f : Fin F,
          ((∑ i : Fin S, c i * Real.cos (m i * θ f)) ^ 2 +
           (∑ i : Fin S, c i * Real.sin (m i * θ f)) ^ 2) := by
      unfold ropeKernel
      calc ∑ i : Fin S, ∑ j : Fin S, c i * c j * ((F : ℝ)⁻¹ * ∑ f : Fin F, Real.cos ((m j - m i) * θ f))
          = (F : ℝ)⁻¹ * ∑ i : Fin S, ∑ j : Fin S, ∑ f : Fin F,
              c i * c j * Real.cos ((m j - m i) * θ f) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, mul_comm (c i * c j) (F : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
        _ = (F : ℝ)⁻¹ * ∑ f : Fin F, ∑ i : Fin S, ∑ j : Fin S,
              c i * c j * (Real.cos (m i * θ f) * Real.cos (m j * θ f) +
                Real.sin (m i * θ f) * Real.sin (m j * θ f)) := by
            congr 1
            rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => ?_
            rw [show (m j - m i) * θ f = m j * θ f - m i * θ f by ring, Real.cos_sub]; ring
        _ = (F : ℝ)⁻¹ * ∑ f : Fin F,
              ((∑ i : Fin S, c i * Real.cos (m i * θ f)) ^ 2 +
               (∑ i : Fin S, c i * Real.sin (m i * θ f)) ^ 2) := by
            congr 1; refine Finset.sum_congr rfl fun f _ => ?_
            rw [sq, sq, Finset.sum_mul, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
    rw [hgram]
    exact mul_nonneg (inv_nonneg.mpr hFpos.le)
      (Finset.sum_nonneg fun f _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro ω δ hsin_ne
    have hdir_eq := hdir F (δ * ω)
    have hsum_eq : ∑ f : Fin F, Real.cos (δ * ((f.val : ℝ) * ω)) =
        (Real.sin ((F : ℝ) * (δ * ω) / 2) * Real.cos (((F : ℝ) - 1) * (δ * ω) / 2)) /
          Real.sin (δ * ω / 2) := by
      have harg : ∑ f : Fin F, Real.cos (δ * ((f.val : ℝ) * ω)) =
          ∑ f : Fin F, Real.cos ((f.val : ℝ) * (δ * ω)) :=
        Finset.sum_congr rfl fun f _ => by congr 1; ring
      rw [harg]
      exact eq_div_of_mul_eq hsin_ne (by rw [mul_comm]; exact hdir_eq)
    unfold ropeKernel
    rw [hsum_eq, abs_mul, abs_of_pos (inv_pos.mpr hFpos), abs_div, abs_mul]
    have hnum_le : |Real.sin ((F : ℝ) * (δ * ω) / 2)| * |Real.cos (((F : ℝ) - 1) * (δ * ω) / 2)| ≤ 1 := by
      nlinarith [Real.abs_sin_le_one ((F : ℝ) * (δ * ω) / 2),
        Real.abs_cos_le_one (((F : ℝ) - 1) * (δ * ω) / 2),
        abs_nonneg (Real.sin ((F : ℝ) * (δ * ω) / 2)),
        abs_nonneg (Real.cos (((F : ℝ) - 1) * (δ * ω) / 2))]
    calc (F : ℝ)⁻¹ * (|Real.sin ((F : ℝ) * (δ * ω) / 2)| *
            |Real.cos (((F : ℝ) - 1) * (δ * ω) / 2)| / |Real.sin (δ * ω / 2)|)
        ≤ (F : ℝ)⁻¹ * (1 / |Real.sin (δ * ω / 2)|) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hnum_le (abs_pos.mpr hsin_ne).le)
            (inv_nonneg.mpr hFpos.le)
      _ = ((F : ℝ) * |Real.sin (δ * ω / 2)|)⁻¹ := by
          rw [one_div, mul_inv]

/-! ### 5. Anisotropic `W_Qᵀ W_K` Conformal Symmetry Breaking (`n - m` vs `m + n` Modes) -/

/-- **A05 Theorem 4 (Exact Fourier Decomposition & Conformal Shift-Symmetry Dichotomy)**:
For any `2 × 2` real matrix `M` (`W_Qᵀ W_K` head block) and any nonzero frequency `θ ≠ 0`:
1. **Exact `n - m` vs `m + n` Fourier Decomposition**:
   Setting `a = (M₀₀ + M₁₁)/2, b = (M₀₁ - M₁₀)/2` (conformal part) and
   `c = (M₀₀ - M₁₁)/2, d = (M₀₁ + M₁₀)/2` (trace-free symmetric anisotropic part),
   `ropeBilinScore M θ m n q k` splits identically into a pure shift-invariant `(n - m)` term
   plus a pure shift-breaking **`(m + n)` second-harmonic term**!
2. **Exact `iff` Characterization**:
   `(∀ m n t q k, ropeBilinScore M θ (m + t) (n + t) q k = ropeBilinScore M θ m n q k)`
   `↔ (∀ v, sympJ (mat2Apply M v) = mat2Apply M (sympJ v))`
   `↔ (M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0)`. -/
theorem rope_conformal_symmetry_dichotomy (M : Matrix (Fin 2) (Fin 2) ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    (∀ (m n : ℝ) (q k : ℝ × ℝ),
      let a := (M 0 0 + M 1 1) / 2
      let b := (M 0 1 - M 1 0) / 2
      let c := (M 0 0 - M 1 1) / 2
      let d := (M 0 1 + M 1 0) / 2
      ropeBilinScore M θ m n q k =
        pairInner q (ropeRot ((n - m) * θ) (a * k.1 + b * k.2, -b * k.1 + a * k.2)) +
        pairInner q (ropeRot (-(m + n) * θ) (c * k.1 + d * k.2, d * k.1 - c * k.2))) ∧
    ((∀ m n t : ℝ, ∀ q k : ℝ × ℝ,
        ropeBilinScore M θ (m + t) (n + t) q k = ropeBilinScore M θ m n q k) ↔
      (M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0)) ∧
    ((∀ v : ℝ × ℝ, sympJ (mat2Apply M v) = mat2Apply M (sympJ v)) ↔
      (M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0)) := by
  have hdecomp : ∀ (m n : ℝ) (q k : ℝ × ℝ),
      let a := (M 0 0 + M 1 1) / 2
      let b := (M 0 1 - M 1 0) / 2
      let c := (M 0 0 - M 1 1) / 2
      let d := (M 0 1 + M 1 0) / 2
      ropeBilinScore M θ m n q k =
        pairInner q (ropeRot ((n - m) * θ) (a * k.1 + b * k.2, -b * k.1 + a * k.2)) +
        pairInner q (ropeRot (-(m + n) * θ) (c * k.1 + d * k.2, d * k.1 - c * k.2)) := by
    intro m n q k a b c d
    unfold ropeBilinScore pairInner ropeRot mat2Apply
    rw [show (n - m) * θ = n * θ - m * θ by ring,
      show -(m + n) * θ = -(m * θ + n * θ) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
    dsimp only [a, b, c, d]
    ring
  refine ⟨hdecomp, ?_, ?_⟩
  · constructor
    · intro hinv
      let t0 := Real.pi / (2 * θ)
      have ht0 : t0 * θ = Real.pi / 2 := by dsimp only [t0]; field_simp [hθ]
      have h1 := hinv 0 0 t0 (1, 0) (1, 0)
      have h2 := hinv 0 0 t0 (1, 0) (0, 1)
      simp only [zero_add] at h1 h2
      rw [ropeBilinScore, ropeBilinScore] at h1 h2
      simp only [zero_mul, ht0, ropeRot, Real.cos_zero, Real.sin_zero,
        Real.cos_pi_div_two, Real.sin_pi_div_two, pairInner, mat2Apply] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hdiag, hanti⟩ m n t q k
      rw [hdecomp (m + t) (n + t) q k, hdecomp m n q k]
      have hc : (M 0 0 - M 1 1) / 2 = 0 := by linarith
      have hd : (M 0 1 + M 1 0) / 2 = 0 := by linarith
      have hsub : (n + t - (m + t)) * θ = (n - m) * θ := by ring
      rw [hc, hd, hsub]
      simp only [zero_mul, add_zero, sub_zero, ropeRot, mul_zero, pairInner]
  · constructor
    · intro hcomm
      have h1 := hcomm (1, 0)
      simp only [sympJ, mat2Apply, Prod.mk.injEq] at h1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hdiag, hanti⟩ v
      apply Prod.ext <;> simp only [sympJ, mat2Apply] <;> rw [hdiag, hanti] <;> ring

/-! ### 6. Concrete Finite-Dimensional Witnesses -/

/-- **A05 Concrete Witnesses**:
1. Exact 4-frequency Dirichlet cancellation (`F = 4, ω = π/2, δ = 1`): `ropeKernel = 0`;
2. Anisotropic `M = diag(2, 1)` breaks shift symmetry (`(0, 0) → 2` vs `(1, 1) → 1 ≠ 2` at `θ = π/2`);
3. RoPE + QK-Norm infinite-context floor `(1 + exp 2)⁻¹` for ALL positions `m, n₀, n₁ ∈ ℝ`! -/
theorem rope_a05_witnesses :
    (ropeKernel (fun f : Fin 4 => (f.val : ℝ) * (Real.pi / 2)) 1 = 0) ∧
    (let M : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 1]]
     ropeBilinScore M (Real.pi / 2) 0 0 (1, 0) (1, 0) = 2 ∧
     ropeBilinScore M (Real.pi / 2) 1 1 (1, 0) (1, 0) = 1 ∧
     ropeBilinScore M (Real.pi / 2) 1 1 (1, 0) (1, 0) ≠
       ropeBilinScore M (Real.pi / 2) 0 0 (1, 0) (1, 0)) ∧
    (∀ (m : ℝ) (n : Fin 2 → ℝ),
      let p := softmaxVec (fun j : Fin 2 =>
        ropeInner_a05 (ropeApply_a05 (fun _ : Fin 1 => (1 : ℝ)) m (fun _ => (1, 0)))
                  (ropeApply_a05 (fun _ : Fin 1 => (1 : ℝ)) (n j) (fun _ => if j = 0 then (1, 0) else (-1, 0))) / 1)
      (1 + Real.exp 2)⁻¹ ≤ p 0 ∧ (1 + Real.exp 2)⁻¹ ≤ p 1 ∧
      (1 + Real.exp 2)⁻¹ ≤ shannonEntropy p) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ropeKernel
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, one_mul, zero_mul, Real.cos_zero, Real.cos_pi_div_two]
    have hc2 : Real.cos (2 * (Real.pi / 2)) = -1 := by
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
    have hc3 : Real.cos (3 * (Real.pi / 2)) = 0 := by
      rw [show 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, Real.cos_add, Real.cos_pi,
        Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    rw [show ((3 : Fin 4).val : ℝ) = 3 by norm_num, hc2, hc3]; norm_num
  · intro M
    have h0 : ropeBilinScore M (Real.pi / 2) 0 0 (1, 0) (1, 0) = 2 := by
      simp [ropeBilinScore, ropeRot, pairInner, mat2Apply, M]
    have h1 : ropeBilinScore M (Real.pi / 2) 1 1 (1, 0) (1, 0) = 1 := by
      simp [ropeBilinScore, ropeRot, pairInner, mat2Apply, M, one_mul, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
    exact ⟨h0, h1, by linarith⟩
  · intro m n p
    have hlock := (rope_group_and_relative_invariance (fun _ : Fin 1 => (1 : ℝ))).2.2.2.2.2
      (T := 2) (le_refl 2) (τ := 1) (R_q := 1) (R_k := 1) (by norm_num) (by norm_num)
      m n (fun _ => (1, 0)) (fun j _ => if j = 0 then (1, 0) else (-1, 0))
      (by simp [ropeNormSq, ropeInner_a05, pairInner])
      (fun j => by fin_cases j <;> simp [ropeNormSq, ropeInner_a05, pairInner])
      (by norm_num)
    have hfloor : (1 + (((2 : ℕ) : ℝ) - 1) * Real.exp (2 * 1 * 1 / 1))⁻¹ = (1 + Real.exp 2)⁻¹ := by
      norm_num
    have hmul : (((2 : ℕ) : ℝ) - 1) * (1 + (((2 : ℕ) : ℝ) - 1) * Real.exp (2 * 1 * 1 / 1))⁻¹ =
        (1 + Real.exp 2)⁻¹ := by norm_num
    exact ⟨by simpa only [hfloor] using hlock.2.1 0,
           by simpa only [hfloor] using hlock.2.1 1,
           by simpa only [hmul] using hlock.2.2.2⟩

end TheoryLab.NNSubRiemannian
