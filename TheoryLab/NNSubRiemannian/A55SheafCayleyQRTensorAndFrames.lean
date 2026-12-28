import Mathlib

/-!
# A55 (`A-19` | NEW Level-2 Frontier: Cellular Sheaf Laplacians & Anti-Oversmoothing, 1-Lipschitz Orthogonal Layers (`Cayley` / `Householder QR` / `GroupSort`), Tensor Decomposition (`HOSVD` `√d` / `W`-Tensor Border Rank 2 vs Rank 3 / Strassen 7), and Finite Parseval Frames & Naimark Dilation)

Opens brand-new Level-2 frontier **`A-19`** (**244th Lean file**!), uniting four foundational
architectural and geometric primitives for modern deep learning:

1. **Cellular Sheaf Laplacians, Discrete Diffusion & Twisted `O(2)` Cycle Anti-Oversmoothing
   (`cellular_sheaf_laplacian_and_twisted_cycle`)**:
   - Arbitrary finite directed graph `(Fin n, Fin m)` with vector-bundle restriction maps
     `Fsrc, Ftgt : Fin m → Matrix (Fin d) (Fin d) ℝ`, coboundary `δ_ℱ`, and symmetric PSD
     sheaf Laplacian `L_ℱ = δ_ℱᵀ δ_ℱ`.
   - Exact Dirichlet energy `x ⬝ᵥ L_ℱ x = ∑_e ‖Ftgt e (x (tgt e)) - Fsrc e (x (src e))‖₂²` and
     exact kernel characterization `ker L_ℱ = H⁰(G; ℱ)`.
   - Spectral discrete sheaf diffusion convergence `(I - η L_ℱ)^t x₀ → h` (`0 < η, η λ_max < 2`),
     preserving the harmonic section `h ∈ H⁰` exactly at every step.
   - Exact monodromy characterization on any cycle `C_n` (`n ≥ 3`): untwisted `C_n` traps every
     constant vector in `ker L_ℱ` (oversmoothing), whereas any twisted `O(2)` monodromy with no
     nonzero fixed vector yields `ker L_ℱ = {0}`!

2. **Real Cayley Transform, Householder QR Factorization & `GroupSort / MaxMin`
   (`cayley_householder_qr_and_groupsort`)**:
   - Real Cayley transform `Q(A) = (1 - A)(1 + A)⁻¹` on skew-symmetric `A = -Aᵀ`: unconditional
     invertibility of `1 + A`, exact orthogonality `Q ∈ O(n)`, `1 + Q = 2 (1 + A)⁻¹` (so
     `-1 ∉ spec(Q)`), exact involution `cayley (cayley A) = A`, and exact `HasDerivAt`
     tangent gradient `-2 (1 + A)⁻¹ H (1 + A)⁻¹`.
   - Householder reflections (symmetric, involutive, orthogonal, exact reflection to `‖a‖₂ e₀`)
     and full inductive `m × n` real QR factorization `A = Q * R` (`Q ∈ O(m)`, `R` upper-triangular).
   - 2-group `GroupSort / MaxMin`: exact `ℓ₂` norm preservation, exact `ℓ₂` and `ℓ_∞`
     1-Lipschitzness, exact `|x|` representation, and strict separation from ReLU norm collapse.

3. **Multi-Mode HOSVD Quasi-Optimality, `W`-Tensor Border Rank vs. CP Rank & Strassen `7`
   (`tensor_hosvd_border_rank_and_strassen`)**:
   - Exact `d`-mode HOSVD / Tucker sequential projection Pythagorean bound
     `‖𝒯 - 𝒫 𝒯‖_F² ≤ ∑_k ‖𝒯 - P_k^{(k)} 𝒯‖_F²` (and hence `≤ √d · max_k`).
   - Strict `2 × 2 × 2` `W`-tensor separation: border rank `≤ 2` via
     `ε⁻¹ ((e₀ + ε e₁)^⊗3 - e₀^⊗3) → W` vs. CP rank `≥ 3` (impossible as sum of 2 rank-1 tensors!).
   - Exact Strassen (1969) `2 × 2` matrix multiplication over ANY `CommRing R` using `7`
     products (`7^k < 8^k` for all `k ≥ 1`).

4. **Finite Real Frame Theory, Naimark Dilation & Concrete Witnesses
   (`parseval_frames_naimark_and_a55_witness`)**:
   - Finite frame bounds `A ‖x‖² ≤ ∑ ⟪f_k, x⟫² ≤ B ‖x‖²`, SPD frame operator `S`, canonical dual
     frame `f̃_k = S⁻¹ f_k`, exact reconstruction, dual frame bounds, and exact Pythagorean
     minimum `ℓ₂`-energy coefficient optimality.
   - Full Naimark dilation theorem: every finite Parseval frame `F : Matrix (Fin m) (Fin d) ℝ`
     (`Fᵀ * F = 1`, `d ≤ m`) extends to an exact orthogonal matrix `U : Matrix (Fin m) (Fin m) ℝ`.
   - Concrete witnesses covering all 4 sections (twisted vs. untwisted `C₃` sheaf, `2×2` Cayley
     rotation, Householder `(3, 4) → (5, 0)`, `GroupSort (-1, 1)` vs `ReLU`, `W`-tensor,
     non-commuting Strassen `2×2`, and `3`-vector Mercedes-Benz `ℝ² → ℝ³` Naimark dilation).
-/

namespace TheoryLab.NNSubRiemannian.A55

open scoped BigOperators Matrix
open Filter Topology

private lemma vecMul_eq_mulVec_t {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) :
    x ᵥ* M = Mᵀ.mulVec x := by
  funext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

private lemma mulVec_vecMulVec' {m : ℕ} (v w u : Fin m → ℝ) :
    (Matrix.vecMulVec v w).mulVec u = (w ⬝ᵥ u) • v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma isUnit_of_mulVec_injective {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hinj : Function.Injective M.mulVec) : IsUnit M := by
  have hbij : Function.Bijective (Matrix.toLin' M) :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := Matrix.toLin' M)).mp hinj⟩
  let e := LinearEquiv.ofBijective (Matrix.toLin' M) hbij
  let N : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hMN : M * N = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro x
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply, N,
      Matrix.toLin'_toMatrix']
    exact e.apply_symm_apply x
  have hNM : N * M = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro x
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply, N,
      Matrix.toLin'_toMatrix']
    exact e.symm_apply_apply x
  exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

private lemma isUnit_det_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp hM

private lemma isUnit_transpose_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    IsUnit Mᵀ :=
  (Matrix.isUnit_iff_isUnit_det Mᵀ).mpr (by rw [Matrix.det_transpose]; exact isUnit_det_of_isUnit hM)

private lemma real_symm_spectral_eqs {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
  intro U
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.prop
  have h2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id] using hM.spectral_theorem
  exact ⟨h1, h2, hspec⟩

private lemma diffAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (x : ℝ) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun t => ∏ i ∈ s, f i t) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 1: Cellular Sheaf Laplacians & Twisted Cycle Anti-Oversmoothing -/

/-- Slice of a stacked node vector `x : Fin n × Fin d → ℝ` at vertex `v`. -/
def stalkSlice {n d : ℕ} (x : Fin n × Fin d → ℝ) (v : Fin n) : Fin d → ℝ :=
  fun a => x (v, a)

/-- Cellular sheaf coboundary operator `δ_ℱ : (V × Fin d → ℝ) → (E × Fin d → ℝ)`. -/
def sheafCoboundary {n m d : ℕ} (src tgt : Fin m → Fin n)
    (Fsrc Ftgt : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin m × Fin d) (Fin n × Fin d) ℝ :=
  fun ⟨e, a⟩ ⟨v, b⟩ =>
    (if v = tgt e then Ftgt e a b else 0) - (if v = src e then Fsrc e a b else 0)

/-- Cellular sheaf Laplacian `L_ℱ = δ_ℱᵀ δ_ℱ`. -/
def sheafLaplacian {n m d : ℕ} (src tgt : Fin m → Fin n)
    (Fsrc Ftgt : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  (sheafCoboundary src tgt Fsrc Ftgt)ᵀ * sheafCoboundary src tgt Fsrc Ftgt

private lemma sheafCoboundary_mulVec {n m d : ℕ} (src tgt : Fin m → Fin n)
    (Fsrc Ftgt : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n × Fin d → ℝ) (e : Fin m) (a : Fin d) :
    (sheafCoboundary src tgt Fsrc Ftgt).mulVec x (e, a) =
      (Ftgt e).mulVec (stalkSlice x (tgt e)) a - (Fsrc e).mulVec (stalkSlice x (src e)) a := by
  simp only [Matrix.mulVec, dotProduct, sheafCoboundary, stalkSlice,
    Fintype.sum_prod_type, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single (tgt e)]
    · simp
    · intro v _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single (src e)]
    · simp
    · intro v _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma sheaf_laplacian_psd_and_ker (n m d : ℕ) (src tgt : Fin m → Fin n)
    (Fsrc Ftgt : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    let L := sheafLaplacian src tgt Fsrc Ftgt
    L.IsSymm ∧
    (∀ x : Fin n × Fin d → ℝ,
      x ⬝ᵥ L.mulVec x =
        ∑ e : Fin m, ∑ a : Fin d,
          ((Ftgt e).mulVec (stalkSlice x (tgt e)) a -
            (Fsrc e).mulVec (stalkSlice x (src e)) a) ^ 2) ∧
    (∀ x : Fin n × Fin d → ℝ, 0 ≤ x ⬝ᵥ L.mulVec x) ∧
    (∀ x : Fin n × Fin d → ℝ,
      L.mulVec x = 0 ↔
        ∀ e : Fin m, (Fsrc e).mulVec (stalkSlice x (src e)) =
          (Ftgt e).mulVec (stalkSlice x (tgt e))) := by
  intro L
  let δ := sheafCoboundary src tgt Fsrc Ftgt
  have hsymm : L.IsSymm := by
    simp [L, sheafLaplacian, Matrix.IsSymm, Matrix.transpose_mul]
  have hdir : ∀ x : Fin n × Fin d → ℝ,
      x ⬝ᵥ L.mulVec x = (δ.mulVec x) ⬝ᵥ (δ.mulVec x) := by
    intro x
    show x ⬝ᵥ (δᵀ * δ).mulVec x = (δ.mulVec x) ⬝ᵥ (δ.mulVec x)
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have henergy : ∀ x : Fin n × Fin d → ℝ,
      x ⬝ᵥ L.mulVec x = ∑ e : Fin m, ∑ a : Fin d,
        ((Ftgt e).mulVec (stalkSlice x (tgt e)) a -
          (Fsrc e).mulVec (stalkSlice x (src e)) a) ^ 2 := by
    intro x
    rw [hdir x]
    simp only [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
    rw [sheafCoboundary_mulVec, sq]
  refine ⟨hsymm, henergy, fun x => ?_, fun x => ?_⟩
  · rw [henergy x]
    exact Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  · constructor
    · intro hx0
      have h0 : x ⬝ᵥ L.mulVec x = 0 := by rw [hx0, dotProduct_zero]
      rw [henergy x] at h0
      intro e; funext a
      have he0 : ∑ a' : Fin d,
          ((Ftgt e).mulVec (stalkSlice x (tgt e)) a' -
            (Fsrc e).mulVec (stalkSlice x (src e)) a') ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun e' _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _) |>.mp h0 e (Finset.mem_univ e)
      have ha0 : ((Ftgt e).mulVec (stalkSlice x (tgt e)) a -
          (Fsrc e).mulVec (stalkSlice x (src e)) a) ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _) |>.mp he0 a (Finset.mem_univ a)
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ha0)).symm
    · intro hsec
      have hδ0 : δ.mulVec x = 0 := by
        funext ⟨e, a⟩
        change (sheafCoboundary src tgt Fsrc Ftgt).mulVec x (e, a) = 0
        rw [sheafCoboundary_mulVec, hsec e, sub_self]
      show (δᵀ * δ).mulVec x = 0
      rw [← Matrix.mulVec_mulVec, hδ0, Matrix.mulVec_zero]

/-- **Theorem 1 (`cellular_sheaf_laplacian_and_twisted_cycle`)**:
1. `L_ℱ` is symmetric PSD with exact Dirichlet energy
   `∑_e ‖Ftgt e (x (tgt e)) - Fsrc e (x (src e))‖₂²`.
2. Exact kernel = global sections `H⁰(G; ℱ)`.
3. Discrete sheaf diffusion `(I - η L_ℱ)^t x₀` preserves the harmonic component `h` exactly
   and contracts the orthogonal component at rate `ρ = max |1 - η μ| |1 - η λ_max| < 1`.
4. Exact cycle `C_n` (`n ≥ 3`) monodromy `iff` and strict anti-oversmoothing separation:
   untwisted `C_n` traps every constant vector in `ker L_ℱ`, while any twisted `O(2)` monodromy
   with no nonzero fixed point gives `ker L_ℱ = {0}`. -/
theorem cellular_sheaf_laplacian_and_twisted_cycle :
    -- (1) Symmetric PSD, exact Dirichlet energy & exact kernel = H⁰
    (∀ (n m d : ℕ) (src tgt : Fin m → Fin n) (Fsrc Ftgt : Fin m → Matrix (Fin d) (Fin d) ℝ),
      let L := sheafLaplacian src tgt Fsrc Ftgt
      L.IsSymm ∧
      (∀ x : Fin n × Fin d → ℝ,
        x ⬝ᵥ L.mulVec x =
          ∑ e : Fin m, ∑ a : Fin d,
            ((Ftgt e).mulVec (stalkSlice x (tgt e)) a -
              (Fsrc e).mulVec (stalkSlice x (src e)) a) ^ 2) ∧
      (∀ x : Fin n × Fin d → ℝ, 0 ≤ x ⬝ᵥ L.mulVec x) ∧
      (∀ x : Fin n × Fin d → ℝ,
        L.mulVec x = 0 ↔
          ∀ e : Fin m, (Fsrc e).mulVec (stalkSlice x (src e)) =
            (Ftgt e).mulVec (stalkSlice x (tgt e)))) ∧
    -- (2) Discrete sheaf diffusion convergence via spectral theorem
    (∀ {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (hL : L.IsHermitian)
       (η μ lamMax : ℝ) (x₀ h : Fin N → ℝ),
      0 < η → 0 < μ → μ ≤ lamMax → η * lamMax < 2 →
      (∀ i : Fin N, hL.eigenvalues i = 0 ∨
        (μ ≤ hL.eigenvalues i ∧ hL.eigenvalues i ≤ lamMax)) →
      L.mulVec h = 0 →
      (∀ v : Fin N → ℝ, L.mulVec v = 0 → v ⬝ᵥ (x₀ - h) = 0) →
      let ρ := max |1 - η * μ| |1 - η * lamMax|
      let step := fun x : Fin N → ℝ => (1 - η • L).mulVec x
      ρ < 1 ∧
      ∀ t : ℕ,
        step^[t] x₀ - h = step^[t] (x₀ - h) ∧
        (step^[t] x₀ - h) ⬝ᵥ (step^[t] x₀ - h) ≤ ρ ^ (2 * t) * ((x₀ - h) ⬝ᵥ (x₀ - h))) ∧
    -- (3) Cycle C_n monodromy iff & twisted O(2) anti-oversmoothing
    (∀ (n : ℕ) (hn : 3 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℝ),
      let src : Fin n → Fin n := id
      let tgt : Fin n → Fin n := fun e => ⟨(e.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      let Fsrc : Fin n → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
      let Ftgt : Fin n → Matrix (Fin 2) (Fin 2) ℝ :=
        fun e => if e.val + 1 = n then M else 1
      let L := sheafLaplacian src tgt Fsrc Ftgt
      (∀ x : Fin n × Fin 2 → ℝ,
        L.mulVec x = 0 ↔
          (∀ v : Fin n, stalkSlice x v = stalkSlice x ⟨0, by omega⟩) ∧
          M.mulVec (stalkSlice x ⟨0, by omega⟩) = stalkSlice x ⟨0, by omega⟩) ∧
      ((∀ v : Fin 2 → ℝ, M.mulVec v = v → v = 0) →
        ∀ x : Fin n × Fin 2 → ℝ, L.mulVec x = 0 → x = 0) ∧
      (M = 1 → ∀ c : Fin 2 → ℝ,
        L.mulVec (fun p => c p.2) = 0)) := by
  refine ⟨sheaf_laplacian_psd_and_ker, ?_, ?_⟩
  · intro N L hL η μ lamMax x₀ h hη hμ hμl hηl heig hLh horth ρ step
    have hρ_lt : ρ < 1 := by
      dsimp only [ρ]
      rw [max_lt_iff, abs_lt, abs_lt]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    have hstep_h : step h = h := by
      simp [step, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hLh]
    have hstep_sub : ∀ t : ℕ, step^[t] x₀ - h = step^[t] (x₀ - h) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        simp [step, Matrix.mulVec_sub, hstep_h]
    let U : Matrix (Fin N) (Fin N) ℝ := (hL.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    have ⟨hUtU, hUUt, hspec⟩ := real_symm_spectral_eqs hL
    have hstep_spec : (1 - η • L) =
        U * Matrix.diagonal (fun i => 1 - η * hL.eigenvalues i) * Uᵀ := by
      calc (1 - η • L)
          = U * 1 * Uᵀ - η • (U * Matrix.diagonal hL.eigenvalues * Uᵀ) := by
              rw [Matrix.mul_one, hUUt]; conv_lhs => rw [hspec]
        _ = U * (1 - η • Matrix.diagonal hL.eigenvalues) * Uᵀ := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = U * Matrix.diagonal (fun i => 1 - η * hL.eigenvalues i) * Uᵀ := by
              congr 2; ext i j
              by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    have hpow_spec : ∀ t : ℕ, (1 - η • L) ^ t =
        U * Matrix.diagonal (fun i => (1 - η * hL.eigenvalues i) ^ t) * Uᵀ := by
      intro t
      induction t with
      | zero =>
        rw [pow_zero]
        have h1 : (fun i : Fin N => (1 - η * hL.eigenvalues i) ^ 0) = fun _ => 1 := by
          ext i; exact pow_zero _
        rw [h1, Matrix.diagonal_one, Matrix.mul_one, hUUt]
      | succ t ih =>
        rw [pow_succ, ih, hstep_spec]
        calc U * Matrix.diagonal (fun i => (1 - η * hL.eigenvalues i) ^ t) * Uᵀ *
              (U * Matrix.diagonal (fun i => 1 - η * hL.eigenvalues i) * Uᵀ)
            = U * (Matrix.diagonal (fun i => (1 - η * hL.eigenvalues i) ^ t) *
                (Uᵀ * U) * Matrix.diagonal (fun i => 1 - η * hL.eigenvalues i)) * Uᵀ := by
                simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => (1 - η * hL.eigenvalues i) ^ (t + 1)) * Uᵀ := by
                rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                have hd : (fun i : Fin N =>
                    (1 - η * hL.eigenvalues i) ^ t * (1 - η * hL.eigenvalues i)) =
                    fun i => (1 - η * hL.eigenvalues i) ^ (t + 1) := by
                  ext i; exact (pow_succ _ _).symm
                rw [hd]
    have hiter_pow : ∀ t (v : Fin N → ℝ), step^[t] v = ((1 - η • L) ^ t).mulVec v := by
      intro t v
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ']
        show (1 - η • L).mulVec (((1 - η • L) ^ t).mulVec v) =
          ((1 - η • L) * (1 - η • L) ^ t).mulVec v
        rw [Matrix.mulVec_mulVec]
    have hnorm_U : ∀ v : Fin N → ℝ, (Uᵀ.mulVec v) ⬝ᵥ (Uᵀ.mulVec v) = v ⬝ᵥ v := by
      intro v
      calc (Uᵀ.mulVec v) ⬝ᵥ (Uᵀ.mulVec v)
          = v ⬝ᵥ (U.mulVec (Uᵀ.mulVec v)) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_eq_mulVec_t,
                Matrix.transpose_transpose, dotProduct_comm]
        _ = v ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    have hcol_ker : ∀ i : Fin N, hL.eigenvalues i = 0 → L.mulVec (fun j => U j i) = 0 := by
      intro i hi
      conv_lhs => rw [hspec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h1 : Uᵀ.mulVec (fun j => U j i) = Pi.single i 1 := by
        funext k
        have := congrFun (congrFun hUtU k) i
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
          Pi.single_apply] using this
      rw [h1]
      have h2 : (Matrix.diagonal hL.eigenvalues).mulVec (Pi.single i 1) = 0 := by
        funext k
        by_cases hki : k = i
        · subst hki; simp [Matrix.mulVec_diagonal, hi]
        · simp [Matrix.mulVec_diagonal, Pi.single_apply, hki]
      rw [h2, Matrix.mulVec_zero]
    refine ⟨hρ_lt, fun t => ⟨hstep_sub t, ?_⟩⟩
    rw [hstep_sub t, hiter_pow t (x₀ - h)]
    have hdot_lhs : (((1 - η • L) ^ t).mulVec (x₀ - h)) ⬝ᵥ (((1 - η • L) ^ t).mulVec (x₀ - h)) =
        ∑ i : Fin N, ((1 - η * hL.eigenvalues i) ^ t * (Uᵀ.mulVec (x₀ - h)) i) ^ 2 := by
      rw [hpow_spec t, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hU_iso : ∀ z : Fin N → ℝ, (U.mulVec z) ⬝ᵥ (U.mulVec z) = z ⬝ᵥ z := fun z => by
        calc (U.mulVec z) ⬝ᵥ (U.mulVec z)
            = z ⬝ᵥ (Uᵀ.mulVec (U.mulVec z)) := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_eq_mulVec_t, dotProduct_comm]
          _ = z ⬝ᵥ z := by rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      rw [hU_iso]
      simp [dotProduct, Matrix.mulVec_diagonal, sq]
    rw [hdot_lhs, ← hnorm_U (x₀ - h), dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set ci := (Uᵀ.mulVec (x₀ - h)) i
    rcases heig i with hi0 | ⟨hlo, hhi⟩
    · have hci0 : ci = 0 := by
        have hdot := horth (fun j => U j i) (hcol_ker i hi0)
        simpa [ci, Matrix.mulVec, dotProduct] using hdot
      simp [hci0]
    · have habs : |1 - η * hL.eigenvalues i| ≤ ρ := by
        dsimp only [ρ]
        rw [le_max_iff, abs_le, abs_le]
        by_cases hsign : 0 ≤ 1 - η * hL.eigenvalues i
        · left
          refine ⟨by linarith [abs_nonneg (1 - η * μ)], ?_⟩
          have h1 : 1 - η * hL.eigenvalues i ≤ 1 - η * μ := by nlinarith
          exact h1.trans (le_abs_self _)
        · right
          refine ⟨?_, by linarith [abs_nonneg (1 - η * lamMax)]⟩
          have h1 : 1 - η * lamMax ≤ 1 - η * hL.eigenvalues i := by nlinarith
          exact (neg_abs_le _).trans h1
      have hsq : (1 - η * hL.eigenvalues i) ^ (2 * t) ≤ ρ ^ (2 * t) := by
        calc (1 - η * hL.eigenvalues i) ^ (2 * t)
            = |1 - η * hL.eigenvalues i| ^ (2 * t) := by
                rw [pow_mul, pow_mul, sq_abs]
          _ ≤ ρ ^ (2 * t) := pow_le_pow_left₀ (abs_nonneg _) habs (2 * t)
      calc ((1 - η * hL.eigenvalues i) ^ t * ci) ^ 2
          = (1 - η * hL.eigenvalues i) ^ (2 * t) * (ci * ci) := by
              rw [mul_pow, ← pow_mul, mul_comm t 2, sq]
        _ ≤ ρ ^ (2 * t) * (ci * ci) := mul_le_mul_of_nonneg_right hsq (mul_self_nonneg ci)
  · intro n hn M src tgt Fsrc Ftgt L
    have hker : ∀ x : Fin n × Fin 2 → ℝ,
        L.mulVec x = 0 ↔
          ∀ e : Fin n, stalkSlice x (src e) = (Ftgt e).mulVec (stalkSlice x (tgt e)) := by
      intro x
      have h1 := (sheaf_laplacian_psd_and_ker n n 2 src tgt Fsrc Ftgt).2.2.2 x
      simpa [L, Fsrc] using h1
    have hiff : ∀ x : Fin n × Fin 2 → ℝ,
        L.mulVec x = 0 ↔
          (∀ v : Fin n, stalkSlice x v = stalkSlice x ⟨0, by omega⟩) ∧
          M.mulVec (stalkSlice x ⟨0, by omega⟩) = stalkSlice x ⟨0, by omega⟩ := by
      intro x
      rw [hker x]
      constructor
      · intro hall
        have hconst : ∀ k : ℕ, (hk : k < n) →
            stalkSlice x ⟨k, hk⟩ = stalkSlice x ⟨0, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk
            have he := hall ⟨k, by omega⟩
            have hne_last : ¬ k + 1 = n := by omega
            have htgt : tgt ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hk)
            simp only [src, id_eq, htgt, Ftgt, hne_last, ite_false, Matrix.one_mulVec] at he
            exact he.symm.trans (ih (by omega))
        refine ⟨fun v => hconst v.val v.isLt, ?_⟩
        have hlast := hall ⟨n - 1, by omega⟩
        have heq_last : (n - 1) + 1 = n := by omega
        have htgt : tgt ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
          apply Fin.ext; simp [tgt, heq_last]
        simp only [src, id_eq, htgt, Ftgt, heq_last, ite_true] at hlast
        rw [hconst (n - 1) (by omega)] at hlast
        exact hlast.symm
      · rintro ⟨hconst, hfix⟩ e
        simp only [src, id_eq, Ftgt]
        by_cases hlast : e.val + 1 = n
        · rw [if_pos hlast, hconst e, hconst (tgt e), hfix]
        · rw [if_neg hlast, Matrix.one_mulVec, hconst e, hconst (tgt e)]
    refine ⟨hiff, ?_, ?_⟩
    · intro hnofix x hx0
      have ⟨hconst, hfix⟩ := (hiff x).mp hx0
      have hx00 : stalkSlice x ⟨0, by omega⟩ = 0 := hnofix _ hfix
      funext ⟨v, a⟩
      exact congrFun ((hconst v).trans hx00) a
    · intro hM c
      rw [hiff]
      exact ⟨fun v => rfl, by simp [hM, stalkSlice]⟩

/-! ### Section 2: Cayley Transform, Householder QR Factorization & `GroupSort / MaxMin` -/

/-- Real Cayley transform `Q(A) = (I - A)(I + A)⁻¹`. -/
noncomputable def cayley {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - A) * (1 + A)⁻¹

/-- Householder reflection `H_v = I - (2 / ‖v‖₂²) v vᵀ`. -/
noncomputable def householder {m : ℕ} (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - ((2 : ℝ) / (v ⬝ᵥ v)) • Matrix.vecMulVec v v

/-- 2-group `GroupSort / MaxMin` activation. -/
def maxMin (p : ℝ × ℝ) : ℝ × ℝ := (max p.1 p.2, min p.1 p.2)

private lemma isUnit_one_add_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) :
    IsUnit (1 + A) := by
  refine isUnit_of_mulVec_injective fun u v huv => ?_
  set w := u - v
  have hw : (1 + A).mulVec w = 0 := by simp [w, Matrix.mulVec_sub, huv]
  have hskew_quad : w ⬝ᵥ A.mulVec w = 0 := by
    have h1 : w ⬝ᵥ A.mulVec w = -(w ⬝ᵥ A.mulVec w) := by
      calc w ⬝ᵥ A.mulVec w
          = (Aᵀ.mulVec w) ⬝ᵥ w := by
              rw [Matrix.dotProduct_mulVec, vecMul_eq_mulVec_t]
        _ = -(A.mulVec w) ⬝ᵥ w := by rw [hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
        _ = -(w ⬝ᵥ A.mulVec w) := by rw [dotProduct_comm]
    linarith
  have h0 : w ⬝ᵥ w = 0 := by
    have hdot : w ⬝ᵥ (1 + A).mulVec w = 0 := by rw [hw, dotProduct_zero]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hskew_quad, add_zero] at hdot
    exact hdot
  have hw0 : w = 0 := by
    funext i
    have := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (w j)) |>.mp h0
      i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp this
  exact sub_eq_zero.mp hw0

private lemma householder_props {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    (householder v).IsSymm ∧
    householder v * householder v = 1 ∧
    (householder v)ᵀ * householder v = 1 ∧
    (householder v).mulVec v = -v ∧
    (∀ w : Fin m → ℝ, v ⬝ᵥ w = 0 → (householder v).mulVec w = w) := by
  have hvv_pos : 0 < v ⬝ᵥ v := by
    by_contra hle
    push_neg at hle
    have h0 : v ⬝ᵥ v = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    apply hv; funext i
    exact mul_self_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg (v j)) |>.mp h0 i (Finset.mem_univ i))
  have hsymm : (householder v)ᵀ = householder v := by
    ext i j
    by_cases hij : i = j <;> simp [householder, Matrix.vecMulVec_apply, Matrix.one_apply, hij,
      eq_comm, mul_comm]
  have hsq : Matrix.vecMulVec v v * Matrix.vecMulVec v v = (v ⬝ᵥ v) • Matrix.vecMulVec v v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
    calc ∑ k, v i * v k * (v k * v j)
        = (∑ k, v k * v k) * (v i * v j) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := rfl
  have hinv : householder v * householder v = 1 := by
    simp only [householder, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hne : v ⬝ᵥ v ≠ 0 := hvv_pos.ne'
    field_simp [hne]
    ring
  refine ⟨hsymm, hinv, by rw [hsymm, hinv], ?_, ?_⟩
  · funext i
    simp only [householder, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      mulVec_vecMulVec', Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    field_simp [hvv_pos.ne']
    ring
  · intro w hw
    funext i
    simp only [householder, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      mulVec_vecMulVec', hw, zero_smul, smul_zero, sub_zero]

private lemma householder_qr_exists :
    ∀ (n m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin m) (Fin n) ℝ),
        Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = Q * R ∧
        ∀ (i : Fin m) (j : Fin n), j.val < i.val → R i j = 0 := by
  intro n
  induction n with
  | zero =>
    intro m A
    exact ⟨1, A, by simp, by simp, by simp, fun _ j => j.elim0⟩
  | succ n ih =>
    intro m A
    cases m with
    | zero =>
      exact ⟨1, A, by simp, by simp, by simp, fun i _ => i.elim0⟩
    | succ m =>
      let a : Fin (m + 1) → ℝ := fun i => A i 0
      let α : ℝ := Real.sqrt (a ⬝ᵥ a)
      let e0 : Fin (m + 1) → ℝ := Pi.single 0 1
      let v : Fin (m + 1) → ℝ := a - α • e0
      have haa_nn : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
      have hα_sq : α ^ 2 = a ⬝ᵥ a := Real.sq_sqrt haa_nn
      have hH1_ex : ∃ H1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
          H1ᵀ * H1 = 1 ∧ H1 * H1ᵀ = 1 ∧ H1 * H1 = 1 ∧
          ∀ i : Fin m, (H1 * A) i.succ 0 = 0 := by
        by_cases hv0 : v = 0
        · refine ⟨1, by simp, by simp, by simp, fun i => ?_⟩
          have hi : a i.succ = α * e0 i.succ := sub_eq_zero.mp (congrFun hv0 i.succ)
          simpa [a, e0, Pi.single_apply, Fin.succ_ne_zero] using hi
        · have ⟨hsymm, hinv, horth, _, _⟩ := householder_props hv0
          refine ⟨householder v, horth, by rw [hsymm, hinv], hinv, fun i => ?_⟩
          have hvv_pos : 0 < v ⬝ᵥ v := by
            by_contra hle; push_neg at hle
            have h0 : v ⬝ᵥ v = 0 := le_antisymm hle (Finset.sum_nonneg fun k _ => mul_self_nonneg (v k))
            apply hv0; funext k
            exact mul_self_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg
              (fun j _ => mul_self_nonneg (v j)) |>.mp h0 k (Finset.mem_univ k))
          have hvv_eq : v ⬝ᵥ v = 2 * (v ⬝ᵥ a) := by
            have he0_dot : ∀ u : Fin (m + 1) → ℝ, e0 ⬝ᵥ u = u 0 := fun u => by
              simp [e0, dotProduct, Pi.single_apply]
            have h1 : v ⬝ᵥ v = a ⬝ᵥ a - 2 * α * a 0 + α ^ 2 := by
              simp only [v, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
                smul_eq_mul, he0_dot, e0, Pi.single_eq_same, mul_one, dotProduct_comm a _]
              ring
            have h2 : v ⬝ᵥ a = a ⬝ᵥ a - α * a 0 := by
              simp only [v, sub_dotProduct, smul_dotProduct, smul_eq_mul, he0_dot]
            linarith [hα_sq]
          have hmap : (householder v).mulVec a = α • e0 := by
            funext k
            simp only [householder, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
              mulVec_vecMulVec', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvv_eq]
            have hva_ne : v ⬝ᵥ a ≠ 0 := by linarith
            field_simp [hva_ne]
            simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          have := congrFun hmap i.succ
          simpa [Matrix.mulVec, Matrix.mul_apply, a, e0, Pi.single_apply, Fin.succ_ne_zero] using this
      obtain ⟨H1, hH1_o1, hH1_o2, hH1_inv, hH1_zero⟩ := hH1_ex
      let B : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ := H1 * A
      let B' : Matrix (Fin m) (Fin n) ℝ := B.submatrix Fin.succ Fin.succ
      obtain ⟨Q', R', hQ'o1, hQ'o2, hBR', hR'ut⟩ := ih m B'
      let Q2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
          (fun i' => Fin.cases 0 (fun j' => Q' i' j') j) i
      let R : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
        fun i j => Fin.cases (B 0 j)
          (fun i' => Fin.cases 0 (fun j' => R' i' j') j) i
      have hQ2_o1 : Q2ᵀ * Q2 = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [Q2]
        · simp [Q2, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero j')]
        · simp [Q2, Matrix.one_apply, Fin.succ_ne_zero]
        · have := congrFun (congrFun hQ'o1 i') j'
          simpa [Q2, Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using this
      have hQ2_o2 : Q2 * Q2ᵀ = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [Q2]
        · simp [Q2, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero j')]
        · simp [Q2, Matrix.one_apply, Fin.succ_ne_zero]
        · have := congrFun (congrFun hQ'o2 i') j'
          simpa [Q2, Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using this
      have hB_eq : B = Q2 * R := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [Q2, R]
        · simp [Q2, R]
        · simpa [Q2, R] using hH1_zero i'
        · have := congrFun (congrFun hBR' i') j'
          simpa [Q2, R, B', Matrix.mul_apply] using this
      refine ⟨H1 * Q2, R, ?_, ?_, ?_, ?_⟩
      · calc (H1 * Q2)ᵀ * (H1 * Q2) = Q2ᵀ * (H1ᵀ * H1) * Q2 := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hH1_o1, Matrix.mul_one, hQ2_o1]
      · calc (H1 * Q2) * (H1 * Q2)ᵀ = H1 * (Q2 * Q2ᵀ) * H1ᵀ := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hQ2_o2, Matrix.mul_one, hH1_o2]
      · rw [Matrix.mul_assoc, ← hB_eq]
        dsimp only [B]
        rw [← Matrix.mul_assoc, hH1_inv, Matrix.one_mul]
      · intro i j hij
        refine Fin.cases (fun h => by simp at h) (fun i' h => ?_) i hij
        refine Fin.cases (by simp [R]) (fun j' h' => ?_) j h
        have hlt : j'.val < i'.val := by simpa using h'
        simpa [R] using hR'ut i' j' hlt

/-- **Theorem 2 (`cayley_householder_qr_and_groupsort`)**:
1. Real Cayley transform `Q(A) = (1 - A)(1 + A)⁻¹` on skew-symmetric `A = -Aᵀ`: unconditional
   invertibility, orthogonality `Q ∈ O(n)`, `1 + Q = 2 (1 + A)⁻¹`, exact involution
   `cayley (cayley A) = A`, and exact `HasDerivAt` tangent gradient `-2 (1 + A)⁻¹ H (1 + A)⁻¹`.
2. Householder reflections & full inductive `m × n` real QR factorization `A = Q * R`.
3. `GroupSort / MaxMin` exact `ℓ₂` norm preservation, `ℓ₂`/`ℓ_∞` 1-Lipschitzness, `|x|`
   representation, and strict separation from ReLU norm shrinkage. -/
theorem cayley_householder_qr_and_groupsort :
    -- (1) Real Cayley transform properties + exact tangent derivative
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Aᵀ = -A →
      let Q := cayley A
      IsUnit (1 + A) ∧
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      1 + Q = (2 : ℝ) • (1 + A)⁻¹ ∧
      IsUnit (1 + Q) ∧
      cayley Q = A ∧
      ∀ (H : Matrix (Fin n) (Fin n) ℝ),
        ∀ i j : Fin n,
          HasDerivAt (fun t : ℝ => cayley (A + t • H) i j)
            (((-2 : ℝ) • ((1 + A)⁻¹ * H * (1 + A)⁻¹)) i j) 0) ∧
    -- (2) Householder reflections & full m × n real QR factorization
    (∀ (m : ℕ) (v : Fin m → ℝ), v ≠ 0 →
      (householder v).IsSymm ∧ householder v * householder v = 1 ∧
      (householder v)ᵀ * householder v = 1 ∧ (householder v).mulVec v = -v ∧
      ∀ w : Fin m → ℝ, v ⬝ᵥ w = 0 → (householder v).mulVec w = w) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin m) (Fin n) ℝ),
        Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = Q * R ∧
        ∀ (i : Fin m) (j : Fin n), j.val < i.val → R i j = 0) ∧
    -- (3) GroupSort / MaxMin exact isometry, 1-Lipschitzness & |x|
    (∀ a b c d : ℝ,
      (maxMin (a, b)).1 ^ 2 + (maxMin (a, b)).2 ^ 2 = a ^ 2 + b ^ 2 ∧
      ((maxMin (a, b)).1 - (maxMin (c, d)).1) ^ 2 +
        ((maxMin (a, b)).2 - (maxMin (c, d)).2) ^ 2 ≤ (a - c) ^ 2 + (b - d) ^ 2 ∧
      max |(maxMin (a, b)).1 - (maxMin (c, d)).1| |(maxMin (a, b)).2 - (maxMin (c, d)).2| ≤
        max |a - c| |b - d| ∧
      (maxMin (a, -a)).1 = |a|) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A hA Q
    have hu : IsUnit (1 + A) := isUnit_one_add_skew hA
    have hud : IsUnit (1 + A).det := isUnit_det_of_isUnit hu
    have hmul_r : (1 + A) * (1 + A)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + A) hud
    have hmul_l : (1 + A)⁻¹ * (1 + A) = 1 := Matrix.nonsing_inv_mul (1 + A) hud
    have h1p1m : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.one_mul, Matrix.mul_one]
      abel
    have hcomm : (1 - A) * (1 + A)⁻¹ = (1 + A)⁻¹ * (1 - A) := by
      calc (1 - A) * (1 + A)⁻¹
          = (1 + A)⁻¹ * ((1 + A) * (1 - A)) * (1 + A)⁻¹ := by
              rw [← Matrix.mul_assoc, hmul_l, Matrix.one_mul]
        _ = (1 + A)⁻¹ * ((1 - A) * (1 + A)) * (1 + A)⁻¹ := by rw [h1p1m]
        _ = (1 + A)⁻¹ * (1 - A) := by
              simp only [Matrix.mul_assoc, hmul_r, Matrix.mul_one]
    have h1t : (1 + A)ᵀ = 1 - A := by rw [Matrix.transpose_add, Matrix.transpose_one, hA]; abel
    have h1m_inv : IsUnit (1 - A) := h1t ▸ isUnit_transpose_of_isUnit hu
    have h1m_det : IsUnit (1 - A).det := isUnit_det_of_isUnit h1m_inv
    have h1m_r : (1 - A) * (1 - A)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 - A) h1m_det
    have h1m_l : (1 - A)⁻¹ * (1 - A) = 1 := Matrix.nonsing_inv_mul (1 - A) h1m_det
    have hinv_t : ((1 + A)⁻¹)ᵀ = (1 - A)⁻¹ := by
      have hm : (1 - A) * ((1 + A)⁻¹)ᵀ = 1 := by
        rw [← h1t, ← Matrix.transpose_mul, hmul_l, Matrix.transpose_one]
      calc ((1 + A)⁻¹)ᵀ = (1 - A)⁻¹ * ((1 - A) * ((1 + A)⁻¹)ᵀ) := by
                rw [← Matrix.mul_assoc, h1m_l, Matrix.one_mul]
        _ = (1 - A)⁻¹ := by rw [hm, Matrix.mul_one]
    have hQt : Qᵀ = (1 - A)⁻¹ * (1 + A) := by
      simp only [Q, cayley, Matrix.transpose_mul, hinv_t, Matrix.transpose_sub,
        Matrix.transpose_one, hA, sub_neg_eq_add]
    have hQtQ : Qᵀ * Q = 1 := by
      calc Qᵀ * Q = (1 - A)⁻¹ * ((1 + A) * (1 + A)⁻¹) * (1 - A) := by
              rw [hQt]; dsimp only [Q, cayley]; rw [hcomm]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hmul_r, Matrix.mul_one, h1m_l]
    have hQQt : Q * Qᵀ = 1 := by
      have hcomm2 : (1 - A)⁻¹ * (1 + A) = (1 + A) * (1 - A)⁻¹ := by
        calc (1 - A)⁻¹ * (1 + A)
            = (1 - A)⁻¹ * ((1 + A) * (1 - A)) * (1 - A)⁻¹ := by
                simp only [Matrix.mul_assoc, h1m_r, Matrix.mul_one]
          _ = (1 - A)⁻¹ * ((1 - A) * (1 + A)) * (1 - A)⁻¹ := by rw [h1p1m]
          _ = (1 + A) * (1 - A)⁻¹ := by
                rw [← Matrix.mul_assoc, h1m_l, Matrix.one_mul]
      calc Q * Qᵀ = (1 - A) * ((1 + A)⁻¹ * (1 + A)) * (1 - A)⁻¹ := by
              rw [hQt]; dsimp only [Q, cayley]; rw [hcomm2]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hmul_l, Matrix.mul_one, h1m_r]
    have h1Q : 1 + Q = (2 : ℝ) • (1 + A)⁻¹ := by
      calc 1 + Q = (1 + A) * (1 + A)⁻¹ + (1 - A) * (1 + A)⁻¹ := by rw [hmul_r]
        _ = ((1 + A) + (1 - A)) * (1 + A)⁻¹ := (Matrix.add_mul _ _ _).symm
        _ = (2 : ℝ) • (1 + A)⁻¹ := by
              have : (1 + A) + (1 - A) = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
                ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> ring
              rw [this, Matrix.smul_mul, Matrix.one_mul]
    have h1Q_hm : (1 + Q) * ((1 / 2 : ℝ) • (1 + A)) = 1 := by
      rw [h1Q, Matrix.smul_mul, Matrix.mul_smul, hmul_l, smul_smul]; norm_num
    have h1Q_hm' : ((1 / 2 : ℝ) • (1 + A)) * (1 + Q) = 1 := by
      rw [h1Q, Matrix.smul_mul, Matrix.mul_smul, hmul_r, smul_smul]; norm_num
    have huQ : IsUnit (1 + Q) := ⟨⟨1 + Q, (1 / 2 : ℝ) • (1 + A), h1Q_hm, h1Q_hm'⟩, rfl⟩
    have hinv_inv : (1 + Q)⁻¹ = (1 / 2 : ℝ) • (1 + A) := by
      calc (1 + Q)⁻¹ = (1 + Q)⁻¹ * ((1 + Q) * ((1 / 2 : ℝ) • (1 + A))) := by
              rw [h1Q_hm, Matrix.mul_one]
        _ = (1 / 2 : ℝ) • (1 + A) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit huQ),
                Matrix.one_mul]
    have h1mQ : 1 - Q = (2 : ℝ) • (A * (1 + A)⁻¹) := by
      calc 1 - Q = (1 + A) * (1 + A)⁻¹ - (1 - A) * (1 + A)⁻¹ := by rw [hmul_r]
        _ = ((1 + A) - (1 - A)) * (1 + A)⁻¹ := (Matrix.sub_mul _ _ _).symm
        _ = (2 : ℝ) • (A * (1 + A)⁻¹) := by
              have : (1 + A) - (1 - A) = (2 : ℝ) • A := by ext i j; simp; ring
              rw [this, Matrix.smul_mul]
    have hinvolution : cayley Q = A := by
      rw [cayley, h1mQ, hinv_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
      rw [Matrix.mul_assoc, hmul_l, Matrix.mul_one]
    refine ⟨hu, hQtQ, hQQt, h1Q, huQ, hinvolution, fun H i j => ?_⟩
    let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => 1 + (A + t • H)
    have hM_deriv : ∀ r c, HasDerivAt (fun t => M t r c) (H r c) 0 := by
      intro r c
      simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H r c)).const_add ((1 + A) r c)
    have hdet_diff : DifferentiableAt ℝ (fun t => (M t).det) 0 := by
      have : (fun t => (M t).det) = fun t =>
          ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, M t (σ r) r := by
        ext t
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Units.smul_def, zsmul_eq_mul]
      rw [this]
      exact DifferentiableAt.sum fun σ _ =>
        (diffAt_finset_prod Finset.univ (fun r t => M t (σ r) r) 0
          fun r _ => (hM_deriv (σ r) r).differentiableAt).const_mul _
    have hadj_diff : ∀ r c, DifferentiableAt ℝ (fun t => (M t).adjugate r c) 0 := by
      intro r c
      have : (fun t => (M t).adjugate r c) = fun t =>
          ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
            ∏ k : Fin n, (M t).updateRow c (Pi.single r 1) (σ k) k := by
        ext t
        rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Units.smul_def, zsmul_eq_mul]
      rw [this]
      refine DifferentiableAt.sum fun σ _ =>
        (diffAt_finset_prod Finset.univ
          (fun k t => (M t).updateRow c (Pi.single r 1) (σ k) k) 0 fun k _ => ?_).const_mul _
      by_cases hk : σ k = c
      · simp only [Matrix.updateRow_apply, hk, ite_true]
        exact differentiableAt_const _
      · simp only [Matrix.updateRow_apply, hk, ite_false]
        exact (hM_deriv (σ k) k).differentiableAt
    have hdet0 : (M 0).det ≠ 0 := by
      have : M 0 = 1 + A := by simp [M]
      rw [this]
      exact hud.ne_zero
    have hinv_diff : ∀ r c, DifferentiableAt ℝ (fun t => (M t)⁻¹ r c) 0 := by
      intro r c
      have : (fun t => (M t)⁻¹ r c) = fun t => ((M t).det)⁻¹ * (M t).adjugate r c := by
        ext t; simp [Matrix.inv_def]
      rw [this]
      exact (hdet_diff.inv hdet0).mul (hadj_diff r c)
    have hQ_diff : ∀ r c, DifferentiableAt ℝ (fun t => cayley (A + t • H) r c) 0 := by
      intro r c
      have : (fun t => cayley (A + t • H) r c) = fun t =>
          ∑ k : Fin n, (1 - (A + t • H)) r k * (M t)⁻¹ k c := by
        ext t; simp [cayley, M, Matrix.mul_apply]
      rw [this]
      refine DifferentiableAt.sum fun k _ => ?_
      have h1 : DifferentiableAt ℝ (fun t => (1 - (A + t • H)) r k) 0 := by
        have heq : (fun t : ℝ => (1 - (A + t • H)) r k) = fun t => (1 - A) r k - t * H r k := by
          ext t; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [heq]
        exact (differentiableAt_const _).sub (differentiableAt_id.mul_const _)
      exact h1.mul (hinv_diff k c)
    let Q' : Matrix (Fin n) (Fin n) ℝ := fun r c => deriv (fun t : ℝ => cayley (A + t • H) r c) 0
    have hprod_eq : ∀ r c, (Q' * (1 + A) + Q * H) r c = -H r c := by
      intro r c
      have hlhs : HasDerivAt (fun t : ℝ => (cayley (A + t • H) * M t) r c)
          ((Q' * (1 + A) + Q * H) r c) 0 := by
        have hsum : HasDerivAt (fun t : ℝ => ∑ k : Fin n, cayley (A + t • H) r k * M t k c)
            (∑ k : Fin n, (Q' r k * M 0 k c + cayley (A + (0 : ℝ) • H) r k * H k c)) 0 :=
          HasDerivAt.sum fun k _ => (hQ_diff r k).hasDerivAt.mul (hM_deriv k c)
        refine hsum.congr_deriv ?_
        simp [M, Q, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
      have hrhs : HasDerivAt (fun t : ℝ => (1 - (A + t • H)) r c) (-H r c) 0 := by
        have heq : (fun t : ℝ => (1 - (A + t • H)) r c) = fun t => (1 - A) r c - t * H r c := by
          ext t; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [heq]
        simpa using (hasDerivAt_const (0 : ℝ) ((1 - A) r c)).sub
          ((hasDerivAt_id (0 : ℝ)).mul_const (H r c))
      have hev : (fun t : ℝ => (cayley (A + t • H) * M t) r c) =ᶠ[𝓝 0]
          (fun t : ℝ => (1 - (A + t • H)) r c) := by
        have hopen : ∀ᶠ t in 𝓝 (0 : ℝ), (M t).det ≠ 0 :=
          hdet_diff.continuousAt.eventually_ne hdet0
        filter_upwards [hopen] with t ht
        have hdt : IsUnit (M t).det := isUnit_iff_ne_zero.mpr ht
        have heqM : cayley (A + t • H) * M t = 1 - (A + t • H) := by
          show (1 - (A + t • H)) * (M t)⁻¹ * M t = 1 - (A + t • H)
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdt, Matrix.mul_one]
        exact congrFun (congrFun heqM r) c
      exact (hlhs.congr_of_eventuallyEq hev).unique hrhs
    have hQ'_mat : Q' = (-2 : ℝ) • ((1 + A)⁻¹ * H * (1 + A)⁻¹) := by
      have h1 : Q' * (1 + A) = -(1 + Q) * H := by
        ext r c
        have hp := hprod_eq r c
        have hsub : (-(1 + Q) * H) r c = -H r c - (Q * H) r c := by
          rw [Matrix.neg_mul, Matrix.add_mul, Matrix.one_mul, Matrix.neg_apply, Matrix.add_apply]
          ring
        rw [hsub]
        simp only [Matrix.add_apply] at hp
        linarith
      calc Q' = (Q' * (1 + A)) * (1 + A)⁻¹ := by
              rw [Matrix.mul_assoc, hmul_r, Matrix.mul_one]
        _ = (-(1 + Q) * H) * (1 + A)⁻¹ := by rw [h1]
        _ = (-2 : ℝ) • ((1 + A)⁻¹ * H * (1 + A)⁻¹) := by
              rw [h1Q, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, neg_smul]
    have hval := congrFun (congrFun hQ'_mat i) j
    rw [← hval]
    exact (hQ_diff i j).hasDerivAt
  · intro m v hv; exact householder_props hv
  · intro m n A; exact householder_qr_exists n m A
  · intro a b c d
    simp only [maxMin]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases le_total a b with h | h <;> simp [max_eq_right, max_eq_left, min_eq_left, min_eq_right, h] <;> ring
    · rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd <;>
        simp [max_eq_right, max_eq_left, min_eq_left, min_eq_right, hab, hcd] <;>
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]
    · rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd <;>
        simp only [max_eq_right, max_eq_left, min_eq_left, min_eq_right, hab, hcd,
          max_le_iff, abs_le]
      all_goals
        have ha := abs_le.mp (le_max_left |a - c| |b - d|)
        have hb := abs_le.mp (le_max_right |a - c| |b - d|)
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact abs_eq_max_neg.symm

/-! ### Section 3: HOSVD Quasi-Optimality, `W`-Tensor Border Rank & Strassen `7` -/

/-- Frobenius norm squared of a `d`-mode tensor. -/
def tFrobSq {d : ℕ} {n : Fin d → ℕ} (T : (∀ k : Fin d, Fin (n k)) → ℝ) : ℝ :=
  ∑ idx : (∀ k : Fin d, Fin (n k)), (T idx) ^ 2

/-- Mode-`k` linear contraction of a `d`-mode tensor by a square matrix `P`. -/
def modeApply {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (P : Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (T : (∀ j : Fin d, Fin (n j)) → ℝ) : (∀ j : Fin d, Fin (n j)) → ℝ :=
  fun idx => ∑ r : Fin (n k), P (idx k) r * T (Function.update idx k r)

/-- Sequential Tucker projection along modes `0, ..., m - 1`. -/
def tuckerProjAux {d : ℕ} {n : Fin d → ℕ}
    (Ps : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) ℝ) :
    ℕ → ((∀ j : Fin d, Fin (n j)) → ℝ) → ((∀ j : Fin d, Fin (n j)) → ℝ)
  | 0, T => T
  | m + 1, T =>
      if hm : m < d then modeApply ⟨m, hm⟩ (Ps ⟨m, hm⟩) (tuckerProjAux Ps m T)
      else tuckerProjAux Ps m T

/-- `2 × 2 × 2` `W`-tensor `e₀⊗e₀⊗e₁ + e₀⊗e₁⊗e₀ + e₁⊗e₀⊗e₀`. -/
def wTensor (i j k : Fin 2) : ℝ :=
  if i.val + j.val + k.val = 1 then 1 else 0

/-- Strassen (1969) `2 × 2` matrix multiplication using exactly `7` scalar multiplications. -/
def strassenMul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  let m1 := (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
  let m2 := (A 1 0 + A 1 1) * B 0 0
  let m3 := A 0 0 * (B 0 1 - B 1 1)
  let m4 := A 1 1 * (B 1 0 - B 0 0)
  let m5 := (A 0 0 + A 0 1) * B 1 1
  let m6 := (A 1 0 - A 0 0) * (B 0 0 + B 0 1)
  let m7 := (A 0 1 - A 1 1) * (B 1 0 + B 1 1)
  ![![m1 + m4 - m5 + m7, m3 + m5], ![m2 + m4, m1 - m2 + m3 + m6]]

private lemma modeApply_orth_pyth {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    {P : Matrix (Fin (n k)) (Fin (n k)) ℝ} (hPsymm : Pᵀ = P) (hPidem : P * P = P)
    (T U : (∀ j : Fin d, Fin (n j)) → ℝ) :
    (∑ idx, (T idx - modeApply k P T idx) * modeApply k P U idx = 0) ∧
    tFrobSq (modeApply k P U) ≤ tFrobSq U := by
  let e : (∀ j : Fin d, Fin (n j)) ≃ (Fin (n k) × (∀ j : {j : Fin d // j ≠ k}, Fin (n j.val))) :=
    { toFun := fun idx => (idx k, fun j => idx j.val)
      invFun := fun p j => if h : j = k then h ▸ p.1 else p.2 ⟨j, h⟩
      left_inv := fun idx => by
        funext j; by_cases h : j = k
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, rest⟩ => by
        ext
        · simp
        · rename_i j; simp [j.property] }
  have hupd : ∀ (a r : Fin (n k)) (rest : ∀ j : {j : Fin d // j ≠ k}, Fin (n j.val)),
      Function.update (e.symm (a, rest)) k r = e.symm (r, rest) := by
    intro a r rest; funext j
    by_cases h : j = k
    · subst h; simp [e]
    · simp [e, h]
  have hadj : ∀ X Y : (∀ j : Fin d, Fin (n j)) → ℝ,
      ∑ idx, X idx * modeApply k P Y idx = ∑ idx, modeApply k P X idx * Y idx := by
    intro X Y
    rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun rest _ => ?_
    simp only [modeApply, Finset.mul_sum, Finset.sum_mul, e, Equiv.coe_fn_symm_mk, dite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
    have h1 : Function.update (fun j => if h : j = k then h ▸ a else rest ⟨j, h⟩) k r =
        fun j => if h : j = k then h ▸ r else rest ⟨j, h⟩ := hupd a r rest
    have h2 : Function.update (fun j => if h : j = k then h ▸ r else rest ⟨j, h⟩) k a =
        fun j => if h : j = k then h ▸ a else rest ⟨j, h⟩ := hupd r a rest
    have hP : P a r = P r a := by
      have := congrFun (congrFun hPsymm r) a; simpa using this
    rw [h1, h2, hP]; ring
  have hidem : ∀ X : (∀ j : Fin d, Fin (n j)) → ℝ,
      modeApply k P (modeApply k P X) = modeApply k P X := by
    intro X; funext idx
    simp only [modeApply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hmul : ∑ r : Fin (n k), P (idx k) r * P r s = P (idx k) s := by
      have := congrFun (congrFun hPidem (idx k)) s; simpa [Matrix.mul_apply] using this
    rw [← hmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Function.update_idem, mul_assoc]
  have horth_any : ∀ X Y : (∀ j : Fin d, Fin (n j)) → ℝ,
      ∑ idx, (X idx - modeApply k P X idx) * modeApply k P Y idx = 0 := by
    intro X Y
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← hadj X (modeApply k P Y), hidem Y]
    exact sub_self _
  refine ⟨horth_any T U, ?_⟩
  have hpyth : tFrobSq U =
      tFrobSq (fun idx => U idx - modeApply k P U idx) + tFrobSq (modeApply k P U) := by
    have hsplit : ∀ idx, U idx = (U idx - modeApply k P U idx) + modeApply k P U idx := fun idx =>
      by ring
    calc tFrobSq U = ∑ idx, ((U idx - modeApply k P U idx) + modeApply k P U idx) ^ 2 := by
            simp only [tFrobSq]; exact Finset.sum_congr rfl fun idx _ => by rw [← hsplit idx]
      _ = tFrobSq (fun idx => U idx - modeApply k P U idx) + tFrobSq (modeApply k P U) +
            2 * ∑ idx, (U idx - modeApply k P U idx) * modeApply k P U idx := by
            simp only [tFrobSq, Finset.mul_sum]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun idx _ => by ring
      _ = _ := by rw [horth_any U U, mul_zero, add_zero]
  have hnn : 0 ≤ tFrobSq (fun idx => U idx - modeApply k P U idx) :=
    Finset.sum_nonneg fun idx _ => sq_nonneg _
  linarith

/-- **Theorem 3 (`tensor_hosvd_border_rank_and_strassen`)**:
1. Exact `d`-mode HOSVD / Tucker sequential projection Pythagorean bound
   `‖𝒯 - 𝒫 𝒯‖_F² ≤ ∑_k ‖𝒯 - P_k^{(k)} 𝒯‖_F²` and `√d` quasi-optimality.
2. Strict `2 × 2 × 2` `W`-tensor separation: border rank `≤ 2` vs. CP rank `≥ 3`.
3. Exact Strassen (1969) `2 × 2` matrix multiplication over ANY `CommRing R` (`7^k < 8^k`). -/
theorem tensor_hosvd_border_rank_and_strassen :
    -- (1) Exact d-mode HOSVD / Tucker Pythagorean bound & √d quasi-optimality
    (∀ (d : ℕ) (n : Fin d → ℕ) (Ps : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) ℝ)
       (T : (∀ j : Fin d, Fin (n j)) → ℝ) (ε : ℝ),
      (∀ k, (Ps k)ᵀ = Ps k ∧ Ps k * Ps k = Ps k) →
      (∀ k, tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) ≤ ε ^ 2) →
      tFrobSq (fun idx => T idx - tuckerProjAux Ps d T idx) ≤
        ∑ k : Fin d, tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) ∧
      (0 ≤ ε →
        Real.sqrt (tFrobSq (fun idx => T idx - tuckerProjAux Ps d T idx)) ≤
          Real.sqrt (d : ℝ) * ε)) ∧
    -- (2) W-tensor border rank ≤ 2 vs CP rank ≥ 3
    ((∀ i j k : Fin 2,
      Tendsto (fun ε : ℝ => ε⁻¹ *
        ((if i = 0 then 1 else ε) * (if j = 0 then 1 else ε) * (if k = 0 then 1 else ε) -
         (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0) * (if k = 0 then 1 else 0)))
        (𝓝[>] (0 : ℝ)) (𝓝 (wTensor i j k))) ∧
     ¬ ∃ u1 v1 w1 u2 v2 w2 : Fin 2 → ℝ,
        ∀ i j k : Fin 2, wTensor i j k = u1 i * v1 j * w1 k + u2 i * v2 j * w2 k) ∧
    -- (3) Exact Strassen (1969) 2×2 bilinear rank ≤ 7 over ANY CommRing R
    (∀ {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R),
      strassenMul A B = A * B) ∧
    (∀ k : ℕ, 1 ≤ k → 7 ^ k < 8 ^ k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d n Ps T ε hP hε
    have hstep : ∀ m : ℕ, m ≤ d →
        tFrobSq (fun idx => T idx - tuckerProjAux Ps m T idx) ≤
          ∑ k : Fin d, if k.val < m then
            tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) else 0 := by
      intro m
      induction m with
      | zero =>
        intro _; simp [tuckerProjAux, tFrobSq]
      | succ m ih =>
        intro hmd
        have hm : m < d := by omega
        have hIH := ih (by omega)
        let S := tuckerProjAux Ps m T
        let P := Ps ⟨m, hm⟩
        have ⟨horth, hnonexp⟩ := modeApply_orth_pyth ⟨m, hm⟩ (hP ⟨m, hm⟩).1 (hP ⟨m, hm⟩).2
          T (fun idx => T idx - S idx)
        have hdecomp : ∀ idx, T idx - tuckerProjAux Ps (m + 1) T idx =
            (T idx - modeApply ⟨m, hm⟩ P T idx) +
              modeApply ⟨m, hm⟩ P (fun j => T j - S j) idx := by
          intro idx
          simp only [tuckerProjAux, hm, dite_true, modeApply, mul_sub, Finset.sum_sub_distrib]
          ring
        have hpyth : tFrobSq (fun idx => T idx - tuckerProjAux Ps (m + 1) T idx) =
            tFrobSq (fun idx => T idx - modeApply ⟨m, hm⟩ P T idx) +
              tFrobSq (modeApply ⟨m, hm⟩ P (fun j => T j - S j)) := by
          have hcross : ∑ idx, 2 * (T idx - modeApply ⟨m, hm⟩ P T idx) *
              modeApply ⟨m, hm⟩ P (fun j => T j - S j) idx = 0 := by
            calc ∑ idx, 2 * (T idx - modeApply ⟨m, hm⟩ P T idx) *
                    modeApply ⟨m, hm⟩ P (fun j => T j - S j) idx
                = 2 * ∑ idx, (T idx - modeApply ⟨m, hm⟩ P T idx) *
                    modeApply ⟨m, hm⟩ P (fun j => T j - S j) idx := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun idx _ => by ring
              _ = 0 := by rw [horth, mul_zero]
          simp only [tFrobSq, hdecomp, add_sq, Finset.sum_add_distrib]
          linarith
        rw [hpyth]
        have hsum_eq : (∑ k : Fin d, if k.val < m + 1 then
            tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) else 0) =
            (∑ k : Fin d, if k.val < m then
              tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) else 0) +
            tFrobSq (fun idx => T idx - modeApply ⟨m, hm⟩ P T idx) := by
          have hpt : ∀ k : Fin d,
              (if k.val < m + 1 then tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) else 0) =
              (if k.val < m then tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) else 0) +
              (if k = ⟨m, hm⟩ then tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) else 0) := by
            intro k
            by_cases h1 : k.val < m
            · have h2 : k.val < m + 1 := by omega
              have h3 : k ≠ ⟨m, hm⟩ := fun h => by rw [h] at h1; simp at h1
              simp [h1, h2, h3]
            · by_cases h3 : k = ⟨m, hm⟩
              · subst h3; simp
              · have hne : k.val ≠ m := fun h => h3 (Fin.ext h)
                have h2 : ¬ k.val < m + 1 := by omega
                simp [h1, h2, h3]
          simp_rw [hpt]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [P]
        linarith
    have hmain : tFrobSq (fun idx => T idx - tuckerProjAux Ps d T idx) ≤
        ∑ k : Fin d, tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) := by
      have h := hstep d le_rfl
      simpa using h
    refine ⟨hmain, fun hε0 => ?_⟩
    have hbd : tFrobSq (fun idx => T idx - tuckerProjAux Ps d T idx) ≤ (d : ℝ) * ε ^ 2 := by
      calc tFrobSq (fun idx => T idx - tuckerProjAux Ps d T idx)
          ≤ ∑ k : Fin d, tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) := hmain
        _ ≤ ∑ _k : Fin d, ε ^ 2 := Finset.sum_le_sum (f := fun k : Fin d =>
            tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx)) fun k _ => hε k
        _ = (d : ℝ) * ε ^ 2 := by simp
    calc Real.sqrt (tFrobSq (fun idx => T idx - tuckerProjAux Ps d T idx))
        ≤ Real.sqrt ((d : ℝ) * ε ^ 2) := Real.sqrt_le_sqrt hbd
      _ = Real.sqrt (d : ℝ) * Real.sqrt (ε ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
      _ = Real.sqrt (d : ℝ) * ε := by rw [Real.sqrt_sq hε0]
  · constructor
    · intro i j k
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          ε⁻¹ * ((if i = 0 then 1 else ε) * (if j = 0 then 1 else ε) * (if k = 0 then 1 else ε) -
                 (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0) * (if k = 0 then 1 else 0)) =
            wTensor i j k + (if i.val + j.val + k.val = 2 then ε
              else if i.val + j.val + k.val = 3 then ε ^ 2 else 0) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hεne : ε ≠ 0 := ne_of_gt hε
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [wTensor] <;> field_simp [hεne]
      have ht0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have htend : Tendsto (fun ε : ℝ => wTensor i j k +
          (if i.val + j.val + k.val = 2 then ε
            else if i.val + j.val + k.val = 3 then ε ^ 2 else 0))
          (𝓝[>] (0 : ℝ)) (𝓝 (wTensor i j k)) := by
        fin_cases i <;> fin_cases j <;> fin_cases k
        · simpa [wTensor] using tendsto_const_nhds
        · simpa [wTensor] using tendsto_const_nhds
        · simpa [wTensor] using tendsto_const_nhds
        · simpa [wTensor] using ht0.const_add (0 : ℝ)
        · simpa [wTensor] using tendsto_const_nhds
        · simpa [wTensor] using ht0.const_add (0 : ℝ)
        · simpa [wTensor] using ht0.const_add (0 : ℝ)
        · simpa [wTensor] using (ht0.pow 2).const_add (0 : ℝ)
      exact htend.congr' (hev.mono fun _ h => h.symm)
    · rintro ⟨u1, v1, w1, u2, v2, w2, h⟩
      have h000 := h 0 0 0; have h100 := h 1 0 0; have h010 := h 0 1 0; have h110 := h 1 1 0
      have h001 := h 0 0 1; have h101 := h 1 0 1; have h011 := h 0 1 1; have h111 := h 1 1 1
      simp only [wTensor] at h000 h100 h010 h110 h001 h101 h011 h111
      norm_num at h000 h100 h010 h110 h001 h101 h011 h111
      have hdet0 : w1 0 * w2 0 * (u1 0 * u2 1 - u1 1 * u2 0) *
          (v1 0 * v2 1 - v1 1 * v2 0) = -1 :=
        calc w1 0 * w2 0 * (u1 0 * u2 1 - u1 1 * u2 0) * (v1 0 * v2 1 - v1 1 * v2 0)
            = (u1 0 * v1 0 * w1 0 + u2 0 * v2 0 * w2 0) *
                (u1 1 * v1 1 * w1 0 + u2 1 * v2 1 * w2 0) -
              (u1 0 * v1 1 * w1 0 + u2 0 * v2 1 * w2 0) *
                (u1 1 * v1 0 * w1 0 + u2 1 * v2 0 * w2 0) := by ring
          _ = 0 * 0 - 1 * 1 := by rw [← h000, ← h110, ← h010, ← h100]
          _ = -1 := by norm_num
      have hdet1 : w1 1 * w2 1 * (u1 0 * u2 1 - u1 1 * u2 0) *
          (v1 0 * v2 1 - v1 1 * v2 0) = 0 :=
        calc w1 1 * w2 1 * (u1 0 * u2 1 - u1 1 * u2 0) * (v1 0 * v2 1 - v1 1 * v2 0)
            = (u1 0 * v1 0 * w1 1 + u2 0 * v2 0 * w2 1) *
                (u1 1 * v1 1 * w1 1 + u2 1 * v2 1 * w2 1) -
              (u1 0 * v1 1 * w1 1 + u2 0 * v2 1 * w2 1) *
                (u1 1 * v1 0 * w1 1 + u2 1 * v2 0 * w2 1) := by ring
          _ = 1 * 0 - 0 * 0 := by rw [← h001, ← h111, ← h011, ← h101]
          _ = 0 := by norm_num
      have hdu_ne : u1 0 * u2 1 - u1 1 * u2 0 ≠ 0 := fun h0 => by
        rw [h0, mul_zero, zero_mul] at hdet0; norm_num at hdet0
      have hdv_ne : v1 0 * v2 1 - v1 1 * v2 0 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hdet0; norm_num at hdet0
      have hw_zero : w1 1 = 0 ∨ w2 1 = 0 := by
        have : w1 1 * w2 1 = 0 := by
          rcases mul_eq_zero.mp hdet1 with h1 | hdv
          · exact (mul_eq_zero.mp h1).resolve_right hdu_ne
          · exact absurd hdv hdv_ne
        exact mul_eq_zero.mp this
      rcases hw_zero with hw1 | hw2
      · rw [hw1, mul_zero, zero_add] at h001 h101 h011
        have hu20 : u2 0 ≠ 0 := fun hz => by rw [hz, zero_mul, zero_mul] at h001; norm_num at h001
        have hv20 : v2 0 ≠ 0 := fun hz => by rw [hz, mul_zero, zero_mul] at h001; norm_num at h001
        have hw21 : w2 1 ≠ 0 := fun hz => by rw [hz, mul_zero] at h001; norm_num at h001
        have hu21 : u2 1 = 0 := by
          rcases mul_eq_zero.mp h101.symm with h1 | hw
          · exact (mul_eq_zero.mp h1).resolve_right hv20
          · exact absurd hw hw21
        have hv21 : v2 1 = 0 := by
          rcases mul_eq_zero.mp h011.symm with h1 | hw
          · exact (mul_eq_zero.mp h1).resolve_left hu20
          · exact absurd hw hw21
        rw [hu21] at h100 h110
        rw [hv21] at h010 h110
        simp only [zero_mul, mul_zero, add_zero] at h100 h010 h110
        have hcontr : (1 : ℝ) = 0 :=
          calc (1 : ℝ) = 1 * 1 := by norm_num
            _ = (u1 1 * v1 0 * w1 0) * (u1 0 * v1 1 * w1 0) := by rw [← h100, ← h010]
            _ = (u1 1 * v1 1 * w1 0) * (u1 0 * v1 0 * w1 0) := by ring
            _ = 0 := by rw [← h110, zero_mul]
        norm_num at hcontr
      · rw [hw2, mul_zero, add_zero] at h001 h101 h011
        have hu10 : u1 0 ≠ 0 := fun hz => by rw [hz, zero_mul, zero_mul] at h001; norm_num at h001
        have hv10 : v1 0 ≠ 0 := fun hz => by rw [hz, mul_zero, zero_mul] at h001; norm_num at h001
        have hw11 : w1 1 ≠ 0 := fun hz => by rw [hz, mul_zero] at h001; norm_num at h001
        have hu11 : u1 1 = 0 := by
          rcases mul_eq_zero.mp h101.symm with h1 | hw
          · exact (mul_eq_zero.mp h1).resolve_right hv10
          · exact absurd hw hw11
        have hv11 : v1 1 = 0 := by
          rcases mul_eq_zero.mp h011.symm with h1 | hw
          · exact (mul_eq_zero.mp h1).resolve_left hu10
          · exact absurd hw hw11
        rw [hu11] at h100 h110
        rw [hv11] at h010 h110
        simp only [zero_mul, mul_zero, zero_add] at h100 h010 h110
        have hcontr : (1 : ℝ) = 0 :=
          calc (1 : ℝ) = 1 * 1 := by norm_num
            _ = (u2 1 * v2 0 * w2 0) * (u2 0 * v2 1 * w2 0) := by rw [← h100, ← h010]
            _ = (u2 1 * v2 1 * w2 0) * (u2 0 * v2 0 * w2 0) := by ring
            _ = 0 := by rw [← h110, zero_mul]
        norm_num at hcontr
  · intro R _ A B
    ext i j
    fin_cases i <;> fin_cases j <;> simp [strassenMul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro k hk
    exact Nat.pow_lt_pow_left (by norm_num : 7 < 8) (by omega)

/-! ### Section 4: Finite Frame Theory, Naimark Dilation & Concrete Witnesses -/

/-- **Theorem 4 (`parseval_frames_naimark_and_a55_witness`)**:
1. Finite real frame theory (`A ‖x‖² ≤ ∑ (f_k ⬝ᵥ x)² ≤ B ‖x‖²`): SPD frame operator `S`,
   canonical dual frame `f̃_k = S⁻¹ f_k`, exact reconstruction, dual frame bounds, and
   Pythagorean minimum `ℓ₂`-energy coefficient optimality.
2. Full Naimark dilation: every finite Parseval frame `F : Matrix (Fin m) (Fin d) ℝ`
   (`Fᵀ * F = 1`, `d ≤ m`) extends to an orthogonal matrix `U : Matrix (Fin m) (Fin m) ℝ`.
3. Concrete witnesses across all 4 sections. -/
theorem parseval_frames_naimark_and_a55_witness :
    -- (1) Finite real frame theory & minimum ℓ₂-energy dual coefficients
    (∀ (m d : ℕ) (f : Fin m → Fin d → ℝ) (A B : ℝ),
      0 < A → A ≤ B →
      (∀ x : Fin d → ℝ, A * (x ⬝ᵥ x) ≤ ∑ k : Fin m, (f k ⬝ᵥ x) ^ 2 ∧
        ∑ k : Fin m, (f k ⬝ᵥ x) ^ 2 ≤ B * (x ⬝ᵥ x)) →
      let F : Matrix (Fin m) (Fin d) ℝ := fun k i => f k i
      let S : Matrix (Fin d) (Fin d) ℝ := Fᵀ * F
      let fdual : Fin m → Fin d → ℝ := fun k => S⁻¹.mulVec (f k)
      S.IsSymm ∧ IsUnit S ∧
      (∀ x : Fin d → ℝ, ∑ k : Fin m, (fdual k ⬝ᵥ x) • f k = x) ∧
      (∀ x : Fin d → ℝ, ∑ k : Fin m, (f k ⬝ᵥ x) • fdual k = x) ∧
      (∀ x : Fin d → ℝ, B⁻¹ * (x ⬝ᵥ x) ≤ ∑ k : Fin m, (fdual k ⬝ᵥ x) ^ 2 ∧
        ∑ k : Fin m, (fdual k ⬝ᵥ x) ^ 2 ≤ A⁻¹ * (x ⬝ᵥ x)) ∧
      (∀ (x : Fin d → ℝ) (c : Fin m → ℝ), ∑ k : Fin m, c k • f k = x →
        ∑ k : Fin m, (c k) ^ 2 =
          ∑ k : Fin m, (fdual k ⬝ᵥ x) ^ 2 + ∑ k : Fin m, (c k - fdual k ⬝ᵥ x) ^ 2)) ∧
    -- (2) Full Naimark dilation for any Parseval frame F (Fᵀ * F = 1)
    (∀ (m d : ℕ) (F : Matrix (Fin m) (Fin d) ℝ), Fᵀ * F = 1 →
      d ≤ m ∧
      ∃ G : Matrix (Fin m) (Fin (m - d)) ℝ,
        Gᵀ * G = 1 ∧ Fᵀ * G = 0 ∧ F * Fᵀ + G * Gᵀ = 1) ∧
    -- (3) Concrete witnesses across all 4 sections
    (let src3 : Fin 3 → Fin 3 := id
     let tgt3 : Fin 3 → Fin 3 := fun e => ⟨(e.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩
     let L_tw := sheafLaplacian src3 tgt3 (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
       (fun e => if e.val + 1 = 3 then (-1 : Matrix (Fin 2) (Fin 2) ℝ) else 1)
     let L_un := sheafLaplacian src3 tgt3 (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
       (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
     (∀ x, L_tw.mulVec x = 0 → x = 0) ∧
     L_un.mulVec (fun p => (![1, 2] : Fin 2 → ℝ) p.2) = 0 ∧
     cayley ![![(0 : ℝ), -1], ![1, 0]] = ![![0, 1], ![-1, 0]] ∧
     ((maxMin (-1, 1)).1 ^ 2 + (maxMin (-1, 1)).2 ^ 2 = 2 ∧
       (max (0 : ℝ) (-1)) ^ 2 + (max (0 : ℝ) 1) ^ 2 = 1) ∧
     (let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![3, 4]]
      let B : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![1, 5]]
      strassenMul A B = ![![4, 10], ![10, 20]] ∧ A * B ≠ B * A) ∧
     (let F : Matrix (Fin 3) (Fin 2) ℝ :=
        ![![Real.sqrt (2 / 3), 0],
          ![-Real.sqrt (2 / 3) / 2, Real.sqrt 2 / 2],
          ![-Real.sqrt (2 / 3) / 2, -Real.sqrt 2 / 2]]
      let G : Matrix (Fin 3) (Fin 1) ℝ :=
        ![![Real.sqrt (1 / 3)], ![Real.sqrt (1 / 3)], ![Real.sqrt (1 / 3)]]
      Fᵀ * F = 1 ∧ Gᵀ * G = 1 ∧ Fᵀ * G = 0 ∧ F * Fᵀ + G * Gᵀ = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m d f A B hA hAB hframe F S fdual
    have hSsymm : S.IsSymm := by simp [S, Matrix.IsSymm, Matrix.transpose_mul]
    have hSquad : ∀ x : Fin d → ℝ, x ⬝ᵥ S.mulVec x = ∑ k : Fin m, (f k ⬝ᵥ x) ^ 2 := by
      intro x
      calc x ⬝ᵥ (Fᵀ * F).mulVec x
          = (F.mulVec x) ⬝ᵥ (F.mulVec x) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = ∑ k : Fin m, (f k ⬝ᵥ x) ^ 2 := by
              simp [dotProduct, Matrix.mulVec, F, sq]
    have hSu : IsUnit S := by
      refine isUnit_of_mulVec_injective fun u v huv => ?_
      set w := u - v
      have hw : S.mulVec w = 0 := by simp [w, Matrix.mulVec_sub, huv]
      have h0 : A * (w ⬝ᵥ w) ≤ 0 := by
        have := (hframe w).1; rwa [← hSquad w, hw, dotProduct_zero] at this
      have hww : w ⬝ᵥ w = 0 := le_antisymm (by nlinarith)
        (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
      have hw0 : w = 0 := funext fun i => mul_self_eq_zero.mp
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (w j)) |>.mp hww i
          (Finset.mem_univ i))
      exact sub_eq_zero.mp hw0
    have hSud : IsUnit S.det := isUnit_det_of_isUnit hSu
    have hSr : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSud
    have hSl : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSud
    have hSinv_symm : S⁻¹ᵀ = S⁻¹ := by
      calc S⁻¹ᵀ = S⁻¹ * (S * S⁻¹ᵀ) := by rw [← Matrix.mul_assoc, hSl, Matrix.one_mul]
        _ = S⁻¹ := by
              have h1 : S * S⁻¹ᵀ = 1 := by
                have h2 : (S⁻¹ * S)ᵀ = 1 := by rw [hSl, Matrix.transpose_one]
                rw [Matrix.transpose_mul, hSsymm.eq] at h2
                exact h2
              rw [h1, Matrix.mul_one]
    have hcomp : ∀ (x : Fin d → ℝ) (k : Fin m), fdual k ⬝ᵥ x = f k ⬝ᵥ S⁻¹.mulVec x := by
      intro x k
      simp only [fdual]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_eq_mulVec_t, hSinv_symm,
        dotProduct_comm]
    have hrec1 : ∀ x : Fin d → ℝ, ∑ k : Fin m, (fdual k ⬝ᵥ x) • f k = x := by
      intro x; funext i
      calc (∑ k : Fin m, (fdual k ⬝ᵥ x) • f k) i
          = ∑ k : Fin m, Fᵀ i k * (F.mulVec (S⁻¹.mulVec x)) k := by
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcomp x, F,
                Matrix.transpose_apply, Matrix.mulVec]
              exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        _ = (S.mulVec (S⁻¹.mulVec x)) i := by
              change ((Fᵀ).mulVec (F.mulVec (S⁻¹.mulVec x))) i = ((Fᵀ * F).mulVec (S⁻¹.mulVec x)) i
              rw [Matrix.mulVec_mulVec]
        _ = x i := by rw [Matrix.mulVec_mulVec, hSr, Matrix.one_mulVec]
    have hrec2 : ∀ x : Fin d → ℝ, ∑ k : Fin m, (f k ⬝ᵥ x) • fdual k = x := by
      intro x
      have hSx : ∑ k : Fin m, (f k ⬝ᵥ x) • f k = S.mulVec x := by
        funext i
        calc (∑ k : Fin m, (f k ⬝ᵥ x) • f k) i
            = ∑ k : Fin m, Fᵀ i k * (F.mulVec x) k := by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, F,
                  Matrix.transpose_apply, Matrix.mulVec]
                exact Finset.sum_congr rfl fun k _ => mul_comm _ _
          _ = (S.mulVec x) i := by
                change ((Fᵀ).mulVec (F.mulVec x)) i = ((Fᵀ * F).mulVec x) i
                rw [Matrix.mulVec_mulVec]
      calc ∑ k : Fin m, (f k ⬝ᵥ x) • S⁻¹.mulVec (f k)
          = S⁻¹.mulVec (∑ k : Fin m, (f k ⬝ᵥ x) • f k) := by
              simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
        _ = x := by rw [hSx, Matrix.mulVec_mulVec, hSl, Matrix.one_mulVec]
    have hdual_quad : ∀ x : Fin d → ℝ, ∑ k : Fin m, (fdual k ⬝ᵥ x) ^ 2 = x ⬝ᵥ S⁻¹.mulVec x := by
      intro x
      simp_rw [hcomp x]
      rw [← hSquad (S⁻¹.mulVec x), Matrix.mulVec_mulVec, hSr, Matrix.one_mulVec, dotProduct_comm]
    refine ⟨hSsymm, hSu, hrec1, hrec2, fun x => ?_, fun x c hc => ?_⟩
    · rw [hdual_quad x]
      have hSh : S.IsHermitian := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSsymm
      let U : Matrix (Fin d) (Fin d) ℝ := (hSh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
      have ⟨hUtU, hUUt, hspec⟩ := real_symm_spectral_eqs hSh
      have heig_bd : ∀ i : Fin d, A ≤ hSh.eigenvalues i ∧ hSh.eigenvalues i ≤ B := by
        intro i
        let ui : Fin d → ℝ := fun j => U j i
        have hnorm1 : ui ⬝ᵥ ui = 1 := by
          have := congrFun (congrFun hUtU i) i
          simpa [ui, dotProduct, Matrix.mul_apply, Matrix.one_apply] using this
        have hval : ui ⬝ᵥ S.mulVec ui = hSh.eigenvalues i := by
          have h1 : Uᵀ.mulVec ui = Pi.single i 1 := by
            funext k
            have := congrFun (congrFun hUtU k) i
            simpa [ui, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
              Pi.single_apply] using this
          calc ui ⬝ᵥ S.mulVec ui
              = ui ⬝ᵥ (U * Matrix.diagonal hSh.eigenvalues * Uᵀ).mulVec ui := by
                  conv_lhs => rw [hspec]
            _ = (Uᵀ.mulVec ui) ⬝ᵥ (Matrix.diagonal hSh.eigenvalues).mulVec (Uᵀ.mulVec ui) := by
                  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                    Matrix.dotProduct_mulVec, vecMul_eq_mulVec_t]
            _ = hSh.eigenvalues i := by
                  rw [h1]; simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
        have hfui := hframe ui
        rw [← hSquad ui, hval, hnorm1, mul_one, mul_one] at hfui
        exact hfui
      have hSinv_spec : S⁻¹ = U * Matrix.diagonal (fun i => (hSh.eigenvalues i)⁻¹) * Uᵀ := by
        have hm : S * (U * Matrix.diagonal (fun i => (hSh.eigenvalues i)⁻¹) * Uᵀ) = 1 := by
          calc S * (U * Matrix.diagonal (fun i => (hSh.eigenvalues i)⁻¹) * Uᵀ)
              = (U * Matrix.diagonal hSh.eigenvalues * Uᵀ) *
                  (U * Matrix.diagonal (fun i => (hSh.eigenvalues i)⁻¹) * Uᵀ) := by
                    conv_lhs => arg 1; rw [hspec]
            _ = U * (Matrix.diagonal hSh.eigenvalues * (Uᵀ * U) *
                  Matrix.diagonal (fun i => (hSh.eigenvalues i)⁻¹)) * Uᵀ := by
                  simp only [Matrix.mul_assoc]
            _ = U * 1 * Uᵀ := by
                  rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                  congr 2; ext i j
                  by_cases hij : i = j
                  · subst hij
                    have hne : hSh.eigenvalues i ≠ 0 := by linarith [(heig_bd i).1]
                    simp [Matrix.diagonal, hne]
                  · simp [Matrix.diagonal, hij]
            _ = 1 := by rw [Matrix.mul_one, hUUt]
        calc S⁻¹ = S⁻¹ * (S * (U * Matrix.diagonal (fun i => (hSh.eigenvalues i)⁻¹) * Uᵀ)) := by
                rw [hm, Matrix.mul_one]
          _ = U * Matrix.diagonal (fun i => (hSh.eigenvalues i)⁻¹) * Uᵀ := by
                rw [← Matrix.mul_assoc, hSl, Matrix.one_mul]
      have hnorm_eq : (Uᵀ.mulVec x) ⬝ᵥ (Uᵀ.mulVec x) = x ⬝ᵥ x := by
        calc (Uᵀ.mulVec x) ⬝ᵥ (Uᵀ.mulVec x)
            = x ⬝ᵥ (U.mulVec (Uᵀ.mulVec x)) := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_eq_mulVec_t,
                  Matrix.transpose_transpose, dotProduct_comm]
          _ = x ⬝ᵥ x := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
      have hquad_eq : x ⬝ᵥ S⁻¹.mulVec x =
          ∑ i : Fin d, (hSh.eigenvalues i)⁻¹ * ((Uᵀ.mulVec x) i * (Uᵀ.mulVec x) i) := by
        rw [hSinv_spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, vecMul_eq_mulVec_t]
        simp [dotProduct, Matrix.mulVec_diagonal, mul_left_comm, mul_assoc]
      rw [hquad_eq, ← hnorm_eq, dotProduct, Finset.mul_sum, Finset.mul_sum]
      constructor
      · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _)
        exact inv_anti₀ (by linarith [(heig_bd i).1]) (heig_bd i).2
      · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _)
        exact inv_anti₀ hA (heig_bd i).1
    · have horth : ∑ k : Fin m, (fdual k ⬝ᵥ x) * (c k - fdual k ⬝ᵥ x) = 0 := by
        calc ∑ k : Fin m, (fdual k ⬝ᵥ x) * (c k - fdual k ⬝ᵥ x)
            = ∑ k : Fin m, (c k - fdual k ⬝ᵥ x) * (f k ⬝ᵥ S⁻¹.mulVec x) :=
                Finset.sum_congr rfl fun k _ => by rw [hcomp x k, mul_comm]
          _ = (∑ k : Fin m, (c k - fdual k ⬝ᵥ x) • f k) ⬝ᵥ S⁻¹.mulVec x := by
                simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                  Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
          _ = (x - x) ⬝ᵥ S⁻¹.mulVec x := by
                congr 1; simp only [sub_smul, Finset.sum_sub_distrib, hc, hrec1 x]
          _ = 0 := by simp
      have hsplit : ∑ k : Fin m, (c k) ^ 2 =
          ∑ k : Fin m, ((fdual k ⬝ᵥ x) ^ 2 + (c k - fdual k ⬝ᵥ x) ^ 2 +
            2 * ((fdual k ⬝ᵥ x) * (c k - fdual k ⬝ᵥ x))) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, horth,
        mul_zero, add_zero]
  · intro m d F hFtF
    let P : Matrix (Fin m) (Fin m) ℝ := 1 - F * Fᵀ
    have hPsymm : P.IsHermitian := by
      simp [P, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul]
    have hPidem : P * P = P := by
      simp only [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      have : F * Fᵀ * (F * Fᵀ) = F * Fᵀ := by
        calc F * Fᵀ * (F * Fᵀ) = F * (Fᵀ * F) * Fᵀ := by simp only [Matrix.mul_assoc]
          _ = F * Fᵀ := by rw [hFtF, Matrix.mul_one]
      rw [this]; abel
    have htraceP : P.trace = (m : ℝ) - (d : ℝ) := by
      have h1 : (F * Fᵀ).trace = (Fᵀ * F).trace := Matrix.trace_mul_comm F Fᵀ
      simp [P, Matrix.trace_sub, h1, hFtF]
    let U : Matrix (Fin m) (Fin m) ℝ := (hPsymm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    have ⟨hUtU, hUUt, hspec⟩ := real_symm_spectral_eqs hPsymm
    have heig01 : ∀ i : Fin m, hPsymm.eigenvalues i = 0 ∨ hPsymm.eigenvalues i = 1 := by
      intro i
      have hsq : U * Matrix.diagonal (fun j => hPsymm.eigenvalues j ^ 2) * Uᵀ =
          U * Matrix.diagonal hPsymm.eigenvalues * Uᵀ := by
        calc U * Matrix.diagonal (fun j => hPsymm.eigenvalues j ^ 2) * Uᵀ
            = (U * Matrix.diagonal hPsymm.eigenvalues * Uᵀ) *
                (U * Matrix.diagonal hPsymm.eigenvalues * Uᵀ) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul,
                  ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
                congr 2; ext r c; by_cases hrc : r = c <;> simp [Matrix.diagonal, hrc, sq]
          _ = P * P := by rw [← hspec]
          _ = P := hPidem
          _ = _ := hspec
      have hdiag : Matrix.diagonal (fun j => hPsymm.eigenvalues j ^ 2) =
          Matrix.diagonal hPsymm.eigenvalues := by
        have hconj : ∀ D : Matrix (Fin m) (Fin m) ℝ, Uᵀ * (U * D * Uᵀ) * U = D := fun D => by
          calc Uᵀ * (U * D * Uᵀ) * U
              = (Uᵀ * U) * D * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
            _ = D := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
        rw [← hconj (Matrix.diagonal (fun j => hPsymm.eigenvalues j ^ 2)), hsq, hconj]
      have hi := congrFun (congrFun hdiag i) i
      simp only [Matrix.diagonal_apply_eq] at hi
      exact (mul_eq_zero.mp (by linarith : hPsymm.eigenvalues i * (hPsymm.eigenvalues i - 1) = 0)).imp_right
        sub_eq_zero.mp
    let ones : Finset (Fin m) := Finset.univ.filter (fun i => hPsymm.eigenvalues i = 1)
    have hcard_eq : (ones.card : ℝ) = (m : ℝ) - (d : ℝ) := by
      have htr : P.trace = ∑ i : Fin m, hPsymm.eigenvalues i := by
        calc P.trace
            = (U * Matrix.diagonal hPsymm.eigenvalues * Uᵀ).trace := by
                conv_lhs => rw [hspec]
          _ = (Uᵀ * (U * Matrix.diagonal hPsymm.eigenvalues)).trace := Matrix.trace_mul_comm _ _
          _ = (Matrix.diagonal hPsymm.eigenvalues).trace := by
                rw [← Matrix.mul_assoc, hUtU, Matrix.one_mul]
          _ = ∑ i : Fin m, hPsymm.eigenvalues i := Matrix.trace_diagonal _
      have hsum : ∑ i : Fin m, hPsymm.eigenvalues i = (ones.card : ℝ) := by
        calc ∑ i : Fin m, hPsymm.eigenvalues i
            = ∑ i : Fin m, if hPsymm.eigenvalues i = 1 then (1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun i _ => by
                  rcases heig01 i with h | h <;> simp [h]
          _ = (ones.card : ℝ) := by simp [ones]
      linarith [htraceP]
    have hdm : d ≤ m := by
      have : (0 : ℝ) ≤ (m : ℝ) - (d : ℝ) := by rw [← hcard_eq]; exact Nat.cast_nonneg _
      have : (d : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this
    have hcard_nat : ones.card = m - d := by
      have h : (ones.card : ℝ) = ((m - d : ℕ) : ℝ) := by
        rw [hcard_eq, Nat.cast_sub hdm]
      exact_mod_cast h
    let e : Fin (m - d) ≃ ones := (Fintype.equivFinOfCardEq (by simp [hcard_nat])).symm
    let G : Matrix (Fin m) (Fin (m - d)) ℝ := fun r j => U r (e j).val
    refine ⟨hdm, G, ?_, ?_, ?_⟩
    · ext i j
      have := congrFun (congrFun hUtU (e i).val) (e j).val
      have hij : (e i).val = (e j).val ↔ i = j := by
        constructor
        · intro h; exact e.injective (Subtype.ext h)
        · intro h; rw [h]
      simpa [G, Matrix.mul_apply, Matrix.one_apply, hij] using this
    · have hPF : P * F = 0 := by
        simp only [P, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hFtF, Matrix.mul_one,
          sub_self]
      have hPG : P * G = G := by
        ext r j
        have h1 : Uᵀ.mulVec (fun s => U s (e j).val) = Pi.single (e j).val 1 := by
          funext k
          have := congrFun (congrFun hUtU k) (e j).val
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
            Pi.single_apply] using this
        have h2 : P.mulVec (fun s => U s (e j).val) = fun s => U s (e j).val := by
          have hlam : hPsymm.eigenvalues (e j).val = 1 := (Finset.mem_filter.mp (e j).property).2
          calc P.mulVec (fun s => U s (e j).val)
              = (U * Matrix.diagonal hPsymm.eigenvalues * Uᵀ).mulVec (fun s => U s (e j).val) := by
                  conv_lhs => rw [hspec]
            _ = U.mulVec ((Matrix.diagonal hPsymm.eigenvalues).mulVec (Uᵀ.mulVec (fun s => U s (e j).val))) := by
                  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = U.mulVec (Pi.single (e j).val 1) := by
                  rw [h1]
                  congr 1; funext k
                  by_cases hk : k = (e j).val
                  · subst hk; simp [Matrix.mulVec_diagonal, hlam]
                  · simp [Matrix.mulVec_diagonal, Pi.single_apply, hk]
            _ = fun s => U s (e j).val := by
                  funext s; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        exact congrFun h2 r
      calc Fᵀ * G = Fᵀ * (P * G) := by rw [hPG]
        _ = (P * F)ᵀ * G := by
              have hPeq : Pᵀ = P := by
                simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hPsymm.eq
              rw [Matrix.transpose_mul, hPeq, Matrix.mul_assoc]
        _ = 0 := by rw [hPF, Matrix.transpose_zero, Matrix.zero_mul]
    · have hGGt : G * Gᵀ = P := by
        conv_rhs => rw [hspec]
        ext r c
        simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
        calc ∑ j : Fin (m - d), U r (e j).val * U c (e j).val
            = ∑ k ∈ ones, U r k * U c k := by
                rw [← Finset.sum_attach ones (fun k => U r k * U c k)]
                exact Fintype.sum_equiv e (fun j => U r (e j).val * U c (e j).val)
                  (fun k => U r k.val * U c k.val) (fun _ => rfl)
          _ = ∑ k : Fin m, (if hPsymm.eigenvalues k = 1 then U r k * U c k else 0) := by
                dsimp only [ones]; rw [Finset.sum_filter]
          _ = ∑ k : Fin m, (∑ l : Fin m, U r l * (if l = k then hPsymm.eigenvalues l else 0)) *
                U c k := by
                refine Finset.sum_congr rfl fun k _ => ?_
                have hinner : ∑ l : Fin m, U r l * (if l = k then hPsymm.eigenvalues l else 0) =
                    U r k * hPsymm.eigenvalues k := by
                  rw [Finset.sum_eq_single k]
                  · simp
                  · intro l _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ k) h
                rw [hinner]
                rcases heig01 k with h | h <;> simp [h]
      rw [hGGt]; simp [P]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx0
      have hsec := (sheaf_laplacian_psd_and_ker 3 3 2 _ _ _ _).2.2.2 x |>.mp hx0
      have h0 := hsec 0; have h1 := hsec 1; have h2 := hsec 2
      funext ⟨v, a⟩
      have h0a := congrFun h0 a; have h1a := congrFun h1 a; have h2a := congrFun h2 a
      simp only [stalkSlice, id_eq, Matrix.one_mulVec, Matrix.neg_mulVec, Pi.neg_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ite_true, ite_false,
        show ¬((0 : ℕ) + 1 = 3) by norm_num, show ¬((1 : ℕ) + 1 = 3) by norm_num,
        show ((2 : ℕ) + 1 = 3) by norm_num] at h0a h1a h2a
      change x (0, a) = x (1, a) at h0a
      change x (1, a) = x (2, a) at h1a
      change x (2, a) = -x (0, a) at h2a
      fin_cases v <;> dsimp <;> linarith
    · refine (sheaf_laplacian_psd_and_ker 3 3 2 _ _ _ _).2.2.2 _ |>.mpr fun e => ?_
      funext a; simp [stalkSlice]
    · have hinv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + ![![0, -1], ![1, 0]])⁻¹ =
          ![![1 / 2, 1 / 2], ![-1 / 2, 1 / 2]] := by
        have hm : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + ![![0, -1], ![1, 0]]) *
            ![![1 / 2, 1 / 2], ![-1 / 2, 1 / 2]] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
        have hu := isUnit_det_of_isUnit (isUnit_one_add_skew (A := ![![(0 : ℝ), -1], ![1, 0]])
          (by ext i j; fin_cases i <;> fin_cases j <;> norm_num))
        calc ((1 : Matrix (Fin 2) (Fin 2) ℝ) + ![![0, -1], ![1, 0]])⁻¹
            = _ * (((1 : Matrix (Fin 2) (Fin 2) ℝ) + ![![0, -1], ![1, 0]]) *
                ![![1 / 2, 1 / 2], ![-1 / 2, 1 / 2]]) := by rw [hm, Matrix.mul_one]
          _ = ![![1 / 2, 1 / 2], ![-1 / 2, 1 / 2]] := by
                rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      rw [cayley, hinv]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · constructor <;> norm_num [maxMin]
    · constructor
      · ext i j; fin_cases i <;> fin_cases j <;> norm_num [strassenMul]
      · intro heq
        have := congrFun (congrFun heq 0) 0
        norm_num [Matrix.mul_apply, Fin.sum_univ_two] at this
    · have hs2 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      have hs1 : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h12 : Real.sqrt (2 / 3) * Real.sqrt 2 = 2 * Real.sqrt (1 / 3) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
        have : (2 / 3 : ℝ) * 2 = 4 * (1 / 3) := by norm_num
        rw [this, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three]
        · ring_nf; rw [hs2]; norm_num
        · ring
        · ring
        · ring_nf; rw [hs2, hsq2]; norm_num
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three]
        ring_nf; rw [hs1]; norm_num
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one] <;>
          ring_nf <;>
          simp only [hs2, hs1, hsq2, h12] <;> norm_num

end TheoryLab.NNSubRiemannian.A55
