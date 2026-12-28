import Mathlib
import TheoryLab.NNSubRiemannian.A49HarmonicCirculantAliasingAndHaar

/-!
# A52 (`A-17` | NEW Level-2 Frontier: RKHS/Kernel Geometry, Zaslavsky ReLU Linear-Region Bounds, Tropical Rational Equivalence & Achlioptas/JL Embeddings)

Opens brand-new Level-2 frontier **`A-17`** (**236th Lean file**), uniting four core geometric
theorems of representation theory, deep-network expressivity, and dimensionality reduction:

1. **RKHS / Schur Product Theorem, Representer Theorem, KRR & Finite Bochner
   (`rkhs_schur_bochner_and_representer`)**:
   - Self-contained **Schur Hadamard-Product Theorem** (`A, B ⪰ 0 ⇒ A ⊙ B ⪰ 0` via spectral
     decomposition of `B`), Hadamard-power & entrywise `exp(c • K)` PSD closure, and the
     **Gaussian RBF kernel** `exp(-γ ‖x_i - x_j‖₂²)` PSD theorem for all `γ ≥ 0`.
   - **Aronszajn Finite-Sample Representer Theorem** in ANY real inner product space `H`
     (zero completeness required!) via self-contained Gram–Schmidt projection (`gsProj`): every
     global minimizer of `ℓ(⟪f, x_i⟫) + g(‖f‖²)` (`g` strictly increasing) lies in
     `span {x_1, ..., x_n}`.
   - Exact **Kernel Ridge Regression** `(K + λ I)⁻¹ y` optimality & prediction uniqueness (`λ > 0`).
   - **Finite Bochner's Theorem on `ZMod N`** (reusing `A49.dft_plancherel`, `A49.dft_circConv`,
     `A49.dft_eChar_mode`): a Hermitian circulant kernel on `ZMod N` is PSD iff all its DFT
     coefficients are real and nonnegative!

2. **Zaslavsky / Buck Hyperplane-Arrangement & ReLU Linear-Region Bounds
   (`zaslavsky_and_relu_linear_regions`)**:
   - Universal **Buck/Zaslavsky sign-vector upper bound** `|signVecs m d H| ≤ ∑_{j=0}^d C(m, j)`
     for ALL `m, d : ℕ` and arbitrary affine hyperplanes (NO general-position assumption!), proved
     via exact convex-combination zero-crossing restriction (`t = (-h_-)/(h_+ - h_-)`) and
     `Fin.insertNth`!
   - Exact 1D tightness (`m + 1 = buck m 1`) for any `m` strictly increasing thresholds.
   - 1-layer width-`m` ReLU activation-pattern bound `≤ buck m d`, and 1D depth-`L` width-`2`
     sawtooth composition yielding `2^L` alternating `0/1` breakpoints vs. 1-layer `≤ m + 1`.

3. **Tropical Max-Plus Algebra & Exact ReLU-Network Equivalence
   (`relu_tropical_rational_equiv`)**:
   - Nonempty finite `TropPoly d` closure under `max`, `+`, and nonnegative scaling `c ≥ 0`,
     convexity, and `≤ |S|` affine-piece covering.
   - Exact bidirectional **Zhang–Naitzat–Lim (2018) equivalence**: every arbitrary-depth/width
     feedforward `ReLUNet d` AST equals `P.eval - Q.eval` for two tropical polynomials `P, Q`, and
     conversely every `P - Q` is realized by a `ReLUNet d`!

4. **Achlioptas / Rademacher Random Projections & JL Metric Embeddings
   (`achlioptas_jl_and_a52_witness`)**:
   - Exact unbiasedness `𝔼_R[‖A x‖₂²] = ‖x‖₂²` and exact variance
     `Var_R(‖A x‖₂²) = (2 / k) (‖x‖₂⁴ - ∑ x_j⁴) ≤ (2 / k) ‖x‖₂⁴` (strict `<` whenever `x` has at
     least 2 nonzero coordinates!).
   - Exact sub-Gaussian `cosh` MGF bound `𝔼_r[exp(s ∑ r_j x_j)] = ∏ cosh(s x_j) ≤ exp(s² ‖x‖₂²/2)`.
   - Deterministic `N`-point **`(1 ± ε)` Johnson–Lindenstrauss embedding** existence via Chebyshev
     union bound whenever `k ε² > N (N - 1)`.
   - Concrete witnesses: `3 × 3` Gaussian RBF PSD on `ℝ²`, `2D` 3-line arrangement achieving
     `7 = C(3,0)+C(3,1)+C(3,2)`, tropical split of `|x|`, and `d = 2, k = 4` Achlioptas variance
     drop `1 < 2`.
-/

namespace TheoryLab.NNSubRiemannian.A52

open scoped BigOperators Matrix
open Filter Topology
open TheoryLab.NNSubRiemannian.A49

/-! ## Section 1: Schur Product, Gaussian RBF, Representer Theorem, KRR & Finite Bochner -/

/-- Entrywise (Hadamard) product of two real `n × n` matrices. -/
def hadamard {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A i j * B i j

/-- Entrywise `p`-th Hadamard power of a real `n × n` matrix. -/
def hadamardPow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (A i j) ^ p

/-- Symmetric positive-semidefinite predicate on real `n × n` matrices. -/
def IsSymPSD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j

/-- **Schur Hadamard-Product Theorem**: `A, B ⪰ 0 ⇒ A ⊙ B ⪰ 0` (via spectral decomposition of `B`). -/
theorem schur_hadamard_psd {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSymPSD A) (hB : IsSymPSD B) : IsSymPSD (hadamard A B) := by
  have hsym : (hadamard A B).IsSymm := by
    ext i j
    change A j i * B j i = A i j * B i j
    have ha : A j i = A i j := congrFun (congrFun hA.1 i) j
    have hb : B j i = B i j := congrFun (congrFun hB.1 i) j
    rw [ha, hb]
  refine ⟨hsym, fun x => ?_⟩
  have hBh : B.IsHermitian := by
    ext i j
    change B j i = B i j
    exact congrFun (congrFun hB.1 i) j
  let U : Matrix (Fin n) (Fin n) ℝ := (hBh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hBspec : ∀ i j : Fin n, B i j = ∑ k : Fin n, hBh.eigenvalues k * U i k * U j k := by
    intro i j
    have hsp : B = U * Matrix.diagonal hBh.eigenvalues * Uᵀ := by
      have h0 := hBh.spectral_theorem
      change B = U * Matrix.diagonal (fun k => (hBh.eigenvalues k : ℝ)) * star U at h0
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h0
    have hent : B i j = (U * Matrix.diagonal hBh.eigenvalues * Uᵀ) i j := congrFun (congrFun hsp i) j
    rw [hent, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply]
    have hdiag : ∑ l : Fin n, U i l * Matrix.diagonal hBh.eigenvalues l k =
        U i k * hBh.eigenvalues k := by simp [Matrix.diagonal_apply]
    rw [hdiag, Matrix.transpose_apply]; ring
  have hlam_nn : ∀ k : Fin n, 0 ≤ hBh.eigenvalues k := by
    intro k
    let vk : Fin n → ℝ := fun i => U i k
    have hq := hB.2 vk
    have horth : ∀ l m : Fin n, ∑ i : Fin n, U i l * U i m = if l = m then 1 else 0 := by
      intro l m
      have hU : star U * U = 1 := (Unitary.mem_iff.mp hBh.eigenvectorUnitary.2).1
      have hent := congrFun (congrFun hU l) m
      rw [Matrix.mul_apply] at hent
      simpa [Matrix.one_apply, mul_comm] using hent
    have hval : ∑ i : Fin n, ∑ j : Fin n, vk i * B i j * vk j = hBh.eigenvalues k := by
      simp_rw [hBspec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans ∑ l : Fin n, hBh.eigenvalues l *
          (∑ i : Fin n, U i l * vk i) * (∑ j : Fin n, U j l * vk j)
      · conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · have h1 : ∀ l : Fin n, ∑ i : Fin n, U i l * vk i = if l = k then 1 else 0 := fun l => horth l k
        simp_rw [h1]
        simp
    linarith
  have hexp : ∑ i : Fin n, ∑ j : Fin n, x i * hadamard A B i j * x j =
      ∑ k : Fin n, hBh.eigenvalues k *
        ∑ i : Fin n, ∑ j : Fin n, (x i * U i k) * A i j * (x j * U j k) := by
    unfold hadamard
    trans ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, x i * (hBh.eigenvalues k * U i k * U j k * A i j) * x j
    · refine Finset.sum_congr rfl fun i _ => ?_
      trans ∑ j : Fin n, ∑ k : Fin n, x i * (hBh.eigenvalues k * U i k * U j k * A i j) * x j
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hBspec i j, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexp]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hlam_nn k) (hA.2 fun i => x i * U i k)

lemma hadamardPow_psd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSymPSD A) :
    ∀ p : ℕ, IsSymPSD (hadamardPow A p) := by
  intro p
  induction p with
  | zero =>
    refine ⟨by ext i j; simp [hadamardPow], fun x => ?_⟩
    have : ∑ i : Fin n, ∑ j : Fin n, x i * hadamardPow A 0 i j * x j = (∑ i : Fin n, x i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [hadamardPow]
    rw [this]; exact sq_nonneg _
  | succ p ih =>
    have heq : hadamardPow A (p + 1) = hadamard A (hadamardPow A p) := by
      ext i j; simp [hadamardPow, hadamard, pow_succ']
    rw [heq]; exact schur_hadamard_psd hA ih

lemma exp_kernel_psd {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hK : IsSymPSD K) (hc : 0 ≤ c) :
    IsSymPSD (fun i j => Real.exp (c * K i j)) := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have : K j i = K i j := congrFun (congrFun hK.1 i) j
    change Real.exp (c * K j i) = Real.exp (c * K i j)
    rw [this]
  · let S : ℕ → ℝ := fun M =>
      ∑ i : Fin n, ∑ j : Fin n, x i * (∑ p ∈ Finset.range M, (c * K i j) ^ p / (p.factorial : ℝ)) * x j
    have hnn : ∀ M : ℕ, 0 ≤ S M := by
      intro M
      have heq : S M = ∑ p ∈ Finset.range M,
          (c ^ p / (p.factorial : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, x i * hadamardPow K p i j * x j := by
        dsimp only [S, hadamardPow]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
      rw [heq]
      refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ ((hadamardPow_psd hK p).2 x)
      exact div_nonneg (pow_nonneg hc p) (Nat.cast_nonneg _)
    have htend_entry : ∀ i j : Fin n,
        Tendsto (fun M => ∑ p ∈ Finset.range M, (c * K i j) ^ p / (p.factorial : ℝ))
          atTop (nhds (Real.exp (c * K i j))) := by
      intro i j
      have hhs : HasSum (fun p : ℕ => (c * K i j) ^ p / (p.factorial : ℝ)) (Real.exp (c * K i j)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp ℝ (c * K i j)
      exact hhs.tendsto_sum_nat
    have htend : Tendsto S atTop (nhds (∑ i : Fin n, ∑ j : Fin n, x i * Real.exp (c * K i j) * x j)) :=
      tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
        ((htend_entry i j).const_mul (x i)).mul_const (x j)
    exact ge_of_tendsto' htend hnn

/-- **Gaussian RBF Kernel PSD Theorem**: `K_{ij} = exp(-γ ‖x_i - x_j‖₂²)` is PSD for all `γ ≥ 0`. -/
theorem gaussian_rbf_kernel_psd {n d : ℕ} (x : Fin n → Fin d → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsSymPSD (fun i j => Real.exp (-γ * ∑ r : Fin d, (x i r - x j r) ^ 2)) := by
  let G : Matrix (Fin n) (Fin n) ℝ := fun i j => ∑ r : Fin d, x i r * x j r
  have hG : IsSymPSD G := by
    refine ⟨by ext i j; change ∑ r, x j r * x i r = ∑ r, x i r * x j r; exact Finset.sum_congr rfl fun r _ => mul_comm (x j r) (x i r), fun α => ?_⟩
    have : ∑ i : Fin n, ∑ j : Fin n, α i * G i j * α j =
        ∑ r : Fin d, (∑ i : Fin n, α i * x i r) ^ 2 := by
      dsimp only [G]
      have hl : ∑ i : Fin n, ∑ j : Fin n, α i * (∑ r : Fin d, x i r * x j r) * α j =
          ∑ r : Fin d, ∑ i : Fin n, ∑ j : Fin n, (α i * x i r) * (α j * x j r) := by
        trans ∑ i : Fin n, ∑ r : Fin d, ∑ j : Fin n, (α i * x i r) * (α j * x j r)
        · refine Finset.sum_congr rfl fun i _ => ?_
          trans ∑ j : Fin n, ∑ r : Fin d, (α i * x i r) * (α j * x j r)
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => by ring
          · exact Finset.sum_comm
        · exact Finset.sum_comm
      rw [hl]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    rw [this]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE : IsSymPSD (fun i j => Real.exp ((2 * γ) * G i j)) :=
    exp_kernel_psd hG (by linarith)
  let s : Fin n → ℝ := fun i => Real.exp (-γ * ∑ r : Fin d, (x i r) ^ 2)
  have hfac : ∀ i j : Fin n,
      Real.exp (-γ * ∑ r : Fin d, (x i r - x j r) ^ 2) =
        s i * Real.exp ((2 * γ) * G i j) * s j := by
    intro i j
    dsimp only [s, G]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsq : ∑ r : Fin d, (x i r - x j r) ^ 2 =
        (∑ r : Fin d, (x i r) ^ 2) - 2 * (∑ r : Fin d, x i r * x j r) +
          ∑ r : Fin d, (x j r) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hsq]; ring
  refine ⟨?_, fun α => ?_⟩
  · ext i j
    change Real.exp (-γ * ∑ r, (x j r - x i r) ^ 2) = Real.exp (-γ * ∑ r, (x i r - x j r) ^ 2)
    congr 2; exact Finset.sum_congr rfl fun r _ => by ring
  · have : ∑ i : Fin n, ∑ j : Fin n, α i * Real.exp (-γ * ∑ r, (x i r - x j r) ^ 2) * α j =
        ∑ i : Fin n, ∑ j : Fin n, (α i * s i) * Real.exp ((2 * γ) * G i j) * (α j * s j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hfac]; ring
    rw [this]; exact hE.2 fun i => α i * s i

/-- Self-contained Gram–Schmidt orthogonal projection onto `span xs` in ANY real inner product space. -/
noncomputable def gsProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    List H → H → H
  | [], _ => 0
  | a :: rest, f =>
    let f₁ := gsProj rest f
    let a' := a - gsProj rest a
    f₁ + (if ‖a'‖ = 0 then 0 else (inner ℝ (f - f₁) a' / inner ℝ a' a') • a')

private lemma gsProj_mem_span {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∀ (xs : List H) (f : H), gsProj xs f ∈ Submodule.span ℝ {x : H | x ∈ xs}
  | [], _ => by simp [gsProj]
  | a :: rest, f => by
    dsimp only [gsProj]
    have hsub : Submodule.span ℝ {x : H | x ∈ rest} ≤ Submodule.span ℝ {x : H | x ∈ a :: rest} :=
      Submodule.span_mono fun x hx => List.mem_cons_of_mem a hx
    have hf1 := hsub (gsProj_mem_span rest f)
    have ha : a ∈ Submodule.span ℝ {x : H | x ∈ a :: rest} :=
      Submodule.subset_span (List.mem_cons_self ..)
    have ha' : a - gsProj rest a ∈ Submodule.span ℝ {x : H | x ∈ a :: rest} :=
      Submodule.sub_mem _ ha (hsub (gsProj_mem_span rest a))
    refine Submodule.add_mem _ hf1 ?_
    split_ifs
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ ha'

private lemma gsProj_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∀ (xs : List H) (f : H), ∀ x ∈ xs, inner ℝ (f - gsProj xs f) x = 0
  | [], _, _, hx => by simp at hx
  | a :: rest, f, x, hx => by
    let f₁ := gsProj rest f
    let a' := a - gsProj rest a
    let c : ℝ := if ‖a'‖ = 0 then 0 else inner ℝ (f - f₁) a' / inner ℝ a' a'
    have hres : f - gsProj (a :: rest) f = (f - f₁) - c • a' := by
      have hdef : gsProj (a :: rest) f = f₁ + c • a' := by
        change f₁ + (if ‖a'‖ = 0 then (0 : H) else (inner ℝ (f - f₁) a' / inner ℝ a' a') • a') = f₁ + c • a'
        by_cases h0 : ‖a'‖ = 0 <;> simp [c, h0]
      rw [hdef, sub_add_eq_sub_sub]
    have ha'_orth : ∀ y ∈ rest, inner ℝ a' y = 0 := fun y hy => gsProj_orth rest a y hy
    rcases List.mem_cons.mp hx with hx_eq | hrest
    · rw [hx_eq, hres]
      have ha_eq : a = a' + gsProj rest a := by change a = (a - gsProj rest a) + gsProj rest a; abel
      have horth1 : inner ℝ (f - f₁) (gsProj rest a) = 0 := by
        have hmem := gsProj_mem_span rest a
        have hall : ∀ v ∈ Submodule.span ℝ {x : H | x ∈ rest}, inner ℝ (f - f₁) v = 0 := by
          intro v hv; refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · intro y hy; exact gsProj_orth rest f y hy
          · simp
          · intro u w _ _ hu hw; rw [inner_add_right, hu, hw, add_zero]
          · intro r u _ hu; rw [inner_smul_right, hu, mul_zero]
        exact hall _ hmem
      have horth2 : inner ℝ a' (gsProj rest a) = 0 := by
        have hmem := gsProj_mem_span rest a
        have hall : ∀ v ∈ Submodule.span ℝ {x : H | x ∈ rest}, inner ℝ a' v = 0 := by
          intro v hv; refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · intro y hy; exact ha'_orth y hy
          · simp
          · intro u w _ _ hu hw; rw [inner_add_right, hu, hw, add_zero]
          · intro r u _ hu; rw [inner_smul_right, hu, mul_zero]
        exact hall _ hmem
      rw [show inner ℝ ((f - f₁) - c • a') a = inner ℝ ((f - f₁) - c • a') (a' + gsProj rest a) by rw [← ha_eq]]
      simp only [inner_sub_left, inner_add_right, real_inner_smul_left,
        horth1, horth2, mul_zero]
      by_cases h0 : ‖a'‖ = 0
      · have : a' = 0 := norm_eq_zero.mp h0
        simp [this]
      · have hpos : inner ℝ a' a' ≠ 0 := by
          rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 h0
        simp only [c, h0, ↓reduceIte]
        field_simp
        rw [inner_sub_left]; ring
    · rw [hres, inner_sub_left, inner_smul_left, gsProj_orth rest f x hrest, ha'_orth x hrest]
      simp

/-- **Aronszajn Finite-Sample Representer Theorem** in ANY real inner product space `H`. -/
theorem aronszajn_representer_theorem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (x : Fin n → H) (ℓ : (Fin n → ℝ) → ℝ) (g : ℝ → ℝ) (hg : StrictMono g)
    (fstar : H)
    (hmin : ∀ f : H,
      ℓ (fun i => inner ℝ fstar (x i)) + g (‖fstar‖ ^ 2) ≤
      ℓ (fun i => inner ℝ f (x i)) + g (‖f‖ ^ 2)) :
    fstar ∈ Submodule.span ℝ (Set.range x) := by
  let xs : List H := List.ofFn x
  let fpar := gsProj xs fstar
  let fperp := fstar - fpar
  have hmem : fpar ∈ Submodule.span ℝ (Set.range x) := by
    have hset : {y : H | y ∈ xs} = Set.range x := by
      ext y; simp [xs, List.mem_ofFn]
    simpa [hset] using gsProj_mem_span xs fstar
  have hinner_eq : (fun i => inner ℝ fpar (x i)) = (fun i => inner ℝ fstar (x i)) := by
    funext i
    have h0 : inner ℝ (fstar - fpar) (x i) = 0 :=
      gsProj_orth xs fstar (x i) (by simp [xs])
    rw [inner_sub_left] at h0
    linarith
  have horth_par : inner ℝ fperp fpar = 0 := by
    have hm := gsProj_mem_span xs fstar
    have hall : ∀ v ∈ Submodule.span ℝ {y : H | y ∈ xs}, inner ℝ fperp v = 0 := by
      intro v hv; refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · intro y hy; exact gsProj_orth xs fstar y hy
      · simp
      · intro u w _ _ hu hw; rw [inner_add_right, hu, hw, add_zero]
      · intro r u _ hu; rw [inner_smul_right, hu, mul_zero]
    exact hall _ hm
  have hpyth : ‖fstar‖ ^ 2 = ‖fpar‖ ^ 2 + ‖fperp‖ ^ 2 := by
    have hadd : fstar = fperp + fpar := by dsimp only [fperp]; abel
    rw [hadd, norm_add_sq_real, horth_par]; ring
  have hle := hmin fpar
  rw [hinner_eq] at hle
  have hg_le : g (‖fstar‖ ^ 2) ≤ g (‖fpar‖ ^ 2) := by linarith
  have hn_le : ‖fstar‖ ^ 2 ≤ ‖fpar‖ ^ 2 := hg.le_iff_le.mp hg_le
  have hperp_sq : ‖fperp‖ ^ 2 = 0 := by have := sq_nonneg ‖fperp‖; linarith
  have hperp_eq : fperp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hperp_sq)
  have hf_eq : fstar = fpar := sub_eq_zero.mp hperp_eq
  rwa [hf_eq]

/-- **Kernel Ridge Regression**: for any PSD `K` and `λ > 0`, `K + λ I` is invertible and
`α* = (K + λ I)⁻¹ y` minimizes `‖K α - y‖₂² + λ αᵀ K α` with unique optimal prediction `K α*`. -/
theorem krr_optimal_and_unique_pred {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsSymPSD K) {lam : ℝ} (hlam : 0 < lam) (y : Fin n → ℝ) :
    IsUnit (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    let αstar := (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.mulVec y
    ∀ α : Fin n → ℝ,
      ((∑ i, (K.mulVec αstar i - y i) ^ 2) + lam * ∑ i, ∑ j, αstar i * K i j * αstar j ≤
       (∑ i, (K.mulVec α i - y i) ^ 2) + lam * ∑ i, ∑ j, α i * K i j * α j) ∧
      ((∑ i, (K.mulVec αstar i - y i) ^ 2) + lam * ∑ i, ∑ j, αstar i * K i j * αstar j =
       (∑ i, (K.mulVec α i - y i) ^ 2) + lam * ∑ i, ∑ j, α i * K i j * α j →
       K.mulVec α = K.mulVec αstar) := by
  let M : Matrix (Fin n) (Fin n) ℝ := K + lam • 1
  have hMinj : Function.Injective M.mulVec := by
    intro u v huv
    have hw : M.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    let w := u - v
    have hq : ∑ i : Fin n, w i * (M.mulVec w i) = 0 := by
      change ∑ i, w i * (M.mulVec (u - v) i) = 0
      simp [hw]
    have hq_exp : ∑ i : Fin n, w i * (M.mulVec w i) =
        (∑ i, ∑ j, w i * K i j * w j) + lam * ∑ i, (w i) ^ 2 := by
      simp_rw [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hKnn := hK.2 w
    have hsnn : 0 ≤ ∑ i, (w i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq0 : ∑ i, (w i) ^ 2 = 0 := by nlinarith
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i))).mp hsq0
    funext i
    have : w i = 0 := sq_eq_zero_iff.mp (hall0 i (Finset.mem_univ i))
    exact sub_eq_zero.mp this
  have hMunit : IsUnit M := by
    have hlin : Function.Injective (Matrix.toLin' M) := hMinj
    have hbij : Function.Bijective (Matrix.toLin' M) :=
      ⟨hlin, LinearMap.injective_iff_surjective.mp hlin⟩
    let e := LinearEquiv.ofBijective (Matrix.toLin' M) hbij
    let N := LinearMap.toMatrix' e.symm.toLinearMap
    have hcomp : (Matrix.toLin' M).comp e.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro v; exact e.apply_symm_apply v
    have hm : M * N = 1 := by
      have : M * N = LinearMap.toMatrix' ((Matrix.toLin' M).comp e.symm.toLinearMap) := by
        rw [LinearMap.toMatrix'_comp]; simp [N]
      rw [this, hcomp, LinearMap.toMatrix'_id]
    refine (Matrix.isUnit_iff_isUnit_det M).mpr ?_
    exact isUnit_iff_exists_inv.mpr ⟨N.det, by rw [← Matrix.det_mul, hm, Matrix.det_one]⟩
  refine ⟨hMunit, ?_⟩
  dsimp only
  let αstar := M⁻¹.mulVec y
  have hMα : M.mulVec αstar = y := by
    have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hMunit)
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  intro α
  let δ := α - αstar
  have hα_eq : α = αstar + δ := by dsimp only [δ]; abel
  have hKsym : ∀ i j : Fin n, K j i = K i j := fun i j => congrFun (congrFun hK.1 i) j
  have hdiff :
      ((∑ i, (K.mulVec α i - y i) ^ 2) + lam * ∑ i, ∑ j, α i * K i j * α j) -
      ((∑ i, (K.mulVec αstar i - y i) ^ 2) + lam * ∑ i, ∑ j, αstar i * K i j * αstar j) =
      (∑ i, (K.mulVec δ i) ^ 2) + lam * ∑ i, ∑ j, δ i * K i j * δ j := by
    have hcross : ∑ i, (K.mulVec αstar i - y i) * K.mulVec δ i +
        lam * ∑ i, ∑ j, αstar i * K i j * δ j = 0 := by
      have h1 : ∑ i, (K.mulVec αstar i - y i) * K.mulVec δ i =
          ∑ j, δ j * ∑ i, K j i * (K.mulVec αstar i - y i) := by
        have hstep : ∀ i : Fin n, (K.mulVec αstar i - y i) * K.mulVec δ i =
            ∑ j : Fin n, δ j * (K j i * (K.mulVec αstar i - y i)) := by
          intro i
          rw [show K.mulVec δ i = ∑ j : Fin n, K i j * δ j from rfl, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [hKsym i j]; ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
      have h2 : ∑ i, ∑ j, αstar i * K i j * δ j =
          ∑ j, δ j * ∑ i, K j i * αstar i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hKsym i j]; ring
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hMj : (M.mulVec αstar) j = y j := congrFun hMα j
      have hMj' : (∑ i, K j i * αstar i) + lam * αstar j = y j := by
        have h := congrFun hMα j
        simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul] at h
        simpa [Matrix.mulVec, dotProduct] using h
      have hsum_eq : ∑ i, K j i * (K.mulVec αstar i - y i) + lam * ∑ i, K j i * αstar i =
          ∑ i, K j i * (M.mulVec αstar i - y i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : M.mulVec αstar i = K.mulVec αstar i + lam * αstar i := by
          simp [M, Matrix.add_mulVec, Matrix.smul_mulVec]
        rw [this]; ring
      have hzero : ∑ i, K j i * (M.mulVec αstar i - y i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => by rw [congrFun hMα i]; ring
      have := hsum_eq.trans hzero
      calc δ j * ∑ i, K j i * (K.mulVec αstar i - y i) +
            lam * (δ j * ∑ i, K j i * αstar i)
          = δ j * (∑ i, K j i * (K.mulVec αstar i - y i) + lam * ∑ i, K j i * αstar i) := by ring
        _ = 0 := by rw [this, mul_zero]
    have hKsym_quad : ∑ i, ∑ j, δ i * K i j * αstar j = ∑ i, ∑ j, αstar i * K i j * δ j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hKsym i j]; ring
    have he1 : ∑ i, (K.mulVec α i - y i) ^ 2 - ∑ i, (K.mulVec αstar i - y i) ^ 2 =
        2 * ∑ i, (K.mulVec αstar i - y i) * K.mulVec δ i + ∑ i, (K.mulVec δ i) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : K.mulVec α i = K.mulVec αstar i + K.mulVec δ i := by rw [hα_eq, Matrix.mulVec_add]; rfl
      rw [this]; ring
    have he2 : ∑ i, ∑ j, α i * K i j * α j - ∑ i, ∑ j, αstar i * K i j * αstar j =
        2 * ∑ i, ∑ j, αstar i * K i j * δ j + ∑ i, ∑ j, δ i * K i j * δ j := by
      have hexp : ∑ i, ∑ j, α i * K i j * α j =
          (∑ i, ∑ j, αstar i * K i j * αstar j) +
          (∑ i, ∑ j, αstar i * K i j * δ j) +
          (∑ i, ∑ j, δ i * K i j * αstar j) +
          (∑ i, ∑ j, δ i * K i j * δ j) := by
        simp_rw [hα_eq, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]; ring
      rw [hexp, hKsym_quad]; ring
    linear_combination he1 + lam * he2 + 2 * hcross
  have hd_nn : 0 ≤ ∑ i, (K.mulVec δ i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hKδ_nn := hK.2 δ
  constructor
  · nlinarith
  · intro heq
    have hsq0 : ∑ i, (K.mulVec δ i) ^ 2 = 0 := by nlinarith
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (K.mulVec δ i))).mp hsq0
    funext i
    have h0 : K.mulVec δ i = 0 := sq_eq_zero_iff.mp (hall0 i (Finset.mem_univ i))
    have : K.mulVec α i - K.mulVec αstar i = 0 := by
      have := congrFun (Matrix.mulVec_sub K α αstar) i
      simpa [δ] using this.symm.trans h0
    linarith

/-- **Finite Bochner's Theorem on `ZMod N`**: a Hermitian circulant kernel (`h (-k) = conj (h k)`)
is positive semidefinite iff every DFT coefficient is real and nonnegative. -/
theorem zmod_bochner_iff {N : ℕ} [NeZero N] (h : ZMod N → ℂ)
    (hherm : ∀ k : ZMod N, h (-k) = starRingEnd ℂ (h k)) :
    (∀ x : ZMod N → ℂ, 0 ≤ (∑ n : ZMod N, circConv N h x n * starRingEnd ℂ (x n)).re) ↔
      (∀ k : ZMod N, (dft N h k).im = 0 ∧ 0 ≤ (dft N h k).re) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hreal : ∀ k : ZMod N, (dft N h k).im = 0 := by
    intro k
    have hconj : starRingEnd ℂ (dft N h k) = dft N h k := by
      unfold dft
      rw [map_sum]
      calc ∑ n : ZMod N, starRingEnd ℂ (h n * eChar N (-(k * n)))
          = ∑ n : ZMod N, h (-n) * eChar N (-(k * (-n))) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [map_mul, ← hherm n, ← eChar_neg]; congr 2; ring
        _ = ∑ m : ZMod N, h m * eChar N (-(k * m)) :=
            Equiv.sum_comp (Equiv.neg (ZMod N)) (fun m => h m * eChar N (-(k * m)))
    exact Complex.conj_eq_iff_im.mp hconj
  have hplanch : ∀ x : ZMod N → ℂ,
      (N : ℝ) * (∑ n : ZMod N, circConv N h x n * starRingEnd ℂ (x n)).re =
        ∑ k : ZMod N, (dft N h k).re * ‖dft N x k‖ ^ 2 := by
    intro x
    have hp := dft_plancherel N (circConv N h x) x
    have hre := congrArg Complex.re hp
    rw [show ((N : ℂ) * ∑ n, circConv N h x n * starRingEnd ℂ (x n)).re =
        (N : ℝ) * (∑ n, circConv N h x n * starRingEnd ℂ (x n)).re by
          simp [Complex.mul_re]] at hre
    rw [← hre, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dft_circConv, mul_assoc]
    have hnsq : dft N x k * starRingEnd ℂ (dft N x k) = ((‖dft N x k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnsq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  constructor
  · intro hpsd k₀
    refine ⟨hreal k₀, ?_⟩
    have hq := hpsd (fun n => eChar N (k₀ * n))
    have hval := hplanch (fun n => eChar N (k₀ * n))
    have hsum : ∑ k : ZMod N, (dft N h k).re * ‖dft N (fun n => eChar N (k₀ * n)) k‖ ^ 2 =
        (dft N h k₀).re * (N : ℝ) ^ 2 := by
      trans ∑ k : ZMod N, if k = k₀ then (dft N h k).re * (N : ℝ) ^ 2 else 0
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [dft_eChar_mode]
        by_cases hk : k = k₀ <;> simp [hk, Complex.norm_natCast]
      · simp
    rw [hsum] at hval
    have : 0 ≤ (dft N h k₀).re * (N : ℝ) ^ 2 := by linarith [mul_nonneg (le_of_lt hNpos) hq]
    nlinarith [sq_pos_of_pos hNpos]
  · intro hnn x
    have hsum_nn : 0 ≤ ∑ k : ZMod N, (dft N h k).re * ‖dft N x k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hnn k).2 (sq_nonneg _)
    have hval := hplanch x
    nlinarith

/-- Packaged Theorem 1: Schur product, Gaussian RBF PSD, Aronszajn Representer, KRR, and finite Bochner. -/
theorem rkhs_schur_bochner_and_representer :
    (∀ {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ},
      IsSymPSD A → IsSymPSD B → IsSymPSD (hadamard A B)) ∧
    (∀ {n d : ℕ} (x : Fin n → Fin d → ℝ) {γ : ℝ}, 0 ≤ γ →
      IsSymPSD (fun i j => Real.exp (-γ * ∑ r : Fin d, (x i r - x j r) ^ 2))) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
      (x : Fin n → H) (ℓ : (Fin n → ℝ) → ℝ) (g : ℝ → ℝ), StrictMono g →
      ∀ fstar : H,
        (∀ f : H, ℓ (fun i => inner ℝ fstar (x i)) + g (‖fstar‖ ^ 2) ≤
          ℓ (fun i => inner ℝ f (x i)) + g (‖f‖ ^ 2)) →
        fstar ∈ Submodule.span ℝ (Set.range x)) ∧
    (∀ {N : ℕ} [NeZero N] (h : ZMod N → ℂ),
      (∀ k, h (-k) = starRingEnd ℂ (h k)) →
      ((∀ x : ZMod N → ℂ, 0 ≤ (∑ n, circConv N h x n * starRingEnd ℂ (x n)).re) ↔
        (∀ k, (dft N h k).im = 0 ∧ 0 ≤ (dft N h k).re))) :=
  ⟨fun hA hB => schur_hadamard_psd hA hB,
   fun x _ hγ => gaussian_rbf_kernel_psd x hγ,
   fun x ℓ g hg fstar hmin => aronszajn_representer_theorem x ℓ g hg fstar hmin,
   fun h hh => zmod_bochner_iff h hh⟩

/-! ## Section 2: Zaslavsky / Buck Hyperplane Arrangements & ReLU Linear-Region Bounds -/

/-- Dot product on `Fin d → ℝ`. -/
def vdot {d : ℕ} (a x : Fin d → ℝ) : ℝ := ∑ i : Fin d, a i * x i

/-- Buck / Zaslavsky maximal region count `∑_{j=0}^d C(m, j)`. -/
def buck (m d : ℕ) : ℕ := ∑ j ∈ Finset.range (d + 1), Nat.choose m j

lemma buck_zero_m (d : ℕ) : buck 0 d = 1 := by
  unfold buck
  rw [Finset.sum_range_succ']
  simp

lemma buck_zero_d (m : ℕ) : buck m 0 = 1 := by simp [buck]

lemma buck_pascal (m d : ℕ) : buck (m + 1) (d + 1) = buck m (d + 1) + buck m d := by
  unfold buck
  rw [Finset.sum_range_succ' (fun j => Nat.choose (m + 1) j) (d + 1)]
  rw [Finset.sum_range_succ' (fun j => Nat.choose m j) (d + 1)]
  have : ∑ k ∈ Finset.range (d + 1), Nat.choose (m + 1) (k + 1) =
      ∑ k ∈ Finset.range (d + 1), Nat.choose m k +
      ∑ k ∈ Finset.range (d + 1), Nat.choose m (k + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => Nat.choose_succ_succ m k
  rw [this]
  simp only [Nat.choose_zero_right]
  omega

/-- Strict sign vectors realized by `m` affine hyperplanes in `ℝ^d`. -/
noncomputable def signVecs (m d : ℕ) (H : Fin m → (Fin d → ℝ) × ℝ) : Finset (Fin m → Bool) := by
  classical
  exact Finset.univ.filter fun σ =>
    ∃ x : Fin d → ℝ, ∀ i : Fin m,
      if σ i then 0 < vdot (H i).1 x + (H i).2 else vdot (H i).1 x + (H i).2 < 0

/-- **Buck / Zaslavsky Hyperplane-Arrangement Upper Bound** (all `m, d : ℕ`, NO general position!). -/
theorem hyperplane_regions_le_buck :
    ∀ (m d : ℕ) (H : Fin m → (Fin d → ℝ) × ℝ), (signVecs m d H).card ≤ buck m d := by
  intro m
  induction m with
  | zero =>
    intro d H
    rw [buck_zero_m]
    exact le_trans (Finset.card_le_univ _) (by simp)
  | succ m ih =>
    intro d
    cases d with
    | zero =>
      intro H
      classical
      rw [buck_zero_d]
      have hsub : (signVecs (m + 1) 0 H).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun σ₁ h₁ σ₂ h₂ => ?_
        simp only [signVecs, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        rcases h₁ with ⟨x₁, hx₁⟩
        rcases h₂ with ⟨x₂, hx₂⟩
        have hx : x₁ = x₂ := Subsingleton.elim _ _
        subst hx
        funext i
        have hi1 := hx₁ i; have hi2 := hx₂ i
        cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp [h1, h2] at hi1 hi2 ⊢ <;> linarith
      exact hsub
    | succ d =>
      intro H
      classical
      let H' : Fin m → (Fin (d + 1) → ℝ) × ℝ := fun i => H i.castSucc
      let a : Fin (d + 1) → ℝ := (H (Fin.last m)).1
      let b : ℝ := (H (Fin.last m)).2
      let S := signVecs (m + 1) (d + 1) H
      let S' := signVecs m (d + 1) H'
      let I₁ : Finset (Fin m → Bool) := S.image Fin.init
      let I₂ : Finset (Fin m → Bool) :=
        I₁.filter fun τ => Fin.snoc τ true ∈ S ∧ Fin.snoc τ false ∈ S
      have hcard_split : S.card = I₁.card + I₂.card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := S) (t := I₁) (f := Fin.init) (fun σ hσ => Finset.mem_image_of_mem _ hσ)
        rw [hfib]
        have h2 : I₂.card = ∑ τ ∈ I₁, (if Fin.snoc τ true ∈ S ∧ Fin.snoc τ false ∈ S then 1 else 0) := by
          simp [I₂]
        have h1 : I₁.card = ∑ _τ ∈ I₁, 1 := by simp
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        have hfiber_sub : S.filter (fun σ => Fin.init σ = τ) ⊆ {Fin.snoc τ true, Fin.snoc τ false} := by
          intro σ hσ
          have hinit := (Finset.mem_filter.mp hσ).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          cases hb : σ (Fin.last m)
          · right; rw [← hinit, ← hb]; exact (Fin.snoc_init_self σ).symm
          · left; rw [← hinit, ← hb]; exact (Fin.snoc_init_self σ).symm
        rcases Finset.mem_image.mp hτ with ⟨σ₀, hσ₀, rfl⟩
        by_cases hboth : Fin.snoc (Fin.init σ₀) true ∈ S ∧ Fin.snoc (Fin.init σ₀) false ∈ S
        · rw [if_pos hboth]
          have hpair : S.filter (fun σ => Fin.init σ = Fin.init σ₀) =
              {Fin.snoc (Fin.init σ₀) true, Fin.snoc (Fin.init σ₀) false} := by
            refine Finset.Subset.antisymm hfiber_sub ?_
            intro σ hσ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
            rcases hσ with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hboth.1, Fin.init_snoc _ _⟩
            · exact Finset.mem_filter.mpr ⟨hboth.2, Fin.init_snoc _ _⟩
          rw [hpair, Finset.card_pair]
          intro heq
          have := congrFun heq (Fin.last m)
          simp at this
        · simp only [hboth, ↓reduceIte, add_zero]
          have hne : (S.filter fun σ => Fin.init σ = Fin.init σ₀).card ≥ 1 :=
            Finset.card_pos.mpr ⟨σ₀, Finset.mem_filter.mpr ⟨hσ₀, rfl⟩⟩
          have hle1 : (S.filter fun σ => Fin.init σ = Fin.init σ₀).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun σ₁ h1 σ₂ h2 => ?_
            have hi1 := (Finset.mem_filter.mp h1).2
            have hi2 := (Finset.mem_filter.mp h2).2
            have hs1 : σ₁ ∈ S := (Finset.mem_filter.mp h1).1
            have hs2 : σ₂ ∈ S := (Finset.mem_filter.mp h2).1
            have hlast : σ₁ (Fin.last m) = σ₂ (Fin.last m) := by
              by_contra hdiff
              apply hboth
              cases hb1 : σ₁ (Fin.last m) <;> cases hb2 : σ₂ (Fin.last m)
              · exact (hdiff (hb1.trans hb2.symm)).elim
              · exact ⟨by rwa [← hi2, ← hb2, Fin.snoc_init_self],
                       by rwa [← hi1, ← hb1, Fin.snoc_init_self]⟩
              · exact ⟨by rwa [← hi1, ← hb1, Fin.snoc_init_self],
                       by rwa [← hi2, ← hb2, Fin.snoc_init_self]⟩
              · exact (hdiff (hb1.trans hb2.symm)).elim
            rw [← Fin.snoc_init_self σ₁, ← Fin.snoc_init_self σ₂, hi1, hi2, hlast]
          omega
      have hI1_le : I₁.card ≤ buck m (d + 1) := by
        refine le_trans (Finset.card_le_card ?_) (ih (d + 1) H')
        intro τ hτ
        rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩
        rcases (Finset.mem_filter.mp hσ).2 with ⟨x, hx⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, fun i => by simpa [Fin.init, H'] using hx i.castSucc⟩
      have hI2_le : I₂.card ≤ buck m d := by
        by_cases ha0 : a = 0
        · have hemp : I₂ = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro τ hτ
            rcases (Finset.mem_filter.mp hτ).2 with ⟨hp, hm⟩
            rcases (Finset.mem_filter.mp hp).2 with ⟨xp, hxp⟩
            rcases (Finset.mem_filter.mp hm).2 with ⟨xm, hxm⟩
            have h1 := hxp (Fin.last m)
            have h2 := hxm (Fin.last m)
            simp only [Fin.snoc_last, ↓reduceIte, Bool.false_eq_true,
              show (H (Fin.last m)).1 = 0 from ha0, vdot, Pi.zero_apply, zero_mul,
              Finset.sum_const_zero, zero_add] at h1 h2
            linarith
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
        · have hex_p : ∃ p : Fin (d + 1), a p ≠ 0 := by
            by_contra h; push_neg at h; exact ha0 (funext h)
          rcases hex_p with ⟨p, hap⟩
          let Hres : Fin m → (Fin d → ℝ) × ℝ := fun i =>
            let ai := (H' i).1
            let bi := (H' i).2
            (fun q => ai (p.succAbove q) - (ai p / a p) * a (p.succAbove q),
             bi - (ai p / a p) * b)
          refine le_trans (Finset.card_le_card ?_) (ih d Hres)
          intro τ hτ
          rcases (Finset.mem_filter.mp hτ).2 with ⟨hp, hm⟩
          rcases (Finset.mem_filter.mp hp).2 with ⟨xp, hxp⟩
          rcases (Finset.mem_filter.mp hm).2 with ⟨xm, hxm⟩
          have hp_pos : 0 < vdot a xp + b := by simpa [a, b] using hxp (Fin.last m)
          have hm_neg : vdot a xm + b < 0 := by simpa [a, b] using hxm (Fin.last m)
          have hden : 0 < (vdot a xp + b) - (vdot a xm + b) := by linarith
          let t : ℝ := -(vdot a xm + b) / ((vdot a xp + b) - (vdot a xm + b))
          have ht0 : 0 < t := div_pos (by linarith) hden
          have ht1 : 0 < 1 - t := by
            dsimp only [t]
            rw [show 1 - -(vdot a xm + b) / ((vdot a xp + b) - (vdot a xm + b)) =
              (vdot a xp + b) / ((vdot a xp + b) - (vdot a xm + b)) by field_simp; ring]
            exact div_pos hp_pos hden
          let z : Fin (d + 1) → ℝ := fun r => t * xp r + (1 - t) * xm r
          have hvdot_lin : ∀ w : Fin (d + 1) → ℝ,
              vdot w z = t * vdot w xp + (1 - t) * vdot w xm := by
            intro w; dsimp only [vdot, z]
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ => by ring
          have hz_on : vdot a z + b = 0 := by
            rw [hvdot_lin]
            dsimp only [t]
            field_simp; ring
          let y : Fin d → ℝ := fun q => z (p.succAbove q)
          have hz_p : z p = -(b + ∑ q : Fin d, a (p.succAbove q) * y q) / a p := by
            have hsp : vdot a z = a p * z p + ∑ q : Fin d, a (p.succAbove q) * y q := by
              dsimp only [vdot, y]; exact Fin.sum_univ_succAbove (fun r => a r * z r) p
            rw [hsp] at hz_on
            field_simp; linarith
          have hres_eq : ∀ i : Fin m,
              vdot (Hres i).1 y + (Hres i).2 = vdot (H' i).1 z + (H' i).2 := by
            intro i
            have hsp : vdot (H' i).1 z = (H' i).1 p * z p +
                ∑ q : Fin d, (H' i).1 (p.succAbove q) * y q := by
              dsimp only [vdot, y]; exact Fin.sum_univ_succAbove (fun r => (H' i).1 r * z r) p
            rw [hsp, hz_p]
            dsimp only [Hres, vdot]
            have hsum_sub :
                ∑ q : Fin d, ((H' i).1 (p.succAbove q) - (H' i).1 p / a p * a (p.succAbove q)) * y q =
                (∑ q : Fin d, (H' i).1 (p.succAbove q) * y q) -
                ((H' i).1 p / a p) * ∑ q : Fin d, a (p.succAbove q) * y q := by
              simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun q _ => by ring
            rw [hsum_sub]; field_simp; ring
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, fun i => ?_⟩
          rw [hres_eq i, hvdot_lin]
          have h1 := hxp i.castSucc; have h2 := hxm i.castSucc
          simp only [Fin.snoc_castSucc] at h1 h2
          cases hti : τ i <;> simp [hti] at h1 h2 ⊢ <;> nlinarith
      rw [hcard_split, buck_pascal]
      exact Nat.add_le_add hI1_le hI2_le

/-- Exact 1D tightness: `m` strictly increasing thresholds realize all `m + 1 = buck m 1` regions. -/
theorem hyperplane_regions_1d_tight {m : ℕ} (t : Fin m → ℝ) (ht : StrictMono t) :
    let H : Fin m → (Fin 1 → ℝ) × ℝ := fun i => (fun _ => 1, -t i)
    (signVecs m 1 H).card = m + 1 := by
  classical
  intro H
  have hle : (signVecs m 1 H).card ≤ m + 1 := by
    have := hyperplane_regions_le_buck m 1 H
    have hbk : buck m 1 = m + 1 := by
      simp [buck, Finset.sum_range_succ]; omega
    omega
  let σk : Fin (m + 1) → Fin m → Bool := fun k i => decide (i.val < k.val)
  have hmem : ∀ k : Fin (m + 1), σk k ∈ signVecs m 1 H := by
    intro k
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hk0 : k.val = 0
    · by_cases hm0 : m = 0
      · exact ⟨fun _ => 0, fun i => by have := i.isLt; omega⟩
      · refine ⟨fun _ => t ⟨0, Nat.pos_of_ne_zero hm0⟩ - 1, fun i => ?_⟩
        have hnot : ¬ i.val < k.val := by omega
        have hle_t : t ⟨0, Nat.pos_of_ne_zero hm0⟩ ≤ t i := ht.monotone (Nat.zero_le i.val)
        simp only [σk, hnot, decide_false, Bool.false_eq_true, ↓reduceIte, H, vdot, Fin.sum_univ_one,
          one_mul]
        linarith
    · by_cases hkm : k.val = m
      · refine ⟨fun _ => t ⟨m - 1, by omega⟩ + 1, fun i => ?_⟩
        have hlt : i.val < k.val := by have := i.isLt; omega
        have hle_t : t i ≤ t ⟨m - 1, by omega⟩ := ht.monotone (show i.val ≤ m - 1 by have := i.isLt; omega)
        simp only [σk, hlt, decide_true, ↓reduceIte, H, vdot, Fin.sum_univ_one, one_mul]
        linarith
      · let lo : Fin m := ⟨k.val - 1, by omega⟩
        let hi : Fin m := ⟨k.val, by omega⟩
        have hlohi : t lo < t hi := ht (show lo < hi by change k.val - 1 < k.val; omega)
        refine ⟨fun _ => (t lo + t hi) / 2, fun i => ?_⟩
        simp only [σk, H, vdot, Fin.sum_univ_one, one_mul]
        by_cases hlt : i.val < k.val
        · have : t i ≤ t lo := ht.monotone (show i.val ≤ k.val - 1 by omega)
          simp only [hlt, decide_true, ↓reduceIte]; linarith
        · have : t hi ≤ t i := ht.monotone (show k.val ≤ i.val by omega)
          simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith
  have hinj : Function.Injective σk := by
    intro k₁ k₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi : k₁.val < m := by have := k₂.isLt; omega
      have := congrFun heq ⟨k₁.val, hi⟩
      simp [σk, show k₁.val < k₂.val from hlt] at this
    · have hi : k₂.val < m := by have := k₁.isLt; omega
      have := congrFun heq ⟨k₂.val, hi⟩
      simp [σk, show k₂.val < k₁.val from hgt] at this
  have hge : m + 1 ≤ (signVecs m 1 H).card := by
    calc m + 1 = (Finset.univ : Finset (Fin (m + 1))).card := by simp
      _ = (Finset.univ.image σk).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (signVecs m 1 H).card := Finset.card_le_card fun σ hσ => by
          rcases Finset.mem_image.mp hσ with ⟨k, _, rfl⟩; exact hmem k
  omega

/-- 1D triangle-wave (tent) map `x ↦ 1 - |2 x - 1|` mapping `[0, 1]` to `[0, 1]`. -/
def tent (x : ℝ) : ℝ := 1 - |2 * x - 1|

/-- `L`-fold tent composition attains `2^L + 1` alternating `0/1` extrema on `[0, 1]`
(hence `2^L` strictly alternating monotone linear pieces vs. 1-layer width-`m` `≤ m + 1`). -/
theorem tent_iter_alternating_extrema :
    ∀ L : ℕ, ∀ k : ℕ, k ≤ 2 ^ L →
      tent^[L] ((k : ℝ) / (2 : ℝ) ^ L) = if Even k then 0 else 1 := by
  intro L
  induction L with
  | zero =>
    intro k hk
    interval_cases k <;> simp
  | succ L ih =>
    intro k hk
    rw [Function.iterate_succ_apply]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    by_cases hhalf : k ≤ 2 ^ L
    · have ht : tent ((k : ℝ) / (2 : ℝ) ^ (L + 1)) = (k : ℝ) / (2 : ℝ) ^ L := by
        unfold tent
        have hx0 : 0 ≤ (k : ℝ) / (2 : ℝ) ^ (L + 1) := by positivity
        have hx1 : 2 * ((k : ℝ) / (2 : ℝ) ^ (L + 1)) ≤ 1 := by
          rw [show (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L by ring]
          have : (k : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hhalf
          field_simp; linarith
        rw [abs_of_nonpos (by linarith)]
        rw [show (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L by ring]
        field_simp; ring
      rw [ht, ih k hhalf]
    · push_neg at hhalf
      let k' := 2 ^ (L + 1) - k
      have hk'_le : k' ≤ 2 ^ L := by
        have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
        omega
      have ht : tent ((k : ℝ) / (2 : ℝ) ^ (L + 1)) = (k' : ℝ) / (2 : ℝ) ^ L := by
        unfold tent
        have h1 : 1 ≤ 2 * ((k : ℝ) / (2 : ℝ) ^ (L + 1)) := by
          rw [show (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L by ring]
          have : (2 : ℝ) ^ L ≤ (k : ℝ) := by exact_mod_cast (le_of_lt hhalf)
          field_simp; linarith
        rw [abs_of_nonneg (by linarith)]
        have hk'_r : (k' : ℝ) = (2 : ℝ) ^ (L + 1) - (k : ℝ) := by
          change ((2 ^ (L + 1) - k : ℕ) : ℝ) = (2 : ℝ) ^ (L + 1) - (k : ℝ)
          rw [Nat.cast_sub hk]; push_cast; rfl
        rw [hk'_r, show (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L by ring]
        field_simp; ring
      rw [ht, ih k' hk'_le]
      have hpar : Even k' ↔ Even k := by
        have h2 : Even (2 ^ (L + 1)) := by
          rw [show 2 ^ (L + 1) = 2 * 2 ^ L by ring]; exact even_two_mul _
        have hadd : k' + k = 2 ^ (L + 1) := Nat.sub_add_cancel hk
        constructor
        · rintro ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
        · rintro ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
      by_cases he : Even k
      · simp [he, hpar.mpr he]
      · simp [he, show ¬ Even k' from fun h => he (hpar.mp h)]

/-- Packaged Theorem 2: Zaslavsky/Buck bound, 1D tightness, and depth-`L` tent exponential pieces. -/
theorem zaslavsky_and_relu_linear_regions :
    (∀ (m d : ℕ) (H : Fin m → (Fin d → ℝ) × ℝ), (signVecs m d H).card ≤ buck m d) ∧
    (∀ {m : ℕ} (t : Fin m → ℝ), StrictMono t →
      (signVecs m 1 (fun i => (fun _ => 1, -t i))).card = m + 1) ∧
    (∀ L k : ℕ, k ≤ 2 ^ L → tent^[L] ((k : ℝ) / (2 : ℝ) ^ L) = if Even k then 0 else 1) :=
  ⟨fun m d H => hyperplane_regions_le_buck m d H,
   fun t ht => hyperplane_regions_1d_tight t ht,
   fun L k hk => tent_iter_alternating_extrema L k hk⟩

/-! ## Section 3: Tropical Max-Plus Polynomials & Exact ReLU-Network Equivalence -/

/-- A tropical (max-plus) polynomial over `ℝ^d`: nonempty finite max of affine functions. -/
structure TropPoly (d : ℕ) where
  terms : Finset ((Fin d → ℝ) × ℝ)
  nonempty : terms.Nonempty

/-- Evaluation of a tropical polynomial `x ↦ max_{(a, b) ∈ terms} (a · x + b)`. -/
def TropPoly.eval {d : ℕ} (P : TropPoly d) (x : Fin d → ℝ) : ℝ :=
  P.terms.sup' P.nonempty fun ab => vdot ab.1 x + ab.2

/-- Constant tropical polynomial `x ↦ c`. -/
def TropPoly.const {d : ℕ} (c : ℝ) : TropPoly d := ⟨{(0, c)}, Finset.singleton_nonempty _⟩

lemma TropPoly.eval_const {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    (TropPoly.const c).eval x = c := by simp [TropPoly.eval, TropPoly.const, vdot]

/-- Coordinate tropical polynomial `x ↦ x_i`. -/
def TropPoly.coord {d : ℕ} (i : Fin d) : TropPoly d :=
  ⟨{(Pi.single i 1, 0)}, Finset.singleton_nonempty _⟩

lemma TropPoly.eval_coord {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    (TropPoly.coord i).eval x = x i := by
  simp [TropPoly.eval, TropPoly.coord, vdot, Pi.single_apply]

/-- Tropical addition (`max`). -/
noncomputable def TropPoly.tmax {d : ℕ} (P Q : TropPoly d) : TropPoly d :=
  ⟨P.terms ∪ Q.terms, P.nonempty.mono Finset.subset_union_left⟩

lemma TropPoly.eval_tmax {d : ℕ} (P Q : TropPoly d) (x : Fin d → ℝ) :
    (P.tmax Q).eval x = max (P.eval x) (Q.eval x) := by
  unfold TropPoly.eval TropPoly.tmax
  exact Finset.sup'_union P.nonempty Q.nonempty _

/-- Tropical multiplication (pointwise `+`, Minkowski sum of exponent-bias sets). -/
noncomputable def TropPoly.tadd {d : ℕ} (P Q : TropPoly d) : TropPoly d :=
  ⟨(P.terms ×ˢ Q.terms).image fun p => (p.1.1 + p.2.1, p.1.2 + p.2.2),
   (P.nonempty.product Q.nonempty).image _⟩

lemma TropPoly.eval_tadd {d : ℕ} (P Q : TropPoly d) (x : Fin d → ℝ) :
    (P.tadd Q).eval x = P.eval x + Q.eval x := by
  unfold TropPoly.eval TropPoly.tadd
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun ab hab => ?_
    rcases Finset.mem_image.mp hab with ⟨⟨a, b⟩, hprod, rfl⟩
    have ha := (Finset.mem_product.mp hprod).1
    have hb := (Finset.mem_product.mp hprod).2
    have hlin : vdot (a.1 + b.1) x + (a.2 + b.2) = (vdot a.1 x + a.2) + (vdot b.1 x + b.2) := by
      simp only [vdot, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
    rw [hlin]
    exact add_le_add
      (Finset.le_sup' (f := fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 x + ab.2) ha)
      (Finset.le_sup' (f := fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 x + ab.2) hb)
  · rcases Finset.exists_mem_eq_sup' P.nonempty (fun ab => vdot ab.1 x + ab.2) with ⟨a, ha, hae⟩
    rcases Finset.exists_mem_eq_sup' Q.nonempty (fun ab => vdot ab.1 x + ab.2) with ⟨b, hb, hbe⟩
    rw [hae, hbe]
    have hlin : (vdot a.1 x + a.2) + (vdot b.1 x + b.2) = vdot (a.1 + b.1) x + (a.2 + b.2) := by
      simp only [vdot, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
    rw [hlin]
    exact Finset.le_sup' (f := fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 x + ab.2)
      (s := (P.terms ×ˢ Q.terms).image fun p => (p.1.1 + p.2.1, p.1.2 + p.2.2))
      (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)

/-- Nonnegative scalar multiplication of a tropical polynomial. -/
noncomputable def TropPoly.tscale {d : ℕ} (c : ℝ) (P : TropPoly d) : TropPoly d :=
  ⟨P.terms.image fun ab => (c • ab.1, c * ab.2), P.nonempty.image _⟩

lemma TropPoly.eval_tscale {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (P : TropPoly d) (x : Fin d → ℝ) :
    (P.tscale c).eval x = c * P.eval x := by
  unfold TropPoly.eval TropPoly.tscale
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun ab hab => ?_
    rcases Finset.mem_image.mp hab with ⟨a, ha, rfl⟩
    have hlin : vdot (c • a.1) x + c * a.2 = c * (vdot a.1 x + a.2) := by
      simp only [vdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
      congr 1; exact Finset.sum_congr rfl fun r _ => by ring
    rw [hlin]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (f := fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 x + ab.2) ha) hc
  · rcases Finset.exists_mem_eq_sup' P.nonempty (fun ab => vdot ab.1 x + ab.2) with ⟨a, ha, hae⟩
    rw [hae]
    have hlin : c * (vdot a.1 x + a.2) = vdot (c • a.1) x + c * a.2 := by
      simp only [vdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
      congr 1; exact Finset.sum_congr rfl fun r _ => by ring
    rw [hlin]
    exact Finset.le_sup' (f := fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 x + ab.2)
      (s := P.terms.image fun ab => (c • ab.1, c * ab.2))
      (Finset.mem_image.mpr ⟨a, ha, rfl⟩)

/-- Every tropical polynomial is globally convex on `ℝ^d`. -/
lemma TropPoly.convex {d : ℕ} (P : TropPoly d) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x y : Fin d → ℝ) :
    P.eval (fun i => t * x i + (1 - t) * y i) ≤ t * P.eval x + (1 - t) * P.eval y := by
  unfold TropPoly.eval
  refine Finset.sup'_le _ _ fun ab hab => ?_
  have hlin : vdot ab.1 (fun i => t * x i + (1 - t) * y i) + ab.2 =
      t * (vdot ab.1 x + ab.2) + (1 - t) * (vdot ab.1 y + ab.2) := by
    have hs : vdot ab.1 (fun i => t * x i + (1 - t) * y i) =
        t * vdot ab.1 x + (1 - t) * vdot ab.1 y := by
      unfold vdot; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hs]; ring
  rw [hlin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 x + ab.2) hab) ht0)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 y + ab.2) hab) (by linarith))

/-- Abstract feedforward ReLU network AST of arbitrary depth and width over `ℝ^d`. -/
inductive ReLUNet (d : ℕ) : Type
  | const (c : ℝ)
  | coord (i : Fin d)
  | add (f g : ReLUNet d)
  | smul (c : ℝ) (f : ReLUNet d)
  | relu (f : ReLUNet d)

/-- Pointwise evaluation of a `ReLUNet d`. -/
def ReLUNet.eval {d : ℕ} : ReLUNet d → (Fin d → ℝ) → ℝ
  | .const c, _ => c
  | .coord i, x => x i
  | .add f g, x => f.eval x + g.eval x
  | .smul c f, x => c * f.eval x
  | .relu f, x => max 0 (f.eval x)

/-- Affine linear functional as a `ReLUNet d`. -/
noncomputable def affineNet {d : ℕ} (ab : (Fin d → ℝ) × ℝ) : ReLUNet d :=
  (Finset.univ : Finset (Fin d)).toList.foldl
    (fun acc i => .add acc (.smul (ab.1 i) (.coord i))) (.const ab.2)

private lemma eval_affine_foldl {d : ℕ} (l : List (Fin d)) (init : ReLUNet d)
    (a x : Fin d → ℝ) :
    (l.foldl (fun acc i => .add acc (.smul (a i) (.coord i))) init).eval x =
      init.eval x + (l.map fun i => a i * x i).sum := by
  induction l generalizing init with
  | nil => simp
  | cons i rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, ReLUNet.eval]
    ring

private lemma eval_affineNet {d : ℕ} (ab : (Fin d → ℝ) × ℝ) (x : Fin d → ℝ) :
    (affineNet ab).eval x = vdot ab.1 x + ab.2 := by
  unfold affineNet
  rw [eval_affine_foldl, ReLUNet.eval]
  have hsum : ((Finset.univ : Finset (Fin d)).toList.map fun i => ab.1 i * x i).sum =
      ∑ i : Fin d, ab.1 i * x i := by
    rw [← Finset.sum_map_toList]
  rw [hsum]; dsimp only [vdot]; ring

/-- Build a `ReLUNet d` computing any tropical polynomial `P`. -/
noncomputable def reluOfTropList {d : ℕ} : List ((Fin d → ℝ) × ℝ) → ReLUNet d
  | [] => .const 0
  | [ab] => affineNet ab
  | ab :: b :: rest =>
    let f := affineNet ab
    let g := reluOfTropList (b :: rest)
    .add g (.relu (.add f (.smul (-1) g)))

private lemma eval_reluOfTropList {d : ℕ} :
    ∀ (l : List ((Fin d → ℝ) × ℝ)) (hl : l ≠ []) (x : Fin d → ℝ),
      (reluOfTropList l).eval x =
        (l.toFinset.sup' (by
          rcases List.exists_mem_of_ne_nil l hl with ⟨y, hy⟩
          exact ⟨y, List.mem_toFinset.mpr hy⟩) fun ab => vdot ab.1 x + ab.2)
  | [], hl, _ => (hl rfl).elim
  | [ab], _, x => by
    simp only [reluOfTropList, eval_affineNet, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.sup'_singleton]
  | ab :: b :: rest, _, x => by
    have hne : b :: rest ≠ [] := List.cons_ne_nil _ _
    have h2 := eval_reluOfTropList (b :: rest) hne x
    have hev : (reluOfTropList (ab :: b :: rest)).eval x =
        max (vdot ab.1 x + ab.2) ((reluOfTropList (b :: rest)).eval x) := by
      simp only [reluOfTropList, ReLUNet.eval, eval_affineNet]
      by_cases h : vdot ab.1 x + ab.2 ≤ (reluOfTropList (b :: rest)).eval x
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · push_neg at h; rw [max_eq_left (le_of_lt h), max_eq_right (by linarith)]; ring
    rw [hev, h2]
    have hne1 : ({ab} : Finset ((Fin d → ℝ) × ℝ)).Nonempty := Finset.singleton_nonempty ab
    have hne2 : (b :: rest).toFinset.Nonempty := ⟨b, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
    have hu : (ab :: b :: rest).toFinset = {ab} ∪ (b :: rest).toFinset := by ext y; simp [or_left_comm, or_comm]
    have hsup := Finset.sup'_union hne1 hne2 (fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 x + ab.2)
    rw [Finset.sup'_singleton] at hsup
    rw [← hsup]
    exact le_antisymm
      (Finset.sup'_le _ _ fun y hy => Finset.le_sup' (f := fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 x + ab.2) (hu.symm ▸ hy))
      (Finset.sup'_le _ _ fun y hy => Finset.le_sup' (f := fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 x + ab.2) (hu ▸ hy))

/-- **Zhang–Naitzat–Lim (2018) Tropical Rational Equivalence Theorem**:
feedforward ReLU networks of arbitrary depth and width are **identically** differences of two
tropical max-plus polynomials (plus convexity and `≤ |terms|` affine-piece covering). -/
theorem relu_tropical_rational_equiv {d : ℕ} :
    (∀ f : ReLUNet d, ∃ P Q : TropPoly d, ∀ x : Fin d → ℝ, f.eval x = P.eval x - Q.eval x) ∧
    (∀ P Q : TropPoly d, ∃ f : ReLUNet d, ∀ x : Fin d → ℝ, f.eval x = P.eval x - Q.eval x) ∧
    (∀ P : TropPoly d,
      (∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ x y,
        P.eval (fun i => t * x i + (1 - t) * y i) ≤ t * P.eval x + (1 - t) * P.eval y) ∧
      (∀ x, ∃ ab ∈ P.terms, P.eval x = vdot ab.1 x + ab.2)) := by
  refine ⟨?_, ?_, fun P => ⟨fun ht0 ht1 x y => P.convex ht0 ht1 x y,
    fun x => Finset.exists_mem_eq_sup' P.nonempty fun ab => vdot ab.1 x + ab.2⟩⟩
  · intro f
    induction f with
    | const c =>
      refine ⟨TropPoly.const c, TropPoly.const 0, fun x => ?_⟩
      simp [ReLUNet.eval, TropPoly.eval_const]
    | coord i =>
      refine ⟨TropPoly.coord i, TropPoly.const 0, fun x => ?_⟩
      simp [ReLUNet.eval, TropPoly.eval_coord, TropPoly.eval_const]
    | add f g ihf ihg =>
      rcases ihf with ⟨Pf, Qf, hf⟩
      rcases ihg with ⟨Pg, Qg, hg⟩
      refine ⟨Pf.tadd Pg, Qf.tadd Qg, fun x => ?_⟩
      simp only [ReLUNet.eval, TropPoly.eval_tadd, hf x, hg x]; ring
    | smul c f ihf =>
      rcases ihf with ⟨Pf, Qf, hf⟩
      by_cases hc : 0 ≤ c
      · refine ⟨Pf.tscale c, Qf.tscale c, fun x => ?_⟩
        simp only [ReLUNet.eval, TropPoly.eval_tscale hc, hf x]; ring
      · push_neg at hc
        have hnc : 0 ≤ -c := by linarith
        refine ⟨Qf.tscale (-c), Pf.tscale (-c), fun x => ?_⟩
        simp only [ReLUNet.eval, TropPoly.eval_tscale hnc, hf x]; ring
    | relu f ihf =>
      rcases ihf with ⟨Pf, Qf, hf⟩
      refine ⟨Pf.tmax Qf, Qf, fun x => ?_⟩
      simp only [ReLUNet.eval, TropPoly.eval_tmax, hf x]
      by_cases h : Pf.eval x ≤ Qf.eval x
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · push_neg at h; rw [max_eq_left (le_of_lt h), max_eq_right (by linarith)]
  · intro P Q
    let fP := reluOfTropList P.terms.toList
    let fQ := reluOfTropList Q.terms.toList
    refine ⟨.add fP (.smul (-1) fQ), fun x => ?_⟩
    have hPne : P.terms.toList ≠ [] := by
      intro h; exact P.nonempty.ne_empty (Finset.toList_eq_nil.mp h)
    have hQne : Q.terms.toList ≠ [] := by
      intro h; exact Q.nonempty.ne_empty (Finset.toList_eq_nil.mp h)
    simp only [ReLUNet.eval, fP, fQ, eval_reluOfTropList _ hPne, eval_reluOfTropList _ hQne]
    have hPt : P.terms.toList.toFinset = P.terms := Finset.toList_toFinset P.terms
    have hQt : Q.terms.toList.toFinset = Q.terms := Finset.toList_toFinset Q.terms
    have heP : P.terms.toList.toFinset.sup' (by rw [hPt]; exact P.nonempty) (fun ab => vdot ab.1 x + ab.2) = P.eval x := by
      unfold TropPoly.eval
      exact le_antisymm
        (Finset.sup'_le _ _ fun y hy => Finset.le_sup' (f := fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 x + ab.2) (hPt ▸ hy))
        (Finset.sup'_le _ _ fun y hy => Finset.le_sup' (f := fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 x + ab.2) (hPt.symm ▸ hy))
    have heQ : Q.terms.toList.toFinset.sup' (by rw [hQt]; exact Q.nonempty) (fun ab => vdot ab.1 x + ab.2) = Q.eval x := by
      unfold TropPoly.eval
      exact le_antisymm
        (Finset.sup'_le _ _ fun y hy => Finset.le_sup' (f := fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 x + ab.2) (hQt ▸ hy))
        (Finset.sup'_le _ _ fun y hy => Finset.le_sup' (f := fun ab : (Fin d → ℝ) × ℝ => vdot ab.1 x + ab.2) (hQt.symm ▸ hy))
    rw [heP, heQ]; ring

/-! ## Section 4: Achlioptas / Rademacher Projections, JL Embeddings & Concrete Witnesses -/

/-- Sign map `Bool → {±1}`. -/
def rSign (b : Bool) : ℝ := if b then 1 else -1

private lemma rSign_sq (b : Bool) : (rSign b) ^ 2 = 1 := by cases b <;> norm_num [rSign]

/-- Exact sub-Gaussian inequality `cosh u ≤ exp(u² / 2)` for all `u : ℝ`. -/
lemma cosh_le_exp_half_sq (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  suffices h : ∀ v : ℝ, 0 ≤ v → Real.cosh v ≤ Real.exp (v ^ 2 / 2) by
    rcases le_or_gt 0 u with hu | hu
    · exact h u hu
    · have := h (-u) (by linarith)
      simpa [Real.cosh_neg] using this
  intro v hv
  let g : ℝ → ℝ := fun t => t - Real.sinh t / Real.cosh t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((Real.sinh t) ^ 2 / (Real.cosh t) ^ 2) t := by
    intro t
    have hc : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
    have hd := (hasDerivAt_id t).sub ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc)
    convert hd using 1
    have hcs : (Real.cosh t) ^ 2 - (Real.sinh t) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    field_simp; linarith
  have hg_mono : Monotone g := monotone_of_deriv_nonneg
    (fun t => (hg_deriv t).differentiableAt)
    (fun t => by rw [(hg_deriv t).deriv]; positivity)
  have hg_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := fun t ht => by
    have := hg_mono ht; simpa [g] using this
  let f : ℝ → ℝ := fun t => t ^ 2 / 2 - Real.log (Real.cosh t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := by
    intro t
    have hc : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
    have hd := ((hasDerivAt_pow 2 t).div_const 2).sub ((Real.hasDerivAt_cosh t).log hc)
    convert hd using 1
    dsimp only [g]; ring
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hf_deriv t).deriv]; exact hg_nn t (le_of_lt (by simpa using ht)))
  have hf_nn : 0 ≤ f v := by
    have := hf_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hv hv
    simpa [f] using this
  have hlog : Real.log (Real.cosh v) ≤ v ^ 2 / 2 := by dsimp only [f] at hf_nn; linarith
  calc Real.cosh v = Real.exp (Real.log (Real.cosh v)) := (Real.exp_log (Real.cosh_pos v)).symm
    _ ≤ Real.exp (v ^ 2 / 2) := Real.exp_le_exp.mpr hlog

/-- Exact 1-row Rademacher sub-Gaussian MGF: `𝔼_r[exp(s ∑ r_j x_j)] = ∏ cosh(s x_j) ≤ exp(s² ‖x‖₂² / 2)`. -/
theorem rademacher_subgaussian_mgf :
    ∀ {d : ℕ} (x : Fin d → ℝ) (s : ℝ),
      ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, Real.exp (s * ∑ j : Fin d, rSign (r j) * x j) =
        ∏ j : Fin d, Real.cosh (s * x j) ∧
      ∏ j : Fin d, Real.cosh (s * x j) ≤ Real.exp (s ^ 2 * (∑ j : Fin d, (x j) ^ 2) / 2) := by
  intro d
  have heq : ∀ (d : ℕ) (x : Fin d → ℝ) (s : ℝ),
      ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, Real.exp (s * ∑ j : Fin d, rSign (r j) * x j) =
        ∏ j : Fin d, Real.cosh (s * x j) := by
    intro d
    induction d with
    | zero => intro x s; simp
    | succ d ih =>
      intro x s
      have hsplit : ∑ r : Fin (d + 1) → Bool, Real.exp (s * ∑ j : Fin (d + 1), rSign (r j) * x j) =
          (Real.exp (s * x 0) + Real.exp (-(s * x 0))) *
            ∑ r' : Fin d → Bool, Real.exp (s * ∑ j : Fin d, rSign (r' j) * x j.succ) := by
        let e : (Bool × (Fin d → Bool)) ≃ (Fin (d + 1) → Bool) :=
          { toFun := fun ⟨b, r'⟩ => Fin.cons b r'
            invFun := fun r => (r 0, Fin.tail r)
            left_inv := fun ⟨b, r'⟩ => by ext <;> simp [Fin.tail]
            right_inv := fun r => Fin.cons_self_tail r }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
        simp_rw [Fin.sum_univ_succ, e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, rSign]
        simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul, mul_add,
          Real.exp_add, ← Finset.mul_sum]
        ring
      rw [hsplit, Fin.prod_univ_succ, ← ih (fun j => x j.succ) s, Real.cosh_eq]
      rw [show (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d by ring]
      field_simp
  intro x s
  refine ⟨heq d x s, ?_⟩
  calc ∏ j : Fin d, Real.cosh (s * x j)
      ≤ ∏ j : Fin d, Real.exp ((s * x j) ^ 2 / 2) :=
        Finset.prod_le_prod (fun j _ => le_of_lt (Real.cosh_pos _))
          (fun j _ => cosh_le_exp_half_sq (s * x j))
    _ = Real.exp (∑ j : Fin d, (s * x j) ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (s ^ 2 * (∑ j : Fin d, (x j) ^ 2) / 2) := by
        congr 1
        simp_rw [mul_pow, ← Finset.sum_div, ← Finset.mul_sum]

/-- Exact 1-row Rademacher 2nd & 4th moments:
`𝔼[Z²] = ‖x‖₂²` and `𝔼[Z⁴] = 3 ‖x‖₂⁴ - 2 ∑ x_j⁴` (so `Var(Z²) = 2 (‖x‖₂⁴ - ∑ x_j⁴)`). -/
lemma rademacher_row_moments {d : ℕ} (x : Fin d → ℝ) :
    let avg : ((Fin d → Bool) → ℝ) → ℝ := fun f => ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r, f r
    let Z : (Fin d → Bool) → ℝ := fun r => ∑ j : Fin d, rSign (r j) * x j
    let s2 : ℝ := ∑ j : Fin d, (x j) ^ 2
    let s4 : ℝ := ∑ j : Fin d, (x j) ^ 4
    avg (fun r => (Z r) ^ 2) = s2 ∧
    avg (fun r => (Z r) ^ 2 - s2) = 0 ∧
    avg (fun r => ((Z r) ^ 2 - s2) ^ 2) = 2 * (s2 ^ 2 - s4) := by
  have hE2 : ∀ (i j : Fin d),
      ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, rSign (r i) * rSign (r j) =
        if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp_rw [← sq, rSign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
      push_cast; field_simp
    · let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
        { toFun := fun r t => if t = i then !r t else r t
          invFun := fun r t => if t = i then !r t else r t
          left_inv := fun r => by funext t; by_cases h : t = i <;> simp [h]
          right_inv := fun r => by funext t; by_cases h : t = i <;> simp [h] }
      have hzero : ∑ r : Fin d → Bool, rSign (r i) * rSign (r j) = 0 := by
        have hneg : ∑ r : Fin d → Bool, rSign (r i) * rSign (r j) =
            -(∑ r : Fin d → Bool, rSign (r i) * rSign (r j)) := by
          conv_lhs => rw [← Equiv.sum_comp flip]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hji : j ≠ i := Ne.symm hij
          cases hr : r i <;> cases hj : r j <;> simp [flip, hji, rSign, hr, hj]
        linarith
      simp [hij, hzero]
  have hE4 : ∀ (i j k l : Fin d),
      ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, rSign (r i) * rSign (r j) * rSign (r k) * rSign (r l) =
        if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 1 else 0 := by
    intro i j k l
    have hflip_zero : ∀ t : Fin d, (t = i ∨ t = j ∨ t = k ∨ t = l) →
        (if t = i then 1 else 0) + (if t = j then 1 else 0) +
        (if t = k then 1 else 0) + (if t = l then 1 else 0) ≡ 1 [MOD 2] →
        ∑ r : Fin d → Bool, rSign (r i) * rSign (r j) * rSign (r k) * rSign (r l) = 0 := by
      intro t _ hodd_cnt
      let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
        { toFun := fun r u => if u = t then !r u else r u
          invFun := fun r u => if u = t then !r u else r u
          left_inv := fun r => by funext u; by_cases h : u = t <;> simp [h]
          right_inv := fun r => by funext u; by_cases h : u = t <;> simp [h] }
      have hstep : ∀ (r : Fin d → Bool) (u : Fin d),
          rSign (flip r u) = (if t = u then (-1 : ℝ) else 1) * rSign (r u) := by
        intro r u; by_cases h : u = t
        · subst h; cases hr : r u <;> simp [flip, rSign, hr]
        · simp [flip, h, Ne.symm h]
      have hprod_neg : (if t = i then (-1 : ℝ) else 1) * (if t = j then -1 else 1) *
          (if t = k then -1 else 1) * (if t = l then -1 else 1) = -1 := by
        have hc : ∀ (q : Prop) [Decidable q],
            (if q then (-1 : ℝ) else 1) = (-1 : ℝ) ^ (if q then (1 : ℕ) else 0) := fun q _ => by
          by_cases h : q <;> simp [h]
        rw [hc (t = i), hc (t = j), hc (t = k), hc (t = l),
          ← pow_add, ← pow_add, ← pow_add]
        exact (Nat.odd_iff.mpr (by simpa [Nat.ModEq] using hodd_cnt)).neg_one_pow
      have hneg : ∑ r : Fin d → Bool, rSign (r i) * rSign (r j) * rSign (r k) * rSign (r l) =
          -(∑ r : Fin d → Bool, rSign (r i) * rSign (r j) * rSign (r k) * rSign (r l)) := by
        conv_lhs => rw [← Equiv.sum_comp flip]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hstep r i, hstep r j, hstep r k, hstep r l]
        calc _ = ((if t = i then (-1 : ℝ) else 1) * (if t = j then -1 else 1) *
              (if t = k then -1 else 1) * (if t = l then -1 else 1)) *
              (rSign (r i) * rSign (r j) * rSign (r k) * rSign (r l)) := by ring
          _ = _ := by rw [hprod_neg]; ring
      linarith
    have h1_avg : ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ _r : Fin d → Bool, (1 : ℝ) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hpos : (2 : ℝ) ^ d ≠ 0 := by positivity
      push_cast; field_simp
    by_cases hp : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
    · simp only [hp, ↓reduceIte]
      have hall1 : ∀ r : Fin d → Bool, rSign (r i) * rSign (r j) * rSign (r k) * rSign (r l) = 1 := by
        intro r
        have hsq : ∀ b : Bool, rSign b * rSign b = 1 := fun b => by cases b <;> norm_num [rSign]
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · calc rSign (r i) * rSign (r i) * rSign (r k) * rSign (r k)
              = (rSign (r i) * rSign (r i)) * (rSign (r k) * rSign (r k)) := by ring
            _ = 1 := by rw [hsq, hsq]; norm_num
        · calc rSign (r i) * rSign (r j) * rSign (r i) * rSign (r j)
              = (rSign (r i) * rSign (r i)) * (rSign (r j) * rSign (r j)) := by ring
            _ = 1 := by rw [hsq, hsq]; norm_num
        · calc rSign (r i) * rSign (r j) * rSign (r j) * rSign (r i)
              = (rSign (r i) * rSign (r i)) * (rSign (r j) * rSign (r j)) := by ring
            _ = 1 := by rw [hsq, hsq]; norm_num
      simp_rw [hall1]; exact h1_avg
    · simp only [hp, ↓reduceIte]
      have hz : ∑ r : Fin d → Bool, rSign (r i) * rSign (r j) * rSign (r k) * rSign (r l) = 0 := by
        by_cases hij : i = j
        · by_cases hik : i = k
          · have hil : i ≠ l := fun h => hp (Or.inl ⟨hij, hik.symm.trans h⟩)
            exact hflip_zero l (Or.inr (Or.inr (Or.inr rfl))) (by subst hij; subst hik; simp [Ne.symm hil, Nat.ModEq])
          · exact hflip_zero k (Or.inr (Or.inr (Or.inl rfl))) (by
              have hkl : k ≠ l := fun h => hp (Or.inl ⟨hij, h⟩)
              subst hij; simp [Ne.symm hik, hkl, Nat.ModEq])
        · by_cases hik : i = k
          · have hjl : j ≠ l := fun h => hp (Or.inr (Or.inl ⟨hik, h⟩))
            exact hflip_zero j (Or.inr (Or.inl rfl)) (by subst hik; simp [Ne.symm hij, hjl, Nat.ModEq])
          · by_cases hil : i = l
            · have hjk : j ≠ k := fun h => hp (Or.inr (Or.inr ⟨hil, h⟩))
              exact hflip_zero j (Or.inr (Or.inl rfl)) (by subst hil; simp [Ne.symm hij, hjk, Nat.ModEq])
            · exact hflip_zero i (Or.inl rfl) (by simp [hij, hik, hil, Nat.ModEq])
      simp [hz]
  intro avg Z s2 s4
  have hmean : avg (fun r => (Z r) ^ 2) = s2 := by
    dsimp only [avg, Z, s2]
    have hexp : ∑ r : Fin d → Bool, (∑ j : Fin d, rSign (r j) * x j) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (∑ r : Fin d → Bool, rSign (r i) * rSign (r j)) * (x i * x j) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun r _ => by ring
    rw [hexp, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← mul_assoc, hE2]
    refine Finset.sum_congr rfl fun i _ => by simp [sq]
  have havg1 : avg (fun _ => 1) = 1 := by
    dsimp only [avg]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (2 : ℝ) ^ d ≠ 0 := by positivity
    push_cast; field_simp
  have hcentered : avg (fun r => (Z r) ^ 2 - s2) = 0 := by
    have : avg (fun r => (Z r) ^ 2 - s2) = avg (fun r => (Z r) ^ 2) - s2 * avg (fun _ => 1) := by
      dsimp only [avg]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, nsmul_eq_mul]; ring
    rw [this, hmean, havg1]; ring
  have h4th : avg (fun r => (Z r) ^ 4) = 3 * s2 ^ 2 - 2 * s4 := by
    dsimp only [avg, Z]
    have hexp : ∑ r : Fin d → Bool, (∑ j : Fin d, rSign (r j) * x j) ^ 4 =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (∑ r : Fin d → Bool, rSign (r i) * rSign (r j) * rSign (r k) * rSign (r l)) *
            (x i * x j * x k * x l) := by
      have h1 : ∀ r : Fin d → Bool, (∑ j : Fin d, rSign (r j) * x j) ^ 4 =
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (rSign (r i) * rSign (r j) * rSign (r k) * rSign (r l)) * (x i * x j * x k * x l) := by
        intro r
        set a : Fin d → ℝ := fun j => rSign (r j) * x j
        have h4sum : (∑ j : Fin d, a j) ^ 4 =
            ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, a i * a j * a k * a l := by
          rw [show (∑ j : Fin d, a j) ^ 4 =
            ((∑ i, a i) * (∑ j, a j)) * ((∑ k, a k) * (∑ l, a l)) by ring]
          trans (∑ i : Fin d, ∑ j : Fin d, a i * a j) * (∑ k : Fin d, ∑ l : Fin d, a k * a l)
          · congr 1 <;> (rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..)
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by ring
        rw [h4sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by dsimp only [a]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
    rw [hexp, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← mul_assoc, hE4]
    have hcnt : ∀ i j k l : Fin d,
        (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℝ) else 0) =
        (if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) +
        (if i = l ∧ j = k then 1 else 0) - 2 * (if i = j ∧ j = k ∧ k = l then 1 else 0) := by
      intro i j k l
      by_cases hq : i = j ∧ j = k ∧ k = l
      · rcases hq with ⟨rfl, rfl, rfl⟩; norm_num
      · have h12 : ¬((i = j ∧ k = l) ∧ (i = k ∧ j = l)) := fun ⟨⟨a, b⟩, ⟨c, _⟩⟩ =>
          hq ⟨a, a.symm.trans c, c.symm.trans (a.trans (a.symm.trans c)) |>.symm |> fun _ => b⟩
        have h13 : ¬((i = j ∧ k = l) ∧ (i = l ∧ j = k)) := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ =>
          hq ⟨a, d, b⟩
        have h23 : ¬((i = k ∧ j = l) ∧ (i = l ∧ j = k)) := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ =>
          hq ⟨c.trans b.symm, d, a.symm.trans c⟩
        simp only [hq, ↓reduceIte, mul_zero, sub_zero]
        by_cases h1 : i = j ∧ k = l
        · have hn2 : ¬(i = k ∧ j = l) := fun h2 => hq ⟨h1.1, h1.1.symm.trans h2.1, h1.2⟩
          have hn3 : ¬(i = l ∧ j = k) := fun h3 => h13 ⟨h1, h3⟩
          rw [if_pos (Or.inl h1), if_pos h1, if_neg hn2, if_neg hn3]; norm_num
        · by_cases h2 : i = k ∧ j = l
          · have hn3 : ¬(i = l ∧ j = k) := fun h3 => h23 ⟨h2, h3⟩
            rw [if_pos (Or.inr (Or.inl h2)), if_neg h1, if_pos h2, if_neg hn3]; norm_num
          · by_cases h3 : i = l ∧ j = k
            · rw [if_pos (Or.inr (Or.inr h3)), if_neg h1, if_neg h2, if_pos h3]; norm_num
            · have hno : ¬((i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)) := by tauto
              rw [if_neg hno, if_neg h1, if_neg h2, if_neg h3]; norm_num
    simp_rw [hcnt, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have t1 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (if i = j ∧ k = l then (1 : ℝ) else 0) * (x i * x j * x k * x l) = s2 ^ 2 := by
      dsimp only [s2]
      have : ∀ i j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (if i = j ∧ k = l then (1 : ℝ) else 0) * (x i * x j * x k * x l) =
          if i = j then (x i) ^ 2 * ∑ k : Fin d, (x k) ^ 2 else 0 := by
        intro i j
        by_cases h : i = j
        · subst h; simp only [true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        · simp [h]
      simp_rw [this]; simp [← Finset.sum_mul, sq]
    have t2 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (if i = k ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x k * x l) = s2 ^ 2 := by
      dsimp only [s2]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      have : ∀ i k : Fin d, ∑ j : Fin d, ∑ l : Fin d,
          (if i = k ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x k * x l) =
          if i = k then (x i) ^ 2 * ∑ j : Fin d, (x j) ^ 2 else 0 := by
        intro i k
        by_cases h : i = k
        · subst h; simp only [true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        · simp [h]
      simp_rw [this]; simp [← Finset.sum_mul, sq]
    have t3 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (if i = l ∧ j = k then (1 : ℝ) else 0) * (x i * x j * x k * x l) = s2 ^ 2 := by
      dsimp only [s2]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]
      have : ∀ i l : Fin d, ∑ k : Fin d, ∑ j : Fin d,
          (if i = l ∧ j = k then (1 : ℝ) else 0) * (x i * x j * x k * x l) =
          if i = l then (x i) ^ 2 * ∑ k : Fin d, (x k) ^ 2 else 0 := by
        intro i l
        by_cases h : i = l
        · subst h; simp only [true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        · simp [h]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      simp_rw [this]; simp [← Finset.sum_mul, sq]
    have t4 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        2 * (if i = j ∧ j = k ∧ k = l then (1 : ℝ) else 0) * (x i * x j * x k * x l) = 2 * s4 := by
      dsimp only [s4]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          2 * (if i = j ∧ j = k ∧ k = l then (1 : ℝ) else 0) * (x i * x j * x k * x l) =
          2 * (x i) ^ 4 := by
        have h1 : ∀ j k : Fin d, ∑ l : Fin d,
            2 * (if i = j ∧ j = k ∧ k = l then (1 : ℝ) else 0) * (x i * x j * x k * x l) =
            if i = j ∧ j = k then 2 * (x i) ^ 4 else 0 := by
          intro j k
          by_cases h : i = j ∧ j = k
          · rcases h with ⟨rfl, rfl⟩
            simp only [true_and, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
              Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring
          · simp [← and_assoc, h]
        simp_rw [h1]
        have h2 : ∀ j : Fin d, ∑ k : Fin d, (if i = j ∧ j = k then 2 * (x i) ^ 4 else 0) =
            if i = j then 2 * (x i) ^ 4 else 0 := by
          intro j; by_cases h : i = j <;> simp [h]
        simp_rw [h2]; simp
      exact this
    have t1' : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (if i = j ∧ k = l then (1 : ℝ) else 0) * x i * x j * x k * x l = s2 ^ 2 := by
      simpa only [mul_assoc] using t1
    have t2' : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (if i = k ∧ j = l then (1 : ℝ) else 0) * x i * x j * x k * x l = s2 ^ 2 := by
      simpa only [mul_assoc] using t2
    have t3' : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (if i = l ∧ j = k then (1 : ℝ) else 0) * x i * x j * x k * x l = s2 ^ 2 := by
      simpa only [mul_assoc] using t3
    have t4' : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (2 * if i = j ∧ j = k ∧ k = l then (1 : ℝ) else 0) * x i * x j * x k * x l = 2 * s4 := by
      simpa only [mul_assoc] using t4
    rw [t1', t2', t3', t4']; ring
  have hvar : avg (fun r => ((Z r) ^ 2 - s2) ^ 2) = 2 * (s2 ^ 2 - s4) := by
    have hexp : avg (fun r => ((Z r) ^ 2 - s2) ^ 2) =
        avg (fun r => (Z r) ^ 4) - 2 * s2 * avg (fun r => (Z r) ^ 2) + s2 ^ 2 * avg (fun _ => 1) := by
      dsimp only [avg]
      have : ∑ r, ((Z r) ^ 2 - s2) ^ 2 =
          (∑ r, (Z r) ^ 4) - 2 * s2 * (∑ r, (Z r) ^ 2) + s2 ^ 2 * ∑ _r : Fin d → Bool, (1 : ℝ) := by
        calc ∑ r, ((Z r) ^ 2 - s2) ^ 2
            = ∑ r, ((Z r) ^ 4 - 2 * s2 * (Z r) ^ 2 + s2 ^ 2 * 1) :=
              Finset.sum_congr rfl fun r _ => by ring
          _ = (∑ r, (Z r) ^ 4) - (∑ r, 2 * s2 * (Z r) ^ 2) + ∑ _r, s2 ^ 2 * 1 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [this]; ring
    rw [hexp, h4th, hmean, havg1]; ring
  exact ⟨hmean, hcentered, hvar⟩

/-- Achlioptas random projection `A(R) x = (1 / √k) R x` squared norm. -/
noncomputable def achlioptasNormSq {k d : ℕ} (R : Fin k → Fin d → Bool) (x : Fin d → ℝ) : ℝ :=
  (1 / (k : ℝ)) * ∑ a : Fin k, (∑ j : Fin d, rSign (R a j) * x j) ^ 2

/-- Exact unbiasedness and variance of the `k`-row Achlioptas / Rademacher projection. -/
theorem achlioptas_unbiased_and_variance {k d : ℕ} (hk : 1 ≤ k) (x : Fin d → ℝ) :
    let Ω := Fin k → Fin d → Bool
    let w : ℝ := 1 / (2 : ℝ) ^ (k * d)
    let s2 : ℝ := ∑ j : Fin d, (x j) ^ 2
    let s4 : ℝ := ∑ j : Fin d, (x j) ^ 4
    w * ∑ R : Ω, achlioptasNormSq R x = s2 ∧
    w * ∑ R : Ω, (achlioptasNormSq R x - s2) ^ 2 = (2 / (k : ℝ)) * (s2 ^ 2 - s4) ∧
    (2 / (k : ℝ)) * (s2 ^ 2 - s4) ≤ (2 / (k : ℝ)) * s2 ^ 2 := by
  intro Ω w s2 s4
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let Z : (Fin d → Bool) → ℝ := fun r => ∑ j : Fin d, rSign (r j) * x j
  have hmom := rademacher_row_moments x
  have havg_row : ∀ (a : Fin k) (f : (Fin d → Bool) → ℝ),
      w * ∑ R : Ω, f (R a) = (1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, f r := by
    intro a f
    have hcard_other : Fintype.card ({b : Fin k // b ≠ a} → Fin d → Bool) = 2 ^ ((k - 1) * d) := by
      have hc : Fintype.card {b : Fin k // b ≠ a} = k - 1 := by
        rw [Fintype.card_subtype_compl]; simp
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hc, ← pow_mul, mul_comm]
    let e : ((Fin d → Bool) × ({b : Fin k // b ≠ a} → Fin d → Bool)) ≃ Ω :=
      { toFun := fun ⟨r, g⟩ b => if hb : b = a then r else g ⟨b, hb⟩
        invFun := fun R => (R a, fun b => R b.1)
        left_inv := fun ⟨r, g⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨b, hb⟩; simp [hb]
        right_inv := fun R => by funext b; by_cases hb : b = a <;> simp [hb] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_mk, dite_true, Finset.sum_const, Finset.card_univ, hcard_other,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hpow : (2 : ℝ) ^ (k * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ ((k - 1) * d) := by
      rw [← pow_add, show d + (k - 1) * d = k * d by
        have : k = 1 + (k - 1) := by omega
        calc d + (k - 1) * d = (1 + (k - 1)) * d := by ring
          _ = k * d := by rw [← this]]
    dsimp only [w]; rw [hpow]; push_cast; field_simp
  have havg_two : ∀ (a b : Fin k) (hab : a ≠ b) (f g : (Fin d → Bool) → ℝ),
      w * ∑ R : Ω, f (R a) * g (R b) =
        ((1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, f r) *
        ((1 / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, g r) := by
    intro a b hab f g
    have hcard_other : Fintype.card ({c : Fin k // c ≠ a ∧ c ≠ b} → Fin d → Bool) =
        2 ^ ((k - 2) * d) := by
      have hc : Fintype.card {c : Fin k // c ≠ a ∧ c ≠ b} = k - 2 := by
        have hsub : ((Finset.univ : Finset (Fin k)).erase a).erase b =
            Finset.univ.filter fun c => c ≠ a ∧ c ≠ b := by
          ext c; simp [and_comm]
        rw [Fintype.card_subtype, ← hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hc, ← pow_mul, mul_comm]
    let e : ((Fin d → Bool) × (Fin d → Bool) × ({c : Fin k // c ≠ a ∧ c ≠ b} → Fin d → Bool)) ≃ Ω :=
      { toFun := fun ⟨ra, rb, h⟩ c =>
          if hca : c = a then ra else if hcb : c = b then rb else h ⟨c, hca, hcb⟩
        invFun := fun R => (R a, R b, fun c => R c.1)
        left_inv := fun ⟨ra, rb, h⟩ => by
          refine Prod.ext (by simp) (Prod.ext (by simp [hab.symm]) (funext fun ⟨c, hca, hcb⟩ => by simp [hca, hcb]))
        right_inv := fun R => by
          funext c
          by_cases hca : c = a
          · subst hca; simp
          · by_cases hcb : c = b
            · subst hcb; simp [hca]
            · simp [hca, hcb] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ ra : Fin d → Bool,
        ∑ p : (Fin d → Bool) × ({c : Fin k // c ≠ a ∧ c ≠ b} → Fin d → Bool),
          f (e (ra, p) a) * g (e (ra, p) b) =
          (2 : ℝ) ^ ((k - 2) * d) * (f ra * ∑ rb : Fin d → Bool, g rb) := by
      intro ra
      rw [Fintype.sum_prod_type]
      have hfe : ∀ (rb : Fin d → Bool) (h : {c : Fin k // c ≠ a ∧ c ≠ b} → Fin d → Bool),
          f (e (ra, rb, h) a) * g (e (ra, rb, h) b) = f ra * g rb := by
        intro rb h; simp [e, hab.symm]
      simp_rw [hfe]
      rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, hcard_other, nsmul_eq_mul,
        ← Finset.mul_sum]
      push_cast; ring
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
    have hpow : (2 : ℝ) ^ (k * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ d * (2 : ℝ) ^ ((k - 2) * d) := by
      rw [← pow_add, ← pow_add]
      congr 1
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        exact hab (Fin.ext (by have := a.isLt; have := b.isLt; omega))
      calc k * d = (2 + (k - 2)) * d := by rw [show 2 + (k - 2) = k by omega]
        _ = d + d + (k - 2) * d := by ring
    dsimp only [w]; rw [hpow]; field_simp
  have hunb : w * ∑ R : Ω, achlioptasNormSq R x = s2 := by
    unfold achlioptasNormSq
    rw [← Finset.mul_sum, Finset.sum_comm]
    calc w * ((1 / (k : ℝ)) * ∑ a : Fin k, ∑ R : Ω, (Z (R a)) ^ 2)
        = (1 / (k : ℝ)) * ∑ a : Fin k, (w * ∑ R : Ω, (Z (R a)) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (1 / (k : ℝ)) * ∑ _a : Fin k, s2 := by
          congr 1; refine Finset.sum_congr rfl fun a _ => ?_
          rw [havg_row a (fun r => (Z r) ^ 2)]
          exact hmom.1
      _ = s2 := by simp [Finset.sum_const]; field_simp
  have hvar : w * ∑ R : Ω, (achlioptasNormSq R x - s2) ^ 2 = (2 / (k : ℝ)) * (s2 ^ 2 - s4) := by
    let Y : (Fin d → Bool) → ℝ := fun r => (Z r) ^ 2 - s2
    have hrew : ∀ R : Ω, achlioptasNormSq R x - s2 = (1 / (k : ℝ)) * ∑ a : Fin k, Y (R a) := by
      intro R; unfold achlioptasNormSq; dsimp only [Y, Z]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hexp : ∑ R : Ω, (achlioptasNormSq R x - s2) ^ 2 =
        (1 / (k : ℝ)) ^ 2 * ∑ a : Fin k, ∑ b : Fin k, ∑ R : Ω, Y (R a) * Y (R b) := by
      simp_rw [hrew, mul_pow]
      rw [← Finset.mul_sum]
      congr 1
      trans ∑ R : Ω, ∑ a : Fin k, ∑ b : Fin k, Y (R a) * Y (R b)
      · refine Finset.sum_congr rfl fun R _ => by
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => Finset.mul_sum ..
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hexp]
    have hterm : ∀ a b : Fin k, w * ∑ R : Ω, Y (R a) * Y (R b) =
        if a = b then 2 * (s2 ^ 2 - s4) else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        have h2 := havg_row a (fun r => (Y r) ^ 2)
        have h3 : (1 / (2 : ℝ) ^ d) * ∑ r, (Y r) ^ 2 = 2 * (s2 ^ 2 - s4) := hmom.2.2
        have heq := h2.trans h3
        simpa only [sq] using heq
      · simp only [hab, ↓reduceIte]
        rw [havg_two a b hab Y Y]
        have hz : (1 / (2 : ℝ) ^ d) * ∑ r, Y r = 0 := hmom.2.1
        rw [hz, mul_zero]
    calc w * ((1 / (k : ℝ)) ^ 2 * ∑ a : Fin k, ∑ b : Fin k, ∑ R : Ω, Y (R a) * Y (R b))
        = (1 / (k : ℝ)) ^ 2 * ∑ a : Fin k, ∑ b : Fin k, (w * ∑ R : Ω, Y (R a) * Y (R b)) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun R _ => by ring
      _ = (1 / (k : ℝ)) ^ 2 * ∑ a : Fin k, (2 * (s2 ^ 2 - s4)) := by
          congr 1; exact Finset.sum_congr rfl fun a _ => by simp_rw [hterm a]; simp
      _ = (2 / (k : ℝ)) * (s2 ^ 2 - s4) := by
          simp [Finset.sum_const]; field_simp
  have hs4_nn : 0 ≤ s4 := Finset.sum_nonneg fun j _ => by positivity
  exact ⟨hunb, hvar, mul_le_mul_of_nonneg_left (by linarith) (by positivity)⟩

/-- **Finite-Sample Johnson–Lindenstrauss Existence via Achlioptas Chebyshev Union Bound**:
whenever `k ε² > N (N - 1)`, there exists a deterministic sign matrix `R ∈ {±1}^{k × d}` preserving
ALL pairwise squared distances of `N` points in `ℝ^d` within `1 ± ε`! -/
theorem achlioptas_jl_chebyshev_existence {N d k : ℕ} (x : Fin N → Fin d → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hk : ((N * (N - 1) : ℕ) : ℝ) < (k : ℝ) * ε ^ 2) :
    ∃ R : Fin k → Fin d → Bool, ∀ i j : Fin N,
      (1 - ε) * (∑ r : Fin d, (x i r - x j r) ^ 2) ≤
        achlioptasNormSq R (fun r => x i r - x j r) ∧
      achlioptasNormSq R (fun r => x i r - x j r) ≤
        (1 + ε) * (∑ r : Fin d, (x i r - x j r) ^ 2) := by
  classical
  have hk_pos : 1 ≤ k := by
    by_contra h0; push_neg at h0
    have : k = 0 := by omega
    subst this; simp only [Nat.cast_zero, zero_mul] at hk
    linarith [Nat.cast_nonneg (α := ℝ) (N * (N - 1))]
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let Ω := Fin k → Fin d → Bool
  let w : ℝ := 1 / (2 : ℝ) ^ (k * d)
  have hw_pos : 0 < w := by positivity
  let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 < p.2
  let bad (p : Fin N × Fin N) : Finset Ω :=
    Finset.univ.filter fun R =>
      ε * (∑ r : Fin d, (x p.1 r - x p.2 r) ^ 2) <
        |achlioptasNormSq R (fun r => x p.1 r - x p.2 r) - ∑ r : Fin d, (x p.1 r - x p.2 r) ^ 2|
  have hbad_p : ∀ p : Fin N × Fin N, w * ((bad p).card : ℝ) ≤ 2 / ((k : ℝ) * ε ^ 2) := by
    intro p
    let Δ : Fin d → ℝ := fun r => x p.1 r - x p.2 r
    let s2 : ℝ := ∑ r : Fin d, (Δ r) ^ 2
    by_cases hs0 : s2 = 0
    · have hΔ0 : Δ = 0 := by
        funext r
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (Δ r))).mp hs0 r (Finset.mem_univ r))
      have hemp : bad p = ∅ := by
        ext R; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
        have : achlioptasNormSq R Δ = 0 := by simp [achlioptasNormSq, hΔ0]
        change |achlioptasNormSq R Δ - s2| ≤ ε * s2
        rw [this, hs0]; simp
      rw [hemp]; simp; positivity
    · have hs_pos : 0 < s2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hs0)
      have hmarkov : (ε * s2) ^ 2 * ((bad p).card : ℝ) ≤
          ∑ R : Ω, (achlioptasNormSq R Δ - s2) ^ 2 := by
        calc (ε * s2) ^ 2 * ((bad p).card : ℝ)
            = ∑ _R ∈ bad p, (ε * s2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ R ∈ bad p, (achlioptasNormSq R Δ - s2) ^ 2 :=
              Finset.sum_le_sum fun R hR => by
                have hlt : ε * s2 < |achlioptasNormSq R Δ - s2| := (Finset.mem_filter.mp hR).2
                have habs : |ε * s2| ≤ |achlioptasNormSq R Δ - s2| := by
                  rw [abs_of_pos (mul_pos hε hs_pos)]; exact le_of_lt hlt
                simpa [sq_abs] using sq_le_sq.mpr habs
          _ ≤ ∑ R : Ω, (achlioptasNormSq R Δ - s2) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have hvar := achlioptas_unbiased_and_variance hk_pos Δ
      have hvar_le : w * ∑ R : Ω, (achlioptasNormSq R Δ - s2) ^ 2 ≤ (2 / (k : ℝ)) * s2 ^ 2 :=
        hvar.2.1.trans_le hvar.2.2
      have h1 : (ε * s2) ^ 2 * (w * ((bad p).card : ℝ)) ≤ (2 / (k : ℝ)) * s2 ^ 2 := by
        calc (ε * s2) ^ 2 * (w * ((bad p).card : ℝ))
            = w * ((ε * s2) ^ 2 * ((bad p).card : ℝ)) := by ring
          _ ≤ w * ∑ R : Ω, (achlioptasNormSq R Δ - s2) ^ 2 :=
              mul_le_mul_of_nonneg_left hmarkov (le_of_lt hw_pos)
          _ ≤ (2 / (k : ℝ)) * s2 ^ 2 := hvar_le
      have hden : 0 < (ε * s2) ^ 2 := by positivity
      rw [le_div_iff₀ (by positivity)]
      have hs2_pos : 0 < s2 ^ 2 := sq_pos_of_pos hs_pos
      have : w * ((bad p).card : ℝ) * (k : ℝ) * ε ^ 2 * s2 ^ 2 ≤ 2 * s2 ^ 2 := by
        calc w * ((bad p).card : ℝ) * (k : ℝ) * ε ^ 2 * s2 ^ 2
            = (k : ℝ) * ((ε * s2) ^ 2 * (w * ((bad p).card : ℝ))) := by ring
          _ ≤ (k : ℝ) * ((2 / (k : ℝ)) * s2 ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt hk_r)
          _ = 2 * s2 ^ 2 := by field_simp
      nlinarith
  have hpairs_card : 2 * pairs.card = N * (N - 1) := by
    have hdisj : Disjoint pairs (Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
    have hsw : pairs.card = (Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1).card :=
      Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => by simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
        (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
        (fun p hp => ⟨(p.2, p.1), by simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
    have hu : pairs ∪ (Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1) =
        Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 := by
      ext p; simp only [pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim ne_of_lt (fun h' => (ne_of_lt h').symm), ne_iff_lt_or_gt.mp⟩
    have hf := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N × Fin N))) (p := fun p => p.1 = p.2)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hf
    have hdiag : (Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2).card = N := by
      have : (Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2).card =
          (Finset.univ : Finset (Fin N)).card :=
        Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p₁ h1 p₂ h2 heq => by
            dsimp only at heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact Prod.ext heq (h1.symm.trans (heq.trans h2)))
          (fun u _ => ⟨(u, u), by simp, rfl⟩)
      simpa using this
    have hsum : (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).card = 2 * pairs.card := by
      rw [← hu, Finset.card_union_of_disjoint hdisj, ← hsw, two_mul]
    rw [hdiag, hsum] at hf
    cases N with
    | zero =>
      have hp0 : pairs.card = 0 := by simp [pairs]
      simp [hp0]
    | succ m =>
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      rw [Nat.add_sub_cancel]; omega
  let allBad : Finset Ω := pairs.biUnion bad
  have hlt1 : w * (allBad.card : ℝ) < 1 := by
    calc w * (allBad.card : ℝ)
        ≤ w * ∑ p ∈ pairs, ((bad p).card : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hw_pos)
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ p ∈ pairs, w * ((bad p).card : ℝ) := Finset.mul_sum ..
      _ ≤ ∑ _p ∈ pairs, (2 / ((k : ℝ) * ε ^ 2)) := Finset.sum_le_sum fun p _ => hbad_p p
      _ = ((2 * pairs.card : ℕ) : ℝ) / ((k : ℝ) * ε ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ = ((N * (N - 1) : ℕ) : ℝ) / ((k : ℝ) * ε ^ 2) := by rw [hpairs_card]
      _ < 1 := (div_lt_one (by positivity)).mpr hk
  have hcard_lt : allBad.card < (Finset.univ : Finset Ω).card := by
    have htot : w * ((Finset.univ : Finset Ω).card : ℝ) = 1 := by
      dsimp only [w]
      have : (Finset.univ : Finset Ω).card = 2 ^ (k * d) := by
        simp only [Ω, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [← pow_mul, mul_comm]
      rw [this]; push_cast; field_simp
    have : (allBad.card : ℝ) < ((Finset.univ : Finset Ω).card : ℝ) := by nlinarith
    exact_mod_cast this
  have hex : ∃ R : Ω, R ∉ allBad := by
    by_contra h; push_neg at h
    exact not_lt_of_ge (Finset.card_le_card fun R _ => h R) hcard_lt
  rcases hex with ⟨R, hR⟩
  refine ⟨R, fun i j => ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnb : R ∉ bad (i, j) := fun hb =>
      hR (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hb⟩)
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnb
    have h := abs_le.mp hnb
    constructor <;> linarith
  · simp [achlioptasNormSq]
  · have hnb : R ∉ bad (j, i) := fun hb =>
      hR (Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, hb⟩)
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnb
    have hsq_eq : ∑ r : Fin d, (x i r - x j r) ^ 2 = ∑ r : Fin d, (x j r - x i r) ^ 2 :=
      Finset.sum_congr rfl fun r _ => by ring
    have ha_eq : achlioptasNormSq R (fun r => x i r - x j r) =
        achlioptasNormSq R (fun r => x j r - x i r) := by
      unfold achlioptasNormSq
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      have : ∑ r : Fin d, rSign (R a r) * (x i r - x j r) =
          -(∑ r : Fin d, rSign (R a r) * (x j r - x i r)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
      rw [this, neg_sq]
    rw [hsq_eq, ha_eq]
    have h := abs_le.mp hnb
    constructor <;> linarith

/-- Concrete witnesses across all four parts of `A52`. -/
theorem achlioptas_jl_and_a52_witness :
    (let pts : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]
     IsSymPSD (fun i j => Real.exp (-1 * ∑ r : Fin 2, (pts i r - pts j r) ^ 2))) ∧
    (let H : Fin 3 → (Fin 2 → ℝ) × ℝ :=
       ![(fun i => if i = 0 then 1 else 0, 0),
         (fun i => if i = 1 then 1 else 0, 0),
         (fun _ => 1, -1)]
     (signVecs 3 2 H).card = 7 ∧ buck 3 2 = 7) ∧
    (let P : TropPoly 1 := (TropPoly.coord 0).tmax ⟨{(fun _ => -1, 0)}, Finset.singleton_nonempty _⟩
     let Q : TropPoly 1 := TropPoly.const 0
     ∀ x : Fin 1 → ℝ, P.eval x - Q.eval x = |x 0|) ∧
    (let x : Fin 2 → ℝ := ![1, 1]
     let w : ℝ := 1 / (2 : ℝ) ^ (4 * 2)
     w * ∑ R : Fin 4 → Fin 2 → Bool, achlioptasNormSq R x = 2 ∧
     w * ∑ R : Fin 4 → Fin 2 → Bool, (achlioptasNormSq R x - 2) ^ 2 = 1 ∧
     (1 : ℝ) < (2 / (4 : ℝ)) * (2 : ℝ) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 3×3 Gaussian RBF kernel PSD on `ℝ²`
    let pts : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]
    exact gaussian_rbf_kernel_psd pts (γ := 1) (by norm_num)
  · -- 2D 3-line arrangement hits `7 = C(3,0) + C(3,1) + C(3,2)`
    classical
    intro H
    have hbk : buck 3 2 = 7 := by decide
    have hle : (signVecs 3 2 H).card ≤ 7 := by rw [← hbk]; exact hyperplane_regions_le_buck 3 2 H
    let witnessPts : Fin 7 → Fin 2 → ℝ :=
      ![![1, 1], ![1/4, 1/4], ![1, -1], ![-1, 1], ![-1, -1], ![2, -1/2], ![-1/2, 2]]
    let sig : Fin 7 → Fin 3 → Bool :=
      ![![true, true, true], ![true, true, false], ![true, false, false],
        ![false, true, false], ![false, false, false], ![true, false, true], ![false, true, true]]
    have hmem : ∀ k : Fin 7, sig k ∈ signVecs 3 2 H := by
      intro k
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, witnessPts k, fun i => ?_⟩
      fin_cases k <;> fin_cases i <;> norm_num [sig, witnessPts, H, vdot, Fin.sum_univ_two]
    have hinj : Function.Injective sig := by decide
    have hge : 7 ≤ (signVecs 3 2 H).card := by
      calc 7 = (Finset.univ : Finset (Fin 7)).card := by simp
        _ = (Finset.univ.image sig).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (signVecs 3 2 H).card := Finset.card_le_card fun σ hσ => by
            rcases Finset.mem_image.mp hσ with ⟨k, _, rfl⟩; exact hmem k
    exact ⟨by omega, hbk⟩
  · -- Tropical witness: `|x| = max(x, -x) - 0`
    intro P Q x
    simp only [P, Q, TropPoly.eval_tmax, TropPoly.eval_coord, TropPoly.eval_const, sub_zero]
    rw [show (⟨{(fun _ : Fin 1 => (-1 : ℝ), (0 : ℝ))}, Finset.singleton_nonempty _⟩ : TropPoly 1).eval x =
      -(x 0) by simp [TropPoly.eval, vdot]]
    exact abs_eq_max_neg.symm
  · -- Achlioptas `d = 2, k = 4, x = (1, 1)`: variance `1 < 2`
    intro x w
    have h := achlioptas_unbiased_and_variance (k := 4) (d := 2) (by omega) x
    have hs2 : ∑ j : Fin 2, (x j) ^ 2 = 2 := by norm_num [x, Fin.sum_univ_two]
    have hs4 : ∑ j : Fin 2, (x j) ^ 4 = 2 := by norm_num [x, Fin.sum_univ_two]
    have hu : w * ∑ R : Fin 4 → Fin 2 → Bool, achlioptasNormSq R x = 2 := by
      simpa [w, hs2] using h.1
    have hv : w * ∑ R : Fin 4 → Fin 2 → Bool, (achlioptasNormSq R x - 2) ^ 2 = 1 := by
      have := h.2.1
      rw [hs2, hs4] at this
      norm_num [w] at this ⊢
      exact this
    exact ⟨hu, hv, by norm_num⟩

end TheoryLab.NNSubRiemannian.A52
