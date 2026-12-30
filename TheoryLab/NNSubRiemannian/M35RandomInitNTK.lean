import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M33NonlinearNTKAndMuPLimit
import TheoryLab.NNSubRiemannian.M34SoftmaxICLFreshPrompt

/-!
# M35 (`M-1` | `M33 × M34`): Random-Init `λ_min(K(0))` & Output Concentration,
# Unconditional High-Probability Global NTK Convergence & `n > d` Non-Orthogonal `tanh` Positivity

Closes the primary open gap in `FRAMEWORK.md` **`M-1`** (*"open: random-init `λ_min(K(0))`
concentration"*), directly discharging ALL hypotheses (`hK₀`, `hW1`, `hW2`) of
`M33MuPNTK.ntk_nonlinear_unconditional_global_exp_conv` with high probability over finite-width
i.i.d. random initialization (including Rademacher `(a, W₀) ∈ ({±1} × {±1}^d / √d)^N`):

1. **Population NTK Gram Matrix, Symmetry, PSD & Schur Product Spectral Lower Bound**
   (`ntkPopGram`, `ntkFeatPopGram`, `ntkPopGram_transpose`, `ntkPopGram_psd`,
   `ntkPopGram_psd_and_upper`, `ntkPopGram_quad_ge_feature_mul_min_norm_sq`,
   `ntkPopGram_eq_expect_init`, `expect_ntkPred_eq_zero`):
   - Defines `K_∞ = ntkPopGram σ' x wOf` over any finite nonempty distribution `Ω` with
     `wOf : Ω → Fin d → ℝ`, proving symmetry, PSD, upper bound `n L₁² R²`, and the **Schur
     product lower bound** `λ_min(K_∞) ≥ λ_min(H) · min_i ‖x_i‖₂²` (valid even when `n ≫ d`
     and `G_x` is rank-deficient!).
2. **Bounded Finite Hoeffding & Empirical NTK Gram Spectral Concentration**
   (`finite_hoeffding_abs_bound`, `abs_quad_le_n_mul_entry_bound`, `ntkGram_spectral_conc`,
   `ntkGram_lambda_min_conc`, `ntkGram_lambda_min_conc_paired`):
   - Reuses `M34SoftmaxICL.finite_hoeffding_two_sided` to prove the entrywise + Cauchy–Schwarz
     spectral concentration tail
     `Pr(|vᵀ (K(W₀) - K_∞) v| > ε ‖v‖₂²) ≤ 2 n² exp(-N ε² / (8 n² L₁⁴ R⁴))`,
     hence `Pr(λ_min(K(W₀)) < λ_∞ / 2) ≤ 2 n² exp(-N λ_∞² / (32 n² L₁⁴ R⁴))` — matching
     Du–Zhai–Póczos–Singh (2019) Lemma 3.1.
3. **Random-Init Output & Residual Concentration (`N`-Independent!)**
   (`ntkPred_init_conc_paired`, `ntkRes_init_conc_paired`):
   - For i.i.d. paired neuron init `s : Fin N → Bool × Ω` (`a_j = ±1`, `w_j = wOf ω_j`),
     `N` cancels identically in the Hoeffding exponent:
     `Pr(∃ i, |f_i(W₀)| > t) ≤ 2 n exp(-t² / (8 Bσ²))`, giving
     `‖r(0)‖₂ ≤ ‖y‖₂ + √n t` uniformly in width `N`.
4. **End-to-End High-Probability Global NTK Convergence (Chaining Into `M33`)**
   (`ntk_random_init_global_exp_conv_whp`, `ntk_random_init_global_exp_conv_explicit_N`,
   `ntk_rademacher_init_global_exp_conv_explicit_N`):
   - Proves that for explicit `N ≥ max (32 n² L₁⁴ R⁴ / λ_∞² · log(4 n² / δ))
     (4096 n³ L₁⁴ L₂² R⁸ rBound² / λ_∞⁴)`, with probability `≥ 1 - δ` over i.i.d. random
     initialization `(a, W₀)`, ALL of `M33`'s hypotheses hold simultaneously (with `hW1`
     automatically implying `hW2`!), yielding global exponential residual decay
     `‖r(k)‖₂ ≤ (1 - η λ_∞ / 8)^k rBound`, uniform-in-`k` weight freezing `O(1/√N)`, and
     permanent NTK positivity `λ_min(K(W_k)) ≥ λ_∞ / 4` for ALL `k : ℕ`.
5. **Non-Orthogonal `n > d` Strict PD Theorem, Orthogonal Lower Bound & Antipodal Singularity**
   (`ntkGram_orthogonal_det_lambda_min`, `ntkGram_antipodal_singular`,
   `ntkPopGram_antipodal_singular`, `tanh_ntkPopGram_n3_d2_pos`,
   `m35_random_init_ntk_witness`):
   - Proves deterministic `λ_min(K(W)) ≥ c_min² r_min²` on orthogonal data, proves exact
     singularity `λ_min(K(W)) = λ_min(K_∞) = 0` for ALL `(N, W)` under antipodal data `x_{i₁} = -x_{i₀}`
     and even `σ'`, proves explicit **`λ_min(K_∞) ≥ 1/144 > 0`** for zero-bias `tanh` on the
     non-orthogonal rank-deficient `n = 3 > d = 2` bias-augmented dataset
     `[(-1, 1), (0, 1), (1, 1)]` over `{±1}² / √2`, and instantiates
     `ntk_rademacher_init_global_exp_conv_explicit_N` end-to-end with `δ = 1/10, η = 1/6`.
-/

open scoped BigOperators Matrix Classical
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.M33MuPNTK
open TheoryLab.NNSubRiemannian.A51

namespace TheoryLab.NNSubRiemannian.M35RandomInitNTK

/-! ### 1. Paired Initialization Space, Population NTK Gram & Schur Product Lower Bound -/

/-- Paired single-neuron initialization space: Rademacher readout sign `±1` and hidden draw `ω ∈ Ω`. -/
abbrev NeuronInit (Ω : Type*) := Bool × Ω

/-- Readout vector `a_j = sgnB (s j).1 ∈ {-1, +1}` (satisfies `(a j)² = 1` identically). -/
def initA {N : ℕ} {Ω : Type*} (s : Fin N → NeuronInit Ω) : Fin N → ℝ :=
  fun j => sgnB (s j).1

/-- Hidden weight matrix `W_j = wOf (s j).2`. -/
def initW {N d : ℕ} {Ω : Type*} (wOf : Ω → Fin d → ℝ) (s : Fin N → NeuronInit Ω) :
    Fin N → Fin d → ℝ :=
  fun j => wOf (s j).2

lemma initA_sq_eq_one {N : ℕ} {Ω : Type*} (s : Fin N → NeuronInit Ω) (j : Fin N) :
    (initA s j) ^ 2 = 1 := by
  dsimp only [initA, sgnB]
  cases (s j).1 <;> norm_num

/-- Normalized Rademacher hidden weight `w_k = sgnB (ω k) / √d` (unit Euclidean norm for `d > 0`). -/
noncomputable def rademacherW (d : ℕ) (ω : Fin d → Bool) : Fin d → ℝ :=
  fun k => sgnB (ω k) / Real.sqrt d

lemma vecNorm_rademacherW {d : ℕ} (hd : 0 < d) (ω : Fin d → Bool) :
    vecNorm (rademacherW d ω) = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsq : vecNormSq (rademacherW d ω) = 1 := by
    unfold vecNormSq rademacherW
    have hterm : ∀ k : Fin d, (sgnB (ω k) / Real.sqrt d) ^ 2 = (d : ℝ)⁻¹ := fun k => by
      rw [div_pow, Real.sq_sqrt hd_pos.le]
      have hs : sgnB (ω k) ^ 2 = 1 := by dsimp only [sgnB]; cases ω k <;> norm_num
      rw [hs, one_div]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hd_pos.ne'
  unfold vecNorm
  rw [hsq, Real.sqrt_one]

/-- Population derivative-feature Gram matrix `H_{i,i'} = 𝔼_ω[σ'(w_ωᵀ x_i) σ'(w_ωᵀ x_{i'})]`. -/
noncomputable def ntkFeatPopGram {Ω : Type*} [Fintype Ω] {n d : ℕ}
    (σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (wOf : Ω → Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i i' =>
    (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω,
      σ' (dotProduct (wOf ω) (x i)) * σ' (dotProduct (wOf ω) (x i'))

/-- Population NTK Gram matrix `K_∞(i, i') = 𝔼_ω[σ'(w_ωᵀ x_i) σ'(w_ωᵀ x_{i'}) ⟨x_i, x_{i'}⟩]`. -/
noncomputable def ntkPopGram {Ω : Type*} [Fintype Ω] {n d : ℕ}
    (σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (wOf : Ω → Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i i' =>
    (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω,
      σ' (dotProduct (wOf ω) (x i)) * σ' (dotProduct (wOf ω) (x i')) * dotProduct (x i) (x i')

lemma ntkPopGram_transpose {Ω : Type*} [Fintype Ω] {n d : ℕ}
    (σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (wOf : Ω → Fin d → ℝ) :
    (ntkPopGram σ' x wOf)ᵀ = ntkPopGram σ' x wOf := by
  ext i i'
  simp only [Matrix.transpose_apply, ntkPopGram, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [dotProduct_comm (x i') (x i)]
  ring

lemma ntkFeatPopGram_transpose {Ω : Type*} [Fintype Ω] {n d : ℕ}
    (σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (wOf : Ω → Fin d → ℝ) :
    (ntkFeatPopGram σ' x wOf)ᵀ = ntkFeatPopGram σ' x wOf := by
  ext i i'
  simp only [Matrix.transpose_apply, ntkFeatPopGram, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun ω _ => mul_comm _ _

lemma quad_ntkPopGram_eq_sum_sq {Ω : Type*} [Fintype Ω] {n d : ℕ}
    (σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (wOf : Ω → Fin d → ℝ) (v : Fin n → ℝ) :
    dotProduct v ((ntkPopGram σ' x wOf).mulVec v) =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, ∑ k : Fin d,
        (∑ i : Fin n, v i * σ' (dotProduct (wOf ω) (x i)) * x i k) ^ 2 := by
  have h1 : dotProduct v ((ntkPopGram σ' x wOf).mulVec v) =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ i : Fin n, ∑ i' : Fin n, ∑ ω : Ω, ∑ k : Fin d,
        (v i * σ' (dotProduct (wOf ω) (x i)) * x i k) *
        (v i' * σ' (dotProduct (wOf ω) (x i')) * x i' k) := by
    change ∑ i : Fin n, v i * (∑ i' : Fin n, ntkPopGram σ' x wOf i i' * v i') = _
    simp only [ntkPopGram, Matrix.of_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    have hmul : v i * ((Fintype.card Ω : ℝ)⁻¹ *
        ∑ ω : Ω, σ' (∑ k : Fin d, wOf ω k * x i k) *
          σ' (∑ k : Fin d, wOf ω k * x i' k) * (∑ k : Fin d, x i k * x i' k) * v i') =
        (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, ∑ k : Fin d,
          (v i * σ' (∑ l : Fin d, wOf ω l * x i l) * x i k) *
          (v i' * σ' (∑ l : Fin d, wOf ω l * x i' l) * x i' k) := by
      rw [← Finset.sum_mul]
      rw [show v i * ((Fintype.card Ω : ℝ)⁻¹ *
          ((∑ ω : Ω, σ' (∑ k : Fin d, wOf ω k * x i k) *
            σ' (∑ k : Fin d, wOf ω k * x i' k) * (∑ k : Fin d, x i k * x i' k)) * v i')) =
          (Fintype.card Ω : ℝ)⁻¹ * ((v i * v i') *
          ∑ ω : Ω, σ' (∑ k : Fin d, wOf ω k * x i k) *
            σ' (∑ k : Fin d, wOf ω k * x i' k) * (∑ k : Fin d, x i k * x i' k)) by ring]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    refine Eq.trans ?_ hmul
    dsimp only [dotProduct]
    exact congrArg (fun z => v i * ((Fintype.card Ω : ℝ)⁻¹ * z))
      (Finset.sum_mul Finset.univ
        (fun ω : Ω => σ' (∑ k : Fin d, wOf ω k * x i k) *
          σ' (∑ k : Fin d, wOf ω k * x i' k) * (∑ k : Fin d, x i k * x i' k)) (v i')).symm
  rw [h1]
  congr 1
  calc ∑ i : Fin n, ∑ i' : Fin n, ∑ ω : Ω, ∑ k : Fin d,
          (v i * σ' (dotProduct (wOf ω) (x i)) * x i k) *
          (v i' * σ' (dotProduct (wOf ω) (x i')) * x i' k)
      = ∑ i : Fin n, ∑ ω : Ω, ∑ i' : Fin n, ∑ k : Fin d,
          (v i * σ' (dotProduct (wOf ω) (x i)) * x i k) *
          (v i' * σ' (dotProduct (wOf ω) (x i')) * x i' k) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ ω : Ω, ∑ i : Fin n, ∑ i' : Fin n, ∑ k : Fin d,
          (v i * σ' (dotProduct (wOf ω) (x i)) * x i k) *
          (v i' * σ' (dotProduct (wOf ω) (x i')) * x i' k) :=
        Finset.sum_comm
    _ = ∑ ω : Ω, ∑ i : Fin n, ∑ k : Fin d, ∑ i' : Fin n,
          (v i * σ' (dotProduct (wOf ω) (x i)) * x i k) *
          (v i' * σ' (dotProduct (wOf ω) (x i')) * x i' k) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ ω : Ω, ∑ k : Fin d, ∑ i : Fin n, ∑ i' : Fin n,
          (v i * σ' (dotProduct (wOf ω) (x i)) * x i k) *
          (v i' * σ' (dotProduct (wOf ω) (x i')) * x i' k) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ ω : Ω, ∑ k : Fin d, (∑ i : Fin n, v i * σ' (dotProduct (wOf ω) (x i)) * x i k) ^ 2 := by
        refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul_sum]

lemma quad_ntkPopGram_eq_sum_feat {Ω : Type*} [Fintype Ω] {n d : ℕ}
    (σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (wOf : Ω → Fin d → ℝ) (v : Fin n → ℝ) :
    dotProduct v ((ntkPopGram σ' x wOf).mulVec v) =
      ∑ k : Fin d,
        dotProduct (fun i => v i * x i k)
          ((ntkFeatPopGram σ' x wOf).mulVec (fun i => v i * x i k)) := by
  have hfeat : ∀ u : Fin n → ℝ,
      dotProduct u ((ntkFeatPopGram σ' x wOf).mulVec u) =
        (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω,
          (∑ i : Fin n, u i * σ' (dotProduct (wOf ω) (x i))) ^ 2 := fun u => by
    unfold dotProduct Matrix.mulVec ntkFeatPopGram
    simp only [Matrix.of_apply]
    calc ∑ i : Fin n, u i * ∑ i' : Fin n,
            ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω,
              σ' (∑ k : Fin d, wOf ω k * x i k) * σ' (∑ k : Fin d, wOf ω k * x i' k)) * u i'
        = (Fintype.card Ω : ℝ)⁻¹ * ∑ i : Fin n, ∑ i' : Fin n, ∑ ω : Ω,
            (u i * σ' (dotProduct (wOf ω) (x i))) * (u i' * σ' (dotProduct (wOf ω) (x i'))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [show u i * (((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω,
                σ' (∑ k : Fin d, wOf ω k * x i k) * σ' (∑ k : Fin d, wOf ω k * x i' k)) * u i') =
                (Fintype.card Ω : ℝ)⁻¹ * ((u i * u i') * ∑ ω : Ω,
                  σ' (∑ k : Fin d, wOf ω k * x i k) * σ' (∑ k : Fin d, wOf ω k * x i' k)) by ring]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => by dsimp only [dotProduct]; ring
      _ = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, ∑ i : Fin n, ∑ i' : Fin n,
            (u i * σ' (dotProduct (wOf ω) (x i))) * (u i' * σ' (dotProduct (wOf ω) (x i'))) := by
            congr 1
            trans ∑ i : Fin n, ∑ ω : Ω, ∑ i' : Fin n,
              (u i * σ' (dotProduct (wOf ω) (x i))) * (u i' * σ' (dotProduct (wOf ω) (x i')))
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · exact Finset.sum_comm
      _ = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω,
            (∑ i : Fin n, u i * σ' (dotProduct (wOf ω) (x i))) ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [sq, Finset.sum_mul_sum]
  rw [quad_ntkPopGram_eq_sum_sq]
  simp_rw [hfeat]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Population NTK Gram matrix is PSD and bounded above by `n * L₁² * R²`. -/
theorem ntkPopGram_psd_and_upper {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n d : ℕ}
    {σ' : ℝ → ℝ} {L₁ R : ℝ} (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ) (v : Fin n → ℝ) :
    0 ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v) ∧
    dotProduct v ((ntkPopGram σ' x wOf).mulVec v) ≤
      ((n : ℝ) * L₁ ^ 2 * R ^ 2) * dotProduct v v := by
  have hC_pos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  rw [quad_ntkPopGram_eq_sum_sq]
  constructor
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hω_ub : ∀ ω : Ω,
        ∑ k : Fin d, (∑ i : Fin n, v i * σ' (dotProduct (wOf ω) (x i)) * x i k) ^ 2 ≤
          ((n : ℝ) * L₁ ^ 2 * R ^ 2) * dotProduct v v := fun ω => by
      have hk : ∀ k : Fin d,
          (∑ i : Fin n, v i * σ' (dotProduct (wOf ω) (x i)) * x i k) ^ 2 ≤
            (∑ i : Fin n, (v i) ^ 2) * (∑ i : Fin n, (σ' (dotProduct (wOf ω) (x i)) * x i k) ^ 2) :=
        fun k => by
          have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v
            (fun i => σ' (dotProduct (wOf ω) (x i)) * x i k)
          refine (le_of_eq ?_).trans this
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      calc ∑ k : Fin d, (∑ i : Fin n, v i * σ' (dotProduct (wOf ω) (x i)) * x i k) ^ 2
          ≤ ∑ k : Fin d, (∑ i : Fin n, (v i) ^ 2) *
              (∑ i : Fin n, (σ' (dotProduct (wOf ω) (x i)) * x i k) ^ 2) :=
            Finset.sum_le_sum fun k _ => hk k
        _ = (∑ i : Fin n, (v i) ^ 2) *
              ∑ i : Fin n, σ' (dotProduct (wOf ω) (x i)) ^ 2 * vecNormSq (x i) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            unfold vecNormSq; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (∑ i : Fin n, (v i) ^ 2) * ∑ _i : Fin n, (L₁ ^ 2 * R ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have h1 : σ' (dotProduct (wOf ω) (x i)) ^ 2 ≤ L₁ ^ 2 := by
              have h := hσ' (dotProduct (wOf ω) (x i))
              nlinarith [sq_abs (σ' (dotProduct (wOf ω) (x i))), abs_nonneg (σ' (dotProduct (wOf ω) (x i))), hL₁]
            have h2 : vecNormSq (x i) ≤ R ^ 2 := by
              have h := hx i
              rw [← vecNorm_sq]
              nlinarith [vecNorm_nonneg (x i), hR]
            exact mul_le_mul h1 h2 (vecNormSq_nonneg _) (sq_nonneg L₁)
        _ = ((n : ℝ) * L₁ ^ 2 * R ^ 2) * dotProduct v v := by
            rw [← vecNormSq_eq_dot]; unfold vecNormSq
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    calc (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, ∑ k : Fin d,
            (∑ i : Fin n, v i * σ' (dotProduct (wOf ω) (x i)) * x i k) ^ 2
        ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ _ω : Ω, (((n : ℝ) * L₁ ^ 2 * R ^ 2) * dotProduct v v) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => hω_ub ω) (by positivity)
      _ = ((n : ℝ) * L₁ ^ 2 * R ^ 2) * dotProduct v v := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]

/-- **Schur Product Spectral Lower Bound** (valid even when `n ≫ d` and `G_x` is rank-deficient!):
if `λ_min(H) ≥ lamH ≥ 0` and `∀ i, ‖x_i‖₂ ≥ rMin ≥ 0`, then `λ_min(K_∞) ≥ lamH * rMin²`. -/
theorem ntkPopGram_quad_ge_feature_mul_min_norm_sq {Ω : Type*} [Fintype Ω] {n d : ℕ}
    (σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (wOf : Ω → Fin d → ℝ)
    {lamH rMin : ℝ} (hlamH : 0 ≤ lamH) (hrMin : 0 ≤ rMin)
    (hH : ∀ u : Fin n → ℝ,
      lamH * dotProduct u u ≤ dotProduct u ((ntkFeatPopGram σ' x wOf).mulVec u))
    (hx : ∀ i : Fin n, rMin ≤ vecNorm (x i)) (v : Fin n → ℝ) :
    (lamH * rMin ^ 2) * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v) := by
  rw [quad_ntkPopGram_eq_sum_feat]
  calc (lamH * rMin ^ 2) * dotProduct v v
      = lamH * ∑ i : Fin n, (v i) ^ 2 * rMin ^ 2 := by
          unfold dotProduct; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ lamH * ∑ i : Fin n, (v i) ^ 2 * vecNormSq (x i) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hlamH
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have h := hx i
          rw [← vecNorm_sq]
          nlinarith [vecNorm_nonneg (x i), hrMin]
    _ = ∑ k : Fin d, lamH * dotProduct (fun i => v i * x i k) (fun i => v i * x i k) := by
          rw [← Finset.mul_sum]
          congr 1
          calc ∑ i : Fin n, (v i) ^ 2 * vecNormSq (x i)
              = ∑ i : Fin n, ∑ k : Fin d, (v i * x i k) * (v i * x i k) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  unfold vecNormSq; rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun k _ => by ring
            _ = ∑ k : Fin d, ∑ i : Fin n, (v i * x i k) * (v i * x i k) := Finset.sum_comm
    _ ≤ ∑ k : Fin d, dotProduct (fun i => v i * x i k)
          ((ntkFeatPopGram σ' x wOf).mulVec (fun i => v i * x i k)) :=
          Finset.sum_le_sum fun k _ => hH _

/-- Single-neuron NTK entry expectation over `NeuronInit Ω = Bool × Ω` equals `ntkPopGram`. -/
lemma expect_ntkEntry_paired_eq {Ω : Type*} [Fintype Ω] {n d : ℕ}
    (σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (wOf : Ω → Fin d → ℝ) (i i' : Fin n) :
    (Fintype.card (NeuronInit Ω) : ℝ)⁻¹ *
      ∑ ω : NeuronInit Ω,
        σ' (dotProduct (wOf ω.2) (x i)) * σ' (dotProduct (wOf ω.2) (x i')) *
          dotProduct (x i) (x i') =
      ntkPopGram σ' x wOf i i' := by
  simp only [NeuronInit, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
    Fintype.sum_prod_type, Fintype.sum_bool, ntkPopGram, Matrix.of_apply]
  have htwo : (2 : ℝ) * (Fintype.card Ω : ℝ) ≠ 0 →
      (2 * (Fintype.card Ω : ℝ))⁻¹ *
        ((∑ b : Ω, σ' (dotProduct (wOf b) (x i)) * σ' (dotProduct (wOf b) (x i')) *
            dotProduct (x i) (x i')) +
         (∑ b : Ω, σ' (dotProduct (wOf b) (x i)) * σ' (dotProduct (wOf b) (x i')) *
            dotProduct (x i) (x i'))) =
      (Fintype.card Ω : ℝ)⁻¹ *
        ∑ b : Ω, σ' (dotProduct (wOf b) (x i)) * σ' (dotProduct (wOf b) (x i')) *
          dotProduct (x i) (x i') := by
    intro _; ring
  by_cases h0 : (Fintype.card Ω : ℝ) = 0
  · haveI : IsEmpty Ω := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h0)
    simp
  · exact htwo (mul_ne_zero (by norm_num) h0)

/-- Single-neuron output `sgnB ω.1 * σ(wOf ω.2 ⬝ z)` has exact zero mean over `NeuronInit Ω`. -/
lemma expect_ntkPred_term_eq_zero {Ω : Type*} [Fintype Ω] {d : ℕ}
    (σ : ℝ → ℝ) (wOf : Ω → Fin d → ℝ) (z : Fin d → ℝ) :
    (Fintype.card (NeuronInit Ω) : ℝ)⁻¹ *
      ∑ ω : NeuronInit Ω, sgnB ω.1 * σ (dotProduct (wOf ω.2) z) = 0 := by
  simp only [NeuronInit, Fintype.sum_prod_type, Fintype.sum_bool, sgnB, ↓reduceIte,
    Bool.false_eq_true, neg_mul, one_mul, Finset.sum_neg_distrib, neg_add_cancel, mul_zero]

/-! ### 2. Bounded Finite Hoeffding & Empirical NTK Gram Spectral Concentration -/

/-- Two-sided Hoeffding tail for bounded random variables `|g ω| ≤ M` on any finite space `Ω`
(direct wrapper around `M34SoftmaxICL.finite_hoeffding_two_sided`). -/
theorem finite_hoeffding_abs_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Ω → ℝ) {M : ℝ} (hM : 0 < M) (hbound : ∀ ω, |g ω| ≤ M)
    (N : ℕ) (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ) :
    let μ := (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, g ω
    ((Finset.univ.filter (fun s : Fin N → Ω =>
        τ ≤ |(N : ℝ)⁻¹ * (∑ j : Fin N, g (s j)) - μ|)).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ N ≤
      2 * Real.exp (-((N : ℝ) * τ ^ 2) / (8 * M ^ 2)) := by
  have hC_pos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let f : Ω → ℝ := fun ω => g ω + M
  have hf_bd : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 2 * M := fun ω => by
    have hab := abs_le.mp (hbound ω)
    exact ⟨by dsimp only [f]; linarith, by dsimp only [f]; linarith⟩
  have hμ_eq : (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω =
      ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, g ω) + M := by
    dsimp only [f]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
      ← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]
  have havg_eq : ∀ s : Fin N → Ω,
      (N : ℝ)⁻¹ * ∑ j : Fin N, f (s j) - (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω =
        (N : ℝ)⁻¹ * ∑ j : Fin N, g (s j) - (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, g ω := by
    intro s
    rw [hμ_eq]
    dsimp only [f]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    ring
  have hbase := M34SoftmaxICL.finite_hoeffding_two_sided f (B := 2 * M) (by linarith) hf_bd N hN hτ
  have hfil : Finset.univ.filter (fun s : Fin N → Ω =>
        τ ≤ |(N : ℝ)⁻¹ * ∑ j : Fin N, g (s j) - (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, g ω|) =
      Finset.univ.filter (fun s : Fin N → Ω =>
        τ ≤ |(N : ℝ)⁻¹ * ∑ j : Fin N, f (s j) - (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω|) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, havg_eq s]
  dsimp only
  rw [hfil]
  refine hbase.trans_eq ?_
  congr 2; ring

/-- Entrywise `ℓ_∞` bound implies operator-norm bound `|vᵀ A v| ≤ n τ ‖v‖₂²`. -/
lemma abs_quad_le_n_mul_entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hA : ∀ i i', |A i i'| ≤ τ) (v : Fin n → ℝ) :
    |dotProduct v (A.mulVec v)| ≤ (n : ℝ) * τ * dotProduct v v := by
  have h1 : |dotProduct v (A.mulVec v)| ≤ τ * (∑ i : Fin n, |v i|) ^ 2 := by
    calc |dotProduct v (A.mulVec v)|
        = |∑ i : Fin n, ∑ i' : Fin n, v i * A i i' * v i'| := by
            congr 1
            change ∑ i : Fin n, v i * (∑ i' : Fin n, A i i' * v i') = _
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i' _ => by ring
      _ ≤ ∑ i : Fin n, |∑ i' : Fin n, v i * A i i' * v i'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ i' : Fin n, |v i * A i i' * v i'| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ i' : Fin n, τ * (|v i| * |v i'|) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
            rw [abs_mul, abs_mul]
            calc |v i| * |A i i'| * |v i'|
                = |A i i'| * (|v i| * |v i'|) := by ring
              _ ≤ τ * (|v i| * |v i'|) :=
                  mul_le_mul_of_nonneg_right (hA i i') (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = τ * (∑ i : Fin n, |v i|) ^ 2 := by
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hcs : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * dotProduct v v := by
    have h := sum_abs_le_sqrt_card_mul_vecNorm v
    have hnn : 0 ≤ ∑ i : Fin n, |v i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsq : (∑ i : Fin n, |v i|) ^ 2 ≤ (Real.sqrt n * vecNorm v) ^ 2 :=
      pow_le_pow_left₀ hnn h 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), vecNorm_sq, vecNormSq_eq_dot] at hsq
    exact hsq
  calc |dotProduct v (A.mulVec v)|
      ≤ τ * (∑ i : Fin n, |v i|) ^ 2 := h1
    _ ≤ τ * ((n : ℝ) * dotProduct v v) := mul_le_mul_of_nonneg_left hcs hτ
    _ = (n : ℝ) * τ * dotProduct v v := by ring

/-- **Empirical NTK Gram Spectral Concentration (Du et al. 2019 Lemma 3.1)** over any finite
nonempty hidden-weight distribution `Ω`:
`Pr(|vᵀ (K(W₀) - K_∞) v| > ε ‖v‖₂²) ≤ 2 n² exp(-N ε² / (8 n² L₁⁴ R⁴))`. -/
theorem ntkGram_spectral_conc {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) {σ' : ℝ → ℝ} {L₁ R ε : ℝ}
    (hL₁ : 0 < L₁) (hR : 0 < R) (hε : 0 < ε)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ) :
    ((Finset.univ.filter (fun Widx : Fin N → Ω =>
        ∃ v : Fin n → ℝ,
          ε * dotProduct v v <
            |dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j)) -
              ntkPopGram σ' x wOf).mulVec v)|)).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ N ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-((N : ℝ) * ε ^ 2) / (8 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set M : ℝ := L₁ ^ 2 * R ^ 2
  have hM_pos : 0 < M := by positivity
  set τ : ℝ := ε / (n : ℝ)
  have hτ_nn : 0 ≤ τ := div_nonneg hε.le hn_pos.le
  let badPair : Fin n × Fin n → Finset (Fin N → Ω) := fun p =>
    Finset.univ.filter (fun Widx : Fin N → Ω =>
      τ ≤ |ntkGram σ' x (fun j => wOf (Widx j)) p.1 p.2 - ntkPopGram σ' x wOf p.1 p.2|)
  have hsub : Finset.univ.filter (fun Widx : Fin N → Ω =>
        ∃ v : Fin n → ℝ,
          ε * dotProduct v v <
            |dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j)) -
              ntkPopGram σ' x wOf).mulVec v)|) ⊆
      Finset.univ.biUnion badPair := by
    intro Widx hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    obtain ⟨v, hv⟩ := hW
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists, badPair,
      Finset.mem_filter, not_le] at hnot
    have hbd : ∀ i i' : Fin n,
        |(ntkGram σ' x (fun j => wOf (Widx j)) - ntkPopGram σ' x wOf) i i'| ≤ τ :=
      fun i i' => (hnot (i, i')).le
    have hq := abs_quad_le_n_mul_entry_bound
      (ntkGram σ' x (fun j => wOf (Widx j)) - ntkPopGram σ' x wOf) hτ_nn hbd v
    have hnt : (n : ℝ) * τ = ε := mul_div_cancel₀ ε hn_pos.ne'
    rw [hnt] at hq
    linarith
  have hpair_bd : ∀ p : Fin n × Fin n,
      ((badPair p).card : ℝ) / (Fintype.card Ω : ℝ) ^ N ≤
        2 * Real.exp (-((N : ℝ) * ε ^ 2) / (8 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4)) := fun p => by
    let g : Ω → ℝ := fun ω =>
      σ' (dotProduct (wOf ω) (x p.1)) * σ' (dotProduct (wOf ω) (x p.2)) * dotProduct (x p.1) (x p.2)
    have hg_bd : ∀ ω : Ω, |g ω| ≤ M := fun ω => by
      dsimp only [g, M]
      rw [abs_mul, abs_mul]
      have h1 := hσ' (dotProduct (wOf ω) (x p.1))
      have h2 := hσ' (dotProduct (wOf ω) (x p.2))
      have h3 : |dotProduct (x p.1) (x p.2)| ≤ R ^ 2 := by
        calc |dotProduct (x p.1) (x p.2)|
            ≤ vecNorm (x p.1) * vecNorm (x p.2) := abs_dot_le_vecNorm_mul _ _
          _ ≤ R * R := mul_le_mul (hx p.1) (hx p.2) (vecNorm_nonneg _) hR.le
          _ = R ^ 2 := by ring
      have h12 : |σ' (dotProduct (wOf ω) (x p.1))| * |σ' (dotProduct (wOf ω) (x p.2))| ≤ L₁ ^ 2 := by
        nlinarith [abs_nonneg (σ' (dotProduct (wOf ω) (x p.1))),
                   abs_nonneg (σ' (dotProduct (wOf ω) (x p.2))), hL₁]
      exact mul_le_mul h12 h3 (abs_nonneg _) (sq_nonneg L₁)
    have hh := finite_hoeffding_abs_bound g hM_pos hg_bd N hN hτ_nn
    have hfil_eq : badPair p = Finset.univ.filter (fun Widx : Fin N → Ω =>
        τ ≤ |(N : ℝ)⁻¹ * (∑ j : Fin N, g (Widx j)) -
          (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, g ω|) := by
      ext Widx
      simp only [badPair, Finset.mem_filter, Finset.mem_univ, true_and, ntkGram, ntkPopGram,
        Matrix.of_apply, g]
    rw [hfil_eq]
    refine hh.trans_eq ?_
    congr 2; dsimp only [τ, M]; field_simp [hn_pos.ne', hL₁.ne', hR.ne']
  have hcard_le : ((Finset.univ.filter (fun Widx : Fin N → Ω =>
        ∃ v : Fin n → ℝ,
          ε * dotProduct v v <
            |dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j)) -
              ntkPopGram σ' x wOf).mulVec v)|)).card : ℝ) ≤
      ∑ p : Fin n × Fin n, ((badPair p).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hden_nn : 0 ≤ (Fintype.card Ω : ℝ) ^ N := by positivity
  calc ((Finset.univ.filter (fun Widx : Fin N → Ω =>
          ∃ v : Fin n → ℝ,
            ε * dotProduct v v <
              |dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j)) -
                ntkPopGram σ' x wOf).mulVec v)|)).card : ℝ) /
          (Fintype.card Ω : ℝ) ^ N
      ≤ (∑ p : Fin n × Fin n, ((badPair p).card : ℝ)) / (Fintype.card Ω : ℝ) ^ N :=
          div_le_div_of_nonneg_right hcard_le hden_nn
    _ = ∑ p : Fin n × Fin n, ((badPair p).card : ℝ) / (Fintype.card Ω : ℝ) ^ N :=
          Finset.sum_div _ _ _
    _ ≤ ∑ _p : Fin n × Fin n,
          (2 * Real.exp (-((N : ℝ) * ε ^ 2) / (8 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4))) :=
          Finset.sum_le_sum fun p _ => hpair_bd p
    _ = 2 * (n : ℝ) ^ 2 * Real.exp (-((N : ℝ) * ε ^ 2) / (8 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring

/-- Specialization of `ntkGram_spectral_conc` to minimum eigenvalue preservation:
`Pr(¬ ∀ v, (λ_∞ / 2) ‖v‖₂² ≤ vᵀ K(W₀) v) ≤ 2 n² exp(-N λ_∞² / (32 n² L₁⁴ R⁴))`. -/
theorem ntkGram_lambda_min_conc {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) {σ' : ℝ → ℝ} {L₁ R lamInf : ℝ}
    (hL₁ : 0 < L₁) (hR : 0 < R) (hlamInf : 0 < lamInf)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v)) :
    ((Finset.univ.filter (fun Widx : Fin N → Ω =>
        ¬ ∀ v : Fin n → ℝ,
          (lamInf / 2) * dotProduct v v ≤
            dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j))).mulVec v))).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ N ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4)) := by
  classical
  have hsub : Finset.univ.filter (fun Widx : Fin N → Ω =>
        ¬ ∀ v : Fin n → ℝ,
          (lamInf / 2) * dotProduct v v ≤
            dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j))).mulVec v)) ⊆
      Finset.univ.filter (fun Widx : Fin N → Ω =>
        ∃ v : Fin n → ℝ,
          (lamInf / 2) * dotProduct v v <
            |dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j)) -
              ntkPopGram σ' x wOf).mulVec v)|) := by
    intro Widx hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hW ⊢
    obtain ⟨v, hv⟩ := hW
    refine ⟨v, ?_⟩
    have hdiff : dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j)) -
          ntkPopGram σ' x wOf).mulVec v) =
        dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j))).mulVec v) -
          dotProduct v ((ntkPopGram σ' x wOf).mulVec v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    have hneg : (lamInf / 2) * dotProduct v v <
        -(dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j)) -
          ntkPopGram σ' x wOf).mulVec v)) := by
      rw [hdiff]; linarith [hKInf v]
    exact hneg.trans_le (neg_le_abs _)
  have hbase := ntkGram_spectral_conc hN hn hL₁ hR (by linarith : 0 < lamInf / 2) hσ' x hx wOf
  have hcard : ((Finset.univ.filter (fun Widx : Fin N → Ω =>
        ¬ ∀ v : Fin n → ℝ,
          (lamInf / 2) * dotProduct v v ≤
            dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j))).mulVec v))).card : ℝ) ≤
      ((Finset.univ.filter (fun Widx : Fin N → Ω =>
        ∃ v : Fin n → ℝ,
          (lamInf / 2) * dotProduct v v <
            |dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j)) -
              ntkPopGram σ' x wOf).mulVec v)|)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  refine (div_le_div_of_nonneg_right hcard (by positivity)).trans (hbase.trans_eq ?_)
  congr 2; ring

/-- Exact same `λ_min` concentration bound over the paired readout+weight initialization space
`Fin N → NeuronInit Ω` (`NeuronInit Ω = Bool × Ω`). -/
theorem ntkGram_lambda_min_conc_paired {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) {σ' : ℝ → ℝ} {L₁ R lamInf : ℝ}
    (hL₁ : 0 < L₁) (hR : 0 < R) (hlamInf : 0 < lamInf)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v)) :
    ((Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
        ¬ ∀ v : Fin n → ℝ,
          (lamInf / 2) * dotProduct v v ≤
            dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v))).card : ℝ) /
        (Fintype.card (NeuronInit Ω) : ℝ) ^ N ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4)) := by
  classical
  let e : (Fin N → NeuronInit Ω) ≃ (Fin N → Bool) × (Fin N → Ω) :=
    { toFun := fun s => (fun j => (s j).1, fun j => (s j).2)
      invFun := fun p j => (p.1 j, p.2 j)
      left_inv := fun s => by ext j <;> rfl
      right_inv := fun p => by ext j <;> rfl }
  let badW : Finset (Fin N → Ω) := Finset.univ.filter (fun Widx : Fin N → Ω =>
    ¬ ∀ v : Fin n → ℝ,
      (lamInf / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j))).mulVec v))
  have hcard_eq : (Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
        ¬ ∀ v : Fin n → ℝ,
          (lamInf / 2) * dotProduct v v ≤
            dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v))).card =
      2 ^ N * badW.card := by
    have hbij : (Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
          ¬ ∀ v : Fin n → ℝ,
            (lamInf / 2) * dotProduct v v ≤
              dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v))).card =
        ((Finset.univ : Finset (Fin N → Bool)) ×ˢ badW).card := by
      refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simp only [Finset.mem_product, Finset.mem_univ, true_and, badW, Finset.mem_filter, e,
          Equiv.coe_fn_mk]
        exact hs
      · intro s₁ _ s₂ _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_product, Finset.mem_univ, true_and, badW, Finset.mem_filter] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_symm_mk]
        exact hp
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_pi]
    simp [Fintype.card_bool]
  have hden_eq : (Fintype.card (NeuronInit Ω) : ℝ) ^ N = (2 : ℝ) ^ N * (Fintype.card Ω : ℝ) ^ N := by
    simp [NeuronInit, Fintype.card_prod, Fintype.card_bool, mul_pow]
  rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hden_eq,
    mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ N ≠ 0)]
  exact ntkGram_lambda_min_conc hN hn hL₁ hR hlamInf hσ' x hx wOf hKInf

/-! ### 3. Width-Independent Random-Init Output & Residual Concentration -/

/-- **Width-independent random-init output tail** (`N` cancels identically!):
`Pr(∃ i, |ntkPred (initA s) σ (initW wOf s) (x i)| > t) ≤ 2 n exp(-t² / (8 Bσ²))`. -/
theorem ntkPred_init_conc_paired {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) {σ : ℝ → ℝ} {R Bσ t : ℝ}
    (_hR : 0 ≤ R) (hBσ : 0 < Bσ) (ht : 0 ≤ t)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ) (hw : ∀ ω, vecNorm (wOf ω) ≤ 1) :
    ((Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
        ∃ i : Fin n, t < |ntkPred (initA s) σ (initW wOf s) (x i)|)).card : ℝ) /
        (Fintype.card (NeuronInit Ω) : ℝ) ^ N ≤
      2 * (n : ℝ) * Real.exp (-(t ^ 2) / (8 * Bσ ^ 2)) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  set τ : ℝ := t / Real.sqrt N
  have hτ_nn : 0 ≤ τ := div_nonneg ht hsqN_pos.le
  let badI : Fin n → Finset (Fin N → NeuronInit Ω) := fun i =>
    Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
      t < |ntkPred (initA s) σ (initW wOf s) (x i)|)
  have hsub : Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
        ∃ i : Fin n, t < |ntkPred (initA s) σ (initW wOf s) (x i)|) ⊆
      Finset.univ.biUnion badI := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨i, hi⟩ := hs
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hi⟩⟩
  have hi_bd : ∀ i : Fin n,
      ((badI i).card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N ≤
        2 * Real.exp (-(t ^ 2) / (8 * Bσ ^ 2)) := fun i => by
    let g : NeuronInit Ω → ℝ := fun ω => sgnB ω.1 * σ (dotProduct (wOf ω.2) (x i))
    have hg_bd : ∀ ω : NeuronInit Ω, |g ω| ≤ Bσ := fun ω => by
      dsimp only [g]
      have hs1 : |sgnB ω.1| = 1 := by dsimp only [sgnB]; cases ω.1 <;> norm_num
      rw [abs_mul, hs1, one_mul]
      refine hσ_bd _ ?_
      calc |dotProduct (wOf ω.2) (x i)|
          ≤ vecNorm (wOf ω.2) * vecNorm (x i) := abs_dot_le_vecNorm_mul _ _
        _ ≤ 1 * R := mul_le_mul (hw ω.2) (hx i) (vecNorm_nonneg _) zero_le_one
        _ = R := one_mul R
    have hmean0 : (Fintype.card (NeuronInit Ω) : ℝ)⁻¹ * ∑ ω : NeuronInit Ω, g ω = 0 :=
      expect_ntkPred_term_eq_zero σ wOf (x i)
    have hsub_i : badI i ⊆ Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
        τ ≤ |(N : ℝ)⁻¹ * (∑ j : Fin N, g (s j)) -
          (Fintype.card (NeuronInit Ω) : ℝ)⁻¹ * ∑ ω : NeuronInit Ω, g ω|) := by
      intro s hs
      simp only [badI, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [hmean0, sub_zero]
      have heq : ntkPred (initA s) σ (initW wOf s) (x i) =
          Real.sqrt N * ((N : ℝ)⁻¹ * ∑ j : Fin N, g (s j)) := by
        dsimp only [ntkPred, initA, initW, g]
        rw [← mul_assoc]
        congr 1
        have hsq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
        field_simp [hsqN_pos.ne', hN_pos.ne']
        exact hsq.symm
      rw [heq, abs_mul, abs_of_pos hsqN_pos] at hs
      have hdiv := div_le_div_of_nonneg_right hs.le hsqN_pos.le
      rw [mul_div_cancel_left₀ _ hsqN_pos.ne'] at hdiv
      exact hdiv
    have hh := finite_hoeffding_abs_bound g hBσ hg_bd N hN hτ_nn
    have hcard_i : ((badI i).card : ℝ) ≤
        ((Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
          τ ≤ |(N : ℝ)⁻¹ * (∑ j : Fin N, g (s j)) -
            (Fintype.card (NeuronInit Ω) : ℝ)⁻¹ * ∑ ω : NeuronInit Ω, g ω|)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_i
    refine (div_le_div_of_nonneg_right hcard_i (by positivity)).trans (hh.trans_eq ?_)
    congr 2; dsimp only [τ]
    rw [div_pow, Real.sq_sqrt hN_pos.le]
    field_simp [hN_pos.ne', hBσ.ne']
  have hcard_le : ((Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
        ∃ i : Fin n, t < |ntkPred (initA s) σ (initW wOf s) (x i)|)).card : ℝ) ≤
      ∑ i : Fin n, ((badI i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc ((Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
          ∃ i : Fin n, t < |ntkPred (initA s) σ (initW wOf s) (x i)|)).card : ℝ) /
          (Fintype.card (NeuronInit Ω) : ℝ) ^ N
      ≤ (∑ i : Fin n, ((badI i).card : ℝ)) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N :=
          div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = ∑ i : Fin n, ((badI i).card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N :=
          Finset.sum_div _ _ _
    _ ≤ ∑ _i : Fin n, (2 * Real.exp (-(t ^ 2) / (8 * Bσ ^ 2))) :=
          Finset.sum_le_sum fun i _ => hi_bd i
    _ = 2 * (n : ℝ) * Real.exp (-(t ^ 2) / (8 * Bσ ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Pointwise bridge: `∀ i, |f_i(W₀)| ≤ t` implies `‖r(0)‖₂ ≤ ‖y‖₂ + √n t`. -/
lemma vecNorm_ntkRes_le_of_pred_le {N n d : ℕ}
    (a : Fin N → ℝ) (σ : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W : Fin N → Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpred : ∀ i : Fin n, |ntkPred a σ W (x i)| ≤ t) :
    vecNorm (ntkRes a σ x y W) ≤ vecNorm y + Real.sqrt n * t := by
  have hf_norm : vecNorm (fun i => ntkPred a σ W (x i)) ≤ Real.sqrt n * t := by
    have hsq : vecNorm (fun i => ntkPred a σ W (x i)) ^ 2 ≤ (Real.sqrt n * t) ^ 2 := by
      rw [vecNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      unfold vecNormSq
      calc ∑ i : Fin n, (ntkPred a σ W (x i)) ^ 2
          ≤ ∑ _i : Fin n, t ^ 2 := Finset.sum_le_sum fun i _ => by
              have h := hpred i
              nlinarith [sq_abs (ntkPred a σ W (x i)), abs_nonneg (ntkPred a σ W (x i)), ht]
        _ = (n : ℝ) * t ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg n) ht)
  have htri : vecNorm (ntkRes a σ x y W) ≤ vecNorm (fun i => ntkPred a σ W (x i)) + vecNorm y :=
    vecNorm_sub_le (fun i => ntkPred a σ W (x i)) y
  linarith

/-! ### 4. End-to-End High-Probability Global NTK Convergence (Chaining Into `M33`) -/

/-- **Main Theorem (`M35`, abstract form)**: completely discharges `M33`'s `hK₀, hW1, hW2`
assumptions with probability `≥ 1 - δ` over i.i.d. random neuron initialization
`s : Fin N → Bool × Ω`, guaranteeing global exponential decay `‖r(k)‖₂ ≤ (1 - η λ_∞ / 8)^k rBound`,
uniform-in-`k` weight freezing `O(1/√N)`, and permanent NTK positivity `≥ λ_∞ / 4` for ALL `k : ℕ`. -/
theorem ntk_random_init_global_exp_conv_whp {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R Bσ lamInf η t δ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hR : 0 < R) (hBσ : 0 < Bσ)
    (hlamInf : 0 < lamInf) (hη : 0 < η) (ht : 0 ≤ t)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (wOf : Ω → Fin d → ℝ) (hw : ∀ ω, vecNorm (wOf ω) ≤ 1)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v))
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hprobK : 2 * (n : ℝ) ^ 2 *
        Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4)) ≤ δ / 2)
    (hprobF : 2 * (n : ℝ) * Real.exp (-(t ^ 2) / (8 * Bσ ^ 2)) ≤ δ / 2)
    (hW1 : 2 * (n : ℝ) * L₁ * L₂ * R ^ 3 *
        (4 * L₁ * R * Real.sqrt n * (vecNorm y + Real.sqrt n * t) /
          ((lamInf / 2) * Real.sqrt N)) ≤ (lamInf / 2) / 2) :
    let rBound := vecNorm y + Real.sqrt n * t
    let ρ := 1 - η * lamInf / 8
    let Dmax := 8 * L₁ * R * Real.sqrt n * rBound / (lamInf * Real.sqrt N)
    let Good := Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
      let W : ℕ → Fin N → Fin d → ℝ :=
        fun k => (ntkStep η (initA s) σ σ' x y)^[k] (initW wOf s)
      vecNorm (ntkRes (initA s) σ x y (initW wOf s)) ≤ rBound ∧
      (∀ v : Fin n → ℝ, (lamInf / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v)) ∧
      (∀ k : ℕ,
        vecNorm (ntkRes (initA s) σ x y (W k)) ≤ ρ ^ k * rBound ∧
        (∀ j : Fin N, vecNorm (W k j - initW wOf s j) ≤ Dmax) ∧
        (∀ v : Fin n → ℝ,
          |dotProduct v ((ntkGram σ' x (W k) - ntkGram σ' x (initW wOf s)).mulVec v)| ≤
            (lamInf / 4) * dotProduct v v) ∧
        (∀ v : Fin n → ℝ, (lamInf / 4) * dotProduct v v ≤
          dotProduct v ((ntkGram σ' x (W k)).mulVec v))))
    1 - δ ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N := by
  classical
  intro rBound ρ Dmax Good
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hlam₀_pos : 0 < lamInf / 2 := by linarith
  -- Show `lamInf ≤ n * L₁² * R²`, hence `hW1` automatically implies `M33`'s `hW2`!
  have hlam_ub : lamInf ≤ (n : ℝ) * L₁ ^ 2 * R ^ 2 := by
    let e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    have he1 : dotProduct e e = 1 := by simp [e, dotProduct, Pi.single_apply]
    have hlo := hKInf e; rw [he1, mul_one] at hlo
    have hhi := (ntkPopGram_psd_and_upper hL₁.le hR.le hσ' x hx wOf e).2; rw [he1, mul_one] at hhi
    exact hlo.trans hhi
  have hη_lam : η * lamInf ≤ 1 := (mul_le_mul_of_nonneg_left hlam_ub hη.le).trans hη_ub
  have hW2 : (η * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) * rBound ≤
      (lamInf / 2) / 4 := by
    have hW1_eq : 16 * (L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N * rBound) /
        lamInf ≤ lamInf / 4 := by
      have hW1' : 2 * (n : ℝ) * L₁ * L₂ * R ^ 3 *
          (4 * L₁ * R * Real.sqrt n * rBound / ((lamInf / 2) * Real.sqrt N)) ≤ lamInf / 4 := by
        linarith [hW1]
      refine (le_of_eq ?_).trans hW1'
      field_simp [hlamInf.ne', hsqrtN_pos.ne']; ring
    set Q : ℝ := L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N * rBound
    have hQ_nn : 0 ≤ Q := by
      dsimp only [Q, rBound]
      have : 0 ≤ vecNorm y + Real.sqrt n * t := add_nonneg (vecNorm_nonneg y) (by positivity)
      positivity
    have hQ_le : Q ≤ lamInf ^ 2 / 64 := by
      have hmul := mul_le_mul_of_nonneg_right hW1_eq hlamInf.le
      rw [div_mul_cancel₀ _ hlamInf.ne'] at hmul
      linarith
    calc (η * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) * rBound
        = η * Q := by dsimp only [Q]; ring
      _ ≤ η * (lamInf ^ 2 / 64) := mul_le_mul_of_nonneg_left hQ_le hη.le
      _ = (η * lamInf) * (lamInf / 64) := by ring
      _ ≤ 1 * (lamInf / 64) := mul_le_mul_of_nonneg_right hη_lam (by positivity)
      _ ≤ (lamInf / 2) / 4 := by linarith
  let badK : Finset (Fin N → NeuronInit Ω) := Finset.univ.filter (fun s =>
    ¬ ∀ v : Fin n → ℝ,
      (lamInf / 2) * dotProduct v v ≤ dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v))
  let badF : Finset (Fin N → NeuronInit Ω) := Finset.univ.filter (fun s =>
    ∃ i : Fin n, t < |ntkPred (initA s) σ (initW wOf s) (x i)|)
  have hcompl_sub : Goodᶜ ⊆ badK ∪ badF := by
    intro s hs
    simp only [Finset.mem_compl] at hs
    by_contra hnot
    simp only [Finset.mem_union, not_or, badK, badF, Finset.mem_filter, Finset.mem_univ,
      true_and, not_not, not_exists, not_lt] at hnot
    obtain ⟨hK₀, hF₀⟩ := hnot
    have hr₀_le : vecNorm (ntkRes (initA s) σ x y (initW wOf s)) ≤ rBound :=
      vecNorm_ntkRes_le_of_pred_le (initA s) σ x y (initW wOf s) ht hF₀
    have hW1_s : 2 * (n : ℝ) * L₁ * L₂ * R ^ 3 *
        (4 * L₁ * R * Real.sqrt n * vecNorm (ntkRes (initA s) σ x y (initW wOf s)) /
          ((lamInf / 2) * Real.sqrt N)) ≤ (lamInf / 2) / 2 := by
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hW1
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr₀_le (by positivity)) (by positivity)
    have hW2_s : (η * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) *
        vecNorm (ntkRes (initA s) σ x y (initW wOf s)) ≤ (lamInf / 2) / 4 :=
      (mul_le_mul_of_nonneg_left hr₀_le (by positivity)).trans hW2
    have hM33 := ntk_nonlinear_unconditional_global_exp_conv hN hn (initA s) (initA_sq_eq_one s)
      hL₁.le hL₂ hR.le hlam₀_pos hη hd hσ' hlip x hx y (initW wOf s) hη_ub hK₀ hW1_s hW2_s
    have hρ_eq : 1 - η * (lamInf / 2) / 4 = ρ := by dsimp only [ρ]; ring
    have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; linarith [hη_lam]
    refine hs ?_
    dsimp only [Good]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ s, hr₀_le, hK₀, fun k => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hM33 k
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hρ_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hr₀_le (pow_nonneg hρ_nn k))
    · intro j
      refine (h2 j).trans ?_
      dsimp only [Dmax]
      have hrewrite : 4 * L₁ * R * Real.sqrt n * vecNorm (ntkRes (initA s) σ x y (initW wOf s)) /
            ((lamInf / 2) * Real.sqrt N) =
          8 * L₁ * R * Real.sqrt n * vecNorm (ntkRes (initA s) σ x y (initW wOf s)) /
            (lamInf * Real.sqrt N) := by
        field_simp [hlamInf.ne', hsqrtN_pos.ne']; ring
      rw [hrewrite]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr₀_le (by positivity)) (by positivity)
    · intro v; have := h3 v; linarith
    · intro v; have := h4 v; linarith
  have hbad_prob : (Goodᶜ.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N ≤ δ := by
    have hcard : (Goodᶜ.card : ℝ) ≤ (badK.card : ℝ) + (badF.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcompl_sub).trans (Finset.card_union_le _ _)
    have h1 := (ntkGram_lambda_min_conc_paired hN hn hL₁ hR hlamInf hσ' x hx wOf hKInf).trans hprobK
    have h2 := (ntkPred_init_conc_paired hN hR.le hBσ ht hσ_bd x hx wOf hw).trans hprobF
    calc (Goodᶜ.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N
        ≤ ((badK.card : ℝ) + (badF.card : ℝ)) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N :=
            div_le_div_of_nonneg_right hcard (by positivity)
      _ = (badK.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N +
          (badF.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N := add_div _ _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add h1 h2
      _ = δ := by ring
  have htot : (Good.card : ℝ) + (Goodᶜ.card : ℝ) = (Fintype.card (NeuronInit Ω) : ℝ) ^ N := by
    have h := Finset.card_add_card_compl Good
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hden_pos : 0 < (Fintype.card (NeuronInit Ω) : ℝ) ^ N := by
    have : 0 < Fintype.card (NeuronInit Ω) := Fintype.card_pos
    positivity
  have hsum_div : (Good.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N +
      (Goodᶜ.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N = 1 := by
    rw [← add_div, htot, div_self hden_pos.ne']
  linarith

/-- Explicit closed-form polynomial width bound `N = Ω(poly(n, L₁, L₂, R, Bσ, ‖y‖₂, 1/λ_∞) · log(n/δ))`
for high-probability global NTK convergence (no abstract `hprobK, hprobF, hW1` left!). -/
theorem ntk_random_init_global_exp_conv_explicit_N {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R Bσ lamInf η δ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hR : 0 < R) (hBσ : 0 < Bσ)
    (hlamInf : 0 < lamInf) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (wOf : Ω → Fin d → ℝ) (hw : ∀ ω, vecNorm (wOf ω) ≤ 1)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v))
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hNK : (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4 / lamInf ^ 2) *
        Real.log (4 * (n : ℝ) ^ 2 / δ) ≤ (N : ℝ))
    (hNW : let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
        let rBound := vecNorm y + Real.sqrt n * t
        4096 * (n : ℝ) ^ 3 * L₁ ^ 4 * L₂ ^ 2 * R ^ 8 * rBound ^ 2 / lamInf ^ 4 ≤ (N : ℝ)) :
    let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
    let rBound := vecNorm y + Real.sqrt n * t
    let ρ := 1 - η * lamInf / 8
    let Dmax := 8 * L₁ * R * Real.sqrt n * rBound / (lamInf * Real.sqrt N)
    let Good := Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
      let W : ℕ → Fin N → Fin d → ℝ :=
        fun k => (ntkStep η (initA s) σ σ' x y)^[k] (initW wOf s)
      vecNorm (ntkRes (initA s) σ x y (initW wOf s)) ≤ rBound ∧
      (∀ v : Fin n → ℝ, (lamInf / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v)) ∧
      (∀ k : ℕ,
        vecNorm (ntkRes (initA s) σ x y (W k)) ≤ ρ ^ k * rBound ∧
        (∀ j : Fin N, vecNorm (W k j - initW wOf s j) ≤ Dmax) ∧
        (∀ v : Fin n → ℝ,
          |dotProduct v ((ntkGram σ' x (W k) - ntkGram σ' x (initW wOf s)).mulVec v)| ≤
            (lamInf / 4) * dotProduct v v) ∧
        (∀ v : Fin n → ℝ, (lamInf / 4) * dotProduct v v ≤
          dotProduct v ((ntkGram σ' x (W k)).mulVec v))))
    1 - δ ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N ∧ Good.Nonempty := by
  intro t rBound ρ Dmax Good
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogF_pos : 0 < Real.log (4 * (n : ℝ) / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have hprobK : 2 * (n : ℝ) ^ 2 *
      Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4)) ≤ δ / 2 := by
    have hden_pos : 0 < 32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4 := by positivity
    have hlog_le : Real.log (4 * (n : ℝ) ^ 2 / δ) ≤
        ((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4) := by
      rw [le_div_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_right hNK (sq_nonneg lamInf)
      calc Real.log (4 * (n : ℝ) ^ 2 / δ) * (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4)
          = (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4 / lamInf ^ 2) *
              Real.log (4 * (n : ℝ) ^ 2 / δ) * lamInf ^ 2 := by
              field_simp [hlamInf.ne']
        _ ≤ (N : ℝ) * lamInf ^ 2 := hmul
    have hexp_le : Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4)) ≤
        δ / (4 * (n : ℝ) ^ 2) := by
      rw [neg_div]
      calc Real.exp (-(((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4)))
          ≤ Real.exp (-Real.log (4 * (n : ℝ) ^ 2 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (4 * (n : ℝ) ^ 2 / δ)))⁻¹ := Real.exp_neg _
        _ = (4 * (n : ℝ) ^ 2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = δ / (4 * (n : ℝ) ^ 2) := by rw [inv_div]
    calc 2 * (n : ℝ) ^ 2 *
            Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4))
        ≤ 2 * (n : ℝ) ^ 2 * (δ / (4 * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ / 2 := by field_simp [show (n : ℝ) ≠ 0 by linarith]; ring
  have hprobF : 2 * (n : ℝ) * Real.exp (-(t ^ 2) / (8 * Bσ ^ 2)) ≤ δ / 2 := by
    have ht_sq : -(t ^ 2) / (8 * Bσ ^ 2) = -Real.log (4 * (n : ℝ) / δ) := by
      dsimp only [t]
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 8 * Real.log (4 * (n : ℝ) / δ))]
      field_simp [hBσ.ne']
    rw [ht_sq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hne : (n : ℝ) ≠ 0 := by linarith
    exact le_of_eq (by field_simp [hne]; ring)
  have hW1 : 2 * (n : ℝ) * L₁ * L₂ * R ^ 3 *
      (4 * L₁ * R * Real.sqrt n * rBound / ((lamInf / 2) * Real.sqrt N)) ≤ (lamInf / 2) / 2 := by
    have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    have hrB_nn : 0 ≤ rBound := add_nonneg (vecNorm_nonneg y) (by positivity)
    set num : ℝ := 64 * (n : ℝ) * Real.sqrt n * L₁ ^ 2 * L₂ * R ^ 4 * rBound
    have hnum_nn : 0 ≤ num := by positivity
    have hsq : num ^ 2 ≤ (lamInf ^ 2 * Real.sqrt N) ^ 2 := by
      rw [mul_pow (lamInf ^ 2) (Real.sqrt (N : ℝ)), Real.sq_sqrt (Nat.cast_nonneg N)]
      have hmul := mul_le_mul_of_nonneg_left hNW (by positivity : 0 ≤ lamInf ^ 4)
      have hlhs : num ^ 2 =
          4096 * (n : ℝ) ^ 3 * L₁ ^ 4 * L₂ ^ 2 * R ^ 8 * rBound ^ 2 := by
        dsimp only [num]
        have hsn : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        ring_nf; rw [hsn]; ring
      have hrhs : lamInf ^ 4 *
          (4096 * (n : ℝ) ^ 3 * L₁ ^ 4 * L₂ ^ 2 * R ^ 8 * rBound ^ 2 / lamInf ^ 4) =
          4096 * (n : ℝ) ^ 3 * L₁ ^ 4 * L₂ ^ 2 * R ^ 8 * rBound ^ 2 :=
        mul_div_cancel₀ _ (by positivity)
      rw [hlhs]; rw [hrhs] at hmul
      calc 4096 * (n : ℝ) ^ 3 * L₁ ^ 4 * L₂ ^ 2 * R ^ 8 * rBound ^ 2
          ≤ lamInf ^ 4 * (N : ℝ) := hmul
        _ = (lamInf ^ 2) ^ 2 * (N : ℝ) := by ring
    have hle : num ≤ lamInf ^ 2 * Real.sqrt N :=
      le_of_sq_le_sq hsq (by positivity)
    have heq : 2 * (n : ℝ) * L₁ * L₂ * R ^ 3 *
        (4 * L₁ * R * Real.sqrt n * rBound / ((lamInf / 2) * Real.sqrt N)) =
        num / (4 * lamInf * Real.sqrt N) := by
      dsimp only [num]; field_simp [hlamInf.ne', hsqrtN_pos.ne']; ring
    rw [heq, div_le_iff₀ (by positivity : 0 < 4 * lamInf * Real.sqrt N)]
    linarith
  have hprob := ntk_random_init_global_exp_conv_whp hN hn hL₁ hL₂ hR hBσ hlamInf hη ht_nn
    hd hσ' hlip hσ_bd x hx y wOf hw hKInf hη_ub hprobK hprobF hW1
  have hne : Good.Nonempty := by
    have hpos : 0 < (Good.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N := by linarith
    have hden_pos : 0 < (Fintype.card (NeuronInit Ω) : ℝ) ^ N := by
      have : 0 < Fintype.card (NeuronInit Ω) := Fintype.card_pos
      positivity
    have hc_pos : 0 < Good.card := by
      have : (0 : ℝ) < (Good.card : ℝ) := (div_pos_iff_of_pos_right hden_pos).mp hpos
      exact_mod_cast this
    exact Finset.card_pos.mp hc_pos
  exact ⟨hprob, hne⟩

/-- Rademacher initialization specialization (`a_j ∈ {±1}`, `W₀ j ∈ {±1}^d / √d`). -/
theorem ntk_rademacher_init_global_exp_conv_explicit_N {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) (hd_pos : 0 < d)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R Bσ lamInf η δ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hR : 0 < R) (hBσ : 0 < Bσ)
    (hlamInf : 0 < lamInf) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x (rademacherW d)).mulVec v))
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hNK : (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4 / lamInf ^ 2) *
        Real.log (4 * (n : ℝ) ^ 2 / δ) ≤ (N : ℝ))
    (hNW : let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
        let rBound := vecNorm y + Real.sqrt n * t
        4096 * (n : ℝ) ^ 3 * L₁ ^ 4 * L₂ ^ 2 * R ^ 8 * rBound ^ 2 / lamInf ^ 4 ≤ (N : ℝ)) :
    let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
    let rBound := vecNorm y + Real.sqrt n * t
    let ρ := 1 - η * lamInf / 8
    let Dmax := 8 * L₁ * R * Real.sqrt n * rBound / (lamInf * Real.sqrt N)
    let Good := Finset.univ.filter (fun s : Fin N → NeuronInit (Fin d → Bool) =>
      let W : ℕ → Fin N → Fin d → ℝ :=
        fun k => (ntkStep η (initA s) σ σ' x y)^[k] (initW (rademacherW d) s)
      vecNorm (ntkRes (initA s) σ x y (initW (rademacherW d) s)) ≤ rBound ∧
      (∀ v : Fin n → ℝ, (lamInf / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (initW (rademacherW d) s)).mulVec v)) ∧
      (∀ k : ℕ,
        vecNorm (ntkRes (initA s) σ x y (W k)) ≤ ρ ^ k * rBound ∧
        (∀ j : Fin N, vecNorm (W k j - initW (rademacherW d) s j) ≤ Dmax) ∧
        (∀ v : Fin n → ℝ,
          |dotProduct v ((ntkGram σ' x (W k) - ntkGram σ' x (initW (rademacherW d) s)).mulVec v)| ≤
            (lamInf / 4) * dotProduct v v) ∧
        (∀ v : Fin n → ℝ, (lamInf / 4) * dotProduct v v ≤
          dotProduct v ((ntkGram σ' x (W k)).mulVec v))))
    1 - δ ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit (Fin d → Bool)) : ℝ) ^ N ∧
      Good.Nonempty :=
  ntk_random_init_global_exp_conv_explicit_N hN hn hL₁ hL₂ hR hBσ hlamInf hη hδ0 hδ1
    hd hσ' hlip hσ_bd x hx y (rademacherW d)
    (fun ω => (vecNorm_rademacherW hd_pos ω).le) hKInf hη_ub hNK hNW

/-! ### 5. Spectral Positivity Theorems, Antipodal Singularity & `n = 3 > d = 2` `tanh` Witness -/

/-- Deterministic `λ_min` lower bound on pairwise-orthogonal data with `rMin ≤ ‖x_i‖₂ ≤ R`,
unit-ball weights `‖W_j‖₂ ≤ 1`, and `|σ'(z)| ≥ cMin` on `[-R, R]`. -/
theorem ntkGram_orthogonal_det_lambda_min {N n d : ℕ} (hN : 0 < N)
    {σ' : ℝ → ℝ} {R rMin cMin : ℝ} (hrMin : 0 ≤ rMin) (hcMin : 0 ≤ cMin)
    (x : Fin n → Fin d → ℝ)
    (horth : ∀ i i' : Fin n, i ≠ i' → dotProduct (x i) (x i') = 0)
    (hnorm_lo : ∀ i : Fin n, rMin ≤ vecNorm (x i))
    (hnorm_hi : ∀ i : Fin n, vecNorm (x i) ≤ R)
    (hσ'_lo : ∀ z : ℝ, |z| ≤ R → cMin ≤ |σ' z|)
    (W : Fin N → Fin d → ℝ) (hW : ∀ j : Fin N, vecNorm (W j) ≤ 1)
    (v : Fin n → ℝ) :
    (cMin ^ 2 * rMin ^ 2) * dotProduct v v ≤ dotProduct v ((ntkGram σ' x W).mulVec v) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdiag : ∀ i : Fin n,
      cMin ^ 2 * rMin ^ 2 ≤ ntkGram σ' x W i i := fun i => by
    unfold ntkGram; simp only [Matrix.of_apply]
    have hsum : (N : ℝ) * (cMin ^ 2 * rMin ^ 2) ≤
        ∑ j : Fin N, σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i)) *
          dotProduct (x i) (x i) := by
      calc (N : ℝ) * (cMin ^ 2 * rMin ^ 2)
          = ∑ _j : Fin N, cMin ^ 2 * rMin ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin N, σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i)) *
              dotProduct (x i) (x i) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hz : |dotProduct (W j) (x i)| ≤ R := by
              calc |dotProduct (W j) (x i)|
                  ≤ vecNorm (W j) * vecNorm (x i) := abs_dot_le_vecNorm_mul _ _
                _ ≤ 1 * R := mul_le_mul (hW j) (hnorm_hi i) (vecNorm_nonneg _) zero_le_one
                _ = R := one_mul R
            have hσsq : cMin ^ 2 ≤ σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i)) := by
              have h := hσ'_lo _ hz
              rw [← sq]
              nlinarith [sq_abs (σ' (dotProduct (W j) (x i))),
                         abs_nonneg (σ' (dotProduct (W j) (x i))), hcMin]
            have hxsq : rMin ^ 2 ≤ dotProduct (x i) (x i) := by
              rw [← vecNormSq_eq_dot, ← vecNorm_sq]
              nlinarith [hnorm_lo i, vecNorm_nonneg (x i), hrMin]
            exact mul_le_mul hσsq hxsq (sq_nonneg rMin) (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)
    rwa [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at hmul
  have hquad : dotProduct v ((ntkGram σ' x W).mulVec v) =
      ∑ i : Fin n, (v i) ^ 2 * ntkGram σ' x W i i := by
    change ∑ i : Fin n, v i * (∑ i' : Fin n, ntkGram σ' x W i i' * v i') = _
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm : ∀ i' : Fin n, i' ≠ i → ntkGram σ' x W i i' * v i' = 0 := fun i' hne => by
      unfold ntkGram; simp [Matrix.of_apply, horth i i' hne.symm]
    rw [Finset.sum_eq_single i (fun i' _ hne => hterm i' hne) (fun h => (h (Finset.mem_univ i)).elim)]
    ring
  rw [hquad]
  unfold dotProduct
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [hdiag i, sq_nonneg (v i)]

/-- **Antipodal Singularity Counterexample**: for ANY even `σ'` (e.g. `tanh' = sech²`),
ANY `(N, d)`, and ANY `W`, antipodal points `x i₁ = -x i₀` force `λ_min(K(W)) = 0` identically. -/
theorem ntkGram_antipodal_singular {N n d : ℕ}
    {σ' : ℝ → ℝ} (heven : ∀ z, σ' (-z) = σ' z)
    (x : Fin n → Fin d → ℝ) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (hant : x i₁ = -x i₀)
    (W : Fin N → Fin d → ℝ) :
    let v : Fin n → ℝ := Pi.single i₀ 1 + Pi.single i₁ 1
    dotProduct v v = 2 ∧ dotProduct v ((ntkGram σ' x W).mulVec v) = 0 := by
  intro v
  have hvv : dotProduct v v = 2 := by
    unfold dotProduct
    have hterm : ∀ i : Fin n, v i * v i =
        (if i = i₀ then (1 : ℝ) else 0) + (if i = i₁ then (1 : ℝ) else 0) := fun i => by
      dsimp only [v]; by_cases h0 : i = i₀
      · subst h0; simp [hne]
      · by_cases h1 : i = i₁
        · subst h1; simp [h0]
        · simp [h0, h1]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
    norm_num
  have hquad0 : dotProduct v ((ntkGram σ' x W).mulVec v) = 0 := by
    have hzero : ∀ i : Fin n, (ntkGram σ' x W).mulVec v i = 0 := fun i => by
      change ∑ i' : Fin n, ntkGram σ' x W i i' * v i' = 0
      simp only [ntkGram, Matrix.of_apply, v, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have h0 : ∑ i' : Fin n, ((N : ℝ)⁻¹ * ∑ j : Fin N,
          σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i')) * dotProduct (x i) (x i')) *
          (Pi.single i₀ 1 : Fin n → ℝ) i' =
          (N : ℝ)⁻¹ * ∑ j : Fin N,
            σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i₀)) * dotProduct (x i) (x i₀) := by
        rw [Finset.sum_eq_single i₀ (fun i' _ h => by simp [h])
          (fun h => (h (Finset.mem_univ i₀)).elim)]
        simp
      have h1 : ∑ i' : Fin n, ((N : ℝ)⁻¹ * ∑ j : Fin N,
          σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i')) * dotProduct (x i) (x i')) *
          (Pi.single i₁ 1 : Fin n → ℝ) i' =
          (N : ℝ)⁻¹ * ∑ j : Fin N,
            σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i₁)) * dotProduct (x i) (x i₁) := by
        rw [Finset.sum_eq_single i₁ (fun i' _ h => by simp [h])
          (fun h => (h (Finset.mem_univ i₁)).elim)]
        simp
      rw [h0, h1, hant]
      have hneg : ∀ j : Fin N,
          σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (-x i₀)) * dotProduct (x i) (-x i₀) =
            -(σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i₀)) *
              dotProduct (x i) (x i₀)) := fun j => by
        rw [dotProduct_neg, dotProduct_neg, heven]; ring
      simp_rw [hneg, Finset.sum_neg_distrib]
      ring
    unfold dotProduct
    simp [hzero]
  exact ⟨hvv, hquad0⟩

/-- Antipodal singularity also holds identically for the population NTK Gram `ntkPopGram`. -/
theorem ntkPopGram_antipodal_singular {Ω : Type*} [Fintype Ω] {n d : ℕ}
    {σ' : ℝ → ℝ} (heven : ∀ z, σ' (-z) = σ' z)
    (x : Fin n → Fin d → ℝ) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (hant : x i₁ = -x i₀)
    (wOf : Ω → Fin d → ℝ) :
    let v : Fin n → ℝ := Pi.single i₀ 1 + Pi.single i₁ 1
    dotProduct v v = 2 ∧ dotProduct v ((ntkPopGram σ' x wOf).mulVec v) = 0 := by
  intro v
  have hvv := (ntkGram_antipodal_singular (N := 1) heven x hne hant (fun _ _ => 0)).1
  refine ⟨hvv, ?_⟩
  rw [quad_ntkPopGram_eq_sum_sq]
  have hterm : ∀ (ω : Ω) (k : Fin d),
      ∑ i : Fin n, v i * σ' (dotProduct (wOf ω) (x i)) * x i k = 0 := fun ω k => by
    dsimp only [v]
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have h0 : ∑ i : Fin n, (Pi.single i₀ 1 : Fin n → ℝ) i * σ' (dotProduct (wOf ω) (x i)) * x i k =
        σ' (dotProduct (wOf ω) (x i₀)) * x i₀ k := by
      rw [Finset.sum_eq_single i₀ (fun i _ h => by simp [h])
        (fun h => (h (Finset.mem_univ i₀)).elim)]
      simp
    have h1 : ∑ i : Fin n, (Pi.single i₁ 1 : Fin n → ℝ) i * σ' (dotProduct (wOf ω) (x i)) * x i k =
        σ' (dotProduct (wOf ω) (x i₁)) * x i₁ k := by
      rw [Finset.sum_eq_single i₁ (fun i _ h => by simp [h])
        (fun h => (h (Finset.mem_univ i₁)).elim)]
      simp
    rw [h0, h1, hant, dotProduct_neg, heven, Pi.neg_apply]
    ring
  simp [hterm]

private lemma quad3_alg_lower {s0 s1 s2 v0 v1 v2 : ℝ}
    (hs0 : s0 = 1) (hs2_pos : 0 ≤ s2) (hs2_le : s2 ≤ 1 / 3) (hs1_ge : 1 / 4 ≤ s1) :
    (1 / 72 : ℝ) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) ≤
      (-v0 * s0 + v2 * s2) ^ 2 + (v0 * s0 + v1 * s1 + v2 * s2) ^ 2 +
        (-v0 * s2 + v2 * s0) ^ 2 + (v0 * s2 + v1 * s1 + v2 * s0) ^ 2 := by
  subst hs0
  set A : ℝ := (-v0 * 1 + v2 * s2) ^ 2 + (-v0 * s2 + v2 * 1) ^ 2
  set a : ℝ := v0 * 1 + v2 * s2
  set a' : ℝ := v0 * s2 + v2 * 1
  set b : ℝ := v1 * s1
  have hA_ge : (4 / 9 : ℝ) * (v0 ^ 2 + v2 ^ 2) ≤ A := by
    have hid : A - (1 - s2) ^ 2 * (v0 ^ 2 + v2 ^ 2) = 2 * s2 * (v0 - v2) ^ 2 := by
      dsimp only [A]; ring
    have hnn : 0 ≤ 2 * s2 * (v0 - v2) ^ 2 := by positivity
    have h2 : (4 / 9 : ℝ) ≤ (1 - s2) ^ 2 := by nlinarith [hs2_le]
    have hmul : (4 / 9 : ℝ) * (v0 ^ 2 + v2 ^ 2) ≤ (1 - s2) ^ 2 * (v0 ^ 2 + v2 ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith [hid, hnn, hmul]
  have hB_ge : (2 / 9 : ℝ) * b ^ 2 - (1 / 8 : ℝ) * (a ^ 2 + a' ^ 2) ≤
      (a + b) ^ 2 + (a' + b) ^ 2 := by
    have hid : (a + b) ^ 2 + (a' + b) ^ 2 - ((2 / 9 : ℝ) * b ^ 2 - (1 / 8 : ℝ) * (a ^ 2 + a' ^ 2)) =
        ((9 * a + 8 * b) ^ 2 + (9 * a' + 8 * b) ^ 2) / 72 := by ring
    have hnn : 0 ≤ ((9 * a + 8 * b) ^ 2 + (9 * a' + 8 * b) ^ 2) / 72 := by positivity
    linarith [hid, hnn]
  have ha_le : a ^ 2 + a' ^ 2 ≤ (16 / 9 : ℝ) * (v0 ^ 2 + v2 ^ 2) := by
    have hid : (1 + s2) ^ 2 * (v0 ^ 2 + v2 ^ 2) - (a ^ 2 + a' ^ 2) = 2 * s2 * (v0 - v2) ^ 2 := by
      dsimp only [a, a']; ring
    have hnn : 0 ≤ 2 * s2 * (v0 - v2) ^ 2 := by positivity
    have h2 : (1 + s2) ^ 2 ≤ (16 / 9 : ℝ) := by nlinarith [hs2_pos, hs2_le]
    have hmul : (1 + s2) ^ 2 * (v0 ^ 2 + v2 ^ 2) ≤ (16 / 9 : ℝ) * (v0 ^ 2 + v2 ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith [hid, hnn, hmul]
  have hb_ge : (1 / 16 : ℝ) * v1 ^ 2 ≤ b ^ 2 := by
    dsimp only [b]; rw [mul_pow]
    have h1 : (1 / 16 : ℝ) ≤ s1 ^ 2 := by nlinarith [hs1_ge]
    have hmul : (1 / 16 : ℝ) * v1 ^ 2 ≤ s1 ^ 2 * v1 ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg v1)
    linarith [hmul]
  have hEq : A + (a + b) ^ 2 + (a' + b) ^ 2 =
      (-v0 * 1 + v2 * s2) ^ 2 + (v0 * 1 + v1 * s1 + v2 * s2) ^ 2 +
        (-v0 * s2 + v2 * 1) ^ 2 + (v0 * s2 + v1 * s1 + v2 * 1) ^ 2 := by
    dsimp only [A, a, a', b]; ring
  linarith [hA_ge, hB_ge, ha_le, hb_ge, sq_nonneg v0, sq_nonneg v2, hEq]

/-- Bias-augmented 1D dataset `x = [(-1, 1), (0, 1), (1, 1)]` in `ℝ²` (`n = 3 > d = 2`). -/
def biasData3 : Fin 3 → Fin 2 → ℝ :=
  ![![(-1 : ℝ), 1], ![0, 1], ![1, 1]]

/-- **`n = 3 > d = 2` Non-Orthogonal `tanh` Population NTK Strict Positivity**:
even though `n = 3 > d = 2` (so the input Gram matrix `G_x` is singular, rank `2`), zero-bias
`tanh` over Rademacher weights `{±1}² / √2` satisfies `λ_min(K_∞) ≥ 1/144 > 0`. -/
theorem tanh_ntkPopGram_n3_d2_pos (v : Fin 3 → ℝ) :
    (1 / 144 : ℝ) * dotProduct v v ≤
      dotProduct v ((ntkPopGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (rademacherW 2)).mulVec v) := by
  set σ' : ℝ → ℝ := fun z => (Real.cosh z)⁻¹ ^ 2
  set s0 : ℝ := σ' 0
  set s1 : ℝ := σ' (1 / Real.sqrt 2)
  set s2 : ℝ := σ' (Real.sqrt 2)
  have hs0 : s0 = 1 := by simp [s0, σ', Real.cosh_zero]
  have hs2_pos : 0 ≤ s2 := sq_nonneg _
  have hsq2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    have : (7 / 5 : ℝ) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsq2_lt : Real.sqrt 2 < (3 / 2 : ℝ) := by
    have : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  -- Bound `s2 ∈ [1/9, 1/3]` using `Real.exp_one_lt_d9` and `Real.sum_le_exp_of_nonneg`.
  have hexp1_lt : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_sq2_lt : Real.exp (Real.sqrt 2) < 5 := by
    have h1 : Real.exp (Real.sqrt 2) ≤ Real.exp (3 / 2) := Real.exp_le_exp.mpr hsq2_lt.le
    have h3 : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he3_lt : Real.exp 3 < 25 := by
      rw [he3]
      have hp : 0 < Real.exp 1 := Real.exp_pos 1
      have hsq : Real.exp 1 ^ 2 < (2.72 : ℝ) ^ 2 := by nlinarith [hexp1_lt, hp]
      nlinarith [hexp1_lt, hp, hsq]
    nlinarith [h1, h3, he3_lt, Real.exp_pos (3 / 2), Real.exp_pos (Real.sqrt 2)]
  have hcosh_sq2_lt : Real.cosh (Real.sqrt 2) < 3 := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-Real.sqrt 2) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg 2])
    linarith
  have hs2_ge : (1 / 9 : ℝ) ≤ s2 := by
    dsimp only [s2, σ']
    have hc_pos : 0 < Real.cosh (Real.sqrt 2) := Real.cosh_pos _
    rw [inv_pow, show (1 / 9 : ℝ) = ((9 : ℝ))⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) (by nlinarith [hcosh_sq2_lt, hc_pos])
  have hexp_sq2_gt : (38 / 10 : ℝ) < Real.exp (Real.sqrt 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (Real.sqrt_nonneg 2) 4
    have hpoly : ∑ i ∈ Finset.range 4, (Real.sqrt 2) ^ i / (i.factorial : ℝ) =
        1 + Real.sqrt 2 + (Real.sqrt 2) ^ 2 / 2 + (Real.sqrt 2) ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hpoly, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsum
    have hcub : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
      calc (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hcub] at hsum
    linarith
  have hcosh_sq2_gt : (19 / 10 : ℝ) < Real.cosh (Real.sqrt 2) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-Real.sqrt 2)]
  have hs2_le : s2 ≤ (1 / 3 : ℝ) := by
    dsimp only [s2, σ']
    have hc_pos : 0 < Real.cosh (Real.sqrt 2) := Real.cosh_pos _
    rw [inv_pow, show (1 / 3 : ℝ) = ((3 : ℝ))⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by nlinarith [hcosh_sq2_gt, hc_pos])
  -- Bound `s1 ≥ 1/4`.
  have hs1_ge : (1 / 4 : ℝ) ≤ s1 := by
    dsimp only [s1, σ']
    have hinv_le1 : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      linarith [hsq2_gt]
    have hinv_nn : 0 ≤ 1 / Real.sqrt 2 := by positivity
    have hc_le : Real.cosh (1 / Real.sqrt 2) ≤ 2 := by
      have h1 : Real.exp (1 / Real.sqrt 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr hinv_le1
      have h2 : Real.exp (-(1 / Real.sqrt 2)) ≤ 1 :=
        (Real.exp_le_exp.mpr (neg_nonpos.mpr hinv_nn)).trans_eq Real.exp_zero
      rw [Real.cosh_eq]; linarith [hexp1_lt]
    have hc_pos : 0 < Real.cosh (1 / Real.sqrt 2) := Real.cosh_pos _
    rw [inv_pow, show (1 / 4 : ℝ) = ((4 : ℝ))⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) (by nlinarith [hc_le, hc_pos])
  -- Expand `vᵀ K_∞ v` explicitly over the 4 Rademacher vectors in `Fin 2 → Bool`.
  have heven : ∀ z, σ' (-z) = σ' z := fun z => by simp [σ', Real.cosh_neg]
  have hcard : Fintype.card (Fin 2 → Bool) = 4 := by decide
  rw [quad_ntkPopGram_eq_sum_sq, hcard]
  have hdot_ff : dotProduct (rademacherW 2 ![false, false]) (biasData3 0) = 0 ∧
      dotProduct (rademacherW 2 ![false, false]) (biasData3 1) = 1 / Real.sqrt 2 ∧
      dotProduct (rademacherW 2 ![false, false]) (biasData3 2) = Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    refine ⟨?_, ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_two, rademacherW, biasData3, sgnB]
    · simp [dotProduct, Fin.sum_univ_two, rademacherW, biasData3, sgnB]
    · simp [dotProduct, Fin.sum_univ_two, rademacherW, biasData3, sgnB]
      field_simp [hne]; linarith [hsq]
  have hdot_tf : dotProduct (rademacherW 2 ![true, false]) (biasData3 0) = Real.sqrt 2 ∧
      dotProduct (rademacherW 2 ![true, false]) (biasData3 1) = 1 / Real.sqrt 2 ∧
      dotProduct (rademacherW 2 ![true, false]) (biasData3 2) = 0 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    refine ⟨?_, ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_two, rademacherW, biasData3, sgnB]
      field_simp [hne]; linarith [hsq]
    · simp [dotProduct, Fin.sum_univ_two, rademacherW, biasData3, sgnB]
    · simp [dotProduct, Fin.sum_univ_two, rademacherW, biasData3, sgnB]; ring
  have hneg_w : ∀ (a b : Bool) (i : Fin 3),
      dotProduct (rademacherW 2 ![!a, !b]) (biasData3 i) =
        -dotProduct (rademacherW 2 ![a, b]) (biasData3 i) := fun a b i => by
    have hsg : ∀ c : Bool, sgnB (!c) = -sgnB c := fun c => by cases c <;> norm_num [sgnB]
    simp [dotProduct, Fin.sum_univ_two, rademacherW, hsg]; ring
  have hsum4 : ∑ ω : Fin 2 → Bool, ∑ k : Fin 2,
        (∑ i : Fin 3, v i * σ' (dotProduct (rademacherW 2 ω) (biasData3 i)) * biasData3 i k) ^ 2 =
      2 * ((-v 0 * s0 + v 2 * s2) ^ 2 + (v 0 * s0 + v 1 * s1 + v 2 * s2) ^ 2 +
           (-v 0 * s2 + v 2 * s0) ^ 2 + (v 0 * s2 + v 1 * s1 + v 2 * s0) ^ 2) := by
    let e : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun f => (f 0, f 1)
        left_inv := fun p => by ext <;> rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
    have htt : ∀ i : Fin 3,
        σ' (dotProduct (rademacherW 2 ![true, true]) (biasData3 i)) =
          σ' (dotProduct (rademacherW 2 ![false, false]) (biasData3 i)) := fun i => by
      have := hneg_w false false i; rw [show (!false) = true from rfl] at this; rw [this, heven]
    have hft : ∀ i : Fin 3,
        σ' (dotProduct (rademacherW 2 ![false, true]) (biasData3 i)) =
          σ' (dotProduct (rademacherW 2 ![true, false]) (biasData3 i)) := fun i => by
      have := hneg_w true false i
      rw [show (!true) = false from rfl, show (!false) = true from rfl] at this
      rw [this, heven]
    simp_rw [htt, hft, Fin.sum_univ_two, Fin.sum_univ_three, hdot_ff.1, hdot_ff.2.1, hdot_ff.2.2,
      hdot_tf.1, hdot_tf.2.1, hdot_tf.2.2]
    have hs0' : σ' 0 = s0 := rfl
    have hs1' : σ' (1 / Real.sqrt 2) = s1 := rfl
    have hs2' : σ' (Real.sqrt 2) = s2 := rfl
    simp_rw [hs0', hs1', hs2']
    simp [biasData3]; ring
  rw [hsum4]
  have hvv : dotProduct v v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hvv]
  have hcomb := quad3_alg_lower (v0 := v 0) (v1 := v 1) (v2 := v 2) hs0 hs2_pos hs2_le hs1_ge
  linarith [hcomb]

/-- **M35 End-to-End Witness (`n = 3 > d = 2`, non-orthogonal `tanh`, Rademacher init)**:
1. Zero-bias `tanh` on `biasData3 = [(-1,1), (0,1), (1,1)]` (`rank(G_x) = 2 < 3 = n`) achieves
   explicit population NTK lower bound `λ_min(K_∞) ≥ 1/144 > 0`;
2. Plugging directly into `ntk_rademacher_init_global_exp_conv_explicit_N` with
   `η = 1/6, δ = 1/10, y = (1, -1, 1)` yields probability `≥ 9/10` global exponential convergence
   `‖r(k)‖₂ ≤ (1 - 1/6912)^k rBound`, `O(1/√N)` uniform-in-`k` weight freezing, and permanent
   `λ_min(K(W_k)) ≥ 1/576` for ALL `k : ℕ` and ALL sufficiently wide `N` — zero assumed loss or
   spectral hypotheses!;
3. Sharp contrast: orthogonal data `[(1,0), (0,1)]` has deterministic `λ_min(K(W)) ≥ 1/16`
   for all `N, W` with `‖W_j‖₂ ≤ 1`, whereas antipodal data `[(-1,1), (1,-1)]` has
   `λ_min(K(W)) = λ_min(K_∞) = 0` for all `N, W`. -/
theorem m35_random_init_ntk_witness :
    (∀ v : Fin 3 → ℝ,
      (1 / 144 : ℝ) * dotProduct v v ≤
        dotProduct v ((ntkPopGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (rademacherW 2)).mulVec v)) ∧
    (∀ (N : ℕ), 0 < N →
      let y : Fin 3 → ℝ := ![1, -1, 1]
      let t := Real.sqrt (8 * Real.log 120)
      let rBound := vecNorm y + Real.sqrt 3 * t
      let Dmax := 8 * Real.sqrt 2 * Real.sqrt 3 * rBound / ((1 / 144 : ℝ) * Real.sqrt N)
      ((32 * 9 * 1 * 4 / ((1 / 144 : ℝ) ^ 2)) * Real.log 360 ≤ (N : ℝ)) →
      (4096 * 27 * 1 * 4 * 16 * rBound ^ 2 / ((1 / 144 : ℝ) ^ 4) ≤ (N : ℝ)) →
      let Good := Finset.univ.filter (fun s : Fin N → NeuronInit (Fin 2 → Bool) =>
        let W : ℕ → Fin N → Fin 2 → ℝ :=
          fun k => (ntkStep (1 / 6) (initA s) Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2)
            biasData3 y)^[k] (initW (rademacherW 2) s)
        vecNorm (ntkRes (initA s) Real.tanh biasData3 y (initW (rademacherW 2) s)) ≤ rBound ∧
        (∀ v : Fin 3 → ℝ, (1 / 288 : ℝ) * dotProduct v v ≤
          dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3
            (initW (rademacherW 2) s)).mulVec v)) ∧
        (∀ k : ℕ,
          vecNorm (ntkRes (initA s) Real.tanh biasData3 y (W k)) ≤
            (1 - (1 / 6912 : ℝ)) ^ k * rBound ∧
          (∀ j : Fin N, vecNorm (W k j - initW (rademacherW 2) s j) ≤ Dmax) ∧
          (∀ v : Fin 3 → ℝ, (1 / 576 : ℝ) * dotProduct v v ≤
            dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (W k)).mulVec v))))
      (9 / 10 : ℝ) ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit (Fin 2 → Bool)) : ℝ) ^ N ∧
        Good.Nonempty) ∧
    (∀ (N : ℕ) (hN : 0 < N) (W : Fin N → Fin 2 → ℝ), (∀ j, vecNorm (W j) ≤ 1) →
      let xOrth : Fin 2 → Fin 2 → ℝ := ![![(1 : ℝ), 0], ![0, 1]]
      ∀ v : Fin 2 → ℝ, (1 / 16 : ℝ) * dotProduct v v ≤
        dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) xOrth W).mulVec v)) ∧
    (∀ (N : ℕ) (W : Fin N → Fin 2 → ℝ),
      let xAnt : Fin 2 → Fin 2 → ℝ := ![![(-1 : ℝ), 1], ![1, -1]]
      let v : Fin 2 → ℝ := Pi.single 0 1 + Pi.single 1 1
      dotProduct v v = 2 ∧
      dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) xAnt W).mulVec v) = 0 ∧
      dotProduct v ((ntkPopGram (fun z => (Real.cosh z)⁻¹ ^ 2) xAnt (rademacherW 2)).mulVec v) = 0) := by
  refine ⟨tanh_ntkPopGram_n3_d2_pos, ?_, ?_, ?_⟩
  · intro N hN y t rBound Dmax hNK hNW
    obtain ⟨hd, htanh_bd, hsech_bd, hlip⟩ := tanh_smooth_bounds
    have hx : ∀ i : Fin 3, vecNorm (biasData3 i) ≤ Real.sqrt 2 := fun i => by
      have hsq : vecNormSq (biasData3 i) ≤ 2 := by
        fin_cases i <;> simp [vecNormSq, Fin.sum_univ_two, biasData3] <;> norm_num
      unfold vecNorm
      exact Real.sqrt_le_sqrt hsq
    have hη_ub : (1 / 6 : ℝ) * ((3 : ℝ) * 1 ^ 2 * (Real.sqrt 2) ^ 2) ≤ 1 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hNK' : (32 * (3 : ℝ) ^ 2 * 1 ^ 4 * (Real.sqrt 2) ^ 4 / (1 / 144 : ℝ) ^ 2) *
        Real.log (4 * (3 : ℝ) ^ 2 / (1 / 10 : ℝ)) ≤ (N : ℝ) := by
      have h4 : (Real.sqrt 2) ^ 4 = 4 := by
        calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
          _ = 4 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [h4]
      refine (le_of_eq ?_).trans hNK
      norm_num
    have hNW' : (let t' := (1 : ℝ) * Real.sqrt (8 * Real.log (4 * (3 : ℝ) / (1 / 10 : ℝ)))
        let rB' := vecNorm y + Real.sqrt 3 * t'
        4096 * (3 : ℝ) ^ 3 * 1 ^ 4 * 2 ^ 2 * (Real.sqrt 2) ^ 8 * rB' ^ 2 /
          (1 / 144 : ℝ) ^ 4 ≤ (N : ℝ)) := by
      have h8 : (Real.sqrt 2) ^ 8 = 16 := by
        calc (Real.sqrt 2) ^ 8 = ((Real.sqrt 2) ^ 2) ^ 4 := by ring
          _ = 16 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      dsimp only
      rw [h8, one_mul, show 4 * (3 : ℝ) / (1 / 10 : ℝ) = 120 by norm_num]
      have hrb : vecNorm y + Real.sqrt 3 * Real.sqrt (8 * Real.log 120) = rBound := rfl
      rw [hrb]
      refine (le_of_eq ?_).trans hNW
      norm_num
    have hres := ntk_rademacher_init_global_exp_conv_explicit_N (N := N) (n := 3) (d := 2)
      hN (by norm_num) (by norm_num) (L₁ := 1) (L₂ := 2) (R := Real.sqrt 2) (Bσ := 1)
      (lamInf := 1 / 144) (η := 1 / 6) (δ := 1 / 10)
      (by norm_num) (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hd hsech_bd hlip (fun z _ => htanh_bd z) biasData3 hx y tanh_ntkPopGram_n3_d2_pos
      hη_ub hNK' hNW'
    have hρ : 1 - (1 / 6 : ℝ) * (1 / 144 : ℝ) / 8 = 1 - 1 / 6912 := by norm_num
    have hlog120 : 4 * ((3 : ℕ) : ℝ) / (1 / 10 : ℝ) = 120 := by norm_num
    have hrb_eq : vecNorm y + Real.sqrt ((3 : ℕ) : ℝ) *
        ((1 : ℝ) * Real.sqrt (8 * Real.log (4 * ((3 : ℕ) : ℝ) / (1 / 10 : ℝ)))) = rBound := by
      dsimp only [rBound, t]; rw [hlog120, one_mul]; norm_num
    have hDmax_eq : 8 * (1 : ℝ) * Real.sqrt 2 * Real.sqrt ((3 : ℕ) : ℝ) * rBound /
        ((1 / 144 : ℝ) * Real.sqrt N) = Dmax := by
      dsimp only [Dmax]; rw [mul_one]; norm_num
    have h288 : (1 / 144 : ℝ) / 2 = 1 / 288 := by norm_num
    have h576 : (1 / 144 : ℝ) / 4 = 1 / 576 := by norm_num
    dsimp only at hres
    simp_rw [hrb_eq, hDmax_eq, hρ, h288, h576] at hres
    have hsub : Finset.univ.filter (fun s : Fin N → NeuronInit (Fin 2 → Bool) =>
        let W : ℕ → Fin N → Fin 2 → ℝ :=
          fun k => (ntkStep (1 / 6) (initA s) Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2)
            biasData3 y)^[k] (initW (rademacherW 2) s)
        vecNorm (ntkRes (initA s) Real.tanh biasData3 y (initW (rademacherW 2) s)) ≤ rBound ∧
        (∀ v : Fin 3 → ℝ, (1 / 288 : ℝ) * dotProduct v v ≤
          dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3
            (initW (rademacherW 2) s)).mulVec v)) ∧
        (∀ k : ℕ,
          vecNorm (ntkRes (initA s) Real.tanh biasData3 y (W k)) ≤
            (1 - (1 / 6912 : ℝ)) ^ k * rBound ∧
          (∀ j : Fin N, vecNorm (W k j - initW (rademacherW 2) s j) ≤ Dmax) ∧
          (∀ v : Fin 3 → ℝ,
            |dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (W k) -
              ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3
                (initW (rademacherW 2) s)).mulVec v)| ≤
              (1 / 576 : ℝ) * dotProduct v v) ∧
          (∀ v : Fin 3 → ℝ, (1 / 576 : ℝ) * dotProduct v v ≤
            dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (W k)).mulVec v)))) ⊆
      Finset.univ.filter (fun s : Fin N → NeuronInit (Fin 2 → Bool) =>
        let W : ℕ → Fin N → Fin 2 → ℝ :=
          fun k => (ntkStep (1 / 6) (initA s) Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2)
            biasData3 y)^[k] (initW (rademacherW 2) s)
        vecNorm (ntkRes (initA s) Real.tanh biasData3 y (initW (rademacherW 2) s)) ≤ rBound ∧
        (∀ v : Fin 3 → ℝ, (1 / 288 : ℝ) * dotProduct v v ≤
          dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3
            (initW (rademacherW 2) s)).mulVec v)) ∧
        (∀ k : ℕ,
          vecNorm (ntkRes (initA s) Real.tanh biasData3 y (W k)) ≤
            (1 - (1 / 6912 : ℝ)) ^ k * rBound ∧
          (∀ j : Fin N, vecNorm (W k j - initW (rademacherW 2) s j) ≤ Dmax) ∧
          (∀ v : Fin 3 → ℝ, (1 / 576 : ℝ) * dotProduct v v ≤
            dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (W k)).mulVec v)))) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨hs.1, hs.2.1, fun k => ⟨(hs.2.2 k).1, (hs.2.2 k).2.1, (hs.2.2 k).2.2.2⟩⟩
    have hcard_le : _ ≤ _ := Finset.card_le_card hsub
    have hprob := hres.1.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity))
    have h9 : (1 - (1 / 10 : ℝ)) = 9 / 10 := by norm_num
    rw [h9] at hprob
    exact ⟨hprob, hres.2.mono hsub⟩
  · intro N hN W hW xOrth v
    have horth : ∀ i i' : Fin 2, i ≠ i' → dotProduct (xOrth i) (xOrth i') = 0 := fun i i' hne => by
      fin_cases i <;> fin_cases i' <;> simp_all [dotProduct, Fin.sum_univ_two, xOrth]
    have hnorm1 : ∀ i : Fin 2, vecNorm (xOrth i) = 1 := fun i => by
      unfold vecNorm vecNormSq
      fin_cases i <;> simp [Fin.sum_univ_two, xOrth]
    have hσ'_lo : ∀ z : ℝ, |z| ≤ 1 → (1 / 4 : ℝ) ≤ |(Real.cosh z)⁻¹ ^ 2| := fun z hz => by
      rw [abs_of_nonneg (sq_nonneg _), inv_pow, show (1 / 4 : ℝ) = ((4 : ℝ))⁻¹ by norm_num]
      have h1 : Real.exp |z| ≤ Real.exp 1 := Real.exp_le_exp.mpr hz
      have h2 : Real.exp (-|z|) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [abs_nonneg z])
      have hexp : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hc_le : Real.cosh z ≤ 2 := by
        rw [← Real.cosh_abs, Real.cosh_eq]; linarith
      exact inv_anti₀ (by positivity) (by nlinarith [hc_le, Real.cosh_pos z])
    have h := ntkGram_orthogonal_det_lambda_min hN (R := 1) (rMin := 1) (cMin := 1 / 4)
      (by norm_num) (by norm_num) xOrth horth (fun i => (hnorm1 i).ge) (fun i => (hnorm1 i).le)
      hσ'_lo W hW v
    have hc : (1 / 4 : ℝ) ^ 2 * 1 ^ 2 = 1 / 16 := by norm_num
    rwa [hc] at h
  · intro N W xAnt v
    have heven : ∀ z : ℝ, (Real.cosh (-z))⁻¹ ^ 2 = (Real.cosh z)⁻¹ ^ 2 :=
      fun z => by rw [Real.cosh_neg]
    have hant : xAnt 1 = -xAnt 0 := by ext k; fin_cases k <;> simp [xAnt]
    have h1 := ntkGram_antipodal_singular (σ' := fun z => (Real.cosh z)⁻¹ ^ 2)
      heven xAnt (by decide : (0 : Fin 2) ≠ 1) hant W
    have h2 := ntkPopGram_antipodal_singular (σ' := fun z => (Real.cosh z)⁻¹ ^ 2)
      heven xAnt (by decide : (0 : Fin 2) ≠ 1) hant (rademacherW 2)
    exact ⟨h1.1, h1.2, h2.2⟩

end TheoryLab.NNSubRiemannian.M35RandomInitNTK
