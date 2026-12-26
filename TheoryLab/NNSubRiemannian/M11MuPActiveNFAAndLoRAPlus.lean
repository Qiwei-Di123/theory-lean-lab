import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A10LoRArsLoRAAndDoRA
import TheoryLab.NNSubRiemannian.O10AdamBiasL2AndSAM

/-!
# M11 (`M01 × M02 × M05 × A10` | Deepens `M-1`, `M-2`, `M-3`):
# `μP` vs. `NTK` vs. `SP` `abc`-Parametrization Law, Active-Cone `NFA`/`AGOP` Loewner Dominance & `LoRA+` Asymmetric LR Scaling

Synthesizes `M01`, `M02`, `M05`, and `A10` into three clean width-scaling & representation theorems:

1. **Yang–Hu (2021) `abc`-Parametrization Law (`mup_abc_classification`, `mup_vs_ntk_vs_sp_limits`)**:
   - Models width-`n` scaling exponents `ABCParams = (a, b_v, c_v, c_w)` for `f(x) = n^{-a} ∑_{k<n} v_k σ(w_kᵀ x)`:
     `initExp = 1/2 - a - b_v`, `readoutExp = 1 - a - c_v`, `featExp = -c_w`.
   - Proves the exact stability + feature-learning characterization:
     `initExp = 0 ∧ readoutExp = 0 ∧ featExp = 0 ↔ b_v = 1/2 - a ∧ c_v = 1 - a ∧ c_w = 0`,
     forcing the universal `μP` readout ratio **`c_v - b_v = 1/2`** for every `a ∈ ℝ`!
   - Strictly separates `μP = (1/2, 0, 1/2, 0)` (`(1, 1, 1)`), `NTK = (1/2, 0, 1/2, 1/2)`
     (`(1, 1, n^{-1/2}) →` feature freezes to `0`!), and `SP = (0, 1/2, 1/2, 1/2)`
     (`(1, n^{1/2}, n^{-1/2}) →` readout blows up to `+∞`!).

2. **Active-Cone ReLU `NFA` (`AGOP = c W₁ᵀ W₁`) & Loewner PSD Dominance (`activeCone_nfa_and_loewner_dominance`)**:
   - For arbitrary rectangular `W₁ ∈ ℝ^{m×d}`, `W₂ ∈ ℝ^{k×m}`, and any ReLU mask `s : Fin m → ℝ`
     with `|s_i| ≤ 1`, sets `J_f = W₂ * diag(s) * W₁`, `AGOP = J_fᵀ * J_f`, `NFM = W₁ᵀ * W₁`.
   - Proves exact active-cone `NFA` identity `s ≡ 1 ∧ W₂ᵀ W₂ = c • I_m → AGOP = c • NFM`.
   - Proves universal Loewner PSD dominance `0 ≤ vᵀ AGOP v ≤ L₂ * vᵀ NFM v` for ANY mask `|s_i| ≤ 1`
     whenever `∀ u, ‖W₂ u‖₂² ≤ L₂ ‖u‖₂²`!

3. **`LoRA+` (Hayou et al. 2024) Asymmetric Width-`n` Learning-Rate Scaling (`loraplus_asymmetric_lr_ratio`)**:
   - On `A10.loraTangent` with normalized aligned `A` (`(A x)_k = σ_A`), unit-scale `B` (`B_{jk} = σ_B`),
     and `x = 1_n`, proves exact `B`-branch step `r · η_B · σ_A` and `A`-branch step `r · σ_B · n · η_A`.
   - Balancing both branches at `Θ(1)` forces **`η_B = (r σ_A)⁻¹`**, **`η_A = (r σ_B n)⁻¹`**, and
     the exact rank-independent ratio **`η_B / η_A = (σ_B / σ_A) * n`**!

4. **Concrete Quantitative Witnesses (`mup_nfa_loraplus_m11_witness`)**:
   - `n ∈ {1, 16, 100}` `μP` / `NTK` / `SP` exact evaluations;
   - `m = 2, d = 2` active-cone `NFA` equality (`s = (1, 1)`) vs. partial-mask drop (`s = (1, 0)`);
   - `LoRA+` (`r = 4, σ_A = σ_B = 1, n = 1024`): `η_B = 1/4, η_A = 1/4096, η_B / η_A = 1024`!
-/

open scoped BigOperators Matrix
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Yang–Hu (2021) `abc`-Parametrization Law (`M01`) -/

section MuPABC

/-- Scaling exponents `(a, b_v, c_v, c_w)` of a width-`n` 2-layer network
`f(x) = n^{-a} ∑_{k<n} v_k σ(w_kᵀ x)` with init `|v_k| ~ n^{-b_v}`, updates `|Δv_k| ~ n^{-c_v}, |Δw_k| ~ n^{-c_w}`. -/
structure ABCParams where
  a : ℝ
  b_v : ℝ
  c_v : ℝ
  c_w : ℝ

/-- CLT initialization output exponent `1/2 - a - b_v`. -/
noncomputable def ABCParams.initExp (p : ABCParams) : ℝ := 1 / 2 - p.a - p.b_v

/-- Aligned readout update exponent `1 - a - c_v`. -/
def ABCParams.readoutExp (p : ABCParams) : ℝ := 1 - p.a - p.c_v

/-- Hidden feature update exponent `-c_w`. -/
def ABCParams.featExp (p : ABCParams) : ℝ := -p.c_w

/-- Canonical `μP` (`a = 1/2, b_v = 0, c_v = 1/2, c_w = 0`). -/
noncomputable def muPParams : ABCParams := ⟨1 / 2, 0, 1 / 2, 0⟩

/-- Canonical `NTK` (`a = 1/2, b_v = 0, c_v = 1/2, c_w = 1/2`). -/
noncomputable def ntkParams : ABCParams := ⟨1 / 2, 0, 1 / 2, 1 / 2⟩

/-- Canonical Standard Parametrization `SP` (`a = 0, b_v = 1/2, c_v = 1/2, c_w = 1/2`). -/
noncomputable def spParams : ABCParams := ⟨0, 1 / 2, 1 / 2, 1 / 2⟩

/-- **M11 Theorem 1a (Exact `μP` Characterization & Universal `c_v - b_v = 1/2` Law)**:
A parametrization stays `Θ(1)` at initialization, under readout updates, AND under hidden feature
updates simultaneously **if and only if** `b_v = 1/2 - a`, `c_v = 1 - a`, and `c_w = 0` —
universally forcing the readout update-to-init gap `c_v - b_v = 1/2`! -/
theorem mup_abc_classification (p : ABCParams) :
    (p.initExp = 0 ∧ p.readoutExp = 0 ∧ p.featExp = 0) ↔
      (p.b_v = 1 / 2 - p.a ∧ p.c_v = 1 - p.a ∧ p.c_w = 0 ∧ p.c_v - p.b_v = 1 / 2) := by
  unfold ABCParams.initExp ABCParams.readoutExp ABCParams.featExp
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, _⟩; exact ⟨by linarith, by linarith, by linarith⟩

/-- **M11 Theorem 1b (Strict `μP` vs. `NTK` vs. `SP` Width-`n` Asymptotic Trichotomy)**:
For all widths `n ≥ 1`:
1. **`μP`**: `(n^{initExp}, n^{readoutExp}, n^{featExp}) = (1, 1, 1)` identically;
2. **`NTK`**: `(1, 1, (√n)⁻¹)`, with hidden feature update `→ 0` as `n → ∞` (kernel freezes!);
3. **`SP`**: `(1, √n, (√n)⁻¹)`, with readout update `→ +∞` (explodes!) and feature update `→ 0`! -/
theorem mup_vs_ntk_vs_sp_limits :
    (∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) ^ muPParams.initExp = 1 ∧ (n : ℝ) ^ muPParams.readoutExp = 1 ∧
        (n : ℝ) ^ muPParams.featExp = 1) ∧
      ((n : ℝ) ^ ntkParams.initExp = 1 ∧ (n : ℝ) ^ ntkParams.readoutExp = 1 ∧
        (n : ℝ) ^ ntkParams.featExp = (Real.sqrt (n : ℝ))⁻¹) ∧
      ((n : ℝ) ^ spParams.initExp = 1 ∧ (n : ℝ) ^ spParams.readoutExp = Real.sqrt (n : ℝ) ∧
        (n : ℝ) ^ spParams.featExp = (Real.sqrt (n : ℝ))⁻¹)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ ntkParams.featExp) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ spParams.readoutExp) atTop atTop := by
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M => by
      refine ⟨Nat.ceil (max 0 M ^ 2), fun n hn => ?_⟩
      have hsq : max 0 M ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (le_max_left 0 M)] at hrt
      exact le_trans (le_max_right 0 M) hrt
  have hp : ∀ (n : ℕ), 1 ≤ n →
      (n : ℝ) ^ ((1 / 2 : ℝ)) = Real.sqrt (n : ℝ) ∧
      (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := fun n hn => by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : (n : ℝ) ^ ((1 / 2 : ℝ)) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
    exact ⟨h1, by rw [Real.rpow_neg hnn, h1]⟩
  refine ⟨fun n hn => ?_, ?_, ?_⟩
  · have h := hp n hn
    unfold ABCParams.initExp ABCParams.readoutExp ABCParams.featExp muPParams ntkParams spParams
    norm_num [h.1, h.2]
  · have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_top
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have h := (hp n hn).2
    unfold ABCParams.featExp ntkParams; norm_num at h ⊢; exact h.symm
  · refine hsqrt_top.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have h := (hp n hn).1
    unfold ABCParams.readoutExp spParams; norm_num at h ⊢; exact h.symm

end MuPABC

/-! ### 2. Active-Cone ReLU `NFA` (`AGOP = c W₁ᵀ W₁`) & Loewner PSD Dominance (`M02 × M05`) -/

section ActiveConeNFA

/-- Local Jacobian `J_f = W₂ * diag(s) * W₁` of a 2-layer masked/ReLU network on a linear region. -/
def activeJac {k m d : ℕ} (W₂ : Matrix (Fin k) (Fin m) ℝ)
    (s : Fin m → ℝ) (W₁ : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin k) (Fin d) ℝ :=
  W₂ * (Matrix.diagonal s * W₁)

/-- Average Gradient Outer Product (`AGOP`) matrix `Jᵀ * J`. -/
def agopMat {k d : ℕ} (J : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Jᵀ * J

/-- Neural Feature Matrix (`NFM`) `W₁ᵀ * W₁`. -/
def nfmMat {m d : ℕ} (W₁ : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  W₁ᵀ * W₁

/-- **M11 Theorem 2 (Exact Active-Cone `NFA` Identity & Universal Loewner PSD Dominance)**:
For arbitrary rectangular `W₁ ∈ ℝ^{m×d}`, `W₂ ∈ ℝ^{k×m}`:
1. **Exact `NFA`**: when all neurons are active (`∀ i, s i = 1`) and `W₂ᵀ * W₂ = c • I_m`,
   `agopMat (activeJac W₂ s W₁) = c • nfmMat W₁` identically;
2. **Universal Loewner PSD Dominance**: for ANY mask `s` with `∀ i, |s i| ≤ 1` and any `L₂ ≥ 0`
   satisfying `∀ u, vecL2Sq (W₂.mulVec u) ≤ L₂ * vecL2Sq u`, every `v : Fin d → ℝ` obeys
   `0 ≤ vᵀ (AGOP v) ≤ L₂ * vᵀ (NFM v)`! -/
theorem activeCone_nfa_and_loewner_dominance {k m d : ℕ}
    (W₂ : Matrix (Fin k) (Fin m) ℝ) (s : Fin m → ℝ) (W₁ : Matrix (Fin m) (Fin d) ℝ) :
    (∀ c : ℝ, (∀ i, s i = 1) → W₂ᵀ * W₂ = c • (1 : Matrix (Fin m) (Fin m) ℝ) →
      agopMat (activeJac W₂ s W₁) = c • nfmMat W₁) ∧
    (∀ L₂ : ℝ, 0 ≤ L₂ → (∀ i, |s i| ≤ 1) →
      (∀ u : Fin m → ℝ, vecL2Sq (W₂.mulVec u) ≤ L₂ * vecL2Sq u) →
      ∀ v : Fin d → ℝ,
        0 ≤ vecDot v ((agopMat (activeJac W₂ s W₁)).mulVec v) ∧
        vecDot v ((agopMat (activeJac W₂ s W₁)).mulVec v) ≤
          L₂ * vecDot v ((nfmMat W₁).mulVec v)) := by
  have hquad_eq : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ),
      vecDot v ((Mᵀ * M).mulVec v) = vecL2Sq (M.mulVec v) := by
    intro p q M v
    unfold vecDot vecL2Sq
    have h1 : (Mᵀ * M).mulVec v = Mᵀ.mulVec (M.mulVec v) := Matrix.mulVec_mulVec v Mᵀ M |>.symm
    rw [h1]
    change dotProduct v (Mᵀ.mulVec (M.mulVec v)) = ∑ i : Fin p, (M.mulVec v i) ^ 2
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  refine ⟨?_, ?_⟩
  · intro c hs hW2
    have hdiag : Matrix.diagonal s = (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j; simp [Matrix.diagonal, Matrix.one_apply, hs]
    unfold agopMat activeJac nfmMat
    rw [hdiag, Matrix.one_mul, Matrix.transpose_mul]
    calc (W₁ᵀ * W₂ᵀ) * (W₂ * W₁)
        = W₁ᵀ * (W₂ᵀ * W₂) * W₁ := by simp [Matrix.mul_assoc]
      _ = W₁ᵀ * (c • (1 : Matrix (Fin m) (Fin m) ℝ)) * W₁ := by rw [hW2]
      _ = c • (W₁ᵀ * W₁) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  · intro L₂ hL₂ hs hW2 v
    rw [agopMat, hquad_eq, nfmMat, hquad_eq]
    have hnn : 0 ≤ vecL2Sq ((activeJac W₂ s W₁).mulVec v) :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hmul : (activeJac W₂ s W₁).mulVec v =
        W₂.mulVec ((Matrix.diagonal s).mulVec (W₁.mulVec v)) := by
      unfold activeJac
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hmask : vecL2Sq ((Matrix.diagonal s).mulVec (W₁.mulVec v)) ≤ vecL2Sq (W₁.mulVec v) := by
      unfold vecL2Sq
      refine Finset.sum_le_sum fun i _ => ?_
      have he : (Matrix.diagonal s).mulVec (W₁.mulVec v) i = s i * W₁.mulVec v i := by
        simp [Matrix.mulVec_diagonal]
      rw [he, mul_pow]
      have hs_sq : (s i) ^ 2 ≤ 1 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hs i) 2
        rwa [sq_abs, one_pow] at h
      exact mul_le_of_le_one_left (sq_nonneg _) hs_sq
    refine ⟨hnn, ?_⟩
    rw [hmul]
    exact le_trans (hW2 _) (mul_le_mul_of_nonneg_left hmask hL₂)

end ActiveConeNFA

/-! ### 3. `LoRA+` (Hayou et al. 2024) Asymmetric Width-`n` Learning-Rate Scaling (`A10 × M01`) -/

section LoRAPlus

/-- **M11 Theorem 3 (`LoRA+` Exact Rank-Independent Asymmetric LR Scaling `η_B / η_A = (σ_B / σ_A) n`)**:
Reusing `A10.loraTangent` on `B ∈ ℝ^{n×r}, A ∈ ℝ^{r×n}` with normalized aligned `A` (`∑_j A_{kj} x_j = σ_A`),
uniform `B` (`B_{jk} = σ_B`), `dB_{jk} = η_B`, `dA_{kj} = η_A`, and `x = 1_n`:
1. Exact `B`-branch output entry `(dB * A).mulVec 1_n j = r * η_B * σ_A`;
2. Exact `A`-branch output entry `(B * dA).mulVec 1_n j = r * σ_B * n * η_A`;
3. Requiring BOTH branches to equal `1` (`Θ(1)` feature learning simultaneously!) forces
   `η_B = (r * σ_A)⁻¹`, `η_A = (r * σ_B * n)⁻¹`, and the exact **rank-independent** ratio
   **`η_B / η_A = (σ_B / σ_A) * n`**! -/
theorem loraplus_asymmetric_lr_ratio {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {σA σB ηB ηA : ℝ} (hσA : 0 < σA) (hσB : 0 < σB)
    (B : Matrix (Fin n) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ)
    (hB : ∀ j k, B j k = σB)
    (hA_row : ∀ k : Fin r, ∑ i : Fin n, A k i = σA)
    (j : Fin n) :
    let dB : Matrix (Fin n) (Fin r) ℝ := fun _ _ => ηB
    let dA : Matrix (Fin r) (Fin n) ℝ := fun _ _ => ηA
    let x : Fin n → ℝ := fun _ => 1
    ((dB * A).mulVec x) j = (r : ℝ) * ηB * σA ∧
    ((B * dA).mulVec x) j = (r : ℝ) * σB * (n : ℝ) * ηA ∧
    ((r : ℝ) * ηB * σA = 1 → (r : ℝ) * σB * (n : ℝ) * ηA = 1 →
      ηB = ((r : ℝ) * σA)⁻¹ ∧ ηA = ((r : ℝ) * σB * (n : ℝ))⁻¹ ∧
      ηB / ηA = (σB / σA) * (n : ℝ)) := by
  intro dB dA x
  have h1 : ((dB * A).mulVec x) j = (r : ℝ) * ηB * σA := by
    rw [← Matrix.mulVec_mulVec]
    have hAx : ∀ k : Fin r, A.mulVec x k = σA := fun k => by
      simp [Matrix.mulVec, dotProduct, x, hA_row k]
    change ∑ k : Fin r, dB j k * A.mulVec x k = (r : ℝ) * ηB * σA
    simp_rw [hAx]
    simp [dB]; ring
  have h2 : ((B * dA).mulVec x) j = (r : ℝ) * σB * (n : ℝ) * ηA := by
    rw [← Matrix.mulVec_mulVec]
    have hdAx : ∀ k : Fin r, dA.mulVec x k = (n : ℝ) * ηA := fun k => by
      simp [Matrix.mulVec, dotProduct, dA, x]
    change ∑ k : Fin r, B j k * dA.mulVec x k = (r : ℝ) * σB * (n : ℝ) * ηA
    simp_rw [hB, hdAx]
    simp; ring
  refine ⟨h1, h2, fun hB1 hA1 => ?_⟩
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hηB : ηB = ((r : ℝ) * σA)⁻¹ := by
    field_simp [hr_ne, hσA.ne']; linarith
  have hηA : ηA = ((r : ℝ) * σB * (n : ℝ))⁻¹ := by
    field_simp [hr_ne, hσB.ne', hn_ne]; linarith
  refine ⟨hηB, hηA, ?_⟩
  rw [hηB, hηA]; field_simp [hr_ne, hσA.ne', hσB.ne', hn_ne]

end LoRAPlus

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **M11 Concrete Witnesses**:
1. **`n ∈ {1, 16, 100}` `μP` vs. `NTK` vs. `SP`**: `μP = (1, 1, 1)`, `NTK = (1, 1, 1/√n)`,
   `SP = (1, √n, 1/√n)` (at `n = 100`: `NTK` feature shrinks `10×`, `SP` readout explodes `10×`!);
2. **`m = 2, d = 2` Active-Cone `NFA` vs. Partial ReLU Mask** (`W₁ = I₂, W₂ = 2 I₂`):
   all-active `s = (1, 1)` gives exact `AGOP = 4 • I₂`, while partial mask `s = (1, 0)` drops
   mode `1` strictly from `4` down to `0` (`0 ≤ 0 < 4`);
3. **`LoRA+` (`r = 4, σ_A = σ_B = 1, n = 1024`)**: `η_B = 1/4, η_A = 1/4096, η_B / η_A = 1024`! -/
theorem mup_nfa_loraplus_m11_witness :
    (((100 : ℝ) ^ muPParams.initExp = 1 ∧ (100 : ℝ) ^ muPParams.readoutExp = 1 ∧
        (100 : ℝ) ^ muPParams.featExp = 1) ∧
     ((100 : ℝ) ^ ntkParams.featExp = 1 / 10) ∧
     ((100 : ℝ) ^ spParams.readoutExp = 10)) ∧
    (let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
     let W₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
     let s_on : Fin 2 → ℝ := fun _ => 1
     let s_part : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 0
     let e1 : Fin 2 → ℝ := fun i => match i with | 0 => 0 | 1 => 1
     agopMat (activeJac W₂ s_on W₁) = (4 : ℝ) • nfmMat W₁ ∧
     vecDot e1 ((agopMat (activeJac W₂ s_part W₁)).mulVec e1) = 0 ∧
     0 < 4 * vecDot e1 ((nfmMat W₁).mulVec e1)) ∧
    (let B : Matrix (Fin 1024) (Fin 4) ℝ := fun _ _ => 1
     let A : Matrix (Fin 4) (Fin 1024) ℝ := fun _ _ => 1 / 1024
     let dB : Matrix (Fin 1024) (Fin 4) ℝ := fun _ _ => 1 / 4
     let dA : Matrix (Fin 4) (Fin 1024) ℝ := fun _ _ => 1 / 4096
     let x : Fin 1024 → ℝ := fun _ => 1
     ((1 / 4 : ℝ) / (1 / 4096 : ℝ) = 1024) ∧
     (∀ j : Fin 1024,
       ((dB * A).mulVec x) j = 1 ∧
       ((B * dA).mulVec x) j = 1)) := by
  have hm := mup_vs_ntk_vs_sp_limits.1 100 (by norm_num)
  have hsqrt100 : Real.sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa using hm.1
  · simpa [hsqrt100] using hm.2.1.2.2
  · simpa [hsqrt100] using hm.2.2.2.1
  · dsimp only
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let s_on : Fin 2 → ℝ := fun _ => 1
    let s_part : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 0
    let e1 : Fin 2 → ℝ := fun i => match i with | 0 => 0 | 1 => 1
    have hW2 : W₂ᵀ * W₂ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [W₂, smul_smul]; norm_num
    have hnfa := (activeCone_nfa_and_loewner_dominance W₂ s_on W₁).1 4 (fun _ => rfl) hW2
    have hpart : vecDot e1 ((agopMat (activeJac W₂ s_part W₁)).mulVec e1) = 0 := by
      unfold vecDot agopMat activeJac
      simp [W₁, W₂, s_part, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hfull : 4 * vecDot e1 ((nfmMat W₁).mulVec e1) = 4 := by
      unfold vecDot nfmMat
      simp [W₁, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ⟨hnfa, hpart, by linarith⟩
  · dsimp only
    let B : Matrix (Fin 1024) (Fin 4) ℝ := fun _ _ => 1
    let A : Matrix (Fin 4) (Fin 1024) ℝ := fun _ _ => 1 / 1024
    refine ⟨by norm_num, fun j => ?_⟩
    have hl := loraplus_asymmetric_lr_ratio (n := 1024) (r := 4)
      (σA := 1) (σB := 1) (ηB := 1 / 4) (ηA := 1 / 4096)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) B A
      (fun _ _ => rfl) (fun _ => by simp [A]) j
    have h1 := hl.1
    have h2 := hl.2.1
    rw [show (4 : ℕ) * (1 / 4 : ℝ) * 1 = 1 by norm_num] at h1
    rw [show (4 : ℕ) * (1 : ℝ) * (1024 : ℕ) * (1 / 4096 : ℝ) = 1 by norm_num] at h2
    exact ⟨h1, h2⟩

end TheoryLab.NNSubRiemannian
