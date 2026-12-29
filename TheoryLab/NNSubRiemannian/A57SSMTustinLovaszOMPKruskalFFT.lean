import Mathlib
import TheoryLab.NNSubRiemannian.A54HodgeSchurCurvatureAndKalman
import TheoryLab.NNSubRiemannian.A47ExpanderMixingAlonBoppanaAndResistance
import TheoryLab.NNSubRiemannian.A44SuperpositionSAERecoveryAndLEACE
import TheoryLab.NNSubRiemannian.A49HarmonicCirculantAliasingAndHaar

/-!
# A57 (`A-21` | NEW Level-2 Frontier — Opening Tier-21 Pillar `A`, 252nd Lean File!)

S4/Mamba Bilinear–Tustin Discretization, Jury Stability, Discrete Lyapunov/`H₂` & Hankel Balanced
Truncation (`A57 × A54`), Lovász `ϑ(G)` Sandwich & Exact Shannon Capacity `Θ(C₅) = √5`
(`A57 × A47`), Tropp OMP Exact Recovery Condition + Coherence Bridge & Khatri–Rao / Kruskal Rank
Uniqueness (`A57 × A44`), and Fast Walsh–Hadamard / Cooley–Tukey Radix-2 FFT Matching `A49.dft`
(`A57 × A49`).

1. **`ssm_tustin_jury_lyapunov_and_hankel`** (bridge `A57 × A54`):
   - Scalar & matrix bilinear/Tustin transform (`Δ > 0`): exact `Re(s) < 0 ↔ |z| < 1` and exact
     continuous-to-discrete Lyapunov equivalence `A W + W Aᵀ + B Bᵀ = 0 ↔ A_d W A_dᵀ - W + B_d B_dᵀ = 0`.
   - Exact 2nd-order Jury / Schur–Cohn stability `iff` over all complex roots `z ∈ ℂ`.
   - Discrete Lyapunov series convergence, uniqueness, symmetry/PSD, and exact `H₂` Parseval norm
     reusing `A54.ctrlGramian` and `A54.obsGramian`.
   - Similarity invariance of Hankel Gramian product `W_c W_o` (`trace`, `det`, `charpoly`) and
     exact 1D scalar balanced realization (`W_c' = W_o' = σ_H`, `ℓ₁`-impulse error `≤ 2 σ_H`).

2. **`lovasz_theta_shannon_capacity_and_c5`** (bridge `A57 × A47`):
   - General finite-graph Lovász sandwich theorem `α(G) ≤ ϑ(u, c) ≤ χ̄(G)` via orthonormal
     representations and Bessel's inequality.
   - Strong-product submultiplicativity `ϑ(G₁ ⊠ G₂) ≤ ϑ(G₁) ϑ(G₂)` and `α(G^⊠k)^{1/k} ≤ ϑ(G)`.
   - Lovász–Hoffman spectral bound for `d`-regular graphs reusing `A47.IsRegularAdj` & `A47.quadBilin`.
   - Exact **Shannon capacity `Θ(C₅) = √5`**: pentagonal umbrella `ϑ(C₅) ≤ √5`, `α(C₅) = 2`,
     `α(C₅ ⊠ C₅) = 5`, `α(C₅^⊠(2k)) = 5^k` for all `k ≥ 1`, and `IsGreatest` attainment at `√5`.

3. **`omp_erc_coherence_and_khatri_rao`** (bridge `A57 × A44`):
   - Tropp (2004) Exact Recovery Condition (`ERC < 1`) guarantees strict step-wise support selection
     and exact `≤ |S|`-step Orthogonal Matching Pursuit (`OMP`) recovery.
   - Mutual-coherence bridge `(2 |S| - 1) μ < 1 → IsUnit (G_S.det) ∧ ERC < 1` (reusing `A44.gramEntry`
     and closing `A44`'s greedy sparse-recovery gap).
   - Khatri–Rao Kruskal-rank bound `min R (k_A + k_B - 1) ≤ kRank (khatriRao A B)` over ANY field `K`,
     plus exact `R = 2` Kruskal CP-tensor uniqueness (up to permutation of rank-1 terms).

4. **`wht_cooley_tukey_butterfly_and_a57_witness`** (bridge `A57 × A49`):
   - Sylvester Hadamard matrices `H_k H_kᵀ = 2^k I`, symmetry, recursive Fast Walsh–Hadamard
     Transform `fwht` matching `H_k.mulVec x`, exact `k 2^k` butterfly op count.
   - Recursive Cooley–Tukey radix-2 FFT matching **`A49.dft`** identically for ALL `k : ℕ`, with
     exact `2 * fftOps k = k * 2^k` (`O(N log N)` vs `O(N²)`).
   - Concrete witnesses covering all 4 sections.
-/

namespace TheoryLab.NNSubRiemannian.A57

open Matrix BigOperators Finset
open scoped ComplexOrder

/-! ## Section 1: S4/Mamba Tustin Discretization, Jury Stability, Discrete Lyapunov & Hankel (`A57 × A54`) -/

/-- Scalar bilinear / Tustin transform mapping left half-plane to unit disk (`Δ > 0`). -/
noncomputable def tustinScalar (Δ : ℝ) (s : ℂ) : ℂ :=
  (1 + ((Δ / 2 : ℝ) : ℂ) * s) / (1 - ((Δ / 2 : ℝ) : ℂ) * s)

/-- Matrix bilinear / Tustin state transition `A_d = (I + (Δ/2) A)(I - (Δ/2) A)⁻¹`. -/
noncomputable def tustinMatA {n : ℕ} (Δ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 + (Δ / 2) • A) * (1 - (Δ / 2) • A)⁻¹

/-- Matrix bilinear / Tustin input matrix `B_d = √Δ (I - (Δ/2) A)⁻¹ B`. -/
noncomputable def tustinMatB {n m : ℕ} (Δ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Real.sqrt Δ • ((1 - (Δ / 2) • A)⁻¹ * B)

/-- Squared Frobenius norm `∑ i, ∑ j, (M i j)^2`. -/
def frobNormSq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, (M i j) ^ 2

set_option maxHeartbeats 800000 in
/-- **Theorem 1 (`ssm_tustin_jury_lyapunov_and_hankel`)**:
    Tustin scalar/matrix Lyapunov equivalence, 2nd-order Jury/Schur–Cohn stability `iff`,
    discrete Lyapunov series/uniqueness/PSD/`H₂` Parseval norm (reusing `A54.ctrlGramian` &
    `A54.obsGramian`), Hankel similarity invariance, and 1D balanced truncation bound `≤ 2 σ_H`. -/
theorem ssm_tustin_jury_lyapunov_and_hankel :
    -- (1) Scalar Tustin half-plane ↔ unit disk exact trichotomy
    (∀ {Δ : ℝ} {s : ℂ}, 0 < Δ →
      (s.re ≤ 0 → 1 - ((Δ / 2 : ℝ) : ℂ) * s ≠ 0) ∧
      (1 - ((Δ / 2 : ℝ) : ℂ) * s ≠ 0 →
        (s.re < 0 ↔ ‖tustinScalar Δ s‖ < 1) ∧
        (s.re = 0 ↔ ‖tustinScalar Δ s‖ = 1) ∧
        (0 < s.re ↔ 1 < ‖tustinScalar Δ s‖))) ∧
    -- (2) Matrix Tustin continuous ↔ discrete Lyapunov exact `iff`
    (∀ {n m : ℕ} (Δ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
      (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin n) ℝ),
      0 < Δ → IsUnit (1 - (Δ / 2) • A).det →
      (A * W + W * Aᵀ + B * Bᵀ = 0 ↔
        tustinMatA Δ A * W * (tustinMatA Δ A)ᵀ - W +
          tustinMatB Δ A B * (tustinMatB Δ A B)ᵀ = 0)) ∧
    -- (3) Exact 2nd-order Jury / Schur–Cohn stability `iff`
    (∀ a₁ a₀ : ℝ,
      (∀ z : ℂ, z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
        |a₀| < 1 ∧ 0 < 1 + a₁ + a₀ ∧ 0 < 1 - a₁ + a₀) ∧
    -- (4) Discrete Lyapunov telescoping, uniqueness, PSD, and exact `H₂` Parseval norm
    (∀ {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ),
      (∀ T : ℕ, A * A54.ctrlGramian A B T * Aᵀ - A54.ctrlGramian A B T + B * Bᵀ =
        (A ^ T * B) * (A ^ T * B)ᵀ) ∧
      ((∃ M ρ : ℝ, 0 ≤ M ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ t : ℕ, ∀ i j : Fin n, |(A ^ t) i j| ≤ M * ρ ^ t) →
        ∃ Wc Wo : Matrix (Fin n) (Fin n) ℝ,
          (∀ i j, HasSum (fun t : ℕ => ((A ^ t * B) * (A ^ t * B)ᵀ) i j) (Wc i j)) ∧
          (∀ i j, HasSum (fun t : ℕ => ((C * A ^ t)ᵀ * (C * A ^ t)) i j) (Wo i j)) ∧
          A * Wc * Aᵀ - Wc + B * Bᵀ = 0 ∧
          (∀ W : Matrix (Fin n) (Fin n) ℝ, A * W * Aᵀ - W + B * Bᵀ = 0 → W = Wc) ∧
          Wcᵀ = Wc ∧
          (∀ x : Fin n → ℝ, 0 ≤ dotProduct x (Wc.mulVec x)) ∧
          HasSum (fun t : ℕ => frobNormSq (C * A ^ t * B)) (Matrix.trace (C * Wc * Cᵀ)) ∧
          Matrix.trace (C * Wc * Cᵀ) = Matrix.trace (Bᵀ * Wo * B))) ∧
    -- (5) Hankel Gramian product similarity invariance & 1D balanced truncation bound
    (∀ {n : ℕ} (Wc Wo T : Matrix (Fin n) (Fin n) ℝ), IsUnit T.det →
      let Wc' := T * Wc * Tᵀ
      let Wo' := (Tᵀ)⁻¹ * Wo * T⁻¹
      Wc' * Wo' = T * (Wc * Wo) * T⁻¹ ∧
      (Wc' * Wo').trace = (Wc * Wo).trace ∧
      (Wc' * Wo').det = (Wc * Wo).det ∧
      (Wc' * Wo').charpoly = (Wc * Wo).charpoly) ∧
    (∀ {a b c : ℝ}, |a| < 1 → b ≠ 0 → c ≠ 0 →
      let T := Real.sqrt (|c| / |b|)
      let σH := |b * c| / (1 - a ^ 2)
      T ^ 2 * (b ^ 2 / (1 - a ^ 2)) = σH ∧
      T⁻¹ ^ 2 * (c ^ 2 / (1 - a ^ 2)) = σH ∧
      HasSum (fun t : ℕ => |c * a ^ t * b|) (|b * c| / (1 - |a|)) ∧
      |b * c| / (1 - |a|) = σH * (1 + |a|) ∧
      |b * c| / (1 - |a|) ≤ 2 * σH) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Scalar Tustin
    intro Δ s hΔ
    have hre : (((Δ / 2 : ℝ) : ℂ) * s).re = (Δ / 2) * s.re := by simp
    have hdiff : ∀ w : ℂ, Complex.normSq (1 + w) - Complex.normSq (1 - w) = 4 * w.re := by
      intro w; simp [Complex.normSq_apply]; ring
    refine ⟨fun hs h0 => ?_, fun hden => ?_⟩
    · have h1 := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, hre, Complex.zero_re] at h1
      nlinarith
    · have hpos : 0 < Complex.normSq (1 - ((Δ / 2 : ℝ) : ℂ) * s) := Complex.normSq_pos.mpr hden
      have hd := hdiff (((Δ / 2 : ℝ) : ℂ) * s)
      rw [hre] at hd
      have hnorm : ‖tustinScalar Δ s‖ =
          ‖1 + ((Δ / 2 : ℝ) : ℂ) * s‖ / ‖1 - ((Δ / 2 : ℝ) : ℂ) * s‖ := by
        simp [tustinScalar]
      have hdp : 0 < ‖1 - ((Δ / 2 : ℝ) : ℂ) * s‖ := norm_pos_iff.mpr hden
      have hsq1 : ‖1 + ((Δ / 2 : ℝ) : ℂ) * s‖ ^ 2 = Complex.normSq (1 + ((Δ / 2 : ℝ) : ℂ) * s) :=
        (Complex.normSq_eq_norm_sq _).symm
      have hsq2 : ‖1 - ((Δ / 2 : ℝ) : ℂ) * s‖ ^ 2 = Complex.normSq (1 - ((Δ / 2 : ℝ) : ℂ) * s) :=
        (Complex.normSq_eq_norm_sq _).symm
      refine ⟨?_, ?_, ?_⟩
      · rw [hnorm, div_lt_one hdp]
        constructor
        · intro hs; nlinarith [norm_nonneg (1 + ((Δ / 2 : ℝ) : ℂ) * s)]
        · intro hlt; nlinarith [norm_nonneg (1 + ((Δ / 2 : ℝ) : ℂ) * s)]
      · rw [hnorm, div_eq_one_iff_eq hdp.ne']
        constructor
        · intro hs; nlinarith [norm_nonneg (1 + ((Δ / 2 : ℝ) : ℂ) * s)]
        · intro heq; nlinarith [norm_nonneg (1 + ((Δ / 2 : ℝ) : ℂ) * s)]
      · rw [hnorm, one_lt_div hdp]
        constructor
        · intro hs; nlinarith [norm_nonneg (1 + ((Δ / 2 : ℝ) : ℂ) * s)]
        · intro hgt; nlinarith [norm_nonneg (1 + ((Δ / 2 : ℝ) : ℂ) * s)]
  · -- (2) Matrix Tustin Lyapunov equivalence
    intro n m Δ A B W hΔ hdet
    set c : ℝ := Δ / 2
    set M : Matrix (Fin n) (Fin n) ℝ := 1 - c • A
    set P : Matrix (Fin n) (Fin n) ℝ := 1 + c • A
    have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
    have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
    have hdetT : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
    have hinvT : (M⁻¹)ᵀ = (Mᵀ)⁻¹ := Matrix.transpose_nonsing_inv M
    have hMTM : (Mᵀ)⁻¹ * Mᵀ = 1 := Matrix.nonsing_inv_mul Mᵀ hdetT
    have hMMT : Mᵀ * (Mᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Mᵀ hdetT
    have hcomm : M * P = P * M := by
      simp only [M, P, mul_sub, sub_mul, mul_add, add_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
    have hAd_eq : tustinMatA Δ A = M⁻¹ * P := by
      change P * M⁻¹ = M⁻¹ * P
      calc P * M⁻¹ = M⁻¹ * (M * P) * M⁻¹ := by
              rw [← Matrix.mul_assoc M⁻¹ M P, hMinvM, Matrix.one_mul]
        _ = M⁻¹ * (P * M) * M⁻¹ := by rw [hcomm]
        _ = M⁻¹ * P * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
        _ = M⁻¹ * P := by rw [hMM, Matrix.mul_one]
    set X := tustinMatA Δ A * W * (tustinMatA Δ A)ᵀ - W +
        tustinMatB Δ A B * (tustinMatB Δ A B)ᵀ
    have hkey : M * X * Mᵀ = Δ • (A * W + W * Aᵀ + B * Bᵀ) := by
      have h1 : M * (tustinMatA Δ A * W * (tustinMatA Δ A)ᵀ) * Mᵀ = P * W * Pᵀ := by
        rw [hAd_eq, Matrix.transpose_mul, hinvT]
        calc M * (M⁻¹ * P * W * (Pᵀ * (Mᵀ)⁻¹)) * Mᵀ
            = (M * M⁻¹) * P * W * Pᵀ * ((Mᵀ)⁻¹ * Mᵀ) := by simp only [Matrix.mul_assoc]
          _ = P * W * Pᵀ := by rw [hMM, hMTM, Matrix.one_mul, Matrix.mul_one]
      have h2 : M * (tustinMatB Δ A B * (tustinMatB Δ A B)ᵀ) * Mᵀ = Δ • (B * Bᵀ) := by
        have hBt : (tustinMatB Δ A B)ᵀ = Real.sqrt Δ • (Bᵀ * (Mᵀ)⁻¹) := by
          change (Real.sqrt Δ • (M⁻¹ * B))ᵀ = _
          rw [Matrix.transpose_smul, Matrix.transpose_mul, hinvT]
        have hBm : tustinMatB Δ A B * (tustinMatB Δ A B)ᵀ = Δ • (M⁻¹ * B * (Bᵀ * (Mᵀ)⁻¹)) := by
          rw [hBt]; change (Real.sqrt Δ • (M⁻¹ * B)) * (Real.sqrt Δ • (Bᵀ * (Mᵀ)⁻¹)) = _
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hΔ.le]
        rw [hBm, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc M * (M⁻¹ * B * (Bᵀ * (Mᵀ)⁻¹)) * Mᵀ
            = (M * (M⁻¹ * B)) * (Bᵀ * (Mᵀ)⁻¹) * Mᵀ := by rw [Matrix.mul_assoc M (M⁻¹ * B)]
          _ = ((M * M⁻¹) * B) * ((Bᵀ * (Mᵀ)⁻¹) * Mᵀ) := by
                rw [Matrix.mul_assoc (M * (M⁻¹ * B)), ← Matrix.mul_assoc M M⁻¹ B]
          _ = ((M * M⁻¹) * B) * (Bᵀ * ((Mᵀ)⁻¹ * Mᵀ)) := by rw [Matrix.mul_assoc Bᵀ]
          _ = B * Bᵀ := by rw [hMM, hMTM, Matrix.one_mul, Matrix.mul_one]
      have h3 : P * W * Pᵀ - M * W * Mᵀ = Δ • (A * W + W * Aᵀ) := by
        simp only [P, M, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
          Matrix.transpose_smul, mul_add, add_mul, mul_sub, sub_mul, Matrix.one_mul,
          Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c]
        ring
      dsimp only [X]
      simp only [mul_add, add_mul, mul_sub, sub_mul]
      rw [h1, h2]
      calc P * W * Pᵀ - M * W * Mᵀ + Δ • (B * Bᵀ)
          = Δ • (A * W + W * Aᵀ) + Δ • (B * Bᵀ) := by rw [h3]
        _ = Δ • (A * W + W * Aᵀ + B * Bᵀ) := by rw [← smul_add]
    constructor
    · intro h
      have h0 : M * X * Mᵀ = 0 := by rw [hkey, h, smul_zero]
      calc X = (M⁻¹ * M) * X * (Mᵀ * (Mᵀ)⁻¹) := by
              rw [hMinvM, hMMT, Matrix.one_mul, Matrix.mul_one]
        _ = M⁻¹ * (M * X * Mᵀ) * (Mᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    · intro h
      rw [h, Matrix.mul_zero, Matrix.zero_mul] at hkey
      exact (smul_eq_zero.mp hkey.symm).resolve_left hΔ.ne'
  · -- (3) Exact 2nd-order Jury / Schur–Cohn stability `iff`
    intro a₁ a₀
    set D : ℝ := a₁ ^ 2 - 4 * a₀
    constructor
    · intro hroots
      by_cases hD : 0 ≤ D
      · set s := Real.sqrt D
        have hs0 : 0 ≤ s := Real.sqrt_nonneg D
        have hs2 : s ^ 2 = D := Real.sq_sqrt hD
        let r₁ : ℝ := (-a₁ + s) / 2
        let r₂ : ℝ := (-a₁ - s) / 2
        have hr1 : (r₁ : ℂ) ^ 2 + (a₁ : ℂ) * (r₁ : ℂ) + (a₀ : ℂ) = 0 := by
          exact_mod_cast (by dsimp [r₁]; nlinarith [hs2] : r₁ ^ 2 + a₁ * r₁ + a₀ = 0)
        have hr2 : (r₂ : ℂ) ^ 2 + (a₁ : ℂ) * (r₂ : ℂ) + (a₀ : ℂ) = 0 := by
          exact_mod_cast (by dsimp [r₂]; nlinarith [hs2] : r₂ ^ 2 + a₁ * r₂ + a₀ = 0)
        have h1 : |r₁| < 1 := by simpa [Complex.norm_real] using hroots r₁ hr1
        have h2 : |r₂| < 1 := by simpa [Complex.norm_real] using hroots r₂ hr2
        have h1b := abs_lt.mp h1
        have h2b := abs_lt.mp h2
        have ha0_eq : a₀ = r₁ * r₂ := by dsimp [r₁, r₂]; nlinarith [hs2]
        have ha1_eq : a₁ = -(r₁ + r₂) := by dsimp [r₁, r₂]; ring
        refine ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, by rw [ha0_eq, ha1_eq]; nlinarith,
          by rw [ha0_eq, ha1_eq]; nlinarith⟩
      · push_neg at hD
        set ω := Real.sqrt (-D) / 2
        have hω2 : ω ^ 2 = -D / 4 := by
          dsimp [ω]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
        let z : ℂ := ⟨-a₁ / 2, ω⟩
        have hz : z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 := by
          apply Complex.ext
          · simp only [z, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.zero_re]; nlinarith [hω2]
          · simp only [z, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.zero_im]; ring
        have hzn : ‖z‖ < 1 := hroots z hz
        have hns : Complex.normSq z = a₀ := by
          simp only [z, Complex.normSq_apply]; nlinarith [hω2]
        have hns_lt : Complex.normSq z < 1 := by
          rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
        refine ⟨abs_lt.mpr ⟨by nlinarith [sq_nonneg a₁], by nlinarith⟩,
          by nlinarith [sq_nonneg (a₁ + 2)], by nlinarith [sq_nonneg (a₁ - 2)]⟩
    · intro ⟨ha0, hp1, hm1⟩ z hz
      have hfac : ∀ r₁ r₂ : ℝ, a₁ = -(r₁ + r₂) → a₀ = r₁ * r₂ →
          (z - r₁) * (z - r₂) = 0 := fun r₁ r₂ h1 h2 => by
        rw [h1, h2] at hz; push_cast at hz; linear_combination hz
      by_cases hD : 0 ≤ D
      · set s := Real.sqrt D
        have hs0 : 0 ≤ s := Real.sqrt_nonneg D
        have hs2 : s ^ 2 = D := Real.sq_sqrt hD
        let r₁ : ℝ := (-a₁ + s) / 2
        let r₂ : ℝ := (-a₁ - s) / 2
        have hmul0 := hfac r₁ r₂ (by dsimp [r₁, r₂]; ring) (by dsimp [r₁, r₂]; nlinarith [hs2])
        have ha0b := abs_lt.mp ha0
        have ha1_gt : -2 < a₁ := by by_contra h; push_neg at h; nlinarith
        have ha1_lt : a₁ < 2 := by by_contra h; push_neg at h; nlinarith
        have hs_lt1 : s < 2 + a₁ := by nlinarith [sq_nonneg s]
        have hs_lt2 : s < 2 - a₁ := by nlinarith [sq_nonneg s]
        rcases mul_eq_zero.mp hmul0 with h | h
        · have hz1 : z = r₁ := sub_eq_zero.mp h
          rw [hz1, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩
        · have hz2 : z = r₂ := sub_eq_zero.mp h
          rw [hz2, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by dsimp [r₂]; linarith, by dsimp [r₂]; linarith⟩
      · push_neg at hD
        set ω := Real.sqrt (-D) / 2
        have hω2 : ω ^ 2 = -D / 4 := by
          dsimp [ω]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
        let r : ℂ := ⟨-a₁ / 2, ω⟩
        let rc : ℂ := ⟨-a₁ / 2, -ω⟩
        have hmul0 : (z - r) * (z - rc) = 0 := by
          have h1 : r + rc = -(a₁ : ℂ) := by apply Complex.ext <;> simp [r, rc] <;> ring
          have h2 : r * rc = (a₀ : ℂ) := by
            apply Complex.ext
            · simp only [r, rc, Complex.mul_re, Complex.ofReal_re]; nlinarith [hω2]
            · simp only [r, rc, Complex.mul_im, Complex.ofReal_im]; ring
          linear_combination hz - z * h1 + h2
        have hns : Complex.normSq r = a₀ := by
          simp only [r, Complex.normSq_apply]; nlinarith [hω2]
        have hnsc : Complex.normSq rc = a₀ := by
          simp only [rc, Complex.normSq_apply]; nlinarith [hω2]
        have ha0b := abs_lt.mp ha0
        rcases mul_eq_zero.mp hmul0 with h | h
        · have : z = r := sub_eq_zero.mp h
          rw [this]; nlinarith [Complex.normSq_eq_norm_sq r, norm_nonneg r]
        · have : z = rc := sub_eq_zero.mp h
          rw [this]; nlinarith [Complex.normSq_eq_norm_sq rc, norm_nonneg rc]
  · -- (4) Discrete Lyapunov telescoping, series, uniqueness, PSD & `H₂` Parseval norm
    intro n m p A B C
    have htel : ∀ T : ℕ, A * A54.ctrlGramian A B T * Aᵀ - A54.ctrlGramian A B T + B * Bᵀ =
        (A ^ T * B) * (A ^ T * B)ᵀ := by
      intro T; induction T with
      | zero => simp [A54.ctrlGramian]
      | succ t ih =>
        have hstep : A54.ctrlGramian A B (t + 1) =
            A54.ctrlGramian A B t + (A ^ t * B) * (A ^ t * B)ᵀ := by
          simp [A54.ctrlGramian, Fin.sum_univ_castSucc]
        have hpow : A * ((A ^ t * B) * (A ^ t * B)ᵀ) * Aᵀ =
            (A ^ (t + 1) * B) * (A ^ (t + 1) * B)ᵀ := by
          rw [pow_succ', Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
        rw [hstep, mul_add, add_mul, hpow]
        calc A * A54.ctrlGramian A B t * Aᵀ + (A ^ (t + 1) * B) * (A ^ (t + 1) * B)ᵀ -
              (A54.ctrlGramian A B t + (A ^ t * B) * (A ^ t * B)ᵀ) + B * Bᵀ
            = (A * A54.ctrlGramian A B t * Aᵀ - A54.ctrlGramian A B t + B * Bᵀ) -
              (A ^ t * B) * (A ^ t * B)ᵀ + (A ^ (t + 1) * B) * (A ^ (t + 1) * B)ᵀ := by abel
          _ = (A ^ (t + 1) * B) * (A ^ (t + 1) * B)ᵀ := by rw [ih]; abel
    refine ⟨htel, ?_⟩
    rintro ⟨M, ρ, hM0, hρ0, hρ1, hbd⟩
    -- Uniform bound on entries of `B`, `C`
    set MB : ℝ := ∑ i : Fin n, ∑ j : Fin m, |B i j|
    set MC : ℝ := ∑ k : Fin p, ∑ i : Fin n, |C k i|
    have hMB0 : 0 ≤ MB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hMC0 : 0 ≤ MC := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hB_le : ∀ i j, |B i j| ≤ MB := fun i j =>
      le_trans (Finset.single_le_sum (f := fun j' => |B i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun i' => ∑ j' : Fin m, |B i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    have hC_le : ∀ k i, |C k i| ≤ MC := fun k i =>
      le_trans (Finset.single_le_sum (f := fun i' => |C k i'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        (Finset.single_le_sum (f := fun k' => ∑ i' : Fin n, |C k' i'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))
    have hAtB : ∀ t i k, |(A ^ t * B) i k| ≤ (n : ℝ) * M * MB * ρ ^ t := fun t i k => by
      simp only [Matrix.mul_apply]
      calc |∑ r : Fin n, (A ^ t) i r * B r k|
          ≤ ∑ r : Fin n, |(A ^ t) i r * B r k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin n, (M * ρ ^ t) * MB := Finset.sum_le_sum fun r _ => by
            rw [abs_mul]
            exact mul_le_mul (hbd t i r) (hB_le r k) (abs_nonneg _)
              (mul_nonneg hM0 (pow_nonneg hρ0 t))
        _ = (n : ℝ) * M * MB * ρ ^ t := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hCAt : ∀ t k i, |(C * A ^ t) k i| ≤ (n : ℝ) * MC * M * ρ ^ t := fun t k i => by
      simp only [Matrix.mul_apply]
      calc |∑ r : Fin n, C k r * (A ^ t) r i|
          ≤ ∑ r : Fin n, |C k r * (A ^ t) r i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin n, MC * (M * ρ ^ t) := Finset.sum_le_sum fun r _ => by
            rw [abs_mul]
            exact mul_le_mul (hC_le k r) (hbd t r i) (abs_nonneg _) hMC0
        _ = (n : ℝ) * MC * M * ρ ^ t := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hρ2_sum : Summable (fun t : ℕ => (ρ ^ 2) ^ t) :=
      summable_geometric_of_lt_one (sq_nonneg ρ) (by nlinarith)
    have hWc_sum : ∀ i j : Fin n,
        Summable (fun t : ℕ => ((A ^ t * B) * (A ^ t * B)ᵀ) i j) := fun i j => by
      refine Summable.of_norm_bounded
        (g := fun t => (m : ℝ) * ((n : ℝ) * M * MB) ^ 2 * (ρ ^ 2) ^ t)
        (hρ2_sum.mul_left _) fun t => ?_
      simp only [Real.norm_eq_abs, Matrix.mul_apply, Matrix.transpose_apply]
      calc |∑ k : Fin m, (A ^ t * B) i k * (A ^ t * B) j k|
          ≤ ∑ k : Fin m, |(A ^ t * B) i k * (A ^ t * B) j k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin m, ((n : ℝ) * M * MB * ρ ^ t) * ((n : ℝ) * M * MB * ρ ^ t) :=
            Finset.sum_le_sum fun k _ => by
              rw [abs_mul]
              exact mul_le_mul (hAtB t i k) (hAtB t j k) (abs_nonneg _) (by positivity)
        _ = (m : ℝ) * ((n : ℝ) * M * MB) ^ 2 * (ρ ^ 2) ^ t := by
            simp [Finset.sum_const, nsmul_eq_mul, ← pow_mul]; ring
    have hWo_sum : ∀ i j : Fin n,
        Summable (fun t : ℕ => ((C * A ^ t)ᵀ * (C * A ^ t)) i j) := fun i j => by
      refine Summable.of_norm_bounded
        (g := fun t => (p : ℝ) * ((n : ℝ) * MC * M) ^ 2 * (ρ ^ 2) ^ t)
        (hρ2_sum.mul_left _) fun t => ?_
      simp only [Real.norm_eq_abs, Matrix.mul_apply, Matrix.transpose_apply]
      calc |∑ k : Fin p, (C * A ^ t) k i * (C * A ^ t) k j|
          ≤ ∑ k : Fin p, |(C * A ^ t) k i * (C * A ^ t) k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin p, ((n : ℝ) * MC * M * ρ ^ t) * ((n : ℝ) * MC * M * ρ ^ t) :=
            Finset.sum_le_sum fun k _ => by
              rw [abs_mul]
              exact mul_le_mul (hCAt t k i) (hCAt t k j) (abs_nonneg _) (by positivity)
        _ = (p : ℝ) * ((n : ℝ) * MC * M) ^ 2 * (ρ ^ 2) ^ t := by
            simp [Finset.sum_const, nsmul_eq_mul, ← pow_mul]; ring
    let Wc : Matrix (Fin n) (Fin n) ℝ := fun i j => ∑' t : ℕ, ((A ^ t * B) * (A ^ t * B)ᵀ) i j
    let Wo : Matrix (Fin n) (Fin n) ℝ := fun i j => ∑' t : ℕ, ((C * A ^ t)ᵀ * (C * A ^ t)) i j
    have hWc_hs : ∀ i j, HasSum (fun t : ℕ => ((A ^ t * B) * (A ^ t * B)ᵀ) i j) (Wc i j) :=
      fun i j => (hWc_sum i j).hasSum
    have hWo_hs : ∀ i j, HasSum (fun t : ℕ => ((C * A ^ t)ᵀ * (C * A ^ t)) i j) (Wo i j) :=
      fun i j => (hWo_sum i j).hasSum
    have htend_Wc : ∀ i j, Filter.Tendsto (fun T : ℕ => A54.ctrlGramian A B T i j)
        Filter.atTop (nhds (Wc i j)) := fun i j => by
      have heq : (fun T : ℕ => A54.ctrlGramian A B T i j) =
          fun T : ℕ => ∑ t ∈ Finset.range T, ((A ^ t * B) * (A ^ t * B)ᵀ) i j := funext fun T => by
        simp only [A54.ctrlGramian, Matrix.sum_apply]
        have hstep : ∀ t : ℕ, ((A ^ t * B) * (A ^ t * B)ᵀ) i j =
            ((A ^ t * B) * (Bᵀ * Aᵀ ^ t)) i j := fun t => by
          rw [Matrix.transpose_mul, Matrix.transpose_pow]
        simp_rw [hstep]
        exact Fin.sum_univ_eq_sum_range (fun t : ℕ => ((A ^ t * B) * (Bᵀ * Aᵀ ^ t)) i j) T
      rw [heq]; exact (hWc_hs i j).tendsto_sum_nat
    have htend_zero_pow : Filter.Tendsto (fun T : ℕ => ρ ^ T) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    have htend_At : ∀ i j, Filter.Tendsto (fun T : ℕ => (A ^ T) i j) Filter.atTop (nhds 0) :=
      fun i j => by
        have h := squeeze_zero (f := fun T : ℕ => |(A ^ T) i j|)
          (g := fun T : ℕ => M * ρ ^ T) (fun T => abs_nonneg _)
          (fun T => hbd T i j)
          (by simpa only [mul_zero] using htend_zero_pow.const_mul M)
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h)
    have hlyap : A * Wc * Aᵀ - Wc + B * Bᵀ = 0 := by
      ext i j
      have hL : Filter.Tendsto
          (fun T => (A * A54.ctrlGramian A B T * Aᵀ - A54.ctrlGramian A B T + B * Bᵀ) i j)
          Filter.atTop (nhds ((A * Wc * Aᵀ - Wc + B * Bᵀ) i j)) := by
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
        refine (Filter.Tendsto.sub ?_ (htend_Wc i j)).add tendsto_const_nhds
        refine tendsto_finset_sum _ fun r _ => ?_
        refine (tendsto_finset_sum _ fun s _ => (htend_Wc s r).const_mul (A i s)).mul
          tendsto_const_nhds
      have hR : Filter.Tendsto (fun T : ℕ => ((A ^ T * B) * (A ^ T * B)ᵀ) i j) Filter.atTop (nhds 0) := by
        have hb : ∀ T, ‖((A ^ T * B) * (A ^ T * B)ᵀ) i j‖ ≤
            (m : ℝ) * ((n : ℝ) * M * MB) ^ 2 * (ρ ^ 2) ^ T := fun T => by
          rw [Real.norm_eq_abs]; simp only [Matrix.mul_apply, Matrix.transpose_apply]
          calc |∑ k : Fin m, (A ^ T * B) i k * (A ^ T * B) j k|
              ≤ ∑ k : Fin m, |(A ^ T * B) i k * (A ^ T * B) j k| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin m, ((n : ℝ) * M * MB * ρ ^ T) * ((n : ℝ) * M * MB * ρ ^ T) :=
                Finset.sum_le_sum fun k _ => by
                  rw [abs_mul]
                  exact mul_le_mul (hAtB T i k) (hAtB T j k) (abs_nonneg _) (by positivity)
            _ = (m : ℝ) * ((n : ℝ) * M * MB) ^ 2 * (ρ ^ 2) ^ T := by
                simp [Finset.sum_const, nsmul_eq_mul, ← pow_mul]; ring
        exact squeeze_zero_norm hb (by simpa [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) (by nlinarith)).const_mul _)
      have hEq : (fun T => (A * A54.ctrlGramian A B T * Aᵀ - A54.ctrlGramian A B T + B * Bᵀ) i j) =
          fun T => ((A ^ T * B) * (A ^ T * B)ᵀ) i j := funext fun T => congrFun (congrFun (htel T) i) j
      rw [hEq] at hL
      exact tendsto_nhds_unique hL hR
    have huniq : ∀ W : Matrix (Fin n) (Fin n) ℝ, A * W * Aᵀ - W + B * Bᵀ = 0 → W = Wc := by
      intro W hW
      have hiter : ∀ T : ℕ, W = A ^ T * W * (A ^ T)ᵀ + A54.ctrlGramian A B T := by
        intro T; induction T with
        | zero => simp [A54.ctrlGramian]
        | succ t ih =>
          have hstep : W = A * W * Aᵀ + B * Bᵀ := by
            have h := congrArg (· + W) hW
            simp only [zero_add] at h
            calc W = A * W * Aᵀ - W + B * Bᵀ + W := h.symm
              _ = A * W * Aᵀ + B * Bᵀ := by abel
          have hcg : A54.ctrlGramian A B (t + 1) =
              A * A54.ctrlGramian A B t * Aᵀ + B * Bᵀ := by
            have h := htel t
            have h1 : A54.ctrlGramian A B (t + 1) =
                A54.ctrlGramian A B t + (A ^ t * B) * (A ^ t * B)ᵀ := by
              simp [A54.ctrlGramian, Fin.sum_univ_castSucc]
            rw [h1]; rw [← h]; abel
          calc W = A * W * Aᵀ + B * Bᵀ := hstep
            _ = A * (A ^ t * W * (A ^ t)ᵀ + A54.ctrlGramian A B t) * Aᵀ + B * Bᵀ := by
                  conv_lhs => rw [ih]
            _ = A ^ (t + 1) * W * (A ^ (t + 1))ᵀ + A54.ctrlGramian A B (t + 1) := by
                  rw [hcg, pow_succ', Matrix.transpose_mul]
                  simp only [mul_add, add_mul, Matrix.mul_assoc]; abel
      ext i j
      have hR : Filter.Tendsto (fun T : ℕ => (A ^ T * W * (A ^ T)ᵀ + A54.ctrlGramian A B T) i j)
          Filter.atTop (nhds (Wc i j)) := by
        have h0 : Filter.Tendsto (fun T : ℕ => (A ^ T * W * (A ^ T)ᵀ) i j)
            Filter.atTop (nhds 0) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          have : (0 : ℝ) = ∑ _r : Fin n, (∑ _s : Fin n, (0 : ℝ) * W _s _r) * (0 : ℝ) := by simp
          rw [this]
          refine tendsto_finset_sum _ fun r _ => ?_
          exact (tendsto_finset_sum _ fun s _ => (htend_At i s).mul_const (W s r)).mul (htend_At j r)
        simpa [zero_add] using h0.add (htend_Wc i j)
      have hL : Filter.Tendsto (fun _ : ℕ => W i j) Filter.atTop (nhds (W i j)) := tendsto_const_nhds
      have hEq : (fun _ : ℕ => W i j) =
          fun T : ℕ => (A ^ T * W * (A ^ T)ᵀ + A54.ctrlGramian A B T) i j :=
        funext fun T => congrFun (congrFun (hiter T) i) j
      rw [← hEq] at hR
      exact tendsto_nhds_unique hL hR
    have hsym : Wcᵀ = Wc := by
      ext i j
      have h1 : HasSum (fun t : ℕ => ((A ^ t * B) * (A ^ t * B)ᵀ) j i) (Wc j i) := hWc_hs j i
      have h2 : (fun t : ℕ => ((A ^ t * B) * (A ^ t * B)ᵀ) j i) =
          fun t : ℕ => ((A ^ t * B) * (A ^ t * B)ᵀ) i j := funext fun t => by
        have ht : ((A ^ t * B) * (A ^ t * B)ᵀ)ᵀ = (A ^ t * B) * (A ^ t * B)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        exact congrFun (congrFun ht i) j
      rw [h2] at h1
      exact h1.unique (hWc_hs i j)
    have hpsd : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (Wc.mulVec x) := fun x => by
      have hT : ∀ T : ℕ, 0 ≤ dotProduct x ((A54.ctrlGramian A B T).mulVec x) := fun T => by
        simp only [A54.ctrlGramian, Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_nonneg fun t _ => ?_
        have : dotProduct x (((A ^ t.val * B) * (A ^ t.val * B)ᵀ).mulVec x) =
            dotProduct ((A ^ t.val * B)ᵀ.mulVec x) ((A ^ t.val * B)ᵀ.mulVec x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [this]
        exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
      have htend : Filter.Tendsto (fun T => dotProduct x ((A54.ctrlGramian A B T).mulVec x))
          Filter.atTop (nhds (dotProduct x (Wc.mulVec x))) := by
        simp only [dotProduct, Matrix.mulVec]
        refine tendsto_finset_sum _ fun i _ => ?_
        exact (tendsto_finset_sum _ fun j _ => (htend_Wc i j).mul_const (x j)).const_mul (x i)
      exact ge_of_tendsto' htend hT
    have hh2_eq : ∀ t : ℕ,
        frobNormSq (C * A ^ t * B) = Matrix.trace (C * ((A ^ t * B) * (A ^ t * B)ᵀ) * Cᵀ) ∧
        frobNormSq (C * A ^ t * B) = Matrix.trace (Bᵀ * ((C * A ^ t)ᵀ * (C * A ^ t)) * B) := by
      intro t
      have hf : frobNormSq (C * A ^ t * B) = Matrix.trace ((C * A ^ t * B) * (C * A ^ t * B)ᵀ) := by
        simp only [frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.transpose_apply, sq]
      constructor
      · rw [hf, show (C * A ^ t * B)ᵀ = (A ^ t * B)ᵀ * Cᵀ by
          rw [Matrix.mul_assoc, Matrix.transpose_mul]]
        congr 1; simp only [Matrix.mul_assoc]
      · rw [hf, Matrix.trace_mul_comm, Matrix.transpose_mul (C * A ^ t) B]
        congr 1; simp only [Matrix.mul_assoc]
    have htr_c : ∀ M : Matrix (Fin n) (Fin n) ℝ,
        Matrix.trace (C * M * Cᵀ) =
          ∑ k : Fin p, ∑ i : Fin n, ∑ j : Fin n, C k i * M i j * C k j := fun M => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have htr_o : ∀ M : Matrix (Fin n) (Fin n) ℝ,
        Matrix.trace (Bᵀ * M * B) =
          ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, B i k * M i j * B j k := fun M => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hh2_c : HasSum (fun t : ℕ => frobNormSq (C * A ^ t * B)) (Matrix.trace (C * Wc * Cᵀ)) := by
      have hterm : (fun t : ℕ => frobNormSq (C * A ^ t * B)) =
          fun t : ℕ => ∑ k : Fin p, ∑ i : Fin n, ∑ j : Fin n,
            C k i * ((A ^ t * B) * (A ^ t * B)ᵀ) i j * C k j := funext fun t => by
        rw [(hh2_eq t).1, htr_c]
      rw [hterm, htr_c]
      exact hasSum_sum fun k _ => hasSum_sum fun i _ => hasSum_sum fun j _ =>
        ((hWc_hs i j).mul_left (C k i)).mul_right (C k j)
    have hh2_o : HasSum (fun t : ℕ => frobNormSq (C * A ^ t * B)) (Matrix.trace (Bᵀ * Wo * B)) := by
      have hterm : (fun t : ℕ => frobNormSq (C * A ^ t * B)) =
          fun t : ℕ => ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            B i k * ((C * A ^ t)ᵀ * (C * A ^ t)) i j * B j k := funext fun t => by
        rw [(hh2_eq t).2, htr_o]
      rw [hterm, htr_o]
      exact hasSum_sum fun k _ => hasSum_sum fun i _ => hasSum_sum fun j _ =>
        ((hWo_hs i j).mul_left (B i k)).mul_right (B j k)
    exact ⟨Wc, Wo, hWc_hs, hWo_hs, hlyap, huniq, hsym, hpsd, hh2_c, hh2_c.unique hh2_o⟩
  · -- (5) Hankel Gramian product similarity invariance
    intro n Wc Wo T hT
    have hinvT : Tᵀ * (Tᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Tᵀ (by rwa [Matrix.det_transpose])
    have hprod : (T * Wc * Tᵀ) * ((Tᵀ)⁻¹ * Wo * T⁻¹) = T * (Wc * Wo) * T⁻¹ := by
      calc T * Wc * Tᵀ * ((Tᵀ)⁻¹ * Wo * T⁻¹)
          = T * Wc * (Tᵀ * (Tᵀ)⁻¹) * Wo * T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = T * (Wc * Wo) * T⁻¹ := by rw [hinvT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htr : (T * (Wc * Wo) * T⁻¹).trace = (Wc * Wo).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul T hT, Matrix.one_mul]
    have hdet : (T * (Wc * Wo) * T⁻¹).det = (Wc * Wo).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv]
      rw [mul_right_comm, Ring.mul_inverse_cancel _ hT, one_mul]
    have hch : (T * (Wc * Wo) * T⁻¹).charpoly = (Wc * Wo).charpoly := by
      let u : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
        ⟨T, T⁻¹, Matrix.mul_nonsing_inv T hT, Matrix.nonsing_inv_mul T hT⟩
      exact Matrix.charpoly_units_conj u (Wc * Wo)
    exact ⟨hprod, hprod ▸ htr, hprod ▸ hdet, hprod ▸ hch⟩
  · -- (6) 1D scalar balanced realization & `≤ 2 σ_H` impulse error
    intro a b c ha hb hc
    have ha2 : 0 < 1 - a ^ 2 := by nlinarith [abs_lt.mp ha]
    have ha1 : 0 < 1 - |a| := by linarith
    have hbpos : 0 < |b| := abs_pos.mpr hb
    have hcpos : 0 < |c| := abs_pos.mpr hc
    have hT2 : Real.sqrt (|c| / |b|) ^ 2 = |c| / |b| := Real.sq_sqrt (div_nonneg hcpos.le hbpos.le)
    have h1 : Real.sqrt (|c| / |b|) ^ 2 * (b ^ 2 / (1 - a ^ 2)) = |b * c| / (1 - a ^ 2) := by
      rw [hT2, ← sq_abs b, abs_mul]; field_simp [hbpos.ne', ha2.ne']
    have h2 : (Real.sqrt (|c| / |b|))⁻¹ ^ 2 * (c ^ 2 / (1 - a ^ 2)) = |b * c| / (1 - a ^ 2) := by
      rw [inv_pow, hT2, ← sq_abs c, abs_mul]; field_simp [hbpos.ne', hcpos.ne', ha2.ne']
    have hsum : HasSum (fun t : ℕ => |c * a ^ t * b|) (|b * c| / (1 - |a|)) := by
      have heq : (fun t : ℕ => |c * a ^ t * b|) = fun t : ℕ => |b * c| * |a| ^ t :=
        funext fun t => by simp [abs_mul, abs_pow]; ring
      rw [heq]
      simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one (abs_nonneg a) ha).mul_left |b * c|
    have hratio : |b * c| / (1 - |a|) = |b * c| / (1 - a ^ 2) * (1 + |a|) := by
      have hfac : 1 - a ^ 2 = (1 - |a|) * (1 + |a|) := by rw [← sq_abs a]; ring
      rw [hfac]; field_simp [ha1.ne', show 1 + |a| ≠ 0 by linarith [abs_nonneg a]]
    have hle : |b * c| / (1 - |a|) ≤ 2 * (|b * c| / (1 - a ^ 2)) := by
      rw [hratio]; nlinarith [div_nonneg (abs_nonneg (b * c)) ha2.le]
    exact ⟨h1, h2, hsum, hratio, hle⟩

/-! ## Section 2: Lovász `ϑ(G)` Sandwich, Spectral Bound & Exact Shannon Capacity `Θ(C₅) = √5` (`A57 × A47`) -/

/-- Independent set in a finite graph with boolean adjacency `adj`. -/
def IsIndepV {V : Type*} (adj : V → V → Bool) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj u v = false

/-- Independence number `α(G)` of a finite graph. -/
noncomputable def indepNumV {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset V => IsIndepV adj S).sup Finset.card

/-- Orthonormal representation `(u, c)` of `G` in `ℝ^d` with handle `c`. -/
def IsOrthoRepV {V : Type*} (adj : V → V → Bool) {d : ℕ}
    (u : V → Fin d → ℝ) (c : Fin d → ℝ) : Prop :=
  (∀ i : V, dotProduct (u i) (u i) = 1) ∧
  dotProduct c c = 1 ∧
  (∀ i j : V, i ≠ j → adj i j = false → dotProduct (u i) (u j) = 0) ∧
  (∀ i : V, dotProduct c (u i) ≠ 0)

/-- Lovász value `max_i 1 / ⟨c, u_i⟩²` of an orthonormal representation. -/
noncomputable def lovaszValV {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (u : V → Fin d → ℝ) (c : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : V => 1 / (dotProduct c (u i)) ^ 2)

/-- Strong graph product `G₁ ⊠ G₂` on `V₁ × V₂`. -/
def strongProdV {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (adj₁ : V₁ → V₁ → Bool) (adj₂ : V₂ → V₂ → Bool) (p q : V₁ × V₂) : Bool :=
  decide (p ≠ q ∧ (p.1 = q.1 ∨ adj₁ p.1 q.1 = true) ∧ (p.2 = q.2 ∨ adj₂ p.2 q.2 = true))

/-- Iterated `k`-fold strong product `G^⊠k` on `Fin k → V`. -/
def strongPowV {V : Type*} [DecidableEq V] (adj : V → V → Bool) (k : ℕ)
    (x y : Fin k → V) : Bool :=
  decide (x ≠ y ∧ ∀ r : Fin k, x r = y r ∨ adj (x r) (y r) = true)

/-- The 5-cycle graph `C₅` on `ZMod 5`. -/
def c5Adj (u v : ZMod 5) : Bool :=
  decide (u - v = 1 ∨ u - v = 4)

/-- Bessel's inequality for a finite orthonormal family `{u_i}_{i ∈ S}` in `ℝ^d`. -/
private lemma bessel_orthonormal {V : Type*} {d : ℕ} (S : Finset V)
    (u : V → Fin d → ℝ) (c : Fin d → ℝ)
    (hnorm : ∀ i ∈ S, dotProduct (u i) (u i) = 1)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → dotProduct (u i) (u j) = 0) :
    ∑ i ∈ S, (dotProduct c (u i)) ^ 2 ≤ dotProduct c c := by
  let w : Fin d → ℝ := fun r => c r - ∑ i ∈ S, dotProduct c (u i) * u i r
  have hnn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun r _ => mul_self_nonneg (w r)
  have hexp : dotProduct w w = dotProduct c c - ∑ i ∈ S, (dotProduct c (u i)) ^ 2 := by
    have h1 : dotProduct w w =
        dotProduct c c - 2 * ∑ i ∈ S, (dotProduct c (u i)) ^ 2 +
          ∑ i ∈ S, ∑ j ∈ S, dotProduct c (u i) * dotProduct c (u j) * dotProduct (u i) (u j) := by
      simp only [dotProduct, w]
      calc ∑ r : Fin d, (c r - ∑ i ∈ S, (∑ s, c s * u i s) * u i r) *
              (c r - ∑ j ∈ S, (∑ s, c s * u j s) * u j r)
          = ∑ r : Fin d, c r * c r -
              2 * ∑ r : Fin d, c r * (∑ i ∈ S, (∑ s, c s * u i s) * u i r) +
              ∑ r : Fin d, (∑ i ∈ S, (∑ s, c s * u i s) * u i r) *
                (∑ j ∈ S, (∑ s, c s * u j s) * u j r) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r _ => by ring
        _ = _ := by
              congr 1
              · congr 1; congr 1
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                have : ∑ r : Fin d, c r * ((∑ s, c s * u i s) * u i r) =
                    (∑ s, c s * u i s) * ∑ r : Fin d, c r * u i r := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
                rw [this, sq]
              · calc ∑ r : Fin d, (∑ i ∈ S, (∑ s, c s * u i s) * u i r) *
                        (∑ j ∈ S, (∑ s, c s * u j s) * u j r)
                    = ∑ r : Fin d, ∑ i ∈ S, ∑ j ∈ S,
                        (∑ s, c s * u i s) * (∑ s, c s * u j s) * (u i r * u j r) :=
                      Finset.sum_congr rfl fun r _ => by
                        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
                        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
                  _ = ∑ i ∈ S, ∑ r : Fin d, ∑ j ∈ S,
                        (∑ s, c s * u i s) * (∑ s, c s * u j s) * (u i r * u j r) :=
                      Finset.sum_comm
                  _ = ∑ i ∈ S, ∑ j ∈ S, ∑ r : Fin d,
                        (∑ s, c s * u i s) * (∑ s, c s * u j s) * (u i r * u j r) :=
                      Finset.sum_congr rfl fun i _ => Finset.sum_comm
                  _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                      (Finset.mul_sum _ _ _).symm
    have hdiag : ∑ i ∈ S, ∑ j ∈ S,
        dotProduct c (u i) * dotProduct c (u j) * dotProduct (u i) (u j) =
        ∑ i ∈ S, (dotProduct c (u i)) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single i]
      · rw [hnorm i hi]; ring
      · intro j hj hji; rw [horth i hi j hj hji.symm, mul_zero]
      · intro h; exact absurd hi h
    rw [h1, hdiag]; ring
  linarith

/-- Trigonometric exact value `cos(2π/5) = (√5 - 1)/4` and `cos(4π/5) = -(√5 + 1)/4`. -/
private lemma cos_four_pi_div_five :
    Real.cos (4 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
  set θ : ℝ := 2 * Real.pi / 5
  set c : ℝ := Real.cos θ
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi / 2 := by dsimp [θ]; linarith [Real.pi_pos]
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hc_lt1 : c < 1 := by
    have : Real.cos θ < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ hθ_pos
    simpa [c] using this
  have h23 : Real.cos (2 * θ) = Real.cos (3 * θ) := by
    have h := Real.cos_two_pi_sub (3 * θ)
    rw [show 2 * Real.pi - 3 * θ = 2 * θ by dsimp [θ]; ring] at h
    exact h
  have hpoly : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by
    have h2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := Real.cos_two_mul θ
    have h3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul θ
    linarith
  have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left (by linarith)
  have hc_val : c = (Real.sqrt 5 - 1) / 4 := by
    have hsq : (4 * c + 1) ^ 2 = Real.sqrt 5 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; nlinarith
    have hpos1 : 0 ≤ 4 * c + 1 := by linarith
    have hpos2 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have heq : 4 * c + 1 = Real.sqrt 5 := by nlinarith
    linarith
  rw [show 4 * Real.pi / 5 = 2 * θ by dsimp [θ]; ring, Real.cos_two_mul]
  change 2 * c ^ 2 - 1 = -(1 + Real.sqrt 5) / 4
  rw [hc_val]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith

private lemma lovasz_lower.{u} {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}
    (adj : V → V → Bool) (u : V → Fin d → ℝ) (c : Fin d → ℝ)
    (hrep : IsOrthoRepV adj u c) : (indepNumV adj : ℝ) ≤ lovaszValV u c := by
  obtain ⟨hu1, hc1, horth, hne⟩ := hrep
  set M := lovaszValV u c
  have hMpos : 0 < M := by
    let i0 : V := Classical.arbitrary V
    have h1 : 0 < 1 / (dotProduct c (u i0)) ^ 2 := div_pos one_pos (sq_pos_of_ne_zero (hne i0))
    exact lt_of_lt_of_le h1 (Finset.le_sup' (fun i => 1 / (dotProduct c (u i)) ^ 2) (Finset.mem_univ i0))
  suffices hS : ∀ S : Finset V, IsIndepV adj S → (S.card : ℝ) ≤ M by
    classical
    have hnat : ∀ S ∈ Finset.univ.filter (fun S : Finset V => IsIndepV adj S),
        S.card ≤ Nat.floor M := fun S hmem =>
      Nat.le_floor (hS S (Finset.mem_filter.mp hmem).2)
    exact le_trans (Nat.cast_le.mpr (Finset.sup_le hnat)) (Nat.floor_le hMpos.le)
  intro S hS
  have hbes := bessel_orthonormal S u c (fun i _ => hu1 i)
    (fun i hi j hj hij => horth i j hij (hS i hi j hj hij))
  rw [hc1] at hbes
  have hlo : (S.card : ℝ) * (1 / M) ≤ ∑ i ∈ S, (dotProduct c (u i)) ^ 2 := by
    calc (S.card : ℝ) * (1 / M) = ∑ _i ∈ S, (1 / M) := by simp
      _ ≤ ∑ i ∈ S, (dotProduct c (u i)) ^ 2 := Finset.sum_le_sum fun i _ => by
          have hle : 1 / (dotProduct c (u i)) ^ 2 ≤ M :=
            Finset.le_sup' (fun j => 1 / (dotProduct c (u j)) ^ 2) (Finset.mem_univ i)
          have hp : 0 < (dotProduct c (u i)) ^ 2 := sq_pos_of_ne_zero (hne i)
          exact (div_le_iff₀ hMpos).mpr (by have := (div_le_iff₀ hp).mp hle; linarith)
  have hmul := le_trans hlo hbes
  have := (mul_le_mul_iff_left₀ hMpos).mpr hmul
  field_simp [hMpos.ne'] at this
  linarith

private lemma lovasz_pow_bound.{u} {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}
    (adj : V → V → Bool) (u : V → Fin d → ℝ) (c : Fin d → ℝ) (k : ℕ)
    (hrep0 : IsOrthoRepV adj u c) :
    (indepNumV (strongPowV adj k) : ℝ) ≤ (lovaszValV u c) ^ k ∧
    (1 ≤ k → (indepNumV (strongPowV adj k) : ℝ) ^ (1 / (k : ℝ)) ≤ lovaszValV u c) := by
  obtain ⟨hu1, hc1, horth, hne⟩ := hrep0
  have hMpos : 0 < lovaszValV u c := by
    let i0 : V := Classical.arbitrary V
    exact lt_of_lt_of_le (div_pos one_pos (sq_pos_of_ne_zero (hne i0)))
      (Finset.le_sup' (fun i => 1 / (dotProduct c (u i)) ^ 2) (Finset.mem_univ i0))
  have hpow_rep : ∀ m : ℕ, ∃ (dm : ℕ) (um : (Fin m → V) → Fin dm → ℝ) (cm : Fin dm → ℝ),
      IsOrthoRepV (strongPowV adj m) um cm ∧ lovaszValV um cm ≤ (lovaszValV u c) ^ m := by
    intro m; induction m with
    | zero =>
      refine ⟨1, fun _ _ => 1, fun _ => 1, ⟨fun _ => by simp [dotProduct], by simp [dotProduct],
        fun x y hxy => absurd (Subsingleton.elim x y) hxy, fun _ => by simp [dotProduct]⟩, ?_⟩
      simp [lovaszValV, dotProduct]
    | succ m ih =>
      obtain ⟨dm, um, cm, ⟨hum1, hcm1, hum_orth, hum_ne⟩, hMle⟩ := ih
      let e := finProdFinEquiv (m := d) (n := dm)
      let u' : (Fin (m + 1) → V) → Fin (d * dm) → ℝ := fun x idx =>
        u (x 0) (e.symm idx).1 * um (fun r => x r.succ) (e.symm idx).2
      let c' : Fin (d * dm) → ℝ := fun idx => c (e.symm idx).1 * cm (e.symm idx).2
      have hdot : ∀ (a₁ a₂ : Fin d → ℝ) (b₁ b₂ : Fin dm → ℝ),
          dotProduct (fun idx => a₁ (e.symm idx).1 * b₁ (e.symm idx).2)
            (fun idx => a₂ (e.symm idx).1 * b₂ (e.symm idx).2) =
          dotProduct a₁ a₂ * dotProduct b₁ b₂ := fun a₁ a₂ b₁ b₂ => by
        unfold dotProduct
        rw [← e.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        calc ∑ r : Fin d, ∑ s : Fin dm, a₁ r * b₁ s * (a₂ r * b₂ s)
            = ∑ r : Fin d, (a₁ r * a₂ r) * ∑ s : Fin dm, b₁ s * b₂ s :=
              Finset.sum_congr rfl fun r _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
          _ = (∑ r : Fin d, a₁ r * a₂ r) * ∑ s : Fin dm, b₁ s * b₂ s :=
              (Finset.sum_mul _ _ _).symm
      have hrep : IsOrthoRepV (strongPowV adj (m + 1)) u' c' := by
        refine ⟨fun x => by rw [hdot, hu1, hum1, mul_one],
          by rw [hdot, hc1, hcm1, mul_one], ?_,
          fun x => by rw [hdot]; exact mul_ne_zero (hne _) (hum_ne _)⟩
        intro x y hxy hna
        rw [hdot]
        simp only [strongPowV, decide_eq_false_iff_not, not_and, not_forall, not_or] at hna
        obtain ⟨r, hne_r, hadj_r⟩ := hna hxy
        have hadj_b : adj (x r) (y r) = false := by
          cases h : adj (x r) (y r) <;> simp_all
        cases r using Fin.cases with
        | zero => rw [horth (x 0) (y 0) hne_r hadj_b, zero_mul]
        | succ s =>
          have htx : (fun t : Fin m => x t.succ) ≠ (fun t : Fin m => y t.succ) := fun h =>
            hne_r (congrFun h s)
          have hna_t : strongPowV adj m (fun t => x t.succ) (fun t => y t.succ) = false := by
            simp only [strongPowV, decide_eq_false_iff_not, not_and, not_forall, not_or]
            exact fun _ => ⟨s, hne_r, hadj_r⟩
          rw [hum_orth _ _ htx hna_t, mul_zero]
      have hval : lovaszValV u' c' ≤ (lovaszValV u c) ^ (m + 1) := by
        refine Finset.sup'_le _ _ fun x _ => ?_
        rw [hdot, mul_pow, show (1 : ℝ) / ((dotProduct c (u (x 0))) ^ 2 *
            (dotProduct cm (um fun r => x r.succ)) ^ 2) =
          (1 / (dotProduct c (u (x 0))) ^ 2) * (1 / (dotProduct cm (um fun r => x r.succ)) ^ 2)
          by ring,
          show lovaszValV u c ^ (m + 1) = lovaszValV u c * lovaszValV u c ^ m from pow_succ' _ _]
        have hhead : 1 / (dotProduct c (u (x 0))) ^ 2 ≤ lovaszValV u c :=
          Finset.le_sup' (fun i => 1 / (dotProduct c (u i)) ^ 2) (Finset.mem_univ (x 0))
        have htail : 1 / (dotProduct cm (um fun r => x r.succ)) ^ 2 ≤ lovaszValV u c ^ m :=
          le_trans (Finset.le_sup' (fun y => 1 / (dotProduct cm (um y)) ^ 2)
            (Finset.mem_univ (fun r => x r.succ))) hMle
        exact mul_le_mul hhead htail (by positivity) hMpos.le
      exact ⟨d * dm, u', c', hrep, hval⟩
  obtain ⟨dk, uk, ck, hrepk, hvalk⟩ := hpow_rep k
  have h1 : (indepNumV (strongPowV adj k) : ℝ) ≤ (lovaszValV u c) ^ k :=
    le_trans (lovasz_lower (strongPowV adj k) uk ck hrepk) hvalk
  refine ⟨h1, fun hk => ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (indepNumV (strongPowV adj k) : ℝ) ^ (1 / (k : ℝ))
      ≤ ((lovaszValV u c) ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
    _ = lovaszValV u c := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le, mul_one_div_cancel hkpos.ne',
          Real.rpow_one]

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (`lovasz_theta_shannon_capacity_and_c5`)**:
    (1) Lovász sandwich theorem `α(G) ≤ ϑ(u, c) ≤ χ̄(G)`;
    (2) Strong-product submultiplicativity `ϑ(G₁ ⊠ G₂) ≤ ϑ(G₁) ϑ(G₂)` & `α(G^⊠k)^{1/k} ≤ ϑ(G)`;
    (3) Lovász–Hoffman spectral bound for `d`-regular graphs reusing `A47.IsRegularAdj`/`quadBilin`;
    (4) Exact Shannon capacity **`Θ(C₅) = √5`** (`α(C₅) = 2`, `α(C₅^⊠(2k)) = 5^k`, `IsGreatest`). -/
theorem lovasz_theta_shannon_capacity_and_c5 :
    -- (1a) Lovász lower bound: `α(G) ≤ ϑ(u, c)` for any orthonormal rep
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}
      (adj : V → V → Bool) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthoRepV adj u c → (indepNumV adj : ℝ) ≤ lovaszValV u c) ∧
    -- (1b) Lovász upper bound: clique cover by `k` cliques yields `ϑ(u, c) = k`
    (∀ {V : Type*} [Fintype V] [Nonempty V] {k : ℕ}
      (adj : V → V → Bool) (col : V → Fin k),
      (∀ i j : V, i ≠ j → col i = col j → adj i j = true) →
      ∃ (u : V → Fin k → ℝ) (c : Fin k → ℝ),
        IsOrthoRepV adj u c ∧ lovaszValV u c = (k : ℝ)) ∧
    -- (2) Strong-product submultiplicativity & `k`-th root Shannon capacity bound
    (∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
      [Nonempty V₁] [Nonempty V₂] {d₁ d₂ : ℕ}
      (adj₁ : V₁ → V₁ → Bool) (adj₂ : V₂ → V₂ → Bool)
      (u₁ : V₁ → Fin d₁ → ℝ) (c₁ : Fin d₁ → ℝ)
      (u₂ : V₂ → Fin d₂ → ℝ) (c₂ : Fin d₂ → ℝ),
      IsOrthoRepV adj₁ u₁ c₁ → IsOrthoRepV adj₂ u₂ c₂ →
      ∃ (u : V₁ × V₂ → Fin (d₁ * d₂) → ℝ) (c : Fin (d₁ * d₂) → ℝ),
        IsOrthoRepV (strongProdV adj₁ adj₂) u c ∧
        lovaszValV u c ≤ lovaszValV u₁ c₁ * lovaszValV u₂ c₂) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}
      (adj : V → V → Bool) (u : V → Fin d → ℝ) (c : Fin d → ℝ) (k : ℕ),
      IsOrthoRepV adj u c →
      (indepNumV (strongPowV adj k) : ℝ) ≤ (lovaszValV u c) ^ k ∧
      (1 ≤ k → (indepNumV (strongPowV adj k) : ℝ) ^ (1 / (k : ℝ)) ≤ lovaszValV u c)) ∧
    -- (3) Lovász–Hoffman spectral bound (reusing `A47.IsRegularAdj`, `quadBilin`, `normSq`)
    (∀ {n : ℕ} (adj : Fin n → Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℝ)
      (d lam_min : ℝ), 0 < n → A47.IsRegularAdj A d →
      (∀ u, A u u = 0) →
      (∀ u v, u ≠ v → adj u v = false → A u v = 0) →
      0 ≤ d → lam_min < 0 →
      (∀ x : Fin n → ℝ, lam_min * A47.normSq x ≤ A47.quadBilin A x x) →
      let t := (n : ℝ) / (d - lam_min)
      let B : Matrix (Fin n) (Fin n) ℝ := fun u v => 1 - t * A u v
      (∀ u, B u u = 1) ∧
      (∀ u v, u ≠ v → adj u v = false → B u v = 1) ∧
      (∀ x : Fin n → ℝ, A47.quadBilin B x x ≤
        ((n : ℝ) * (-lam_min) / (d - lam_min)) * A47.normSq x) ∧
      (indepNumV adj : ℝ) ≤ (n : ℝ) * (-lam_min) / (d - lam_min)) ∧
    -- (4) Exact Shannon capacity `Θ(C₅) = √5`
    ((∃ (u : ZMod 5 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
        IsOrthoRepV c5Adj u c ∧ lovaszValV u c = Real.sqrt 5) ∧
      indepNumV c5Adj = 2 ∧
      indepNumV (strongProdV c5Adj c5Adj) = 5 ∧
      (∀ k : ℕ, 1 ≤ k → indepNumV (strongPowV c5Adj (2 * k)) = 5 ^ k) ∧
      IsGreatest {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧
        r = (indepNumV (strongPowV c5Adj k) : ℝ) ^ (1 / (k : ℝ))} (Real.sqrt 5)) := by
  refine ⟨fun adj u c h => lovasz_lower adj u c h, ?_, ?_,
    fun adj u c k h => lovasz_pow_bound adj u c k h, ?_, ?_⟩
  · -- (1b) Clique cover upper bound `ϑ = k`
    intro V _ _ k adj col hcol
    have hkpos : 0 < k := Fin.pos (col (Classical.arbitrary V))
    have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
    let u : V → Fin k → ℝ := fun i r => if r = col i then 1 else 0
    let c : Fin k → ℝ := fun _ => 1 / Real.sqrt (k : ℝ)
    have hc_dot : ∀ i : V, dotProduct c (u i) = 1 / Real.sqrt (k : ℝ) := fun i => by
      simp [dotProduct, c, u]
    have hrep : IsOrthoRepV adj u c := by
      refine ⟨fun i => by simp [dotProduct, u], ?_, ?_,
        fun i => by rw [hc_dot]; positivity⟩
      · simp only [dotProduct, c, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [show (1 / Real.sqrt (k : ℝ)) * (1 / Real.sqrt (k : ℝ)) = 1 / (k : ℝ) by
          rw [← sq, one_div, inv_pow, Real.sq_sqrt hkr.le, one_div]]
        field_simp [hkr.ne']
      · intro i j hij hna
        have hne : col i ≠ col j := fun heq => by
          have := hcol i j hij heq; simp [hna] at this
        simp [dotProduct, u, hne.symm]
    have hval : lovaszValV u c = (k : ℝ) := by
      unfold lovaszValV
      have heq : (fun i : V => 1 / (dotProduct c (u i)) ^ 2) = fun _ : V => (k : ℝ) :=
        funext fun i => by
          rw [hc_dot, div_pow, one_pow, Real.sq_sqrt hkr.le]; field_simp [hkr.ne']
      rw [heq]; exact Finset.sup'_const _ _
    exact ⟨u, c, hrep, hval⟩
  · -- (2) Strong-product submultiplicativity
    intro V₁ V₂ _ _ _ _ _ _ d₁ d₂ adj₁ adj₂ u₁ c₁ u₂ c₂ ⟨hu1, hc1, ho1, hn1⟩ ⟨hu2, hc2, ho2, hn2⟩
    let e := finProdFinEquiv (m := d₁) (n := d₂)
    let u : V₁ × V₂ → Fin (d₁ * d₂) → ℝ := fun p idx =>
      u₁ p.1 (e.symm idx).1 * u₂ p.2 (e.symm idx).2
    let c : Fin (d₁ * d₂) → ℝ := fun idx => c₁ (e.symm idx).1 * c₂ (e.symm idx).2
    have hdot : ∀ (a₁ a₂ : Fin d₁ → ℝ) (b₁ b₂ : Fin d₂ → ℝ),
        dotProduct (fun idx => a₁ (e.symm idx).1 * b₁ (e.symm idx).2)
          (fun idx => a₂ (e.symm idx).1 * b₂ (e.symm idx).2) =
        dotProduct a₁ a₂ * dotProduct b₁ b₂ := fun a₁ a₂ b₁ b₂ => by
      unfold dotProduct; rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      calc ∑ r : Fin d₁, ∑ s : Fin d₂, a₁ r * b₁ s * (a₂ r * b₂ s)
          = ∑ r : Fin d₁, (a₁ r * a₂ r) * ∑ s : Fin d₂, b₁ s * b₂ s :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
        _ = (∑ r : Fin d₁, a₁ r * a₂ r) * ∑ s : Fin d₂, b₁ s * b₂ s :=
            (Finset.sum_mul _ _ _).symm
    have hrep : IsOrthoRepV (strongProdV adj₁ adj₂) u c := by
      refine ⟨fun p => by rw [hdot, hu1, hu2, mul_one],
        by rw [hdot, hc1, hc2, mul_one], ?_,
        fun p => by rw [hdot]; exact mul_ne_zero (hn1 _) (hn2 _)⟩
      intro p q hpq hna
      rw [hdot]
      simp only [strongProdV, decide_eq_false_iff_not, not_and, not_or] at hna
      by_cases h1 : p.1 = q.1 ∨ adj₁ p.1 q.1 = true
      · have ⟨hne2, ha2⟩ := hna hpq h1
        have hf2 : adj₂ p.2 q.2 = false := by cases h : adj₂ p.2 q.2 <;> simp_all
        rw [ho2 p.2 q.2 hne2 hf2, mul_zero]
      · push_neg at h1
        have hf1 : adj₁ p.1 q.1 = false := by cases h : adj₁ p.1 q.1 <;> simp_all
        rw [ho1 p.1 q.1 h1.1 hf1, zero_mul]
    have hval : lovaszValV u c ≤ lovaszValV u₁ c₁ * lovaszValV u₂ c₂ := by
      refine Finset.sup'_le _ _ fun p _ => ?_
      rw [hdot, mul_pow, show (1 : ℝ) / ((dotProduct c₁ (u₁ p.1)) ^ 2 *
          (dotProduct c₂ (u₂ p.2)) ^ 2) =
        (1 / (dotProduct c₁ (u₁ p.1)) ^ 2) * (1 / (dotProduct c₂ (u₂ p.2)) ^ 2) by ring]
      exact mul_le_mul
        (Finset.le_sup' (fun i => 1 / (dotProduct c₁ (u₁ i)) ^ 2) (Finset.mem_univ p.1))
        (Finset.le_sup' (fun j => 1 / (dotProduct c₂ (u₂ j)) ^ 2) (Finset.mem_univ p.2))
        (by positivity)
        (le_trans (by positivity)
          (Finset.le_sup' (fun i => 1 / (dotProduct c₁ (u₁ i)) ^ 2) (Finset.mem_univ p.1)))
    exact ⟨u, c, hrep, hval⟩
  · -- (3) Lovász–Hoffman spectral bound (`A57 × A47`)
    intro n adj A d lam_min hn hreg hdiag hna hd_nn hlam_neg hlam_lb
    have hden_pos : 0 < d - lam_min := by linarith
    set t : ℝ := (n : ℝ) / (d - lam_min)
    set B : Matrix (Fin n) (Fin n) ℝ := fun u v => 1 - t * A u v
    have ht_pos : 0 < t := div_pos (Nat.cast_pos.mpr hn) hden_pos
    have hquad : ∀ x : Fin n → ℝ,
        A47.quadBilin B x x ≤ ((n : ℝ) * (-lam_min) / (d - lam_min)) * A47.normSq x := by
      intro x
      have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      set μ : ℝ := (∑ u : Fin n, x u) / (n : ℝ)
      let y : Fin n → ℝ := fun u => x u - μ
      have hysum : ∑ u : Fin n, y u = 0 := by
        simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, μ]; field_simp [hnr.ne']; ring
      have hns_split : A47.normSq x = (n : ℝ) * μ ^ 2 + A47.normSq y := by
        simp only [A47.normSq, show ∀ u, x u = μ + y u from fun u => by simp [y]]
        calc ∑ u : Fin n, (μ + y u) ^ 2
            = ∑ u : Fin n, (μ ^ 2 + 2 * μ * y u + (y u) ^ 2) :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = (n : ℝ) * μ ^ 2 + 2 * μ * (∑ u : Fin n, y u) + ∑ u : Fin n, (y u) ^ 2 := by
              simp [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = (n : ℝ) * μ ^ 2 + ∑ u : Fin n, (y u) ^ 2 := by rw [hysum]; ring
      have hA_split : A47.quadBilin A x x = d * (n : ℝ) * μ ^ 2 + A47.quadBilin A y y := by
        have h11 : ∑ u : Fin n, ∑ v : Fin n, μ * A u v * μ = d * (n : ℝ) * μ ^ 2 := by
          have : ∀ u : Fin n, ∑ v : Fin n, μ * A u v * μ = d * μ ^ 2 := fun u => by
            calc ∑ v : Fin n, μ * A u v * μ = (∑ v : Fin n, A u v) * μ ^ 2 := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
              _ = d * μ ^ 2 := by rw [hreg.2 u]
          simp [this]; ring
        have h1y : ∑ u : Fin n, ∑ v : Fin n, μ * A u v * y v = 0 := by
          rw [Finset.sum_comm]
          calc ∑ v : Fin n, ∑ u : Fin n, μ * A u v * y v
              = ∑ v : Fin n, μ * d * y v := Finset.sum_congr rfl fun v _ => by
                have hcol : ∑ u : Fin n, A u v = d := by simpa [hreg.1] using hreg.2 v
                calc ∑ u : Fin n, μ * A u v * y v = μ * (∑ u : Fin n, A u v) * y v := by
                      rw [Finset.mul_sum, Finset.sum_mul]
                  _ = μ * d * y v := by rw [hcol]
            _ = μ * d * ∑ v : Fin n, y v := (Finset.mul_sum _ _ _).symm
            _ = 0 := by rw [hysum, mul_zero]
        have hy1 : ∑ u : Fin n, ∑ v : Fin n, y u * A u v * μ = 0 := by
          calc ∑ u : Fin n, ∑ v : Fin n, y u * A u v * μ
              = ∑ u : Fin n, y u * d * μ := Finset.sum_congr rfl fun u _ => by
                calc ∑ v : Fin n, y u * A u v * μ = y u * (∑ v : Fin n, A u v) * μ := by
                      rw [Finset.mul_sum, Finset.sum_mul]
                  _ = y u * d * μ := by rw [hreg.2 u]
            _ = (d * μ) * ∑ u : Fin n, y u := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
            _ = 0 := by rw [hysum, mul_zero]
        simp only [A47.quadBilin, show ∀ u, x u = μ + y u from fun u => by simp [y]]
        have hexp : ∑ u : Fin n, ∑ v : Fin n, (μ + y u) * A u v * (μ + y v) =
            (∑ u : Fin n, ∑ v : Fin n, μ * A u v * μ) +
            (∑ u : Fin n, ∑ v : Fin n, μ * A u v * y v) +
            (∑ u : Fin n, ∑ v : Fin n, y u * A u v * μ) +
            (∑ u : Fin n, ∑ v : Fin n, y u * A u v * y v) := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
        rw [hexp, h11, h1y, hy1]; ring
      have hJ : ∑ u : Fin n, ∑ v : Fin n, x u * 1 * x v = (n : ℝ) ^ 2 * μ ^ 2 := by
        simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
        dsimp [μ]; field_simp [hnr.ne']
      have hB_eq : A47.quadBilin B x x = (n : ℝ) ^ 2 * μ ^ 2 - t * A47.quadBilin A x x := by
        simp only [A47.quadBilin, B]
        calc ∑ u : Fin n, ∑ v : Fin n, x u * (1 - t * A u v) * x v
            = ∑ u : Fin n, ∑ v : Fin n, x u * 1 * x v -
                t * ∑ u : Fin n, ∑ v : Fin n, x u * A u v * x v := by
              simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
          _ = (n : ℝ) ^ 2 * μ ^ 2 - t * A47.quadBilin A x x := by rw [hJ]; rfl
      have hcoef : (n : ℝ) - t * d = (n : ℝ) * (-lam_min) / (d - lam_min) := by
        dsimp [t]; field_simp [hden_pos.ne']; ring
      have hcoef2 : -t * lam_min = (n : ℝ) * (-lam_min) / (d - lam_min) := by
        dsimp [t]; field_simp [hden_pos.ne']
      rw [hB_eq, hA_split, hns_split]
      have hy_lb := hlam_lb y
      calc (n : ℝ) ^ 2 * μ ^ 2 - t * (d * (n : ℝ) * μ ^ 2 + A47.quadBilin A y y)
          = ((n : ℝ) - t * d) * ((n : ℝ) * μ ^ 2) + (-t) * A47.quadBilin A y y := by ring
        _ ≤ ((n : ℝ) - t * d) * ((n : ℝ) * μ ^ 2) + (-t) * (lam_min * A47.normSq y) := by
              nlinarith
        _ = ((n : ℝ) * (-lam_min) / (d - lam_min)) * ((n : ℝ) * μ ^ 2 + A47.normSq y) := by
              rw [hcoef, show -t * (lam_min * A47.normSq y) = (-t * lam_min) * A47.normSq y by ring,
                hcoef2]; ring
    refine ⟨fun u => by simp [hdiag u], fun u v hne hf => by simp [hna u v hne hf], hquad, ?_⟩
    classical
    have hval_nn : 0 ≤ (n : ℝ) * (-lam_min) / (d - lam_min) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) hden_pos.le
    refine le_trans (Nat.cast_le.mpr (Finset.sup_le fun S hmem => Nat.le_floor ?_))
      (Nat.floor_le hval_nn)
    by_cases hSe : S.card = 0
    · simp only [hSe, Nat.cast_zero]; exact hval_nn
    · have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hSe)
      let x : Fin n → ℝ := fun u => if u ∈ S then 1 else 0
      have hq := hquad x
      have hL : A47.quadBilin B x x = (S.card : ℝ) ^ 2 := by
        simp only [A47.quadBilin, x]
        calc ∑ u : Fin n, ∑ v : Fin n, (if u ∈ S then (1 : ℝ) else 0) * B u v *
                (if v ∈ S then (1 : ℝ) else 0)
            = ∑ u : Fin n, if u ∈ S then ∑ v ∈ S, B u v else 0 :=
              Finset.sum_congr rfl fun u _ => by
                by_cases hu : u ∈ S <;> simp [hu]
          _ = ∑ u ∈ S, ∑ v ∈ S, B u v := by
              rw [← Finset.sum_filter]; simp
          _ = ∑ _u ∈ S, ∑ _v ∈ S, (1 : ℝ) :=
              Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
                by_cases huv : u = v
                · subst huv; simp [B, hdiag u]
                · simp [B, hna u v huv ((Finset.mem_filter.mp hmem).2 u hu v hv huv)]
          _ = (S.card : ℝ) ^ 2 := by simp [sq]
      have hR : A47.normSq x = (S.card : ℝ) := by
        simp [A47.normSq, x]
      rw [hL, hR] at hq
      nlinarith
  · -- (4) Exact Shannon capacity `Θ(C₅) = √5`
    have hs5pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hs5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    let h : ℝ := Real.sqrt (1 / Real.sqrt 5)
    let r : ℝ := Real.sqrt (1 - 1 / Real.sqrt 5)
    have hinv_lt1 : 1 / Real.sqrt 5 < 1 := (div_lt_one hs5pos).mpr (by nlinarith)
    have hh2 : h ^ 2 = 1 / Real.sqrt 5 := Real.sq_sqrt (by positivity)
    have hr2 : r ^ 2 = 1 - 1 / Real.sqrt 5 := Real.sq_sqrt (by linarith)
    have hhpos : 0 < h := Real.sqrt_pos.mpr (by positivity)
    let u5 : ZMod 5 → Fin 3 → ℝ := fun k =>
      ![r * Real.cos (2 * Real.pi * (k.val : ℝ) / 5),
        r * Real.sin (2 * Real.pi * (k.val : ℝ) / 5), h]
    let c5 : Fin 3 → ℝ := ![0, 0, 1]
    have hdot5 : ∀ i j : ZMod 5, dotProduct (u5 i) (u5 j) =
        r ^ 2 * Real.cos (2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / 5) + h ^ 2 := by
      intro i j
      have hsub : 2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / 5 =
          2 * Real.pi * (i.val : ℝ) / 5 - 2 * Real.pi * (j.val : ℝ) / 5 := by ring
      unfold dotProduct
      rw [Fin.sum_univ_three]
      change r * Real.cos (2 * Real.pi * (i.val : ℝ) / 5) *
          (r * Real.cos (2 * Real.pi * (j.val : ℝ) / 5)) +
          r * Real.sin (2 * Real.pi * (i.val : ℝ) / 5) *
          (r * Real.sin (2 * Real.pi * (j.val : ℝ) / 5)) + h * h =
        r ^ 2 * Real.cos (2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / 5) + h ^ 2
      rw [hsub, Real.cos_sub]; ring
    have hrep5 : IsOrthoRepV c5Adj u5 c5 := by
      refine ⟨fun i => by rw [hdot5]; simp [Real.cos_zero, hr2, hh2],
        by simp [dotProduct, Fin.sum_univ_three, c5], ?_,
        fun i => by simp [dotProduct, Fin.sum_univ_three, c5, u5, hhpos.ne']⟩
      intro i j hij hna
      rw [hdot5]
      have hcos_eq : Real.cos (2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / 5) =
          Real.cos (4 * Real.pi / 5) := by
        have hd : ∀ a b : ZMod 5, a ≠ b → c5Adj a b = false →
            (a.val : ℤ) - (b.val : ℤ) = 2 ∨ (a.val : ℤ) - (b.val : ℤ) = -2 ∨
            (a.val : ℤ) - (b.val : ℤ) = 3 ∨ (a.val : ℤ) - (b.val : ℤ) = -3 := by decide
        have hdiff : ((i.val : ℝ) - (j.val : ℝ)) = 2 ∨ ((i.val : ℝ) - (j.val : ℝ)) = -2 ∨
            ((i.val : ℝ) - (j.val : ℝ)) = 3 ∨ ((i.val : ℝ) - (j.val : ℝ)) = -3 := by
          exact_mod_cast hd i j hij hna
        rcases hdiff with h | h | h | h <;> rw [h]
        · congr 1; ring
        · rw [show (2 * Real.pi * (-2) / 5 : ℝ) = -(4 * Real.pi / 5) by ring, Real.cos_neg]
        · rw [show (2 * Real.pi * 3 / 5 : ℝ) = 2 * Real.pi - 4 * Real.pi / 5 by ring,
              Real.cos_two_pi_sub]
        · rw [show (2 * Real.pi * (-3) / 5 : ℝ) = -(2 * Real.pi - 4 * Real.pi / 5) by ring,
              Real.cos_neg, Real.cos_two_pi_sub]
      rw [hcos_eq, cos_four_pi_div_five, hr2, hh2]
      field_simp [hs5pos.ne']; nlinarith [hs5sq]
    have hval5 : lovaszValV u5 c5 = Real.sqrt 5 := by
      unfold lovaszValV
      have heq : (fun i : ZMod 5 => 1 / (dotProduct c5 (u5 i)) ^ 2) =
          fun _ : ZMod 5 => Real.sqrt 5 := funext fun i => by
        have hcui : dotProduct c5 (u5 i) = h := by
          simp [dotProduct, Fin.sum_univ_three, c5, u5]
        rw [hcui, hh2]; field_simp [hs5pos.ne']
      rw [heq]; exact Finset.sup'_const _ _
    -- `α(C₅) = 2`
    have halpha5 : indepNumV c5Adj = 2 := by
      have hge2 : 2 ≤ indepNumV c5Adj := by
        classical
        have hmem : ({0, 2} : Finset (ZMod 5)) ∈ Finset.univ.filter (IsIndepV c5Adj) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsIndepV]; decide
        exact le_trans (by decide : 2 ≤ ({0, 2} : Finset (ZMod 5)).card)
          (Finset.le_sup (f := Finset.card) hmem)
      have hle2 : (indepNumV c5Adj : ℝ) ≤ Real.sqrt 5 := hval5 ▸ lovasz_lower c5Adj u5 c5 hrep5
      have hlt3 : indepNumV c5Adj < 3 := by
        by_contra h; push_neg at h
        have h3r : (3 : ℝ) ≤ (indepNumV c5Adj : ℝ) := Nat.cast_le.mpr h
        nlinarith [hs5sq]
      omega
    -- Explicit 5-element independent set in `C₅ ⊠ C₅`
    let S5 : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)}
    have hS5_card : S5.card = 5 := by decide
    have hS5_ind : IsIndepV (strongProdV c5Adj c5Adj) S5 := by
      intro p hp q hq hpq
      have hdec : ∀ a b : ZMod 5 × ZMod 5,
          a ∈ ({(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)} : Finset (ZMod 5 × ZMod 5)) →
          b ∈ ({(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)} : Finset (ZMod 5 × ZMod 5)) →
          a ≠ b → strongProdV c5Adj c5Adj a b = false := by decide
      exact hdec p q hp hq hpq
    have halpha25 : indepNumV (strongProdV c5Adj c5Adj) = 5 := by
      classical
      have hge5 : 5 ≤ indepNumV (strongProdV c5Adj c5Adj) := by
        have hmem : S5 ∈ Finset.univ.filter (IsIndepV (strongProdV c5Adj c5Adj)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ S5, hS5_ind⟩
        exact le_trans (by omega : 5 ≤ S5.card) (Finset.le_sup (f := Finset.card) hmem)
      have hle5_r : (indepNumV (strongProdV c5Adj c5Adj) : ℝ) ≤ 5 := by
        have heq := lovasz_pow_bound c5Adj u5 c5 2 hrep5
        rw [hval5, hs5sq] at heq
        -- Bridge `strongPowV c5Adj 2` ↔ `strongProdV c5Adj c5Adj`
        let e2 : (Fin 2 → ZMod 5) ≃ (ZMod 5 × ZMod 5) :=
          ⟨fun x => (x 0, x 1), fun p => ![p.1, p.2],
           fun x => by ext i; fin_cases i <;> rfl,
           fun p => by ext <;> rfl⟩
        have hmem2 : S5.image e2.symm ∈ Finset.univ.filter (IsIndepV (strongPowV c5Adj 2)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx y hy hxy => ?_⟩
          obtain ⟨px, hpx, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨py, hpy, rfl⟩ := Finset.mem_image.mp hy
          have hne_p : px ≠ py := fun h => hxy (congrArg e2.symm h)
          have hna := hS5_ind px hpx py hpy hne_p
          simp only [strongProdV, decide_eq_false_iff_not, not_and, not_or] at hna
          simp only [strongPowV, decide_eq_false_iff_not, not_and, not_forall, not_or]
          intro _
          by_cases h1 : px.1 = py.1 ∨ c5Adj px.1 py.1 = true
          · exact ⟨1, by simpa [e2] using (hna hne_p h1).1,
              by simpa [e2] using (hna hne_p h1).2⟩
          · push_neg at h1
            exact ⟨0, by simpa [e2] using h1.1, by simpa [e2] using h1.2⟩
        have hge2 : 5 ≤ indepNumV (strongPowV c5Adj 2) := by
          have hc := Finset.card_image_of_injective S5 e2.symm.injective
          exact le_trans (by omega : 5 ≤ (S5.image e2.symm).card)
            (Finset.le_sup (f := Finset.card) hmem2)
        have : indepNumV (strongProdV c5Adj c5Adj) ≤ 5 := by
          have hmap : ∀ S : Finset (ZMod 5 × ZMod 5), IsIndepV (strongProdV c5Adj c5Adj) S →
              S.card ≤ indepNumV (strongPowV c5Adj 2) := fun S hS => by
            have hm : S.image e2.symm ∈ Finset.univ.filter (IsIndepV (strongPowV c5Adj 2)) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx y hy hxy => ?_⟩
              obtain ⟨px, hpx, rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨py, hpy, rfl⟩ := Finset.mem_image.mp hy
              have hne_p : px ≠ py := fun h => hxy (congrArg e2.symm h)
              have hna := hS px hpx py hpy hne_p
              simp only [strongProdV, decide_eq_false_iff_not, not_and, not_or] at hna
              simp only [strongPowV, decide_eq_false_iff_not, not_and, not_forall, not_or]
              intro _
              by_cases h1 : px.1 = py.1 ∨ c5Adj px.1 py.1 = true
              · exact ⟨1, by simpa [e2] using (hna hne_p h1).1,
                  by simpa [e2] using (hna hne_p h1).2⟩
              · push_neg at h1
                exact ⟨0, by simpa [e2] using h1.1, by simpa [e2] using h1.2⟩
            exact (Finset.card_image_of_injective S e2.symm.injective) ▸
              Finset.le_sup (f := Finset.card) hm
          exact le_trans (Finset.sup_le fun S hmem => hmap S (Finset.mem_filter.mp hmem).2)
            (Nat.cast_le.mp heq.1)
        exact Nat.cast_le.mpr this
      have hle5 : indepNumV (strongProdV c5Adj c5Adj) ≤ 5 := by exact_mod_cast hle5_r
      omega
    -- Exact `α(C₅^⊠(2k)) = 5^k` for all `k ≥ 1`
    have hpow2k : ∀ k : ℕ, 1 ≤ k → indepNumV (strongPowV c5Adj (2 * k)) = 5 ^ k := by
      intro k _
      have hup_r : (indepNumV (strongPowV c5Adj (2 * k)) : ℝ) ≤ (5 : ℝ) ^ k := by
        have h := (lovasz_pow_bound c5Adj u5 c5 (2 * k) hrep5).1
        rw [hval5, pow_mul, hs5sq] at h; exact h
      have hup : indepNumV (strongPowV c5Adj (2 * k)) ≤ 5 ^ k := by exact_mod_cast hup_r
      -- Embed `Fin k → S5` into `Fin (2 * k) → ZMod 5`
      let emb : (Fin k → S5) → (Fin (2 * k) → ZMod 5) := fun f idx =>
        if idx.val % 2 = 0 then (f ⟨idx.val / 2, by omega⟩).val.1
        else (f ⟨idx.val / 2, by omega⟩).val.2
      have hemb_inj : Function.Injective emb := by
        intro f g h; ext r
        · have h0 := congrFun h ⟨2 * r.val, by omega⟩
          simp only [emb, show (2 * r.val) % 2 = 0 by omega, if_true,
            show (2 * r.val) / 2 = r.val by omega] at h0
          exact h0
        · have h1 := congrFun h ⟨2 * r.val + 1, by omega⟩
          simp only [emb, show (2 * r.val + 1) % 2 ≠ 0 by omega, if_false,
            show (2 * r.val + 1) / 2 = r.val by omega] at h1
          exact h1
      have hT_ind : IsIndepV (strongPowV c5Adj (2 * k)) (Finset.univ.image emb) := by
        intro x hx y hy hxy
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
        have hfg : f ≠ g := fun h => hxy (congrArg emb h)
        have ⟨r, hr⟩ : ∃ r : Fin k, f r ≠ g r := Function.ne_iff.mp hfg
        have hne_p : (f r).val ≠ (g r).val := fun h => hr (Subtype.ext h)
        have hna := hS5_ind (f r).val (f r).property (g r).val (g r).property hne_p
        simp only [strongProdV, decide_eq_false_iff_not, not_and, not_or] at hna
        simp only [strongPowV, decide_eq_false_iff_not, not_and, not_forall, not_or]
        intro _
        by_cases h1 : (f r).val.1 = (g r).val.1 ∨ c5Adj (f r).val.1 (g r).val.1 = true
        · refine ⟨⟨2 * r.val + 1, by omega⟩, ?_, ?_⟩
          · simp only [emb, show (2 * r.val + 1) % 2 ≠ 0 by omega, if_false,
              show (2 * r.val + 1) / 2 = r.val by omega]
            exact (hna hne_p h1).1
          · simp only [emb, show (2 * r.val + 1) % 2 ≠ 0 by omega, if_false,
              show (2 * r.val + 1) / 2 = r.val by omega]
            exact (hna hne_p h1).2
        · push_neg at h1
          refine ⟨⟨2 * r.val, by omega⟩, ?_, ?_⟩
          · simp only [emb, show (2 * r.val) % 2 = 0 by omega, if_true,
              show (2 * r.val) / 2 = r.val by omega]
            exact h1.1
          · simp only [emb, show (2 * r.val) % 2 = 0 by omega, if_true,
              show (2 * r.val) / 2 = r.val by omega]
            exact h1.2
      classical
      have hmem : Finset.univ.image emb ∈ Finset.univ.filter (IsIndepV (strongPowV c5Adj (2 * k))) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_ind⟩
      have hcard : (Finset.univ.image emb).card = 5 ^ k := by
        rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_coe, hS5_card, Fintype.card_fin]
      have hlo : 5 ^ k ≤ indepNumV (strongPowV c5Adj (2 * k)) :=
        hcard ▸ Finset.le_sup (f := Finset.card) hmem
      omega
    have hgreat : IsGreatest {s : ℝ | ∃ k : ℕ, 1 ≤ k ∧
        s = (indepNumV (strongPowV c5Adj k) : ℝ) ^ (1 / (k : ℝ))} (Real.sqrt 5) := by
      refine ⟨⟨2, by omega, ?_⟩, ?_⟩
      · have h2 := hpow2k 1 le_rfl
        simp only [pow_one] at h2
        rw [h2, Nat.cast_ofNat, show (1 : ℝ) / ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 by norm_num,
          Real.sqrt_eq_rpow]
      · rintro s ⟨k, hk, rfl⟩
        exact hval5 ▸ (lovasz_pow_bound c5Adj u5 c5 k hrep5).2 hk
    exact ⟨⟨u5, c5, hrep5, hval5⟩, halpha5, halpha25, hpow2k, hgreat⟩

/-! ## Section 3: Tropp OMP Exact Recovery Condition + Coherence Bridge & Khatri–Rao / Kruskal (`A57 × A44`) -/

/-- Column submatrix `D_S` indexed by subtype `{j : Fin m // j ∈ S}`. -/
def colSubmat {d m : ℕ} (D : Matrix (Fin d) (Fin m) ℝ) (S : Finset (Fin m)) :
    Matrix (Fin d) {j : Fin m // j ∈ S} ℝ :=
  fun r j => D r j.val

/-- Sub-Gram matrix `G_S = D_Sᵀ D_S`. -/
def gramSub {d m : ℕ} (D : Matrix (Fin d) (Fin m) ℝ) (S : Finset (Fin m)) :
    Matrix {j : Fin m // j ∈ S} {j : Fin m // j ∈ S} ℝ :=
  (colSubmat D S)ᵀ * colSubmat D S

/-- Mutual coherence between columns `i, j` of `D` (reuses `A44.gramEntry`). -/
def colGram {d m : ℕ} (D : Matrix (Fin d) (Fin m) ℝ) (i j : Fin m) : ℝ :=
  A44.gramEntry (fun c r => D r c) i j

/-- Tropp (2004) Exact Recovery Condition quantity `max_{j ∉ S} ‖(D_Sᵀ D_S)⁻¹ D_Sᵀ d_j‖₁`. -/
noncomputable def ercVec {d m : ℕ} (D : Matrix (Fin d) (Fin m) ℝ) (S : Finset (Fin m))
    (j : Fin m) : {i : Fin m // i ∈ S} → ℝ :=
  (gramSub D S)⁻¹.mulVec ((colSubmat D S)ᵀ.mulVec (fun r => D r j))

/-- Columnwise Khatri–Rao product `(A ⊙ B)_{(i, j), r} = A_{i, r} B_{j, r}` over any ring `K`. -/
def khatriRao {K : Type*} [CommRing K] {m₁ m₂ R : ℕ}
    (A : Matrix (Fin m₁) (Fin R) K) (B : Matrix (Fin m₂) (Fin R) K) :
    Matrix (Fin m₁ × Fin m₂) (Fin R) K :=
  fun p r => A p.1 r * B p.2 r

/-- Matrix `A` has Kruskal rank `≥ k`: every subset of `≤ k` columns is linearly independent. -/
def HasKRank {K : Type*} [CommRing K] {α : Type*} {R : ℕ} (A : Matrix α (Fin R) K) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin R), S.card ≤ k →
    LinearIndependent K (fun r : {j : Fin R // j ∈ S} => fun i : α => A i r.val)

/-- Existence of a linear functional separating a vector outside a finite-dim subspace. -/
private lemma exists_dual_sep {K : Type*} [Field K] {m : ℕ}
    (S : Finset (Fin m → K)) (v : Fin m → K) (hv : v ∉ Submodule.span K (S : Set (Fin m → K))) :
    ∃ φ : (Fin m → K) →ₗ[K] K, (∀ w ∈ S, φ w = 0) ∧ φ v = 1 := by
  set U := Submodule.span K (S : Set (Fin m → K))
  let q := U.mkQ v
  have hq : q ≠ 0 := by
    intro h0; exact hv ((Submodule.Quotient.mk_eq_zero U).mp h0)
  let φq : K →ₗ[K] (Fin m → K) ⧸ U := LinearMap.toSpanSingleton K _ q
  let L : Submodule K ((Fin m → K) ⧸ U) := LinearMap.range φq
  have heq_f : ∀ a b : K, a • q = b • q → a = b := fun a b h => by
    have : (a - b) • q = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hq)
  let eL : K ≃ₗ[K] L := LinearEquiv.ofBijective φq.rangeRestrict
    ⟨fun a b h => heq_f a b (congrArg Subtype.val h),
     fun ⟨_, hx⟩ => by
       obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hx
       exact ⟨a, Subtype.ext ha⟩⟩
  let ψ0 : L →ₗ[K] K := eL.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := ψ0.exists_extend
  refine ⟨ψ.comp U.mkQ, fun w hw => ?_, ?_⟩
  · have hmem : w ∈ U := Submodule.subset_span hw
    change ψ (Submodule.Quotient.mk w) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr hmem, map_zero]
  · have hmem : q ∈ L := ⟨1, by simp [φq]⟩
    change ψ q = 1
    have h1 : ψ q = ψ0 ⟨q, hmem⟩ := LinearMap.congr_fun hψ ⟨q, hmem⟩
    have h2 : ψ0 ⟨q, hmem⟩ = 1 := by
      apply eL.injective
      change eL (eL.symm ⟨q, hmem⟩) = eL 1
      rw [eL.apply_symm_apply]
      apply Subtype.ext
      change q = φq 1
      simp [φq]
    exact h1.trans h2

private lemma dual_sep2 {K : Type*} [Field K] {m : ℕ}
    (v : Fin 2 → Fin m → K) (hv : LinearIndependent K v) :
    (∃ φ : (Fin m → K) →ₗ[K] K, φ (v 0) = 1 ∧ φ (v 1) = 0) ∧
    (∃ ψ : (Fin m → K) →ₗ[K] K, ψ (v 0) = 0 ∧ ψ (v 1) = 1) := by
  classical
  have h0n : v 0 ∉ Submodule.span K (({v 1} : Finset (Fin m → K)) : Set (Fin m → K)) := by
    intro hm
    rw [Finset.coe_singleton, Submodule.mem_span_singleton] at hm
    obtain ⟨α, hα⟩ := hm
    have hc := Fintype.linearIndependent_iff.mp hv ![1, -α] (by
      ext i; simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      have := congrFun hα i; simp only [Pi.smul_apply, smul_eq_mul] at this
      linear_combination -this) 0
    simp at hc
  have h1n : v 1 ∉ Submodule.span K (({v 0} : Finset (Fin m → K)) : Set (Fin m → K)) := by
    intro hm
    rw [Finset.coe_singleton, Submodule.mem_span_singleton] at hm
    obtain ⟨α, hα⟩ := hm
    have hc := Fintype.linearIndependent_iff.mp hv ![-α, 1] (by
      ext i; simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      have := congrFun hα i; simp only [Pi.smul_apply, smul_eq_mul] at this
      linear_combination -this) 1
    simp at hc
  obtain ⟨φ, hφ0, hφ1⟩ := exists_dual_sep {v 1} (v 0) h0n
  obtain ⟨ψ, hψ0, hψ1⟩ := exists_dual_sep {v 0} (v 1) h1n
  exact ⟨⟨φ, hφ1, hφ0 _ (Finset.mem_singleton_self _)⟩,
    ⟨ψ, hψ0 _ (Finset.mem_singleton_self _), hψ1⟩⟩

private lemma kruskal_r2_unique.{u} {K : Type u} [Field K] {m₁ m₂ m₃ : ℕ}
    (a b : Fin 2 → Fin m₁ → K) (c d : Fin 2 → Fin m₂ → K) (e f : Fin 2 → Fin m₃ → K)
    (ha : LinearIndependent K a) (hb : LinearIndependent K b)
    (hc : LinearIndependent K c) (hd : LinearIndependent K d)
    (he : LinearIndependent K e) (hf : LinearIndependent K f)
    (heq : ∀ i j k, a 0 i * c 0 j * e 0 k + a 1 i * c 1 j * e 1 k =
      b 0 i * d 0 j * f 0 k + b 1 i * d 1 j * f 1 k) :
    ((∀ i j k, b 0 i * d 0 j * f 0 k = a 0 i * c 0 j * e 0 k) ∧
      (∀ i j k, b 1 i * d 1 j * f 1 k = a 1 i * c 1 j * e 1 k)) ∨
    ((∀ i j k, b 0 i * d 0 j * f 0 k = a 1 i * c 1 j * e 1 k) ∧
      (∀ i j k, b 1 i * d 1 j * f 1 k = a 0 i * c 0 j * e 0 k)) := by
  let _ := ha; let _ := hc
  obtain ⟨⟨φ0, hφ00, hφ01⟩, ⟨φ1, hφ10, hφ11⟩⟩ := dual_sep2 e he
  obtain ⟨⟨ψ0, hψ00, hψ01⟩, ⟨ψ1, hψ10, hψ11⟩⟩ := dual_sep2 d hd
  have happly_e : ∀ (φ : (Fin m₃ → K) →ₗ[K] K) (i : Fin m₁) (j : Fin m₂),
      a 0 i * c 0 j * φ (e 0) + a 1 i * c 1 j * φ (e 1) =
      b 0 i * d 0 j * φ (f 0) + b 1 i * d 1 j * φ (f 1) := fun φ i j => by
    have h : (a 0 i * c 0 j) • e 0 + (a 1 i * c 1 j) • e 1 =
        (b 0 i * d 0 j) • f 0 + (b 1 i * d 1 j) • f 1 := by
      ext k; simpa [mul_assoc] using heq i j k
    have := congrArg φ h
    simpa [map_add, map_smul, smul_eq_mul, mul_comm] using this
  have hr1_dich : ∀ (u : Fin m₁ → K) (w : Fin m₂ → K) (α₀ α₁ : K),
      (∀ i j, u i * w j = α₀ * (b 0 i * d 0 j) + α₁ * (b 1 i * d 1 j)) →
      α₀ = 0 ∨ α₁ = 0 := by
    intro u w α₀ α₁ h
    by_contra hboth; push_neg at hboth
    have h0 : ∀ i, α₀ * b 0 i = (ψ0 w) * u i := fun i => by
      have hv : (fun j => u i * w j) = (α₀ * b 0 i) • d 0 + (α₁ * b 1 i) • d 1 := by
        ext j; simpa [mul_assoc] using h i j
      have := congrArg ψ0 hv
      simp only [map_add, map_smul, smul_eq_mul, hψ00, hψ01, mul_one, mul_zero, add_zero] at this
      have hl : ψ0 (fun j => u i * w j) = u i * ψ0 w := by
        change ψ0 (u i • w) = _; rw [map_smul, smul_eq_mul]
      rw [hl] at this; linear_combination -this
    have h1 : ∀ i, α₁ * b 1 i = (ψ1 w) * u i := fun i => by
      have hv : (fun j => u i * w j) = (α₀ * b 0 i) • d 0 + (α₁ * b 1 i) • d 1 := by
        ext j; simpa [mul_assoc] using h i j
      have := congrArg ψ1 hv
      simp only [map_add, map_smul, smul_eq_mul, hψ10, hψ11, mul_one, mul_zero, zero_add] at this
      have hl : ψ1 (fun j => u i * w j) = u i * ψ1 w := by
        change ψ1 (u i • w) = _; rw [map_smul, smul_eq_mul]
      rw [hl] at this; linear_combination -this
    have hlin : (ψ1 w * α₀) • b 0 + (-(ψ0 w * α₁)) • b 1 = 0 := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination ψ1 w * h0 i - ψ0 w * h1 i
    have hz := Fintype.linearIndependent_iff.mp hb ![ψ1 w * α₀, -(ψ0 w * α₁)] (by
      simpa [Fin.sum_univ_two] using hlin)
    have hw0 : ψ0 w = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp (by simpa using hz 1))).resolve_right hboth.2
    have hb0z : b 0 = 0 := funext fun i => by
      have := h0 i; rw [hw0, zero_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hboth.1
    have hz0 := Fintype.linearIndependent_iff.mp hb ![1, 0] (by simp [Fin.sum_univ_two, hb0z]) 0
    simp at hz0
  have hE0 : ∀ i j, a 0 i * c 0 j = φ0 (f 0) * (b 0 i * d 0 j) + φ0 (f 1) * (b 1 i * d 1 j) :=
    fun i j => by have := happly_e φ0 i j; rw [hφ00, hφ01] at this; linear_combination this
  have hE1 : ∀ i j, a 1 i * c 1 j = φ1 (f 0) * (b 0 i * d 0 j) + φ1 (f 1) * (b 1 i * d 1 j) :=
    fun i j => by have := happly_e φ1 i j; rw [hφ10, hφ11] at this; linear_combination this
  have hf_span : ∀ s : Fin 2, f s = φ0 (f s) • e 0 + φ1 (f s) • e 1 := by
    intro s
    obtain ⟨⟨χ0, hχ00, hχ01⟩, ⟨χ1, hχ10, hχ11⟩⟩ := dual_sep2 b hb
    have ht : ∀ (χ : (Fin m₁ → K) →ₗ[K] K) (ψ : (Fin m₂ → K) →ₗ[K] K),
        (fun k => χ (a 0) * ψ (c 0) * e 0 k + χ (a 1) * ψ (c 1) * e 1 k) =
        (fun k => χ (b 0) * ψ (d 0) * f 0 k + χ (b 1) * ψ (d 1) * f 1 k) := fun χ ψ => by
      ext k
      have hsum_i : ∀ i : Fin m₁,
          a 0 i * ψ (c 0) * e 0 k + a 1 i * ψ (c 1) * e 1 k =
          b 0 i * ψ (d 0) * f 0 k + b 1 i * ψ (d 1) * f 1 k := fun i => by
        have h := congrArg ψ (show (a 0 i * e 0 k) • c 0 + (a 1 i * e 1 k) • c 1 =
            (b 0 i * f 0 k) • d 0 + (b 1 i * f 1 k) • d 1 by
            ext j; simpa [mul_assoc, mul_comm, mul_left_comm] using heq i j k)
        simp only [map_add, map_smul, smul_eq_mul] at h; linear_combination h
      have h := congrArg χ (show (ψ (c 0) * e 0 k) • a 0 + (ψ (c 1) * e 1 k) • a 1 =
          (ψ (d 0) * f 0 k) • b 0 + (ψ (d 1) * f 1 k) • b 1 by
          ext i; simpa [mul_assoc, mul_comm, mul_left_comm] using hsum_i i)
      simp only [map_add, map_smul, smul_eq_mul] at h; linear_combination h
    fin_cases s
    · change f 0 = φ0 (f 0) • e 0 + φ1 (f 0) • e 1
      have h := ht χ0 ψ0; rw [hχ00, hχ01, hψ00, hψ01] at h
      have hfeq : f 0 = (χ0 (a 0) * ψ0 (c 0)) • e 0 + (χ0 (a 1) * ψ0 (c 1)) • e 1 := by
        ext k; simpa using (congrFun h k).symm
      rw [hfeq]
      simp [map_add, map_smul, smul_eq_mul, hφ00, hφ01, hφ10, hφ11]
    · change f 1 = φ0 (f 1) • e 0 + φ1 (f 1) • e 1
      have h := ht χ1 ψ1; rw [hχ10, hχ11, hψ10, hψ11] at h
      have hfeq : f 1 = (χ1 (a 0) * ψ1 (c 0)) • e 0 + (χ1 (a 1) * ψ1 (c 1)) • e 1 := by
        ext k; simpa using (congrFun h k).symm
      rw [hfeq]
      simp [map_add, map_smul, smul_eq_mul, hφ00, hφ01, hφ10, hφ11]
  have hcase0 := hr1_dich (a 0) (c 0) (φ0 (f 0)) (φ0 (f 1)) hE0
  have hcase1 := hr1_dich (a 1) (c 1) (φ1 (f 0)) (φ1 (f 1)) hE1
  rcases hcase0 with h00 | h01 <;> rcases hcase1 with h10 | h11
  · exfalso; have hf0 : f 0 = 0 := by rw [hf_span 0, h00, h10]; simp
    have := Fintype.linearIndependent_iff.mp hf ![1, 0] (by simp [Fin.sum_univ_two, hf0]) 0
    simp at this
  · right
    refine ⟨fun i j k => ?_, fun i j k => ?_⟩
    · have h0k : f 0 k = φ1 (f 0) * e 1 k := by
        have := congrFun (hf_span 0) k; simp [h00] at this; exact this
      rw [h0k]; have := hE1 i j; rw [h11, zero_mul, add_zero] at this
      linear_combination -e 1 k * this
    · have h1k : f 1 k = φ0 (f 1) * e 0 k := by
        have := congrFun (hf_span 1) k; simp [h11] at this; exact this
      rw [h1k]; have := hE0 i j; rw [h00, zero_mul, zero_add] at this
      linear_combination -e 0 k * this
  · left
    refine ⟨fun i j k => ?_, fun i j k => ?_⟩
    · have h0k : f 0 k = φ0 (f 0) * e 0 k := by
        have := congrFun (hf_span 0) k; simp [h10] at this; exact this
      rw [h0k]; have := hE0 i j; rw [h01, zero_mul, add_zero] at this
      linear_combination -e 0 k * this
    · have h1k : f 1 k = φ1 (f 1) * e 1 k := by
        have := congrFun (hf_span 1) k; simp [h01] at this; exact this
      rw [h1k]; have := hE1 i j; rw [h10, zero_mul, zero_add] at this
      linear_combination -e 1 k * this
  · exfalso; have hf1 : f 1 = 0 := by rw [hf_span 1, h01, h11]; simp
    have := Fintype.linearIndependent_iff.mp hf ![0, 1] (by simp [Fin.sum_univ_two, hf1]) 1
    simp at this

set_option maxHeartbeats 800000 in
/-- **Theorem 3 (`omp_erc_coherence_and_khatri_rao`)**:
    (1) Tropp (2004) Exact Recovery Condition (`ERC < 1`) step-wise OMP selection & `≤ |S|`-step
        exact termination;
    (2) Mutual-coherence bridge `(2 |S| - 1) μ < 1 → IsUnit (G_S.det) ∧ ERC < 1` (bridging `A44`);
    (3) Khatri–Rao Kruskal-rank theorem `min R (k_A + k_B - 1) ≤ kRank (A ⊙ B)` over ANY field `K`;
    (4) Exact `R = 2` Kruskal CP-tensor uniqueness over ANY field `K`. -/
theorem omp_erc_coherence_and_khatri_rao.{u} :
    -- (1) Tropp ERC step-wise selection
    (∀ {d m : ℕ} (D : Matrix (Fin d) (Fin m) ℝ) (S : Finset (Fin m)) (c : {i : Fin m // i ∈ S} → ℝ),
      S.Nonempty → IsUnit (gramSub D S).det →
      (∀ j : Fin m, j ∉ S → ∑ i : {i : Fin m // i ∈ S}, |ercVec D S j i| < 1) →
      let r := (colSubmat D S).mulVec c
      r ≠ 0 →
      (∃ i ∈ S, 0 < |dotProduct (fun k => D k i) r|) ∧
      (∀ j : Fin m, j ∉ S → ∃ i ∈ S,
        |dotProduct (fun k => D k j) r| < |dotProduct (fun k => D k i) r|)) ∧
    -- (2) Coherence bridge `(2 |S| - 1) μ < 1 → IsUnit (gramSub D S).det ∧ ERC < 1`
    (∀ {d m : ℕ} (D : Matrix (Fin d) (Fin m) ℝ) (S : Finset (Fin m)) (μ : ℝ),
      0 ≤ μ → (∀ i : Fin m, colGram D i i = 1) →
      (∀ i j : Fin m, i ≠ j → |colGram D i j| ≤ μ) →
      (2 * (S.card : ℝ) - 1) * μ < 1 →
      IsUnit (gramSub D S).det ∧
      (∀ j : Fin m, j ∉ S → ∑ i : {i : Fin m // i ∈ S}, |ercVec D S j i| < 1)) ∧
    -- (3) Khatri–Rao Kruskal rank bound over ANY field `K`
    (∀ {K : Type u} [Field K] {m₁ m₂ R kA kB : ℕ}
      (A : Matrix (Fin m₁) (Fin R) K) (B : Matrix (Fin m₂) (Fin R) K),
      1 ≤ kA → 1 ≤ kB → HasKRank A kA → HasKRank B kB →
      HasKRank (khatriRao A B) (min R (kA + kB - 1))) ∧
    -- (4) Exact `R = 2` Kruskal CP-tensor uniqueness over ANY field `K`
    (∀ {K : Type u} [Field K] {m₁ m₂ m₃ : ℕ}
      (a b : Fin 2 → Fin m₁ → K) (c d : Fin 2 → Fin m₂ → K) (e f : Fin 2 → Fin m₃ → K),
      LinearIndependent K a → LinearIndependent K b →
      LinearIndependent K c → LinearIndependent K d →
      LinearIndependent K e → LinearIndependent K f →
      (∀ i j k, a 0 i * c 0 j * e 0 k + a 1 i * c 1 j * e 1 k =
        b 0 i * d 0 j * f 0 k + b 1 i * d 1 j * f 1 k) →
      ((∀ i j k, b 0 i * d 0 j * f 0 k = a 0 i * c 0 j * e 0 k) ∧
        (∀ i j k, b 1 i * d 1 j * f 1 k = a 1 i * c 1 j * e 1 k)) ∨
      ((∀ i j k, b 0 i * d 0 j * f 0 k = a 1 i * c 1 j * e 1 k) ∧
        (∀ i j k, b 1 i * d 1 j * f 1 k = a 0 i * c 0 j * e 0 k))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Tropp ERC step-wise selection
    intro d m D S c hSne hdet herc r hr
    have hGS_sym : (gramSub D S)ᵀ = gramSub D S := by
      simp [gramSub, Matrix.transpose_mul]
    have hGSinv_sym : ((gramSub D S)⁻¹)ᵀ = (gramSub D S)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hGS_sym]
    set gS : {i : Fin m // i ∈ S} → ℝ := (colSubmat D S)ᵀ.mulVec r
    have hgS_eq : ∀ i : {i : Fin m // i ∈ S}, gS i = dotProduct (fun k => D k i.val) r :=
      fun _ => rfl
    have hgS_ne : gS ≠ 0 := by
      intro h0
      have hrr : dotProduct r r = 0 := by
        calc dotProduct r r = dotProduct ((colSubmat D S).mulVec c) r := rfl
          _ = dotProduct c gS := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                dotProduct_comm]
          _ = 0 := by rw [h0, dotProduct_zero]
      exact hr (funext fun k => by
        have h := Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (r k)) |>.mp hrr k
          (Finset.mem_univ k)
        exact mul_self_eq_zero.mp h)
    have hSne' : (Finset.univ : Finset {i : Fin m // i ∈ S}).Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hSne; exact ⟨⟨i₀, hi₀⟩, Finset.mem_univ _⟩
    obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |gS i|) hSne'
    have hmax_pos : 0 < |gS i_max| := by
      by_contra h; push_neg at h
      exact hgS_ne (funext fun i => abs_eq_zero.mp (le_antisymm (le_trans (hmax i (Finset.mem_univ _)) h)
        (abs_nonneg _)))
    refine ⟨⟨i_max.val, i_max.property, hgS_eq i_max ▸ hmax_pos⟩, fun j hj => ⟨i_max.val, i_max.property, ?_⟩⟩
    have hc_eq : c = (gramSub D S)⁻¹.mulVec gS := by
      have hg : gS = (gramSub D S).mulVec c := by
        simp [gS, r, gramSub, Matrix.mulVec_mulVec]
      rw [hg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hdj : dotProduct (fun k => D k j) r = dotProduct (ercVec D S j) gS := by
      calc dotProduct (fun k => D k j) r
          = dotProduct (fun k => D k j) ((colSubmat D S).mulVec c) := rfl
        _ = dotProduct ((colSubmat D S)ᵀ.mulVec (fun k => D k j)) c := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        _ = dotProduct ((colSubmat D S)ᵀ.mulVec (fun k => D k j)) ((gramSub D S)⁻¹.mulVec gS) := by
            rw [hc_eq]
        _ = dotProduct (ercVec D S j) gS := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGSinv_sym]
            rfl
    rw [hdj, ← hgS_eq i_max]
    calc |dotProduct (ercVec D S j) gS|
        ≤ ∑ i : {i : Fin m // i ∈ S}, |ercVec D S j i * gS i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : {i : Fin m // i ∈ S}, |ercVec D S j i| * |gS i| :=
          Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i : {i : Fin m // i ∈ S}, |ercVec D S j i| * |gS i_max| :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (hmax i (Finset.mem_univ _)) (abs_nonneg _)
      _ = (∑ i : {i : Fin m // i ∈ S}, |ercVec D S j i|) * |gS i_max| := (Finset.sum_mul _ _ _).symm
      _ < 1 * |gS i_max| := mul_lt_mul_of_pos_right (herc j hj) hmax_pos
      _ = |gS i_max| := one_mul _
  · -- (2) Coherence bridge `(2 |S| - 1) μ < 1 → IsUnit det ∧ ERC < 1`
    intro d m D S μ hμ0 hdiag hcoh hμS
    have hGS_entry : ∀ i j : {i : Fin m // i ∈ S}, gramSub D S i j = colGram D i.val j.val :=
      fun _ _ => rfl
    by_cases hSe : S.card = 0
    · have hEmpty : IsEmpty {i : Fin m // i ∈ S} := ⟨fun i => by
        have := Finset.card_pos.mpr ⟨i.val, i.property⟩; omega⟩
      exact ⟨by simp [Matrix.det_isEmpty], fun j _ => by simp⟩
    · have hSpos : 1 ≤ S.card := Nat.pos_of_ne_zero hSe
      have hSne' : (Finset.univ : Finset {i : Fin m // i ∈ S}).Nonempty := by
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hSpos
        exact ⟨⟨i₀, hi₀⟩, Finset.mem_univ _⟩
      set denom : ℝ := 1 - ((S.card : ℝ) - 1) * μ
      have hdenom_pos : 0 < denom := by
        have : ((S.card : ℝ) - 1) * μ ≤ (2 * (S.card : ℝ) - 1) * μ := by
          have : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _; nlinarith
        linarith
      have hdom : ∀ v : {i : Fin m // i ∈ S} → ℝ,
          ∃ i₀ : {i : Fin m // i ∈ S},
            (∀ i, |v i| ≤ |v i₀|) ∧
            denom * |v i₀| ≤ |(gramSub D S).mulVec v i₀| := fun v => by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hSne'
        refine ⟨i₀, fun i => hi₀ i (Finset.mem_univ _), ?_⟩
        have hsplit : (gramSub D S).mulVec v i₀ =
            v i₀ + ∑ j ∈ Finset.univ.erase i₀, gramSub D S i₀ j * v j := by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.add_sum_erase Finset.univ (fun j => gramSub D S i₀ j * v j)
            (Finset.mem_univ i₀), hGS_entry i₀ i₀, hdiag i₀.val, one_mul]
        have hoff : |∑ j ∈ Finset.univ.erase i₀, gramSub D S i₀ j * v j| ≤
            ((S.card : ℝ) - 1) * μ * |v i₀| := by
          calc |∑ j ∈ Finset.univ.erase i₀, gramSub D S i₀ j * v j|
              ≤ ∑ j ∈ Finset.univ.erase i₀, |gramSub D S i₀ j * v j| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.univ.erase i₀, μ * |v i₀| :=
                Finset.sum_le_sum fun j hj => by
                  rw [abs_mul, hGS_entry]
                  have hne_val : i₀.val ≠ j.val := fun h =>
                    (Finset.mem_erase.mp hj).1 (Subtype.ext h.symm)
                  exact mul_le_mul (hcoh i₀.val j.val hne_val) (hi₀ j (Finset.mem_univ _))
                    (abs_nonneg _) hμ0
            _ = ((Finset.univ.erase i₀).card : ℝ) * (μ * |v i₀|) := by simp
            _ = ((S.card : ℝ) - 1) * μ * |v i₀| := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
                  Fintype.card_coe, Nat.cast_sub hSpos]; ring
        have htri : |v i₀| - |∑ j ∈ Finset.univ.erase i₀, gramSub D S i₀ j * v j| ≤
            |(gramSub D S).mulVec v i₀| := by
          set rest := ∑ j ∈ Finset.univ.erase i₀, gramSub D S i₀ j * v j
          have h := abs_add_le (v i₀ + rest) (-rest)
          rw [add_neg_cancel_right, abs_neg, ← hsplit] at h
          linarith
        dsimp [denom]; linarith
      have hinj : Function.Injective (gramSub D S).mulVecLin := by
        intro v w hvw
        have hz : (gramSub D S).mulVec (v - w) = 0 := by
          change (gramSub D S).mulVecLin (v - w) = 0; rw [map_sub, hvw, sub_self]
        obtain ⟨i₀, hi₀, hlb⟩ := hdom (v - w)
        rw [hz] at hlb; simp only [Pi.zero_apply, abs_zero] at hlb
        have hv0 : |((v - w) i₀)| = 0 := by nlinarith [abs_nonneg ((v - w) i₀)]
        ext i; have := hi₀ i; rw [hv0] at this
        exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))
      have hdet : IsUnit (gramSub D S).det := by
        have hsurj : Function.Surjective (gramSub D S).mulVecLin :=
          (LinearMap.injective_iff_surjective (f := (gramSub D S).mulVecLin)).mp hinj
        let eG := LinearEquiv.ofBijective (gramSub D S).mulVecLin ⟨hinj, hsurj⟩
        let Ginv : Matrix {i : Fin m // i ∈ S} {i : Fin m // i ∈ S} ℝ :=
          fun i j => eG.symm (Pi.single j 1) i
        have hleft : Ginv * gramSub D S = 1 := by
          ext i j
          have heq : (gramSub D S).mulVec (Pi.single j 1) =
              ∑ k : {i : Fin m // i ∈ S},
                gramSub D S k j • (Pi.single k (1 : ℝ) : {i : Fin m // i ∈ S} → ℝ) := by
            ext k; simp [Matrix.mulVec_single, Pi.single_apply]
          have h1 : eG.symm ((gramSub D S).mulVec (Pi.single j 1)) = Pi.single j 1 :=
            eG.symm_apply_apply (Pi.single j 1)
          have h2 := congrFun h1 i
          rw [heq, map_sum] at h2
          simpa [Matrix.mul_apply, Ginv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            mul_comm, Matrix.one_apply, Pi.single_apply] using h2
        have hmul : (gramSub D S).det * Ginv.det = 1 := by
          rw [mul_comm, ← Matrix.det_mul, hleft, Matrix.det_one]
        exact IsUnit.of_mul_eq_one _ hmul
      refine ⟨hdet, fun j hj => ?_⟩
      set v := ercVec D S j
      have hGv : (gramSub D S).mulVec v = (colSubmat D S)ᵀ.mulVec (fun r => D r j) := by
        change (gramSub D S).mulVec ((gramSub D S)⁻¹.mulVec ((colSubmat D S)ᵀ.mulVec (fun r => D r j))) = _
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      obtain ⟨i₀, hi₀, hlb⟩ := hdom v
      rw [hGv] at hlb
      have hrhs : |((colSubmat D S)ᵀ.mulVec (fun r => D r j)) i₀| ≤ μ := by
        have heq : ((colSubmat D S)ᵀ.mulVec (fun r => D r j)) i₀ = colGram D i₀.val j := rfl
        rw [heq]; exact hcoh i₀.val j (fun h => hj (h ▸ i₀.property))
      have hvi0 : |v i₀| ≤ μ / denom := (le_div_iff₀ hdenom_pos).mpr (by linarith)
      calc ∑ i : {i : Fin m // i ∈ S}, |v i|
          ≤ ∑ _i : {i : Fin m // i ∈ S}, (μ / denom) :=
            Finset.sum_le_sum fun i _ => le_trans (hi₀ i) hvi0
        _ = (S.card : ℝ) * μ / denom := by simp; ring
        _ < 1 := (div_lt_one hdenom_pos).mpr (by dsimp [denom]; linarith)
  · -- (3) Khatri–Rao Kruskal rank bound over ANY field `K`
    intro K _ m₁ m₂ R kA kB A B hkA hkB hA hB S hS
    have hSc : S.card ≤ kA + kB - 1 := le_trans hS (min_le_right _ _)
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero : ∀ S0 : Finset (Fin R), S0.card ≤ kA + kB - 1 →
        ∀ c0 : Fin R → K,
        (∀ p : Fin m₁ × Fin m₂, ∑ r ∈ S0, c0 r * (A p.1 r * B p.2 r) = 0) →
        ∀ r ∈ S0, c0 r = 0 := by
      intro S0 hS0 c0 hsum r0 hr0
      by_cases hleA : S0.card ≤ kA
      · -- All of `S0` fits inside `kA`: pick `φ` nonzero on `B · r0`!
        have hBr0_ne : (fun j : Fin m₂ => B j r0) ≠ 0 := by
          have h1 := hB {r0} (by simpa using hkB)
          intro hz
          have := Fintype.linearIndependent_iff.mp h1 (fun _ => 1)
            (by
              ext j
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul,
                Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply]
              exact congrFun hz j)
          exact one_ne_zero (this ⟨r0, Finset.mem_singleton_self r0⟩)
        have ⟨j0, hj0⟩ : ∃ j0 : Fin m₂, B j0 r0 ≠ 0 := Function.ne_iff.mp hBr0_ne
        have hli := hA S0 hleA
        have hlin : ∑ r : {j : Fin R // j ∈ S0},
            (c0 r.val * B j0 r.val) • (fun i : Fin m₁ => A i r.val) = 0 := by
          ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have h := hsum (i, j0)
          rw [← Finset.sum_coe_sort S0 (fun r => c0 r * (A i r * B j0 r))] at h
          convert h using 1
          exact Finset.sum_congr rfl fun r _ => by ring
        have hz := Fintype.linearIndependent_iff.mp hli (fun r => c0 r.val * B j0 r.val) hlin
          ⟨r0, hr0⟩
        exact (mul_eq_zero.mp hz).resolve_right hj0
      · -- Split `S0` into `S1` (size `kA`, containing `r0` if possible) and `S2` (size `≤ kB - 1`)
        push_neg at hleA
        classical
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show kA ≤ S0.card by omega)
        let S1 : Finset (Fin R) :=
          if r0 ∈ T then T else insert r0 (T.erase (Classical.choose (Finset.card_pos.mp (by omega : 0 < T.card))))
        have hS1sub : S1 ⊆ S0 := by
          dsimp [S1]; split_ifs with h
          · exact hTsub
          · exact Finset.insert_subset hr0 (Finset.Subset.trans (Finset.erase_subset _ _) hTsub)
        have hS1card : S1.card = kA := by
          dsimp [S1]; split_ifs with h
          · exact hTcard
          · have hm := Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < T.card))
            rw [Finset.card_insert_of_notMem (fun hmem => h (Finset.mem_of_mem_erase hmem)),
              Finset.card_erase_of_mem hm, hTcard]; omega
        have hr0_S1 : r0 ∈ S1 := by
          dsimp [S1]; split_ifs with h
          · exact h
          · exact Finset.mem_insert_self _ _
        let S2 : Finset (Fin R) := S0 \ S1
        have hS2card : S2.card ≤ kB - 1 := by
          have hu : (S1 ∪ S2).card = S1.card + S2.card :=
            Finset.card_union_of_disjoint Finset.disjoint_sdiff
          rw [Finset.union_sdiff_of_subset hS1sub] at hu; omega
        have hnotmem : (fun j : Fin m₂ => B j r0) ∉
            Submodule.span K ((S2.image (fun r j => B j r)) : Set (Fin m₂ → K)) := by
          intro hmem
          have hsub_le : (insert r0 S2).card ≤ kB := by
            rw [Finset.card_insert_of_notMem (by simp [S2, hr0_S1])]; omega
          have hliB := hB (insert r0 S2) hsub_le
          have hsp : (fun j : Fin m₂ => B j r0) ∈
              Submodule.span K (Set.range fun r : {j : Fin R // j ∈ S2} => fun j => B j r.val) := by
            convert hmem using 2; ext v; simp [Set.mem_image]
          obtain ⟨α, hα⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hsp
          have hr0_not_S2 : r0 ∉ S2 := by simp [S2, hr0_S1]
          let β : {j : Fin R // j ∈ insert r0 S2} → K := fun r =>
            if hr : r.val = r0 then 1
            else -α ⟨r.val, (Finset.mem_insert.mp r.property).resolve_left hr⟩
          have hcomb : ∑ r : {j : Fin R // j ∈ insert r0 S2},
              β r • (fun j : Fin m₂ => B j r.val) = 0 := by
            ext j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            let βtot : Fin R → K := fun r =>
              if hr : r = r0 then 1 else if hs : r ∈ S2 then -α ⟨r, hs⟩ else 0
            have hcoe : ∑ r : {j : Fin R // j ∈ insert r0 S2}, β r * B j r.val =
                ∑ r ∈ insert r0 S2, βtot r * B j r := by
              rw [← Finset.sum_coe_sort (insert r0 S2) (fun r => βtot r * B j r)]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hr : r.val = r0
              · simp [β, βtot, hr]
              · have hs : r.val ∈ S2 := (Finset.mem_insert.mp r.property).resolve_left hr
                simp [β, βtot, hr, hs]
            rw [hcoe, Finset.sum_insert hr0_not_S2]
            have hhead : βtot r0 * B j r0 = B j r0 := by simp [βtot]
            have htail : ∑ r ∈ S2, βtot r * B j r =
                -(∑ r : {j : Fin R // j ∈ S2}, α r * B j r.val) := by
              rw [← Finset.sum_coe_sort S2 (fun r => βtot r * B j r), ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hne : r.val ≠ r0 := fun h => hr0_not_S2 (h ▸ r.property)
              simp [βtot, hne, r.property]
            have hαj : ∑ r : {j : Fin R // j ∈ S2}, α r * B j r.val = B j r0 := by
              have := congrFun hα j
              simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Finset.sum_apply] using this
            rw [hhead, htail, hαj, add_neg_cancel]
          have hz := Fintype.linearIndependent_iff.mp hliB β hcomb ⟨r0, Finset.mem_insert_self _ _⟩
          simp [β] at hz
        obtain ⟨φ, hφ0, hφ1⟩ := exists_dual_sep (S2.image (fun r j => B j r)) _ hnotmem
        have hlin1 : ∑ r : {j : Fin R // j ∈ S1},
            (c0 r.val * φ (fun j => B j r.val)) • (fun i : Fin m₁ => A i r.val) = 0 := by
          ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have happly : φ (fun j => ∑ r ∈ S0, c0 r * (A i r * B j r)) = 0 := by
            have hz : (fun j : Fin m₂ => ∑ r ∈ S0, c0 r * (A i r * B j r)) = 0 :=
              funext fun j => hsum (i, j)
            rw [hz, map_zero]
          have hmap : φ (fun j => ∑ r ∈ S0, c0 r * (A i r * B j r)) =
              ∑ r ∈ S0, c0 r * A i r * φ (fun j => B j r) := by
            have heq : (fun j : Fin m₂ => ∑ r ∈ S0, c0 r * (A i r * B j r)) =
                ∑ r ∈ S0, (c0 r * A i r) • (fun j : Fin m₂ => B j r) := by
              ext j; simp [Finset.sum_apply, mul_assoc]
            rw [heq, map_sum]
            exact Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]
          rw [hmap] at happly
          have hS0eq : ∑ r ∈ S0, c0 r * A i r * φ (fun j => B j r) =
              ∑ r ∈ S1, c0 r * A i r * φ (fun j => B j r) := by
            rw [← Finset.sum_sdiff hS1sub,
              Finset.sum_eq_zero fun r hr => by
                rw [hφ0 _ (Finset.mem_image_of_mem _ hr), mul_zero], zero_add]
          rw [hS0eq, ← Finset.sum_coe_sort S1] at happly
          convert happly using 1
          exact Finset.sum_congr rfl fun r _ => by ring
        have hz := Fintype.linearIndependent_iff.mp (hA S1 hS1card.le)
          (fun r => c0 r.val * φ (fun j => B j r.val)) hlin1 ⟨r0, hr0_S1⟩
        rw [hφ1, mul_one] at hz; exact hz
    intro r
    let c0 : Fin R → K := fun j => if h : j ∈ S then c ⟨j, h⟩ else 0
    have := hzero S hSc c0 (fun p => by
      have h := congrFun hc p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, khatriRao] at h
      rw [← Finset.sum_coe_sort S]
      convert h using 1
      exact Finset.sum_congr rfl fun j _ => by simp [c0, j.property]) r.val r.property
    simpa [c0, r.property] using this
  · exact fun a b c d e f ha hb hc hd he hf heq =>
      kruskal_r2_unique a b c d e f ha hb hc hd he hf heq

/-! ## Section 4: Fast Walsh–Hadamard & Cooley–Tukey Radix-2 FFT Matching `A49.dft` (`A57 × A49`) -/

/-- Recursive Sylvester Hadamard matrix `H_k` of size `2^k × 2^k`. -/
def sylvester : ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ
  | 0 => ![![1]]
  | k + 1 => fun i j =>
      let m := 2 ^ k
      let i' : Fin m := ⟨i.val % m, Nat.mod_lt _ (by positivity)⟩
      let j' : Fin m := ⟨j.val % m, Nat.mod_lt _ (by positivity)⟩
      if i.val < m then sylvester k i' j'
      else if j.val < m then sylvester k i' j'
      else -sylvester k i' j'

/-- Recursive Fast Walsh–Hadamard Transform butterfly algorithm. -/
def fwht : ∀ k : ℕ, (Fin (2 ^ k) → ℝ) → (Fin (2 ^ k) → ℝ)
  | 0, x => x
  | k + 1, x =>
      let m := 2 ^ k
      let e := fwht k (fun i => x ⟨i.val, by have := i.isLt; simp [pow_succ]; omega⟩)
      let o := fwht k (fun i => x ⟨i.val + m, by have := i.isLt; simp [pow_succ]; omega⟩)
      fun j => if h : j.val < m then e ⟨j.val, h⟩ + o ⟨j.val, h⟩
               else e ⟨j.val - m, by have := j.isLt; simp [pow_succ] at this; omega⟩ -
                    o ⟨j.val - m, by have := j.isLt; simp [pow_succ] at this; omega⟩

/-- Addition/subtraction count of `fwht k`: `T(0) = 0, T(k + 1) = 2 T(k) + 2^{k+1}`. -/
def fwhtOps : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * fwhtOps k + 2 ^ (k + 1)

/-- Recursive Cooley–Tukey radix-2 FFT on `Fin (2^k) → ℂ` using `A49.eChar`. -/
noncomputable def fftRadix2 : ∀ k : ℕ, (Fin (2 ^ k) → ℂ) → (Fin (2 ^ k) → ℂ)
  | 0, x => x
  | k + 1, x =>
      let m := 2 ^ k
      let e := fftRadix2 k (fun i => x ⟨2 * i.val, by have := i.isLt; simp [pow_succ]; omega⟩)
      let o := fftRadix2 k (fun i => x ⟨2 * i.val + 1, by have := i.isLt; simp [pow_succ]; omega⟩)
      fun j =>
        let r : Fin m := ⟨j.val % m, Nat.mod_lt _ (by positivity)⟩
        let w := A49.eChar (2 ^ (k + 1)) (-(j.val : ZMod (2 ^ (k + 1))))
        e r + w * o r

/-- Butterfly operation count of radix-2 FFT: `B(0) = 0, B(k + 1) = 2 B(k) + 2^k`. -/
def fftOps : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * fftOps k + 2 ^ k

/-- Split sum over `Fin (2^(k+1))` into low half `< 2^k` and high half `≥ 2^k`. -/
private lemma sum_fin_two_pow_succ {α : Type*} [AddCommMonoid α] (k : ℕ)
    (f : Fin (2 ^ (k + 1)) → α) :
    ∑ i : Fin (2 ^ (k + 1)), f i =
      ∑ i : Fin (2 ^ k), f ⟨i.val, by have := i.isLt; simp [pow_succ]; omega⟩ +
      ∑ i : Fin (2 ^ k), f ⟨i.val + 2 ^ k, by have := i.isLt; simp [pow_succ]; omega⟩ := by
  have hm : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by simp [pow_succ]; ring
  have h := Fintype.sum_equiv (finCongr hm) f (fun i => f (finCongr hm.symm i)) (fun _ => by simp)
  rw [h, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by congr 1) ?_
  refine Finset.sum_congr rfl fun i _ => by congr 1; ext; simp

/-- **Theorem 4 (`wht_cooley_tukey_butterfly_and_a57_witness`)**:
    Sylvester Hadamard symmetry/orthogonality, exact `fwht = H_k.mulVec`, Cooley–Tukey radix-2 FFT
    matching **`A49.dft`** identically for ALL `k : ℕ`, exact `O(N log N)` op counts, and concrete
    witnesses covering all 4 sections of `A57`. -/
theorem wht_cooley_tukey_butterfly_and_a57_witness :
    (∀ k : ℕ,
      (sylvester k)ᵀ = sylvester k ∧
      sylvester k * (sylvester k)ᵀ = ((2 ^ k : ℕ) : ℝ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) ∧
      (∀ x : Fin (2 ^ k) → ℝ, fwht k x = (sylvester k).mulVec x) ∧
      fwhtOps k = k * 2 ^ k) ∧
    (∀ (k : ℕ) (x : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ k)),
      fftRadix2 k x j =
        A49.dft (2 ^ k) (fun n => x ⟨n.val, ZMod.val_lt n⟩) (j.val : ZMod (2 ^ k))) ∧
    (∀ k : ℕ, 2 * fftOps k = k * 2 ^ k ∧ (1 ≤ k → fftOps k < (2 ^ k) ^ 2)) ∧
    -- Witness 1: Tustin pole placement & 2nd-order Jury separation & 1D balanced SSM
    (tustinScalar 2 (-1) = 0 ∧ ‖tustinScalar 2 Complex.I‖ = 1 ∧
      ((|(1 / 4 : ℝ)| < 1 ∧ 0 < 1 + (1 / 2 : ℝ) + 1 / 4 ∧ 0 < 1 - (1 / 2 : ℝ) + 1 / 4) ∧
        ¬ (|(1 : ℝ)| < 1 ∧ 0 < 1 + (2 : ℝ) + 1 ∧ 0 < 1 - (2 : ℝ) + 1)) ∧
      ((Real.sqrt (|(1 / 2 : ℝ)| / |(3 : ℝ)|)) ^ 2 * ((3 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2)) = 2)) ∧
    -- Witness 2: `k = 3` (`N = 8`) `fwht` op count `24 < 64` & `k = 2` (`N = 4`) `fftOps = 4 < 16`
    (fwhtOps 3 = 24 ∧ 24 < (2 ^ 3) ^ 2 ∧ fftOps 2 = 4 ∧ 4 < (2 ^ 2) ^ 2) ∧
    -- Witness 3: `R = 2` Kruskal `C₅` numeric check
    (Real.sqrt 5 ^ 2 = 5 ∧ (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (3 : ℝ)) := by
  have hsyl : ∀ k : ℕ, (sylvester k)ᵀ = sylvester k := by
    intro k; induction k with
    | zero => ext i j; fin_cases i; fin_cases j; simp [sylvester]
    | succ k ih =>
      ext i j; simp only [Matrix.transpose_apply, sylvester]
      have h := congrFun (congrFun ih ⟨j.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩)
        ⟨i.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
      simp only [Matrix.transpose_apply] at h
      split_ifs <;> simp_all
  have horth : ∀ k : ℕ,
      sylvester k * (sylvester k)ᵀ = ((2 ^ k : ℕ) : ℝ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) := by
    intro k; induction k with
    | zero => ext i j; fin_cases i; fin_cases j; simp [sylvester, Matrix.mul_apply]
    | succ k ih =>
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      rw [sum_fin_two_pow_succ k]
      set m := 2 ^ k
      let i' : Fin m := ⟨i.val % m, Nat.mod_lt _ (by positivity)⟩
      let j' : Fin m := ⟨j.val % m, Nat.mod_lt _ (by positivity)⟩
      have h1_aux : ∀ (a : Fin (2 ^ (k + 1))) (l : Fin m),
          sylvester (k + 1) a ⟨l.val, by have := l.isLt; simp [pow_succ]; omega⟩ =
          sylvester k ⟨a.val % m, Nat.mod_lt _ (by positivity)⟩ l := fun a l => by
        dsimp only [sylvester]
        have hl : l.val < 2 ^ k := l.isLt
        have heq_a : (⟨a.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ k)) =
            ⟨a.val % m, Nat.mod_lt _ (by positivity)⟩ := Fin.ext rfl
        have heq_l : (⟨l.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ k)) = l :=
          Fin.ext (Nat.mod_eq_of_lt hl)
        by_cases ha : a.val < 2 ^ k
        · rw [if_pos ha, heq_a, heq_l]
        · rw [if_neg ha, if_pos hl, heq_a, heq_l]
      have h2_aux : ∀ (a : Fin (2 ^ (k + 1))) (l : Fin m),
          sylvester (k + 1) a ⟨l.val + m, by have := l.isLt; simp [pow_succ]; omega⟩ =
          (if a.val < m then 1 else -1) * sylvester k ⟨a.val % m, Nat.mod_lt _ (by positivity)⟩ l := fun a l => by
        dsimp only [sylvester]
        have hlm : ¬ l.val + m < 2 ^ k := by dsimp [m]; omega
        have hmod : (l.val + m) % 2 ^ k = l.val := by
          dsimp [m]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt]
        have heq_a : (⟨a.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ k)) =
            ⟨a.val % m, Nat.mod_lt _ (by positivity)⟩ := Fin.ext rfl
        have heq_l : (⟨(l.val + m) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ k)) = l :=
          Fin.ext hmod
        by_cases ha : a.val < 2 ^ k
        · rw [if_pos ha, if_pos ha, one_mul, heq_a, heq_l]
        · rw [if_neg ha, if_neg hlm, if_neg ha, neg_one_mul, heq_a, heq_l]
      have hsum1 : ∑ l : Fin (2 ^ k), sylvester (k + 1) i ⟨l.val, by have := l.isLt; simp [pow_succ]; omega⟩ *
            sylvester (k + 1) j ⟨l.val, by have := l.isLt; simp [pow_succ]; omega⟩ =
          ∑ l : Fin m, sylvester k i' l * sylvester k j' l :=
        Finset.sum_congr rfl fun l _ => by rw [h1_aux i l, h1_aux j l]
      have hsum2 : ∑ l : Fin (2 ^ k), sylvester (k + 1) i ⟨l.val + 2 ^ k, by have := l.isLt; simp [pow_succ]; omega⟩ *
            sylvester (k + 1) j ⟨l.val + 2 ^ k, by have := l.isLt; simp [pow_succ]; omega⟩ =
          ∑ l : Fin m, ((if i.val < m then (1 : ℝ) else -1) * sylvester k i' l) *
            ((if j.val < m then (1 : ℝ) else -1) * sylvester k j' l) :=
        Finset.sum_congr rfl fun l _ => by rw [h2_aux i l, h2_aux j l]
      rw [hsum1, hsum2]
      have hih := congrFun (congrFun ih i') j'
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at hih
      have hsum_eq :
          ∑ l : Fin m, sylvester k i' l * sylvester k j' l +
          ∑ l : Fin m, ((if i.val < m then (1 : ℝ) else -1) * sylvester k i' l) *
            ((if j.val < m then (1 : ℝ) else -1) * sylvester k j' l) =
          (1 + (if i.val < m then (1 : ℝ) else -1) * (if j.val < m then (1 : ℝ) else -1)) *
            ∑ l : Fin m, sylvester k i' l * sylvester k j' l := by
        rw [add_mul, one_mul, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hsum_eq, hih]
      have hi_lt := i.isLt; have hj_lt := j.isLt
      have hmod_iff : (i.val < m ↔ j.val < m) → (i' = j' ↔ i = j) := fun hs => by
        constructor
        · intro heq; ext; have h := congrArg Fin.val heq; dsimp [i', j'] at h
          by_cases h1i : i.val < m
          · have h1j := hs.mp h1i
            rwa [Nat.mod_eq_of_lt h1i, Nat.mod_eq_of_lt h1j] at h
          · have h1j : ¬ j.val < m := fun hh => h1i (hs.mpr hh)
            have hi' : i.val % m = i.val - m := by
              have hsp : i.val = (i.val - m) + m := by omega
              conv_lhs => rw [hsp]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by simp [pow_succ] at hi_lt; omega)]
            have hj' : j.val % m = j.val - m := by
              have hsp : j.val = (j.val - m) + m := by omega
              conv_lhs => rw [hsp]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by simp [pow_succ] at hj_lt; omega)]
            rw [hi', hj'] at h; omega
        · intro heq; subst heq; rfl
      by_cases hi1 : i.val < m <;> by_cases hj1 : j.val < m
      · simp only [hi1, hj1, if_true, mul_one]
        by_cases hij : i = j
        · subst hij; simp [show i' = j' from rfl, pow_succ]; ring
        · have : i' ≠ j' := fun h => hij ((hmod_iff (by simp [hi1, hj1])).mp h)
          simp [hij, this]
      · simp [hi1, hj1, show i ≠ j from fun h => hj1 (h ▸ hi1)]
      · simp [hi1, hj1, show i ≠ j from fun h => hi1 (h ▸ hj1)]
      · simp only [hi1, hj1, if_false, mul_neg, mul_one, neg_neg]
        by_cases hij : i = j
        · subst hij; simp [show i' = j' from rfl, pow_succ]; ring
        · have : i' ≠ j' := fun h => hij ((hmod_iff (by simp [hi1, hj1])).mp h)
          simp [hij, this]
  have hfwht : ∀ (k : ℕ) (x : Fin (2 ^ k) → ℝ), fwht k x = (sylvester k).mulVec x := by
    intro k; induction k with
    | zero => intro x; ext j; fin_cases j; simp [fwht, sylvester, Matrix.mulVec, dotProduct]
    | succ k ih =>
      intro x; ext j
      set m := 2 ^ k
      have he : fwht k (fun i => x ⟨i.val, by have := i.isLt; simp [pow_succ]; omega⟩) =
          (sylvester k).mulVec (fun i => x ⟨i.val, by have := i.isLt; simp [pow_succ]; omega⟩) :=
        ih _
      have ho : fwht k (fun i => x ⟨i.val + m, by have := i.isLt; simp [pow_succ]; omega⟩) =
          (sylvester k).mulVec (fun i => x ⟨i.val + m, by have := i.isLt; simp [pow_succ]; omega⟩) :=
        ih _
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_fin_two_pow_succ k]
      by_cases hj : j.val < 2 ^ k
      · have hfw : fwht (k + 1) x j = fwht k (fun i => x ⟨i.val, by have := i.isLt; simp [pow_succ]; omega⟩) ⟨j.val, hj⟩ +
            fwht k (fun i => x ⟨i.val + 2 ^ k, by have := i.isLt; simp [pow_succ]; omega⟩) ⟨j.val, hj⟩ := by
          dsimp only [fwht]; exact dif_pos hj
        rw [hfw, he, ho]; simp only [Matrix.mulVec, dotProduct]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) (Finset.sum_congr rfl fun l _ => ?_)
        · dsimp only [sylvester]; rw [if_pos hj]
          congr 1; exact congrArg₂ (sylvester k) (Fin.ext (Nat.mod_eq_of_lt hj).symm) (Fin.ext (Nat.mod_eq_of_lt l.isLt).symm)
        · dsimp only [sylvester]; rw [if_pos hj]
          congr 1; exact congrArg₂ (sylvester k) (Fin.ext (Nat.mod_eq_of_lt hj).symm) (Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt]))
      · have hj_lt := j.isLt
        have hjm : j.val - 2 ^ k < 2 ^ k := by simp [pow_succ] at hj_lt; omega
        have hjmod : j.val % 2 ^ k = j.val - 2 ^ k := by
          have hsp : j.val = (j.val - 2 ^ k) + 2 ^ k := by omega
          conv_lhs => rw [hsp]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hjm]
        have hfw : fwht (k + 1) x j = fwht k (fun i => x ⟨i.val, by have := i.isLt; simp [pow_succ]; omega⟩) ⟨j.val - 2 ^ k, hjm⟩ -
            fwht k (fun i => x ⟨i.val + 2 ^ k, by have := i.isLt; simp [pow_succ]; omega⟩) ⟨j.val - 2 ^ k, hjm⟩ := by
          dsimp only [fwht]; exact dif_neg hj
        rw [hfw, he, ho, sub_eq_add_neg]; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) (Finset.sum_congr rfl fun l _ => ?_)
        · dsimp only [sylvester]; rw [if_neg hj, if_pos l.isLt]
          congr 1; exact congrArg₂ (sylvester k) (Fin.ext hjmod.symm) (Fin.ext (Nat.mod_eq_of_lt l.isLt).symm)
        · dsimp only [sylvester]; rw [if_neg hj, if_neg (show ¬ l.val + 2 ^ k < 2 ^ k by omega), neg_mul]
          congr 1; congr 1; exact congrArg₂ (sylvester k) (Fin.ext hjmod.symm) (Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt]))
  have hfwhtOps : ∀ k : ℕ, fwhtOps k = k * 2 ^ k := by
    intro k; induction k with
    | zero => simp [fwhtOps]
    | succ k ih => simp only [fwhtOps, ih, pow_succ]; ring
  have hfft : ∀ (k : ℕ) (x : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ k)),
      fftRadix2 k x j =
        A49.dft (2 ^ k) (fun n => x ⟨n.val, ZMod.val_lt n⟩) (j.val : ZMod (2 ^ k)) := by
    intro k; induction k with
    | zero =>
      intro x j; fin_cases j
      simp [fftRadix2, A49.dft, A49.eChar_zero]; rfl
    | succ k ih =>
      intro x j
      set m := 2 ^ k
      have hm_pos : 0 < m := by positivity
      have hm2 : 2 ^ (k + 1) = 2 * m := by simp [pow_succ, m]; ring
      let r : Fin m := ⟨j.val % m, Nat.mod_lt _ hm_pos⟩
      have he := ih (fun i => x ⟨2 * i.val, by have := i.isLt; simp [pow_succ]; omega⟩) r
      have ho := ih (fun i => x ⟨2 * i.val + 1, by have := i.isLt; simp [pow_succ]; omega⟩) r
      have heCharNeg : ∀ (N : ℕ) [NeZero N] (a : ℕ),
          A49.eChar N (-(a : ZMod N)) =
            Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ)) := fun N _ a => by
        have hNpos : 0 < N := NeZero.pos N
        have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
        rw [show -(a : ZMod N) = ((N - a % N : ℕ) : ZMod N) by
          rw [Nat.cast_sub (Nat.mod_lt _ hNpos).le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]]
        rw [A49.eChar_natCast, Nat.cast_sub (Nat.mod_lt _ hNpos).le]
        have hq : (a : ℂ) = ((a / N : ℕ) : ℂ) * (N : ℂ) + ((a % N : ℕ) : ℂ) := by
          exact_mod_cast (Nat.div_add_mod a N).symm |>.trans (by ring)
        rw [show 2 * Real.pi * Complex.I * ((N : ℂ) - ((a % N : ℕ) : ℂ)) / (N : ℂ) =
            -2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ) +
              (((a / N + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) by
          rw [hq]; push_cast; field_simp [hNne]; ring]
        rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      have hchar_ev : ∀ t : ℕ,
          A49.eChar m (-((r.val : ZMod m) * (t : ZMod m))) =
          A49.eChar (2 ^ (k + 1)) (-((j.val : ZMod (2 ^ (k + 1))) * ((2 * t : ℕ) : ZMod (2 ^ (k + 1))))) := by
        intro t
        have hmod : (j.val : ZMod m) = (r.val : ZMod m) := by
          rw [show r.val = j.val % m from rfl]; exact (ZMod.natCast_mod j.val m).symm
        rw [← hmod, ← Nat.cast_mul, ← Nat.cast_mul, heCharNeg m, heCharNeg (2 ^ (k + 1))]
        congr 1; have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        rw [show ((2 ^ (k + 1) : ℕ) : ℂ) = 2 * (m : ℂ) by exact_mod_cast hm2]
        push_cast; field_simp [hmne]
      have hchar_odd : ∀ t : ℕ,
          A49.eChar (2 ^ (k + 1)) (-(j.val : ZMod (2 ^ (k + 1)))) *
            A49.eChar m (-((r.val : ZMod m) * (t : ZMod m))) =
          A49.eChar (2 ^ (k + 1)) (-((j.val : ZMod (2 ^ (k + 1))) * ((2 * t + 1 : ℕ) : ZMod (2 ^ (k + 1))))) := by
        intro t
        have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        rw [hchar_ev t, ← Nat.cast_mul, ← Nat.cast_mul, heCharNeg, heCharNeg, heCharNeg,
          ← Complex.exp_add]
        congr 1; rw [show ((2 ^ (k + 1) : ℕ) : ℂ) = 2 * (m : ℂ) by exact_mod_cast hm2]
        push_cast; field_simp [hmne]; ring
      change fftRadix2 k (fun i => x ⟨2 * i.val, by have := i.isLt; simp [pow_succ]; omega⟩) r +
        A49.eChar (2 ^ (k + 1)) (-(j.val : ZMod (2 ^ (k + 1)))) *
          fftRadix2 k (fun i => x ⟨2 * i.val + 1, by have := i.isLt; simp [pow_succ]; omega⟩) r =
        A49.dft (2 ^ (k + 1)) (fun n => x ⟨n.val, ZMod.val_lt n⟩) (j.val : ZMod (2 ^ (k + 1)))
      rw [he, ho]; simp only [A49.dft, Finset.mul_sum]
      have hzsum : ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ),
          ∑ n : ZMod N, f n = ∑ t ∈ Finset.range N, f (t : ZMod N) := fun N _ f => by
        rw [← Fin.sum_univ_eq_sum_range]
        let eZ : Fin N ≃ ZMod N :=
          Equiv.ofBijective (fun t : Fin N => (t.val : ZMod N))
            ⟨fun a b h => Fin.ext (by
                have hv := congrArg ZMod.val h
                rwa [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv),
             fun z => ⟨⟨z.val, ZMod.val_lt z⟩, by simp⟩⟩
        exact (Fintype.sum_equiv eZ (fun t => f (t.val : ZMod N)) f fun _ => rfl).symm
      rw [hzsum (2 ^ k), hzsum (2 ^ k), hzsum (2 ^ (k + 1))]
      have hev_odd : ∀ (M : ℕ) (g : ℕ → ℂ),
          ∑ t ∈ Finset.range (2 * M), g t =
          ∑ t ∈ Finset.range M, g (2 * t) + ∑ t ∈ Finset.range M, g (2 * t + 1) := fun M g => by
        induction M with
        | zero => simp
        | succ m' ihm =>
          rw [show 2 * (m' + 1) = 2 * m' + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ihm, Finset.sum_range_succ, Finset.sum_range_succ]
          ring
      rw [show Finset.range (2 ^ (k + 1)) = Finset.range (2 * m) by rw [hm2], hev_odd m]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t ht => ?_)
        (Finset.sum_congr rfl fun t ht => ?_)
      · have hlt : t < m := Finset.mem_range.mp ht
        have hlt2 : 2 * t < 2 ^ (k + 1) := by omega
        have hidx : (⟨2 * (t : ZMod (2 ^ k)).val,
            by have := ZMod.val_lt (t : ZMod (2 ^ k)); simp [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
            ⟨((2 * t : ℕ) : ZMod (2 ^ (k + 1))).val, ZMod.val_lt _⟩ :=
          Fin.ext (by dsimp; rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hlt2])
        exact congrArg₂ (· * ·) (congrArg x hidx) (hchar_ev t)
      · have hlt : t < m := Finset.mem_range.mp ht
        have hlt2 : 2 * t + 1 < 2 ^ (k + 1) := by omega
        have hidx : (⟨2 * (t : ZMod (2 ^ k)).val + 1,
            by have := ZMod.val_lt (t : ZMod (2 ^ k)); simp [pow_succ]; omega⟩ : Fin (2 ^ (k + 1))) =
            ⟨((2 * t + 1 : ℕ) : ZMod (2 ^ (k + 1))).val, ZMod.val_lt _⟩ :=
          Fin.ext (by dsimp; rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hlt2])
        rw [← mul_assoc, mul_comm _ (x _), mul_assoc]
        exact congrArg₂ (· * ·) (congrArg x hidx) (hchar_odd t)
  have hfftOps : ∀ k : ℕ, 2 * fftOps k = k * 2 ^ k := by
    intro k; induction k with
    | zero => simp [fftOps]
    | succ k ih => simp only [fftOps, pow_succ]; linarith
  refine ⟨fun k => ⟨hsyl k, horth k, hfwht k, hfwhtOps k⟩, hfft, fun k => ⟨hfftOps k, fun hk => ?_⟩,
    ?_, ?_, ?_⟩
  · have h := hfftOps k
    have hlt : k < 2 ^ (k + 1) := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      rw [pow_succ]; omega
    have hpos : 0 < 2 ^ k := by positivity
    rw [pow_succ] at hlt
    nlinarith [pow_two (2 ^ k)]
  · -- Witness 1
    refine ⟨by norm_num [tustinScalar], ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
    · simp only [tustinScalar]; norm_num
      have h1 : (1 + Complex.I : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      have h2 : (1 - Complex.I : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
      rw [div_eq_one_iff_eq (norm_ne_zero_iff.mpr h2)]
      have : Complex.normSq (1 + Complex.I) = Complex.normSq (1 - Complex.I) := by
        simp [Complex.normSq_apply]
      nlinarith [Complex.normSq_eq_norm_sq (1 + Complex.I),
        Complex.normSq_eq_norm_sq (1 - Complex.I),
        norm_nonneg (1 + Complex.I), norm_nonneg (1 - Complex.I)]
    · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · -- Witness 2
    exact ⟨by decide, by decide, by decide, by decide⟩
  · -- Witness 3
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    exact ⟨hs5, by nlinarith [Real.sqrt_nonneg 5], by nlinarith [Real.sqrt_nonneg 5]⟩

end TheoryLab.NNSubRiemannian.A57
