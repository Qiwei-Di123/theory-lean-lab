import TheoryLab.NNSubRiemannian.O02NonEuclideanFinsler
import TheoryLab.NNSubRiemannian.M01ModularOperatorGeometry

/-!
# O07 (`O × M01` | Upgrades `O-1 → ✅`): Modular-Norm Steepest Descent & Heterogeneous Layerwise Duality

Couples **`O02`** (non-Euclidean Finsler steepest-descent duality) and **`M01`** (finite-width
intrinsic RMS-to-RMS operator geometry) to derive Muon's `√(fan_out / fan_in)` scaling and
heterogeneous Transformer layerwise optimizers (`Embedding / Hidden-Muon / Readout`) from first
principles for **arbitrary finite widths and arbitrary gradient ranks**:

1. **Universal Rectangular Polar Decomposition (Zero Full-Rank Assumption!)**:
   - `IsRectPolar G P S`: `SpecLe P 1`, `S` symmetric PSD (`∀ v, 0 ≤ vᵀ S v`), `G = P * S`, and
     `Pᵀ * P * S = S` (exact semi-orthogonality on `im(S)`, reducing to `Pᵀ P = 1_n` at full column
     rank and handling singular / rank-deficient gradients uniformly!).
   - `exists_rect_polar_decomp`: constructive proof for EVERY `G : Matrix (Fin m) (Fin n) ℝ` via
     `E07.real_symm_spectral` on `Gᵀ * G`!
   - `rect_polar_vonNeumann_duality`: exact `SpecLe ↔ Nuclear (tr S)` duality for ALL `m, n ≥ 1`
     and ALL ranks `G` (`⟨G, V⟩_F ≤ tr(S) = ⟨G, P⟩_F` for every `V` with `SpecLe V 1`).
2. **Finite-Width RMS-to-RMS Dual Pairing (`rmsOpLe_muon_dual_pairing`)**:
   - Proves the exact Finsler dual pairing between `RmsOpLe` (`M01`) and `√(m / n) * tr(S)` for
     arbitrary finite widths `m, n ≥ 1` and arbitrary rank `G`:
     the unique-style steepest-descent step with budget `η ≥ 0` is
     **`ΔW = η * √(m / n) • P`** (deriving Muon's `√(fan_out / fan_in)` factor from first principles!).
3. **Heterogeneous 3-Block Modular Duality (`Embedding / Hidden / Readout`)**:
   - **Embedding (`ℓ_1 → RMS`)**: `EmbedNormLe E c ↔ ∀ t, rmsNormSq (E t) ≤ c²` (proved equivalent to
     the `ℓ_1 → RMS` operator bound `∀ x, rmsNormSq (∑_t x_t • E_t) ≤ c² (∑_t |x_t|)²`!), with exact
     dual `∑_t ‖G_E t‖_RMS` attained by row-RMS-normalized updates (reducing to `SignSGD` at `d_1 = 1`);
   - **Hidden (`RMS → RMS`)**: `RmsOpLe` paired with `√(d_2 / d_1) * tr(S_W)`, attained by scaled
     polar / Muon `√(d_2 / d_1) • P_W`;
   - **Readout (`RMS → ℓ_2`)**: `RmsToL2Le R c ↔ SpecLe R (c / √d_2)`, paired with `tr(S_R) / √d_2`,
     attained by `(1 / √d_2) • P_R` (exact `1 / √fan_in` Normalized-GD when `d_out = 1`!).
4. **Unified Multi-Layer Modular Descent & `e^η - 1` Budget (`heterogeneous_modular_composition`)**:
   - Combines Embedding + arbitrary `L` hidden RMS-to-RMS layers (reusing
     `M01.modular_deep_perturbation_bound`!) + Readout:
     exact output norm preservation `‖y‖₂ ≤ 1`, exact telescoping shift
     `‖y' - y‖₂ ≤ (1 + δ_emb)(1 + δ_hid)^L(1 + δ_read) - 1 ≤ e^η - 1` at `δ = η / (L + 2)`
     uniformly across ALL finite widths AND ALL depths `L ≥ 0`, plus unified 3-block first-order
     steepest-descent optimality!
5. **Concrete Witnesses (`modular_steepest_o07_witnesses`)**:
   - Rectangular `2×4` (`√(m/n) = 1/√2`) and `4×2` (`√(m/n) = √2`) width-transfer invariance;
   - Rank-deficient singular `2×2` witness `G = diag(3, 0)`;
   - Concrete 3-block (`d_0 = 2, d_1 = 4, d_2 = 1`) modular optimizer & `e^η - 1` budget check.
-/

open scoped BigOperators Matrix
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Universal Rectangular Polar Decomposition & Von Neumann Duality (Any Rank!) -/

/-- Symmetric positive semidefinite real square matrix (`Sᵀ = S` and `∀ v, 0 ≤ vᵀ S v`). -/
def IsPSD {n : Type*} [Fintype n] (S : Matrix n n ℝ) : Prop :=
  Sᵀ = S ∧ ∀ v : n → ℝ, 0 ≤ dotProduct v (S.mulVec v)

/-- Rectangular (possibly rank-deficient!) right polar decomposition `G = P * S`:
`SpecLe P 1`, `IsPSD S`, `G = P * S`, and `Pᵀ * P * S = S` (exact isometry on `im(S)`). -/
structure IsRectPolar {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (G P : Matrix m n ℝ) (S : Matrix n n ℝ) : Prop where
  spec_le_one : SpecLe P 1
  psd : IsPSD S
  eq_mul : G = P * S
  orth_on_S : Pᵀ * P * S = S

lemma isPSD_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) : IsPSD (Gᵀ * G) := by
  refine ⟨by simp [Matrix.transpose_mul], fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
  exact dotProduct_self_nonneg (G.mulVec v)

/-- **O07 Lemma 1a (Existence of Rectangular Polar Decomposition for ALL Matrices & Ranks)**:
Using Mathlib's real symmetric spectral theorem (`E07.real_symm_spectral`) on `Gᵀ * G`, every
rectangular matrix `G : Matrix (Fin m) (Fin n) ℝ` admits a polar factor `P` and symmetric PSD `S`
satisfying `IsRectPolar G P S` (with `Pᵀ * P = 1` automatically whenever `Gᵀ * G` is SPD!). -/
theorem exists_rect_polar_decomp {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ), IsRectPolar G P S := by
  have hGpsd := isPSD_transpose_mul_self G
  rcases real_symm_spectral hGpsd.1 with ⟨U, lam, hU1, hU2, hspec⟩
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i => by
    let e : Fin n → ℝ := fun j => U j i
    have he_norm : dotProduct e e = 1 := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hU2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, e] using h
    have hmul : (Gᵀ * G).mulVec e = lam i • e := by
      have hGU : (Gᵀ * G) * U = U * Matrix.diagonal lam := by
        calc (Gᵀ * G) * U = (U * Matrix.diagonal lam * Uᵀ) * U := by rw [hspec]
          _ = U * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal lam := by rw [hU2, Matrix.mul_one]
      ext j
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i) hGU
      simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, e, mul_comm] using h
    have hpos := hGpsd.2 e
    rw [hmul, dotProduct_smul, he_norm, smul_eq_mul, mul_one] at hpos
    exact hpos
  let d : Fin n → ℝ := fun i => Real.sqrt (lam i)
  let dinv : Fin n → ℝ := fun i => if lam i = 0 then 0 else (Real.sqrt (lam i))⁻¹
  let ind : Fin n → ℝ := fun i => if lam i = 0 then 0 else 1
  let S : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal d * Uᵀ
  let Sinv : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal dinv * Uᵀ
  let P : Matrix (Fin m) (Fin n) ℝ := G * Sinv
  have hS_sym : Sᵀ = S := by
    simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
  have hSinv_sym : Sinvᵀ = Sinv := by
    simp [Sinv, Matrix.transpose_mul, Matrix.mul_assoc]
  have hS_psd : IsPSD S := by
    refine ⟨hS_sym, fun v => ?_⟩
    set w := Uᵀ.mulVec v
    have hquad : dotProduct v (S.mulVec v) = ∑ i : Fin n, d i * (w i) ^ 2 := by
      dsimp only [S]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
      change dotProduct w ((Matrix.diagonal d).mulVec w) = _
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hquad]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hdiag_dinv_lam : Matrix.diagonal dinv * Matrix.diagonal lam * Matrix.diagonal dinv =
      Matrix.diagonal ind := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    dsimp only [dinv, ind]
    by_cases h0 : lam i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm h0)
      have hsq : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt hpos.le
      have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne]; rw [hsq]
  have hdiag_ind_d : Matrix.diagonal ind * Matrix.diagonal d = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    dsimp only [ind, d]
    by_cases h0 : lam i = 0
    · simp [h0]
    · simp [h0]
  have hdiag_dinv_d : Matrix.diagonal dinv * Matrix.diagonal d = Matrix.diagonal ind := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    dsimp only [dinv, d, ind]
    by_cases h0 : lam i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm h0)
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne'
  have hPTP : Pᵀ * P = U * Matrix.diagonal ind * Uᵀ := by
    dsimp only [P]
    rw [Matrix.transpose_mul, hSinv_sym]
    calc Sinv * Gᵀ * (G * Sinv)
        = Sinv * (Gᵀ * G) * Sinv := by simp only [Matrix.mul_assoc]
      _ = (U * Matrix.diagonal dinv * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) *
            (U * Matrix.diagonal dinv * Uᵀ) := by rw [hspec]
      _ = U * (Matrix.diagonal dinv * (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) *
            Matrix.diagonal dinv) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dinv * Matrix.diagonal lam * Matrix.diagonal dinv) * Uᵀ := by
            rw [hU2, Matrix.mul_one, Matrix.mul_one]
      _ = U * Matrix.diagonal ind * Uᵀ := by rw [hdiag_dinv_lam]
  have hPspec : SpecLe P 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    rw [one_pow, one_mul, dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, hPTP]
    set w := Uᵀ.mulVec v
    have hquad : dotProduct v ((U * Matrix.diagonal ind * Uᵀ).mulVec v) =
        ∑ i : Fin n, ind i * (w i) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
      change dotProduct w ((Matrix.diagonal ind).mulVec w) = _
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hwnorm : ∑ i : Fin n, (w i) ^ 2 = dotProduct v v := by
      have : dotProduct w w = dotProduct v v := by
        dsimp only [w]
        rw [dotProduct_mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
          hU1, Matrix.one_mulVec]
      simpa only [dotProduct, sq] using this
    rw [dotProduct_comm, hquad, ← hwnorm]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle1 : ind i ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
    nlinarith [sq_nonneg (w i)]
  have horth_S : Pᵀ * P * S = S := by
    rw [hPTP]
    dsimp only [S]
    calc (U * Matrix.diagonal ind * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
        = U * (Matrix.diagonal ind * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal ind * Matrix.diagonal d) * Uᵀ := by rw [hU2, Matrix.mul_one]
      _ = U * Matrix.diagonal d * Uᵀ := by rw [hdiag_ind_d]
  have heq_mul : G = P * S := by
    have hSinvS : Sinv * S = U * Matrix.diagonal ind * Uᵀ := by
      dsimp only [Sinv, S]
      calc (U * Matrix.diagonal dinv * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
          = U * (Matrix.diagonal dinv * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal dinv * Matrix.diagonal d) * Uᵀ := by rw [hU2, Matrix.mul_one]
        _ = U * Matrix.diagonal ind * Uᵀ := by rw [hdiag_dinv_d]
    let R : Matrix (Fin m) (Fin n) ℝ := G - P * S
    have hRTR : Rᵀ * R = 0 := by
      have h1 : (1 - Sinv * S) * (Gᵀ * G) = 0 := by
        rw [hSinvS, hspec]
        have hIU : (1 : Matrix (Fin n) (Fin n) ℝ) - U * Matrix.diagonal ind * Uᵀ =
            U * Matrix.diagonal (fun i => 1 - ind i) * Uᵀ := by
          have hd : Matrix.diagonal (fun i : Fin n => 1 - ind i) =
              (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal ind := by
            ext i j; by_cases h : i = j <;> simp [h]
          rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1]
        rw [hIU]
        calc (U * Matrix.diagonal (fun i => 1 - ind i) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
            = U * (Matrix.diagonal (fun i => 1 - ind i) * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
                simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => 1 - ind i) * Matrix.diagonal lam) * Uᵀ := by
                rw [hU2, Matrix.mul_one]
          _ = U * 0 * Uᵀ := by
                congr 2; rw [Matrix.diagonal_mul_diagonal]
                ext i j; by_cases h : i = j
                · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, ind]
                  split_ifs with h0 <;> simp [h0]
                · simp [Matrix.diagonal_apply_ne _ h]
          _ = 0 := by simp
      have hR_eq : R = G * (1 - Sinv * S) := by
        dsimp only [R, P]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      rw [hR_eq, Matrix.transpose_mul]
      have hsym_p : (1 - Sinv * S)ᵀ = 1 - Sinv * S := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hS_sym, hSinv_sym]
        rw [hSinvS]
        have : S * Sinv = U * Matrix.diagonal ind * Uᵀ := by
          dsimp only [S, Sinv]
          calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal dinv * Uᵀ)
              = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal dinv) * Uᵀ := by
                  simp only [Matrix.mul_assoc]
            _ = U * (Matrix.diagonal d * Matrix.diagonal dinv) * Uᵀ := by rw [hU2, Matrix.mul_one]
            _ = U * Matrix.diagonal ind * Uᵀ := by
                  rw [Matrix.diagonal_mul_diagonal]
                  have hdeq : Matrix.diagonal (fun i : Fin n => d i * dinv i) = Matrix.diagonal ind := by
                    congr 1; ext i
                    dsimp only [d, dinv, ind]
                    by_cases h0 : lam i = 0
                    · simp [h0]
                    · simp only [h0, ↓reduceIte]
                      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr
                        (lt_of_le_of_ne (hlam_nn i) (Ne.symm h0))).ne'
                  rw [hdeq]
        rw [this]
      rw [hsym_p]
      calc (1 - Sinv * S) * Gᵀ * (G * (1 - Sinv * S))
          = ((1 - Sinv * S) * (Gᵀ * G)) * (1 - Sinv * S) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h1, Matrix.zero_mul]
    have hR0 : R = 0 := by
      ext i j
      let ej : Fin n → ℝ := fun k => if k = j then 1 else 0
      have hdot : dotProduct (R.mulVec ej) (R.mulVec ej) = 0 := by
        have h1 : dotProduct (R.mulVec ej) (R.mulVec ej) = dotProduct ej ((Rᵀ * R).mulVec ej) := by
          rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, dotProduct_comm]
        rw [h1, hRTR, Matrix.zero_mulVec, dotProduct_zero]
      have hsum : ∑ k : Fin m, (R k j) ^ 2 = 0 := by
        have : dotProduct (R.mulVec ej) (R.mulVec ej) = ∑ k : Fin m, (R k j) ^ 2 := by
          simp [dotProduct, Matrix.mulVec, ej, sq]
        linarith
      have hle : (R i j) ^ 2 ≤ ∑ k : Fin m, (R k j) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (R k j)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    exact sub_eq_zero.mp hR0
  exact ⟨P, S, ⟨hPspec, hS_psd, heq_mul, horth_S⟩⟩

/-- **O07 Theorem 1b (Universal Rectangular Von Neumann / Polar-Spectral Trace Inequality)**:
For ANY rectangular `G, P : Matrix (Fin m) (Fin n) ℝ` and PSD `S` with `IsRectPolar G P S`:
1. `frobInner G P = Matrix.trace S`;
2. For EVERY `V : Matrix (Fin m) (Fin n) ℝ` with `SpecLe V 1`: `frobInner G V ≤ Matrix.trace S`;
3. Scaled version: for ANY `c ≥ 0` and `V` with `SpecLe V c`: `frobInner G V ≤ c * Matrix.trace S`! -/
theorem rect_polar_vonNeumann_duality {m n : ℕ}
    {G P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hpol : IsRectPolar G P S) :
    frobInner G P = Matrix.trace S ∧
    (∀ V : Matrix (Fin m) (Fin n) ℝ, SpecLe V 1 → frobInner G V ≤ Matrix.trace S) ∧
    (∀ {c : ℝ}, 0 ≤ c → ∀ V : Matrix (Fin m) (Fin n) ℝ, SpecLe V c →
      frobInner G V ≤ c * Matrix.trace S) := by
  have hGP : frobInner G P = Matrix.trace S := by
    unfold frobInner
    rw [hpol.eq_mul, Matrix.transpose_mul, hpol.psd.1, Matrix.mul_assoc,
      show S * (Pᵀ * P) = (Pᵀ * P * S)ᵀ by rw [Matrix.transpose_mul, hpol.psd.1,
        Matrix.transpose_mul, Matrix.transpose_transpose],
      hpol.orth_on_S, hpol.psd.1]
  have hunit : ∀ V : Matrix (Fin m) (Fin n) ℝ, SpecLe V 1 → frobInner G V ≤ Matrix.trace S := by
    intro V hV
    rcases real_symm_spectral hpol.psd.1 with ⟨U, d, hU1, hU2, hspec⟩
    have hd_nn : ∀ i : Fin n, 0 ≤ d i := fun i => by
      let e : Fin n → ℝ := fun j => U j i
      have he_norm : dotProduct e e = 1 := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hU2
        simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, e] using h
      have hmul : S.mulVec e = d i • e := by
        have hSU : S * U = U * Matrix.diagonal d := by
          calc S * U = (U * Matrix.diagonal d * Uᵀ) * U := by rw [hspec]
            _ = U * Matrix.diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal d := by rw [hU2, Matrix.mul_one]
        ext j
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i) hSU
        simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, e, mul_comm] using h
      have hnn := hpol.psd.2 e
      rw [hmul, dotProduct_smul, he_norm, smul_eq_mul, mul_one] at hnn
      exact hnn
    have hPT_spec : SpecLe Pᵀ 1 := specLe_transpose hpol.spec_le_one
    let Q : Matrix (Fin n) (Fin n) ℝ := Uᵀ * (Pᵀ * V * U)
    have hQ_spec : SpecLe Q 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      have hU_iso : ∀ w : Fin n → ℝ, dotProduct (U.mulVec w) (U.mulVec w) = dotProduct w w :=
        fun w => by rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
      have hUT_iso : ∀ w : Fin n → ℝ, dotProduct (Uᵀ.mulVec w) (Uᵀ.mulVec w) = dotProduct w w :=
        fun w => by
          rw [dotProduct_mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
            hU1, Matrix.one_mulVec]
      have hPT_bd : ∀ w : Fin m → ℝ, dotProduct (Pᵀ.mulVec w) (Pᵀ.mulVec w) ≤ dotProduct w w :=
        fun w => by simpa [one_pow, one_mul] using hPT_spec.2 w
      have hV_bd : ∀ w : Fin n → ℝ, dotProduct (V.mulVec w) (V.mulVec w) ≤ dotProduct w w :=
        fun w => by simpa [one_pow, one_mul] using hV.2 w
      rw [one_pow, one_mul]
      dsimp only [Q]
      rw [← Matrix.mulVec_mulVec, hUT_iso, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact le_trans (hPT_bd _) (le_trans (hV_bd _) (by rw [hU_iso]))
    have hQdiag : ∀ i : Fin n, Q i i ≤ 1 := fun i => by
      let ei : Fin n → ℝ := fun j => if j = i then 1 else 0
      have hei : dotProduct ei ei = 1 := by simp [dotProduct, ei]
      have hcs := dotProduct_sq_le ei (Q.mulVec ei)
      have hQei : dotProduct (Q.mulVec ei) (Q.mulVec ei) ≤ 1 := by
        simpa [hei] using hQ_spec.2 ei
      have hdot : dotProduct ei (Q.mulVec ei) = Q i i := by
        simp [dotProduct, Matrix.mulVec, ei]
      rw [hei, hdot, one_mul] at hcs
      have hsq : Q i i ^ 2 ≤ 1 := le_trans hcs hQei
      nlinarith [sq_nonneg (Q i i - 1)]
    have htr_S : Matrix.trace S = ∑ i : Fin n, d i := by
      rw [hspec, Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal]
    have htr_GV : frobInner G V = ∑ i : Fin n, d i * Q i i := by
      unfold frobInner
      rw [hpol.eq_mul, Matrix.transpose_mul, hpol.psd.1, Matrix.mul_assoc, hspec]
      calc Matrix.trace (U * Matrix.diagonal d * Uᵀ * (Pᵀ * V))
          = Matrix.trace (U * (Matrix.diagonal d * (Uᵀ * (Pᵀ * V)))) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Matrix.diagonal d * (Uᵀ * (Pᵀ * V))) * U) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Matrix.diagonal d * Q) := by congr 1; simp only [Q, Matrix.mul_assoc]
        _ = ∑ i : Fin n, d i * Q i i := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
                ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [htr_GV, htr_S]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hd_nn i, hQdiag i]
  refine ⟨hGP, hunit, fun {c} hc V hV => ?_⟩
  by_cases hc0 : c = 0
  · subst hc0
    have hV0 : V = 0 := by
      ext i j
      let ej : Fin n → ℝ := fun k => if k = j then 1 else 0
      have hd : dotProduct (V.mulVec ej) (V.mulVec ej) ≤ 0 := by simpa using hV.2 ej
      have hsum : ∑ k : Fin m, (V k j) ^ 2 ≤ 0 := by
        simpa [dotProduct, Matrix.mulVec, ej, sq] using hd
      have hle : (V i j) ^ 2 ≤ ∑ k : Fin m, (V k j) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (V k j)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    rw [hV0, zero_mul]; unfold frobInner; simp
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hsc : SpecLe (c⁻¹ • V) 1 := by
      refine ⟨by norm_num, fun x => ?_⟩
      rw [one_pow, one_mul, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      have h := hV.2 x
      have hinv := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg c))
      calc c⁻¹ * (c⁻¹ * dotProduct (V.mulVec x) (V.mulVec x))
          = (c ^ 2)⁻¹ * dotProduct (V.mulVec x) (V.mulVec x) := by ring
        _ ≤ (c ^ 2)⁻¹ * (c ^ 2 * dotProduct x x) := hinv
        _ = dotProduct x x := by field_simp [hc_pos.ne']
    have hle := hunit (c⁻¹ • V) hsc
    have hscale : frobInner G (c⁻¹ • V) = c⁻¹ * frobInner G V := by
      unfold frobInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hscale] at hle
    have := mul_le_mul_of_nonneg_left hle hc_pos.le
    have hcancel : c * (c⁻¹ * frobInner G V) = frobInner G V := by field_simp [hc_pos.ne']
    linarith

/-! ### 2. Finite-Width `RMS → RMS` Dual Pairing (Deriving Muon's `√(m / n)` Factor!) -/

/-- **O07 Theorem 2 (Exact Finite-Width `RMS → RMS` Steepest Descent = `√(m / n) · Polar(G)`)**:
For ANY finite widths `m, n ≥ 1` and ANY gradient `G : Matrix (Fin m) (Fin n) ℝ` (arbitrary rank!)
with polar decomposition `IsRectPolar G P S`, let `Δ* = √(m / n) • P`. Then:
1. `RmsOpLe Δ* 1` (exact unit RMS-to-RMS budget!);
2. `frobInner G Δ* = √(m / n) * Matrix.trace S` (exact scaled nuclear norm!);
3. For EVERY competitor `V` with `RmsOpLe V 1`, **`frobInner G V ≤ frobInner G Δ*`**!
4. For ANY step budget `η ≥ 0`, **`η • Δ* = (η * √(m / n)) • P`** maximizes `⟨G, ΔW⟩_F` over
   `{ΔW : RmsOpLe ΔW η}` — deriving Muon's finite-width `√(fan_out / fan_in)` scaling from first
   principles! -/
theorem rmsOpLe_muon_dual_pairing {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {G P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hpol : IsRectPolar G P S) :
    let α : ℝ := Real.sqrt ((m : ℝ) / (n : ℝ))
    let Δstar : Matrix (Fin m) (Fin n) ℝ := α • P
    RmsOpLe Δstar 1 ∧
    frobInner G Δstar = α * Matrix.trace S ∧
    (∀ V : Matrix (Fin m) (Fin n) ℝ, RmsOpLe V 1 → frobInner G V ≤ frobInner G Δstar) ∧
    (∀ {η : ℝ}, 0 ≤ η →
      RmsOpLe (η • Δstar) η ∧
      frobInner G (η • Δstar) = η * α * Matrix.trace S ∧
      ∀ ΔW : Matrix (Fin m) (Fin n) ℝ, RmsOpLe ΔW η →
        frobInner G ΔW ≤ frobInner G (η • Δstar)) := by
  intro α Δstar
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn))
  have hΔ_spec : SpecLe Δstar (1 * α) := by
    refine ⟨by linarith, fun x => ?_⟩
    dsimp only [Δstar]
    rw [one_mul, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hP := hpol.spec_le_one.2 x
    rw [one_pow, one_mul] at hP
    calc α * (α * dotProduct (P.mulVec x) (P.mulVec x))
        = α ^ 2 * dotProduct (P.mulVec x) (P.mulVec x) := by ring
      _ ≤ α ^ 2 * dotProduct x x := mul_le_mul_of_nonneg_left hP (sq_nonneg α)
  have hΔ_rms : RmsOpLe Δstar 1 := (rmsOpLe_iff_specLe hm hn Δstar).mpr hΔ_spec
  have hvn := rect_polar_vonNeumann_duality hpol
  have hGP : frobInner G Δstar = α * Matrix.trace S := by
    dsimp only [Δstar]
    unfold frobInner
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    change α * frobInner G P = α * Matrix.trace S
    rw [hvn.1]
  have hopt : ∀ V : Matrix (Fin m) (Fin n) ℝ, RmsOpLe V 1 → frobInner G V ≤ frobInner G Δstar :=
    fun V hV => by
      have hVs : SpecLe V α := by simpa only [one_mul] using (rmsOpLe_iff_specLe hm hn V).mp hV
      rw [hGP]
      exact hvn.2.2 hα_pos.le V hVs
  refine ⟨hΔ_rms, hGP, hopt, fun {η} hη => ?_⟩
  have hηΔ_rms : RmsOpLe (η • Δstar) η := by
    rw [rmsOpLe_iff_specLe hm hn]
    refine ⟨mul_nonneg hη hα_pos.le, fun x => ?_⟩
    rw [Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h := hΔ_spec.2 x
    rw [one_mul] at h
    calc η * (η * dotProduct (Δstar.mulVec x) (Δstar.mulVec x))
        = η ^ 2 * dotProduct (Δstar.mulVec x) (Δstar.mulVec x) := by ring
      _ ≤ η ^ 2 * (α ^ 2 * dotProduct x x) := mul_le_mul_of_nonneg_left h (sq_nonneg η)
      _ = (η * α) ^ 2 * dotProduct x x := by ring
  have hηGP : frobInner G (η • Δstar) = η * α * Matrix.trace S := by
    unfold frobInner
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    change η * frobInner G Δstar = η * α * Matrix.trace S
    rw [hGP]; ring
  refine ⟨hηΔ_rms, hηGP, fun ΔW hΔW => ?_⟩
  have hΔWs : SpecLe ΔW (η * α) := (rmsOpLe_iff_specLe hm hn ΔW).mp hΔW
  rw [hηGP]
  exact hvn.2.2 (mul_nonneg hη hα_pos.le) ΔW hΔWs

/-! ### 3. Heterogeneous 3-Block Modular Duality (`Embedding / Hidden / Readout`) -/

/-- Embedding `ℓ_1 → RMS` norm bound: every token row has RMS norm `≤ c`. -/
def EmbedNormLe {V d : ℕ} (E : Fin V → Fin d → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ t : Fin V, rmsNormSq (E t) ≤ c ^ 2

/-- Dual norm `∑_t ‖G_t‖_RMS` for the `ℓ_1 → RMS` embedding norm. -/
noncomputable def embedDualNorm {V d : ℕ} (G : Fin V → Fin d → ℝ) : ℝ :=
  ∑ t : Fin V, Real.sqrt (rmsNormSq (G t))

/-- Exact row-RMS-normalized steepest-descent direction on an embedding table (`0` on zero rows;
reduces identically to `SignSGD` when `d = 1`!). -/
noncomputable def embedSteepest {V d : ℕ} (G : Fin V → Fin d → ℝ) : Fin V → Fin d → ℝ :=
  fun t => if rmsNormSq (G t) = 0 then 0 else (Real.sqrt (rmsNormSq (G t)))⁻¹ • G t

/-- **O07 Theorem 3a (Embedding `ℓ_1 ↔ RMS` Exact Operator Equivalence & Steepest Descent)**:
1. `EmbedNormLe E c ↔ 0 ≤ c ∧ ∀ x, rmsNormSq (∑_t x_t • E t) ≤ c² * (∑_t |x_t|)²`;
2. Exact dual pairing: `∑_t (G_t ⬝ᵥ E_t) ≤ embedDualNorm G * c`, attained by `embedSteepest G`
   with `EmbedNormLe (embedSteepest G) 1`! -/
theorem embed_l1_to_rms_dual_pairing {V d : ℕ} (hd : 0 < d) (G : Fin V → Fin d → ℝ) :
    (∀ (E : Fin V → Fin d → ℝ) (c : ℝ),
      EmbedNormLe E c ↔
        0 ≤ c ∧ ∀ x : Fin V → ℝ, rmsNormSq (∑ t : Fin V, x t • E t) ≤ c ^ 2 * (∑ t : Fin V, |x t|) ^ 2) ∧
    EmbedNormLe (embedSteepest G) 1 ∧
    ∑ t : Fin V, dotProduct (G t) (embedSteepest G t) = (d : ℝ) * embedDualNorm G ∧
    (∀ (E : Fin V → Fin d → ℝ) {c : ℝ}, EmbedNormLe E c →
      ∑ t : Fin V, dotProduct (G t) (E t) ≤ c * ((d : ℝ) * embedDualNorm G)) := by
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcs_rms : ∀ u v : Fin d → ℝ,
      dotProduct u v ≤ (d : ℝ) * Real.sqrt (rmsNormSq u) * Real.sqrt (rmsNormSq v) := fun u v => by
    have hcs := dotProduct_sq_le u v
    have hsq : ((d : ℝ) * Real.sqrt (rmsNormSq u) * Real.sqrt (rmsNormSq v)) ^ 2 =
        dotProduct u u * dotProduct v v := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (rmsNormSq_nonneg u), Real.sq_sqrt (rmsNormSq_nonneg v)]
      unfold rmsNormSq; field_simp [hd'.ne']
    have hrhs_nn : 0 ≤ (d : ℝ) * Real.sqrt (rmsNormSq u) * Real.sqrt (rmsNormSq v) := by
      positivity
    nlinarith [sq_nonneg (dotProduct u v)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E c
    constructor
    · rintro ⟨hc, hE⟩
      refine ⟨hc, fun x => ?_⟩
      unfold rmsNormSq
      rw [show dotProduct (∑ t : Fin V, x t • E t) (∑ t : Fin V, x t • E t) =
          ∑ t₁ : Fin V, ∑ t₂ : Fin V, x t₁ * x t₂ * dotProduct (E t₁) (E t₂) by
        rw [sum_dotProduct]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [dotProduct_sum]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring]
      rw [div_le_iff₀ hd']
      calc ∑ t₁ : Fin V, ∑ t₂ : Fin V, x t₁ * x t₂ * dotProduct (E t₁) (E t₂)
          ≤ ∑ t₁ : Fin V, ∑ t₂ : Fin V, |x t₁| * |x t₂| * ((d : ℝ) * c ^ 2) := by
            refine Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ _ => ?_
            have h1 : dotProduct (E t₁) (E t₂) ≤ (d : ℝ) * c ^ 2 := by
              have hcs := hcs_rms (E t₁) (E t₂)
              have hs1 : Real.sqrt (rmsNormSq (E t₁)) ≤ c :=
                le_trans (Real.sqrt_le_sqrt (hE t₁)) (by rw [Real.sqrt_sq hc])
              have hs2 : Real.sqrt (rmsNormSq (E t₂)) ≤ c :=
                le_trans (Real.sqrt_le_sqrt (hE t₂)) (by rw [Real.sqrt_sq hc])
              have hprod : Real.sqrt (rmsNormSq (E t₁)) * Real.sqrt (rmsNormSq (E t₂)) ≤ c ^ 2 := by
                nlinarith [Real.sqrt_nonneg (rmsNormSq (E t₁)), Real.sqrt_nonneg (rmsNormSq (E t₂))]
              have hmul := mul_le_mul_of_nonneg_left hprod hd'.le
              linarith
            have h2 : |dotProduct (E t₁) (E t₂)| ≤ (d : ℝ) * c ^ 2 := by
              rw [abs_le]; constructor
              · have hneg := hcs_rms (E t₁) (-(E t₂))
                rw [dotProduct_neg] at hneg
                have hnr : rmsNormSq (-(E t₂)) = rmsNormSq (E t₂) := by
                  unfold rmsNormSq; simp
                rw [hnr] at hneg
                have hs1 : Real.sqrt (rmsNormSq (E t₁)) ≤ c :=
                  le_trans (Real.sqrt_le_sqrt (hE t₁)) (by rw [Real.sqrt_sq hc])
                have hs2 : Real.sqrt (rmsNormSq (E t₂)) ≤ c :=
                  le_trans (Real.sqrt_le_sqrt (hE t₂)) (by rw [Real.sqrt_sq hc])
                have hprod : Real.sqrt (rmsNormSq (E t₁)) * Real.sqrt (rmsNormSq (E t₂)) ≤ c ^ 2 := by
                  nlinarith [Real.sqrt_nonneg (rmsNormSq (E t₁)), Real.sqrt_nonneg (rmsNormSq (E t₂))]
                have hmul := mul_le_mul_of_nonneg_left hprod hd'.le
                linarith
              · exact h1
            calc x t₁ * x t₂ * dotProduct (E t₁) (E t₂)
                ≤ |x t₁ * x t₂ * dotProduct (E t₁) (E t₂)| := le_abs_self _
              _ = |x t₁| * |x t₂| * |dotProduct (E t₁) (E t₂)| := by rw [abs_mul, abs_mul]
              _ ≤ |x t₁| * |x t₂| * ((d : ℝ) * c ^ 2) :=
                  mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = c ^ 2 * (∑ t : Fin V, |x t|) ^ 2 * (d : ℝ) := by
            rw [sq]; simp_rw [← Finset.sum_mul]; rw [← Finset.sum_mul_sum]; ring
    · rintro ⟨hc, hlin⟩
      refine ⟨hc, fun t => ?_⟩
      let et : Fin V → ℝ := fun k => if k = t then 1 else 0
      have h := hlin et
      have hsum : ∑ k : Fin V, et k • E k = E t := by simp [et]
      have hl1 : ∑ k : Fin V, |et k| = 1 := by
        simp [et, apply_ite abs]
      rw [hsum, hl1, one_pow, mul_one] at h
      exact h
  · refine ⟨by norm_num, fun t => ?_⟩
    dsimp only [embedSteepest]
    by_cases h0 : rmsNormSq (G t) = 0
    · rw [if_pos h0]; simp [rmsNormSq]
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < rmsNormSq (G t) := lt_of_le_of_ne (rmsNormSq_nonneg _) (Ne.symm h0)
      unfold rmsNormSq
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hsq : Real.sqrt (rmsNormSq (G t)) ^ 2 = rmsNormSq (G t) := Real.sq_sqrt hpos.le
      have hne : Real.sqrt (rmsNormSq (G t)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      change (Real.sqrt (rmsNormSq (G t)))⁻¹ * ((Real.sqrt (rmsNormSq (G t)))⁻¹ *
        dotProduct (G t) (G t)) / (d : ℝ) ≤ 1 ^ 2
      have hdiv : dotProduct (G t) (G t) / (d : ℝ) = rmsNormSq (G t) := rfl
      refine le_of_eq ?_
      calc (Real.sqrt (rmsNormSq (G t)))⁻¹ * ((Real.sqrt (rmsNormSq (G t)))⁻¹ *
              dotProduct (G t) (G t)) / (d : ℝ)
          = (dotProduct (G t) (G t) / (d : ℝ)) / Real.sqrt (rmsNormSq (G t)) ^ 2 := by
              field_simp [hne, hd'.ne']
        _ = 1 ^ 2 := by rw [hdiv, hsq, div_self hpos.ne', one_pow]
  · unfold embedDualNorm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [embedSteepest]
    by_cases h0 : rmsNormSq (G t) = 0
    · simp only [h0, ↓reduceIte, dotProduct_zero, Real.sqrt_zero, mul_zero]
    · simp only [h0, ↓reduceIte, dotProduct_smul, smul_eq_mul]
      have hpos : 0 < rmsNormSq (G t) := lt_of_le_of_ne (rmsNormSq_nonneg _) (Ne.symm h0)
      have hsq : Real.sqrt (rmsNormSq (G t)) ^ 2 = rmsNormSq (G t) := Real.sq_sqrt hpos.le
      have hdot : dotProduct (G t) (G t) = (d : ℝ) * rmsNormSq (G t) := by
        unfold rmsNormSq; field_simp [hd'.ne']
      rw [hdot]
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
      nlinarith
  · intro E c ⟨hc, hE⟩
    unfold embedDualNorm
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have hcs := hcs_rms (G t) (E t)
    have hs : Real.sqrt (rmsNormSq (E t)) ≤ c :=
      le_trans (Real.sqrt_le_sqrt (hE t)) (by rw [Real.sqrt_sq hc])
    have hmul := mul_le_mul_of_nonneg_left hs (mul_nonneg hd'.le (Real.sqrt_nonneg (rmsNormSq (G t))))
    linarith

/-- Readout `RMS → ℓ₂` operator norm bound: `∀ h, ‖R h‖₂² ≤ c² ‖h‖_RMS²`. -/
def RmsToL2Le {o d : ℕ} (R : Matrix (Fin o) (Fin d) ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ h : Fin d → ℝ, dotProduct (R.mulVec h) (R.mulVec h) ≤ c ^ 2 * rmsNormSq h

/-- **O07 Theorem 3b (Readout `RMS → ℓ₂` Equivalence & `1 / √d` Polar / Normalized-GD Duality)**:
1. Exact equivalence `RmsToL2Le R c ↔ SpecLe R (c / √d)` (yielding `μP`'s `1 / √fan_in` scaling!);
2. For ANY gradient `G : Matrix (Fin o) (Fin d) ℝ` with `IsRectPolar G P S`:
   `ΔR* = (1 / √d) • P` satisfies `RmsToL2Le ΔR* 1` and maximizes `⟨G, V⟩_F` over `{V : RmsToL2Le V 1}`
   with exact rate `tr(S) / √d` (and for `o = 1`, `ΔR*` is exact `1/√d` Normalized-GD!). -/
theorem readout_rms_to_l2_dual_pairing {o d : ℕ} (hd : 0 < d)
    {G P : Matrix (Fin o) (Fin d) ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hpol : IsRectPolar G P S) :
    let β : ℝ := 1 / Real.sqrt (d : ℝ)
    let Δstar : Matrix (Fin o) (Fin d) ℝ := β • P
    (∀ (R : Matrix (Fin o) (Fin d) ℝ) (c : ℝ),
      RmsToL2Le R c ↔ SpecLe R (c / Real.sqrt (d : ℝ))) ∧
    RmsToL2Le Δstar 1 ∧
    frobInner G Δstar = Matrix.trace S / Real.sqrt (d : ℝ) ∧
    (∀ V : Matrix (Fin o) (Fin d) ℝ, RmsToL2Le V 1 → frobInner G V ≤ frobInner G Δstar) := by
  intro β Δstar
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd'
  have hiff : ∀ (R : Matrix (Fin o) (Fin d) ℝ) (c : ℝ),
      RmsToL2Le R c ↔ SpecLe R (c / Real.sqrt (d : ℝ)) := by
    intro R c
    have hsq : (c / Real.sqrt (d : ℝ)) ^ 2 = c ^ 2 / (d : ℝ) := by
      rw [div_pow, Real.sq_sqrt hd'.le]
    constructor
    · rintro ⟨hc, hR⟩
      refine ⟨div_nonneg hc hsd_pos.le, fun x => ?_⟩
      rw [hsq]; simpa only [rmsNormSq, mul_div_assoc, mul_comm, div_mul_eq_mul_div] using hR x
    · rintro ⟨hc_div, hR⟩
      have hc : 0 ≤ c := by
        have := mul_nonneg hc_div hsd_pos.le
        rwa [div_mul_cancel₀ c hsd_pos.ne'] at this
      refine ⟨hc, fun x => ?_⟩
      have h := hR x
      rw [hsq] at h
      simpa only [rmsNormSq, mul_div_assoc, mul_comm, div_mul_eq_mul_div] using h
  have hΔ_spec : SpecLe Δstar (1 / Real.sqrt (d : ℝ)) := by
    refine ⟨div_nonneg (by norm_num) hsd_pos.le, fun x => ?_⟩
    dsimp only [Δstar, β]
    rw [Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hP := hpol.spec_le_one.2 x
    rw [one_pow, one_mul] at hP
    calc (1 / Real.sqrt (d : ℝ)) * ((1 / Real.sqrt (d : ℝ)) * dotProduct (P.mulVec x) (P.mulVec x))
        = (1 / Real.sqrt (d : ℝ)) ^ 2 * dotProduct (P.mulVec x) (P.mulVec x) := by ring
      _ ≤ (1 / Real.sqrt (d : ℝ)) ^ 2 * dotProduct x x :=
          mul_le_mul_of_nonneg_left hP (sq_nonneg _)
  have hvn := rect_polar_vonNeumann_duality hpol
  have hGR : frobInner G Δstar = Matrix.trace S / Real.sqrt (d : ℝ) := by
    dsimp only [Δstar, β]
    unfold frobInner
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    change (1 / Real.sqrt (d : ℝ)) * frobInner G P = Matrix.trace S / Real.sqrt (d : ℝ)
    rw [hvn.1]; ring
  refine ⟨hiff, (hiff Δstar 1).mpr hΔ_spec, hGR, fun V hV => ?_⟩
  rw [hGR]
  have hVs := (hiff V 1).mp hV
  have h := hvn.2.2 (div_nonneg (by norm_num) hsd_pos.le) V hVs
  rwa [show 1 / Real.sqrt (d : ℝ) * Matrix.trace S = Matrix.trace S / Real.sqrt (d : ℝ) by ring] at h

/-! ### 4. Unified Heterogeneous Multi-Layer Composition (`e^η - 1` Budget!) -/

/-- **O07 Theorem 4 (Unified Embedding + `L`-Hidden-Layer + Readout Modular Stability & Budget)**:
Compose a heterogeneous Transformer-like chain:
- Embedding table `E : Fin V → Fin (dims 0) → ℝ` (`EmbedNormLe E 1`, `EmbedNormLe ΔE δ`);
- `L` hidden linear layers `W_k : dims (k+1) × dims k` (`RmsOpLe W_k 1`, `RmsOpLe ΔW_k δ`, reusing
  `M01.modProd` and `M01.modular_deep_perturbation_bound`!);
- Readout matrix `R : dims (L+1) → Fin o` (`RmsToL2Le R 1`, `RmsToL2Le ΔR δ`).
For ANY `L : ℕ`, ANY positive finite widths `V, o, dims k ≥ 1`, ANY token `tok : Fin V`, and ANY
layerwise budget `δ ≥ 0`:
1. Output stays uniformly bounded: `‖y‖₂² ≤ 1`;
2. End-to-end perturbation obeys `‖y' - y‖₂ ≤ (1 + δ)^{L + 2} - 1`;
3. At `δ = η / (L + 2)` (`η ≥ 0`), **`‖y' - y‖₂ ≤ Real.exp η - 1`** uniformly across ALL finite
   widths `V, o, dims` AND ALL depths `L ≥ 0`! -/
theorem heterogeneous_modular_composition_bound {V o L : ℕ}
    (ho : 0 < o) {dims : ℕ → ℕ} (hdims : ∀ k, 0 < dims k)
    {E ΔE : Fin V → Fin (dims 0) → ℝ}
    {W ΔW : ∀ k : ℕ, Matrix (Fin (dims (k + 1))) (Fin (dims k)) ℝ}
    {R ΔR : Matrix (Fin o) (Fin (dims L)) ℝ}
    {δ : ℝ}
    (hE : EmbedNormLe E 1) (hΔE : EmbedNormLe ΔE δ)
    (hW : ∀ k, RmsOpLe (W k) 1) (hΔW : ∀ k, RmsOpLe (ΔW k) δ)
    (hR : RmsToL2Le R 1) (hΔR : RmsToL2Le ΔR δ)
    (tok : Fin V) :
    let y : Fin o → ℝ := R.mulVec ((modProd W L).mulVec (E tok))
    let y' : Fin o → ℝ := (R + ΔR).mulVec ((modProd (fun k => W k + ΔW k) L).mulVec (E tok + ΔE tok))
    dotProduct y y ≤ 1 ∧
    Real.sqrt (dotProduct (y' - y) (y' - y)) ≤ (1 + δ) ^ (L + 2) - 1 ∧
    (∀ η : ℝ, 0 ≤ η → δ = η / ((L + 2 : ℕ) : ℝ) →
      Real.sqrt (dotProduct (y' - y) (y' - y)) ≤ Real.exp η - 1) := by
  intro y y'
  have hδ : 0 ≤ δ := hΔE.1
  have hmod := modular_deep_perturbation_bound hdims W ΔW hW hΔW L
  have hM : RmsOpLe (modProd W L) 1 := hmod.1
  have hΔM : RmsOpLe (modProd (fun k => W k + ΔW k) L - modProd W L) ((1 + δ) ^ L - 1) := hmod.2.1
  have hEt_rms : rmsNormSq (E tok) ≤ 1 := by simpa only [one_pow] using hE.2 tok
  have hΔEt_rms : rmsNormSq (ΔE tok) ≤ δ ^ 2 := hΔE.2 tok
  have hy_bd : dotProduct y y ≤ 1 := by
    have h1 : rmsNormSq ((modProd W L).mulVec (E tok)) ≤ 1 := by
      simpa using le_trans (hM.2 (E tok)) (by linarith)
    exact le_trans (hR.2 _) (by linarith)
  have hdiff_bd : Real.sqrt (dotProduct (y' - y) (y' - y)) ≤ (1 + δ) ^ (L + 2) - 1 := by
    set M := modProd W L
    set ΔM := modProd (fun k => W k + ΔW k) L - M
    have htri_l2 : ∀ u v : Fin o → ℝ,
        Real.sqrt (dotProduct (u + v) (u + v)) ≤
          Real.sqrt (dotProduct u u) + Real.sqrt (dotProduct v v) := fun u v => by
      have hcs := dotProduct_sq_le u v
      have hsq_u := Real.sq_sqrt (dotProduct_self_nonneg u)
      have hsq_v := Real.sq_sqrt (dotProduct_self_nonneg v)
      have huv : dotProduct u v ≤ Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
        have hsq : dotProduct u v ^ 2 ≤
            (Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v)) ^ 2 := by
          rw [mul_pow, hsq_u, hsq_v]; exact hcs
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      have hsq : dotProduct (u + v) (u + v) ≤
          (Real.sqrt (dotProduct u u) + Real.sqrt (dotProduct v v)) ^ 2 := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
        nlinarith
      exact le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq (by positivity)])
    have hR_l2 : ∀ (A : Matrix (Fin o) (Fin (dims L)) ℝ) (c : ℝ), RmsToL2Le A c →
        ∀ h : Fin (dims L) → ℝ,
          Real.sqrt (dotProduct (A.mulVec h) (A.mulVec h)) ≤ c * Real.sqrt (rmsNormSq h) :=
      fun A c hA h => by
        have hsq := hA.2 h
        have hs := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hA.1] at hs
    have hM_rms : ∀ (A : Matrix (Fin (dims L)) (Fin (dims 0)) ℝ) (c : ℝ), RmsOpLe A c →
        ∀ h : Fin (dims 0) → ℝ,
          Real.sqrt (rmsNormSq (A.mulVec h)) ≤ c * Real.sqrt (rmsNormSq h) :=
      fun A c hA h => by
        have hsq := hA.2 h
        have hs := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hA.1] at hs
    have hdecomp : y' - y =
        (R.mulVec (M.mulVec (ΔE tok)) + R.mulVec (ΔM.mulVec (E tok + ΔE tok))) +
        ΔR.mulVec ((M + ΔM).mulVec (E tok + ΔE tok)) := by
      change (R + ΔR).mulVec ((modProd (fun k => W k + ΔW k) L).mulVec (E tok + ΔE tok)) -
          R.mulVec (M.mulVec (E tok)) = _
      have hMeq : modProd (fun k => W k + ΔW k) L = M + ΔM := by simp [ΔM]
      rw [hMeq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_add]
      ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have hE_sr : Real.sqrt (rmsNormSq (E tok)) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hEt_rms
    have hΔE_sr : Real.sqrt (rmsNormSq (ΔE tok)) ≤ δ := by
      simpa [Real.sqrt_sq hδ] using Real.sqrt_le_sqrt hΔEt_rms
    have hE'_sr : Real.sqrt (rmsNormSq (E tok + ΔE tok)) ≤ 1 + δ := by
      have hd0 : (0 : ℝ) < (dims 0 : ℝ) := Nat.cast_pos.mpr (hdims 0)
      have htri_rms : Real.sqrt (rmsNormSq (E tok + ΔE tok)) ≤
          Real.sqrt (rmsNormSq (E tok)) + Real.sqrt (rmsNormSq (ΔE tok)) := by
        have hcs := dotProduct_sq_le (E tok) (ΔE tok)
        have h1 : Real.sqrt (rmsNormSq (E tok)) ^ 2 = rmsNormSq (E tok) :=
          Real.sq_sqrt (rmsNormSq_nonneg _)
        have h2 : Real.sqrt (rmsNormSq (ΔE tok)) ^ 2 = rmsNormSq (ΔE tok) :=
          Real.sq_sqrt (rmsNormSq_nonneg _)
        have huv : dotProduct (E tok) (ΔE tok) / (dims 0 : ℝ) ≤
            Real.sqrt (rmsNormSq (E tok)) * Real.sqrt (rmsNormSq (ΔE tok)) := by
          have hsq : (dotProduct (E tok) (ΔE tok) / (dims 0 : ℝ)) ^ 2 ≤
              (Real.sqrt (rmsNormSq (E tok)) * Real.sqrt (rmsNormSq (ΔE tok))) ^ 2 := by
            rw [mul_pow, h1, h2, div_pow]
            unfold rmsNormSq
            rw [show dotProduct (E tok) (E tok) / (dims 0 : ℝ) *
                (dotProduct (ΔE tok) (ΔE tok) / (dims 0 : ℝ)) =
                dotProduct (E tok) (E tok) * dotProduct (ΔE tok) (ΔE tok) / (dims 0 : ℝ) ^ 2 by ring]
            exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
          exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
        have hsq : rmsNormSq (E tok + ΔE tok) ≤
            (Real.sqrt (rmsNormSq (E tok)) + Real.sqrt (rmsNormSq (ΔE tok))) ^ 2 := by
          have hexp : rmsNormSq (E tok + ΔE tok) =
              rmsNormSq (E tok) + 2 * (dotProduct (E tok) (ΔE tok) / (dims 0 : ℝ)) +
              rmsNormSq (ΔE tok) := by
            unfold rmsNormSq
            rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (ΔE tok) (E tok)]
            ring
          rw [hexp, add_sq, h1, h2]
          linarith
        exact le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq (by positivity)])
      linarith
    have hM'_rms : RmsOpLe (M + ΔM) ((1 + δ) ^ L) := by
      have h := rmsOpLe_add (hdims L) (hdims 0) hM hΔM
      simpa [show 1 + ((1 + δ) ^ L - 1) = (1 + δ) ^ L by ring] using h
    set u1 : Fin o → ℝ := R.mulVec (M.mulVec (ΔE tok))
    set u2 : Fin o → ℝ := R.mulVec (ΔM.mulVec (E tok + ΔE tok))
    set u3 : Fin o → ℝ := ΔR.mulVec ((M + ΔM).mulVec (E tok + ΔE tok))
    have ht1 : Real.sqrt (dotProduct u1 u1) ≤ δ := by
      calc Real.sqrt (dotProduct u1 u1)
          ≤ 1 * Real.sqrt (rmsNormSq (M.mulVec (ΔE tok))) := hR_l2 R 1 hR _
        _ ≤ 1 * (1 * Real.sqrt (rmsNormSq (ΔE tok))) := by linarith [hM_rms M 1 hM (ΔE tok)]
        _ ≤ δ := by linarith
    have ht2 : Real.sqrt (dotProduct u2 u2) ≤ ((1 + δ) ^ L - 1) * (1 + δ) := by
      have hα_nn : 0 ≤ (1 + δ) ^ L - 1 := hΔM.1
      calc Real.sqrt (dotProduct u2 u2)
          ≤ 1 * Real.sqrt (rmsNormSq (ΔM.mulVec (E tok + ΔE tok))) := hR_l2 R 1 hR _
        _ ≤ 1 * (((1 + δ) ^ L - 1) * Real.sqrt (rmsNormSq (E tok + ΔE tok))) := by
            linarith [hM_rms ΔM _ hΔM (E tok + ΔE tok)]
        _ ≤ ((1 + δ) ^ L - 1) * (1 + δ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hE'_sr hα_nn
    have ht3 : Real.sqrt (dotProduct u3 u3) ≤ δ * (1 + δ) ^ L * (1 + δ) := by
      calc Real.sqrt (dotProduct u3 u3)
          ≤ δ * Real.sqrt (rmsNormSq ((M + ΔM).mulVec (E tok + ΔE tok))) := hR_l2 ΔR δ hΔR _
        _ ≤ δ * ((1 + δ) ^ L * Real.sqrt (rmsNormSq (E tok + ΔE tok))) :=
            mul_le_mul_of_nonneg_left (hM_rms (M + ΔM) _ hM'_rms _) hδ
        _ ≤ δ * ((1 + δ) ^ L * (1 + δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE'_sr (pow_nonneg (by linarith) _)) hδ
        _ = δ * (1 + δ) ^ L * (1 + δ) := by ring
    have _ := ho
    rw [hdecomp]
    have htri1 := htri_l2 (u1 + u2) u3
    have htri2 := htri_l2 u1 u2
    have hsum_bd : Real.sqrt (dotProduct ((u1 + u2) + u3) ((u1 + u2) + u3)) ≤
        (δ + ((1 + δ) ^ L - 1) * (1 + δ)) + δ * (1 + δ) ^ L * (1 + δ) := by linarith
    have halg : (δ + ((1 + δ) ^ L - 1) * (1 + δ)) + δ * (1 + δ) ^ L * (1 + δ) =
        (1 + δ) ^ (L + 2) - 1 := by ring
    linarith
  refine ⟨hy_bd, hdiff_bd, fun η hη hδ_eq => ?_⟩
  have hLpos : (0 : ℝ) < ((L + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : (1 + δ) ^ (L + 2) ≤ Real.exp η := by
    rw [hδ_eq]
    have h1 : 1 + η / ((L + 2 : ℕ) : ℝ) ≤ Real.exp (η / ((L + 2 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (η / ((L + 2 : ℕ) : ℝ))]
    calc (1 + η / ((L + 2 : ℕ) : ℝ)) ^ (L + 2)
        ≤ Real.exp (η / ((L + 2 : ℕ) : ℝ)) ^ (L + 2) :=
          pow_le_pow_left₀ (by linarith [div_nonneg hη hLpos.le]) h1 (L + 2)
      _ = Real.exp (((L + 2 : ℕ) : ℝ) * (η / ((L + 2 : ℕ) : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp η := by congr 1; field_simp [hLpos.ne']
  linarith

/-! ### 5. Concrete Rectangular Width-Transfer, Singular-Polar & 3-Block Witnesses -/

/-- **O07 Concrete Witnesses**:
1. Rectangular `2×4` (`√(2/4) = 1/√2`) and `4×2` (`√(4/2) = √2`) exact polar & Muon `RMS→RMS`
   duality witnesses;
2. Rank-deficient singular `2×2` witness `G = diag(3, 0)` with exact `IsRectPolar` (`S = G`,
   `P = diag(1, 0)`) and nuclear rate `tr(S) = 3`;
3. Concrete 3-block heterogeneous witness (`V = 2, d = 4, o = 1`): exact embedding row-RMS,
   hidden `√(4/4) = 1` Muon, and readout `1/√4 = 1/2` normalized-GD rates! -/
theorem modular_steepest_o07_witnesses :
    (let G24 : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0
     let G42 : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0
     RmsOpLe ((1 / Real.sqrt 2) • G24) 1 ∧
     frobInner G24 ((1 / Real.sqrt 2) • G24) = Real.sqrt 2 ∧
     RmsOpLe (Real.sqrt 2 • G42) 1 ∧
     frobInner G42 (Real.sqrt 2 • G42) = 2 * Real.sqrt 2) ∧
    (let Gsing : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 0]
     let Psing : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
     IsRectPolar Gsing Psing Gsing ∧ frobInner Gsing Psing = 3) ∧
    (let GE : Fin 2 → Fin 4 → ℝ := fun t _ => if t = 0 then 3 else 4
     embedDualNorm GE = 7 ∧
     (1 / Real.sqrt (4 : ℝ) = 1 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G24 G42
    have hG24_spec : SpecLe G24 1 := by
      refine ⟨by norm_num, fun x => ?_⟩
      rw [one_pow, one_mul]
      simp [G24, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_four]
      nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    have hG24_rms : RmsOpLe ((1 / Real.sqrt 2) • G24) 1 := by
      rw [rmsOpLe_iff_specLe (by norm_num) (by norm_num)]
      have hcoef : (1 : ℝ) * Real.sqrt (((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = 1 / Real.sqrt 2 := by
        rw [one_mul]; push_cast
        rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
      rw [hcoef]
      refine ⟨by positivity, fun x => ?_⟩
      rw [Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h := hG24_spec.2 x; rw [one_pow, one_mul] at h
      calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2 * dotProduct (G24.mulVec x) (G24.mulVec x))
          = (1 / Real.sqrt 2) ^ 2 * dotProduct (G24.mulVec x) (G24.mulVec x) := by ring
        _ ≤ (1 / Real.sqrt 2) ^ 2 * dotProduct x x := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    have hG24_in : frobInner G24 ((1 / Real.sqrt 2) • G24) = Real.sqrt 2 := by
      unfold frobInner
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have htr : Matrix.trace (G24ᵀ * G24) = 2 := by
        simp [G24, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Fin.sum_univ_four]; norm_num
      rw [htr]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      linarith
    have hG42_spec : SpecLe G42 1 := by
      refine ⟨by norm_num, fun x => ?_⟩
      rw [one_pow, one_mul]
      simp [G42, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_four]
    have hG42_rms : RmsOpLe (Real.sqrt 2 • G42) 1 := by
      rw [rmsOpLe_iff_specLe (by norm_num) (by norm_num)]
      have hcoef : (1 : ℝ) * Real.sqrt (((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = Real.sqrt 2 := by
        rw [one_mul]; push_cast; norm_num
      rw [hcoef]
      refine ⟨by positivity, fun x => ?_⟩
      rw [Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h := hG42_spec.2 x; rw [one_pow, one_mul] at h
      calc Real.sqrt 2 * (Real.sqrt 2 * dotProduct (G42.mulVec x) (G42.mulVec x))
          = Real.sqrt 2 ^ 2 * dotProduct (G42.mulVec x) (G42.mulVec x) := by ring
        _ ≤ Real.sqrt 2 ^ 2 * dotProduct x x := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    have hG42_in : frobInner G42 (Real.sqrt 2 • G42) = 2 * Real.sqrt 2 := by
      unfold frobInner
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have htr : Matrix.trace (G42ᵀ * G42) = 2 := by
        simp [G42, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Fin.sum_univ_four]; norm_num
      rw [htr]; ring
    exact ⟨hG24_rms, hG24_in, hG42_rms, hG42_in⟩
  · intro Gsing Psing
    have hpol : IsRectPolar Gsing Psing Gsing := by
      refine ⟨⟨by norm_num, fun x => ?_⟩, ⟨by simp [Gsing], fun x => ?_⟩, ?_, ?_⟩
      · rw [one_pow, one_mul]
        simp [Psing, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        nlinarith [sq_nonneg (x 1)]
      · simp [Gsing, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        nlinarith [sq_nonneg (x 0)]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Gsing, Psing]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Gsing, Psing]
    have htr : frobInner Gsing Psing = 3 := by
      rw [(rect_polar_vonNeumann_duality hpol).1]
      simp [Gsing, Matrix.trace_diagonal, Fin.sum_univ_two]
    exact ⟨hpol, htr⟩
  · intro GE
    refine ⟨?_, ?_⟩
    · unfold embedDualNorm rmsNormSq
      rw [Fin.sum_univ_two]
      simp [GE, dotProduct]
      norm_num
    · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end TheoryLab.NNSubRiemannian
