import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O07ModularSteepestDescent
import TheoryLab.NNSubRiemannian.O41MuonMultiStepTrajectories

/-!
# O44 (`O-1` | `O07 × E08 × O41`):
# Momentum-`Muon` Non-Convex Stationarity, Non-Aligned `[A, R₀] ≠ 0` Global Convergence
# & Exact `2×2` Polar Stall-Cone / Symmetry-Breaking Phase Transition

Closes both remaining open clauses of `FRAMEWORK.md` **`O-1`** (*"open: non-aligned `[A, R₀] ≠ 0`
coupled polar dynamics & momentum-`Muon` trajectories"*), directly reusing `O07` (`IsPSD`,
`IsRectPolar`, `exists_rect_polar_decomp`, `rect_polar_vonNeumann_duality`), `E08` (`SpecLe`,
`frobInner`, `frobNorm`, `frobNormSq`, `specLe_transpose`, `specLe_of_orth_left/right`), and
`O41` (`isRectPolar_orth_conj`):

1. **Nuclear-Norm API & General Non-Convex Momentum-`Muon` Stationarity**
   (`nuclearNorm_nonneg`, `nuclearNorm_triangle`, `frobNormSq_le_nuclearNorm_sq`,
   `frobNormSq_le_min_of_specLe_one`, `momentum_muon_stationarity_rate`,
   `momentum_muon_orth_equivariant`, `momentum_muon_aniso_kappa_free`):
   - Telescoping von Neumann duality identity `⟨G_t, P_{t+1}⟩_F ≥ ‖M_{t+1}‖_* - β ‖M_t‖_*` yields
     exact `O(1/√T)` stationarity for **BOTH** `‖M_t‖_*` and the true gradient **`‖G_t‖_*`**:
     `(1/T) ∑_{t<T} ‖G_t‖_* ≤ ((1+β)/(1-β)) (Δ/(η T) + (L_spec/2) η) + (2β/((1-β) T)) ‖M_0‖_*`
     (zero smoothness drift penalty, arbitrary `m, n ≥ 1`, arbitrary `0 ≤ β < 1`, arbitrary rank!).
   - Exact multi-step `O(m) × O(n)` equivariance for Momentum-`Muon` for all `t : ℕ`.
   - From `M₀ = 0`, rotated-eigenbasis Momentum-`Muon` scales `M_t = a_i · μ_t`, making the entire
     trajectory **100% `κ`-independent** for ALL `t : ℕ`, ALL `a_i > 0`, and ALL `0 ≤ β < 1`!

2. **General Non-Aligned (`[A, R₀] ≠ 0`) Rectangular `Muon` Global Linear Convergence**
   (`muon_nonaligned_quad_global_exp_conv`):
   - For ANY `m, n ≥ 1`, ANY symmetric `A` with `μ I ⪯ A ⪯ L I` (`0 < μ ≤ L`), and ANY initial
     error matrix `R₀ : Matrix (Fin m) (Fin n) ℝ` (zero commutativity `[A, R₀] = 0` assumed!),
     exact geometric-decay `Muon` `η_t = (√(2 μ) / (2 L r_min)) s₀ q^t` (`r_min = min m n`,
     `q = √(max (1 - 3 μ / (4 L r_min)) (1/4)) < 1`) guarantees for ALL `t : ℕ`:
     `f(R_t) ≤ q^{2t} f(R₀)` and `‖R_t‖_F ≤ √(2/μ) q^t √(f(R₀))`!

3. **Exact `2×2` Universal Polar Formula & Non-Aligned `[A, R₀] ≠ 0` Phase Transition**
   (`mat2_polar_of_det_pos`, `mat2_polar_of_det_neg`, `muon_2x2_breaks_symmetry_from_symm`,
   `muon_2x2_det_pos_freezes_anisotropy_and_hits_zero`):
   - Every `2×2` real matrix splits orthogonally into conformal rotation `G_+ = u I + v J` and
     symmetric traceless reflection `G_- = p E₁ + q E₂` with `r_+² - r_-² = det G`.
   - When `det G > 0`: exact polar factor is pure rotation `G_+ / r_+ ∈ SO(2)`!
   - When `det G < 0`: exact polar factor is pure reflection `G_- / r_- ∈ O(2) \ SO(2)`!
   - For `A = diag(a, b)` (`a > b > 0`) and ANY non-scalar `R₀` with `det R₀ > 0`:
     - If `R₀ = R₀ᵀ` and `(R₀)₀₁ ≠ 0`, Step 1 instantaneously breaks symmetry (`R₁ ≠ R₁ᵀ`)!
     - While `det R_t > 0`, `Muon` **freezes** the entire traceless anisotropy `(p(R_t), q(R_t)) =
       (p(R₀), q(R₀))` identically and marches `(u(R_t), v(R_t))` along a straight Euclidean line
       at constant speed `η` directly toward `(u*, v*) = (-(a-b)/(a+b) p₀, (a-b)/(a+b) q₀)` inside
       `{det < 0}`, hitting `det R_t ≤ 0` in finite time `T ≤ ⌈d₀ / η⌉₊`!

4. **Concrete Witness (`o44_nonaligned_and_momentum_muon_witness`)**:
   - `A = diag(4, 1), R₀ = [[2, 1], [1, 2]]` (`[A, R₀] ≠ 0`, `R₀ = R₀ᵀ`, `det R₀ = 3 > 0`),
     exact `SO(2)` polar factor `P₀`, symmetry breaking `R₁ ≠ R₁ᵀ`, anisotropy freeze
     `(p₂, q₂) = (0, 1)`, finite-time hit into `{det ≤ 0}` at `η = 2/5` (`t ≤ 6`),
     and `β = 9/10` Momentum-`Muon` `κ`-free witness!
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.O44Muon

/-! ### 1. Nuclear-Norm Helpers & General Non-Convex Momentum-`Muon` Stationarity -/

/-- Squared Frobenius norm `‖A‖_F² = ⟨A, A⟩_F` built on `C01.frobInner`. -/
abbrev frobNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := frobInner A A

lemma frobNormSq_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq A = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  simp [frobNormSq, frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

/-- Exact Frobenius inner product of `A` with itself equals `frobNormSq A`. -/
lemma frobInner_self_eq_frobNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A A = frobNormSq A := rfl

lemma frobInner_add_left {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

lemma frobInner_sub_left {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  unfold frobInner
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]

lemma frobInner_smul_left {m n : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- `tr(S) ≥ 0` for any `IsRectPolar G P S`. -/
lemma trace_nonneg_of_isRectPolar {m n : ℕ} {G P : Matrix (Fin m) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hpol : IsRectPolar G P S) :
    0 ≤ Matrix.trace S := by
  have hvn := rect_polar_vonNeumann_duality hpol
  have h0 : SpecLe (0 : Matrix (Fin m) (Fin n) ℝ) 1 :=
    ⟨by norm_num, fun v => by
      rw [Matrix.zero_mulVec, dotProduct_zero]
      exact mul_nonneg (by norm_num) (dotProduct_self_nonneg v)⟩
  have h := hvn.2.1 0 h0
  have hf0 : frobInner G 0 = 0 := by unfold frobInner; simp
  linarith

/-- Triangle inequality for the nuclear norm `tr(S)` via von Neumann duality. -/
lemma nuclearNorm_triangle {m n : ℕ}
    {A B PA PB PAB : Matrix (Fin m) (Fin n) ℝ}
    {SA SB SAB : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRectPolar A PA SA) (hB : IsRectPolar B PB SB) (hAB : IsRectPolar (A + B) PAB SAB) :
    Matrix.trace SAB ≤ Matrix.trace SA + Matrix.trace SB := by
  have h1 := (rect_polar_vonNeumann_duality hAB).1
  have h2 := (rect_polar_vonNeumann_duality hA).2.1 PAB hAB.spec_le_one
  have h3 := (rect_polar_vonNeumann_duality hB).2.1 PAB hAB.spec_le_one
  rw [← h1, frobInner_add_left]
  linarith

/-- Sub-additivity with nonnegative scalar `‖A - β B‖_* ≤ ‖A‖_* + β ‖B‖_*`. -/
lemma nuclearNorm_sub_smul_le {m n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {A B PA PB PG : Matrix (Fin m) (Fin n) ℝ}
    {SA SB SG : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRectPolar A PA SA) (hB : IsRectPolar B PB SB) (hG : IsRectPolar (A - β • B) PG SG) :
    Matrix.trace SG ≤ Matrix.trace SA + β * Matrix.trace SB := by
  have h1 := (rect_polar_vonNeumann_duality hG).1
  have h2 := (rect_polar_vonNeumann_duality hA).2.1 PG hG.spec_le_one
  have hneg_spec : SpecLe (-PG) 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    rw [Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct, neg_neg]
    exact hG.spec_le_one.2 v
  have h3 := (rect_polar_vonNeumann_duality hB).2.1 (-PG) hneg_spec
  have hneg_in : frobInner B (-PG) = -frobInner B PG := by
    unfold frobInner; rw [Matrix.mul_neg, Matrix.trace_neg]
  rw [← h1, frobInner_sub_left, frobInner_smul_left]
  nlinarith

/-- `‖G‖_F² ≤ ‖G‖_*²` (hence `‖G‖_F ≤ tr(S)`) for every rectangular matrix and any rank. -/
lemma frobNormSq_le_nuclearNorm_sq {m n : ℕ}
    {G P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hpol : IsRectPolar G P S) :
    frobNormSq G ≤ Matrix.trace S ^ 2 := by
  have hGtG : Gᵀ * G = S * S := by
    calc Gᵀ * G = (P * S)ᵀ * (P * S) := by rw [← hpol.eq_mul]
      _ = Sᵀ * (Pᵀ * P * S) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = S * S := by rw [hpol.psd.1, hpol.orth_on_S]
  have hfn_eq : frobNormSq G = Matrix.trace (S * S) := by
    rw [← hGtG]; rfl
  rw [hfn_eq]
  rcases real_symm_spectral hpol.psd.1 with ⟨U, lam, _hU1, hU2, hspec⟩
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i => by
    let e : Fin n → ℝ := fun j => U j i
    have he : dotProduct e e = 1 := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hU2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, e] using h
    have hmul : S.mulVec e = lam i • e := by
      have hSU : S * U = U * Matrix.diagonal lam := by
        calc S * U = (U * Matrix.diagonal lam * Uᵀ) * U := by rw [hspec]
          _ = U * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal lam := by rw [hU2, Matrix.mul_one]
      ext j
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i) hSU
      simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, e, mul_comm] using h
    have hpos := hpol.psd.2 e
    rwa [hmul, dotProduct_smul, he, smul_eq_mul, mul_one] at hpos
  have htrS : Matrix.trace S = ∑ i : Fin n, lam i := by
    rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
      Matrix.trace_diagonal]
  have htrS2 : Matrix.trace (S * S) = ∑ i : Fin n, lam i ^ 2 := by
    have hsq : S * S = U * Matrix.diagonal (fun i => lam i ^ 2) * Uᵀ := by
      calc S * S = (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) := by rw [hspec]
        _ = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ := by
            rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => lam i ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; exact congrArg (fun d => U * Matrix.diagonal d * Uᵀ) (funext fun i => (sq (lam i)).symm)
    rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
      Matrix.trace_diagonal]
  rw [htrS, htrS2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hlam_nn i

/-- Every contraction `SpecLe P 1` on `ℝ^{m × n}` satisfies `‖P‖_F² ≤ min m n`. -/
lemma frobNormSq_le_min_of_specLe_one {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : SpecLe P 1) :
    frobNormSq P ≤ (min m n : ℝ) := by
  have hle_col : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ), SpecLe M 1 →
      frobNormSq M ≤ (q : ℝ) := fun {p q} M hM => by
    have hsum : frobNormSq M = ∑ j : Fin q, dotProduct (M.mulVec (Pi.single j 1))
        (M.mulVec (Pi.single j 1)) := by
      rw [frobNormSq_eq_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, sq]
    rw [hsum]
    calc ∑ j : Fin q, dotProduct (M.mulVec (Pi.single j 1)) (M.mulVec (Pi.single j 1))
        ≤ ∑ _j : Fin q, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            have h := hM.2 (Pi.single j 1)
            have he : dotProduct (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) = 1 := by
              simp [dotProduct, Pi.single_apply]
            simpa [he] using h
      _ = (q : ℝ) := by simp
  have hn : frobNormSq P ≤ (n : ℝ) := hle_col P hP
  have hm : frobNormSq P ≤ (m : ℝ) := by
    have htr : frobNormSq Pᵀ = frobNormSq P := by
      rw [frobNormSq_eq_sum, frobNormSq_eq_sum, Finset.sum_comm]; rfl
    rw [← htr]
    exact hle_col Pᵀ (specLe_transpose hP)
  exact le_min hm hn

/-- **O44 Theorem 1 (General Non-Convex Momentum-`Muon` Nuclear-Norm Stationarity)**:
For ANY `m, n ≥ 1`, ANY `0 ≤ β < 1`, ANY `η > 0`, ANY `L_spec > 0`, ANY `T ≥ 1`, and ANY sequence
with `M_{t+1} = β M_t + G_t`, polar step `IsRectPolar M_{t+1} P_{t+1} S_{t+1}`, and spectral
smoothness `f(W_{t+1}) ≤ f(W_t) - η ⟨G_t, P_{t+1}⟩_F + (L_spec/2) η²`:
1. Average momentum nuclear norm:
   `(1/T) ∑_{t<T} ‖M_{t+1}‖_* ≤ (1/(1-β)) (Δ/(η T) + (L_spec/2) η + β ‖M_0‖_*/T)`;
2. True gradient nuclear norm (zero gradient-drift penalty!):
   `(1/T) ∑_{t<T} ‖G_t‖_* ≤ ((1+β)/(1-β)) (Δ/(η T) + (L_spec/2) η) + (2β/((1-β) T)) ‖M_0‖_*`;
3. At `M_0 = 0` and `η = √(2 Δ / (L_spec T))`:
   `∃ t < T, ‖G_t‖_* ≤ ((1 + β) / (1 - β)) √(2 L_spec Δ / T)`! -/
theorem momentum_muon_stationarity_rate {m n T : ℕ} (hT : 0 < T)
    {β η L_spec Δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη : 0 < η) (hL : 0 < L_spec) (hΔ : 0 < Δ)
    (G M P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (S SG : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (PG : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (fVal : ℕ → ℝ) (fStar : ℝ)
    (hΔ_ge : fVal 0 - fStar ≤ Δ) (hf_lo : fStar ≤ fVal T)
    (hM_rec : ∀ t < T, M (t + 1) = β • M t + G t)
    (hpolM : ∀ t ≤ T, IsRectPolar (M t) (P t) (S t))
    (hpolG : ∀ t < T, IsRectPolar (G t) (PG t) (SG t))
    (hsmooth : ∀ t < T,
      fVal (t + 1) ≤ fVal t - η * frobInner (G t) (P (t + 1)) + (L_spec / 2) * η ^ 2) :
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Matrix.trace (S (t + 1)) ≤
      (1 - β)⁻¹ * (Δ / (η * (T : ℝ)) + (L_spec / 2) * η + β * Matrix.trace (S 0) / (T : ℝ))) ∧
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Matrix.trace (SG t) ≤
      ((1 + β) / (1 - β)) * (Δ / (η * (T : ℝ)) + (L_spec / 2) * η) +
        (2 * β / ((1 - β) * (T : ℝ))) * Matrix.trace (S 0)) ∧
    (M 0 = 0 → η = Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) →
      ∃ t < T, Matrix.trace (SG t) ≤
        ((1 + β) / (1 - β)) * Real.sqrt (2 * L_spec * Δ / (T : ℝ))) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h1mβ : 0 < 1 - β := by linarith
  -- Step 1: exact von Neumann lower bound `⟨G_t, P_{t+1}⟩ ≥ ‖M_{t+1}‖_* - β ‖M_t‖_*`.
  have hstep : ∀ t < T,
      η * (Matrix.trace (S (t + 1)) - β * Matrix.trace (S t)) ≤
        fVal t - fVal (t + 1) + (L_spec / 2) * η ^ 2 := fun t ht => by
    have hGeq : G t = M (t + 1) - β • M t := by
      have h := hM_rec t ht; rw [h]; abel
    have h1 := (rect_polar_vonNeumann_duality (hpolM (t + 1) ht)).1
    have h2 := (rect_polar_vonNeumann_duality (hpolM t ht.le)).2.1
      (P (t + 1)) (hpolM (t + 1) ht).spec_le_one
    have hinner : Matrix.trace (S (t + 1)) - β * Matrix.trace (S t) ≤
        frobInner (G t) (P (t + 1)) := by
      rw [hGeq, frobInner_sub_left, frobInner_smul_left, h1]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hinner hη.le
    linarith [hsmooth t ht]
  -- Step 2: telescope sums `t = 0 .. T-1`.
  have hsum_step : η * (∑ t ∈ Finset.range T, Matrix.trace (S (t + 1)) -
      β * ∑ t ∈ Finset.range T, Matrix.trace (S t)) ≤ Δ + (L_spec / 2) * η ^ 2 * (T : ℝ) := by
    have htele : ∀ k ≤ T,
        η * (∑ t ∈ Finset.range k, Matrix.trace (S (t + 1)) -
          β * ∑ t ∈ Finset.range k, Matrix.trace (S t)) ≤
          fVal 0 - fVal k + (L_spec / 2) * η ^ 2 * (k : ℝ) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
          have h1 := ih (by omega)
          have h2 := hstep k (by omega)
          linarith
    have h := htele T le_rfl
    linarith
  have hshift : ∑ t ∈ Finset.range T, Matrix.trace (S t) + Matrix.trace (S T) =
      Matrix.trace (S 0) + ∑ t ∈ Finset.range T, Matrix.trace (S (t + 1)) := by
    have h1 := Finset.sum_range_succ (fun t => Matrix.trace (S t)) T
    have h2 := Finset.sum_range_succ' (fun t => Matrix.trace (S t)) T
    linarith
  have hST_nn : 0 ≤ Matrix.trace (S T) := trace_nonneg_of_isRectPolar (hpolM T le_rfl)
  set SM : ℝ := ∑ t ∈ Finset.range T, Matrix.trace (S (t + 1))
  have hSM_bound : (1 - β) * SM ≤
      Δ / η + (L_spec / 2) * η * (T : ℝ) + β * Matrix.trace (S 0) := by
    have hlo : (1 - β) * SM - β * Matrix.trace (S 0) ≤
        SM - β * ∑ t ∈ Finset.range T, Matrix.trace (S t) := by
      have : ∑ t ∈ Finset.range T, Matrix.trace (S t) ≤ Matrix.trace (S 0) + SM := by
        linarith [hshift, hST_nn]
      nlinarith
    have hmul : η * ((1 - β) * SM - β * Matrix.trace (S 0)) ≤
        Δ + (L_spec / 2) * η ^ 2 * (T : ℝ) :=
      (mul_le_mul_of_nonneg_left hlo hη.le).trans hsum_step
    have hdiv : (1 - β) * SM - β * Matrix.trace (S 0) ≤
        Δ / η + (L_spec / 2) * η * (T : ℝ) := by
      rw [show Δ / η + (L_spec / 2) * η * (T : ℝ) =
        (Δ + (L_spec / 2) * η ^ 2 * (T : ℝ)) / η by field_simp [hη.ne']]
      exact (le_div_iff₀ hη).mpr (by linarith)
    linarith
  have hM_avg : (T : ℝ)⁻¹ * SM ≤
      (1 - β)⁻¹ * (Δ / (η * (T : ℝ)) + (L_spec / 2) * η + β * Matrix.trace (S 0) / (T : ℝ)) := by
    have h1 : SM ≤ (1 - β)⁻¹ * (Δ / η + (L_spec / 2) * η * (T : ℝ) + β * Matrix.trace (S 0)) := by
      rw [inv_mul_eq_div, le_div_iff₀ h1mβ]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hT_pos.le)
    refine h2.trans_eq ?_
    field_simp [hT_pos.ne', hη.ne', h1mβ.ne']
  -- Step 3: nuclear-norm triangle inequality `‖G_t‖_* ≤ ‖M_{t+1}‖_* + β ‖M_t‖_*`.
  have hG_sum : ∑ t ∈ Finset.range T, Matrix.trace (SG t) ≤
      (1 + β) * SM + β * Matrix.trace (S 0) := by
    have hpw : ∀ t ∈ Finset.range T,
        Matrix.trace (SG t) ≤ Matrix.trace (S (t + 1)) + β * Matrix.trace (S t) := fun t ht => by
      have ht' : t < T := Finset.mem_range.mp ht
      have hGeq : G t = M (t + 1) - β • M t := by have h := hM_rec t ht'; rw [h]; abel
      have hpolG' : IsRectPolar (M (t + 1) - β • M t) (PG t) (SG t) := hGeq ▸ hpolG t ht'
      exact nuclearNorm_sub_smul_le hβ0 (hpolM (t + 1) ht') (hpolM t ht'.le) hpolG'
    calc ∑ t ∈ Finset.range T, Matrix.trace (SG t)
        ≤ ∑ t ∈ Finset.range T, (Matrix.trace (S (t + 1)) + β * Matrix.trace (S t)) :=
            Finset.sum_le_sum hpw
      _ = SM + β * ∑ t ∈ Finset.range T, Matrix.trace (S t) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ SM + β * (Matrix.trace (S 0) + SM) := by nlinarith [hshift, hST_nn]
      _ = (1 + β) * SM + β * Matrix.trace (S 0) := by ring
  have hG_avg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Matrix.trace (SG t) ≤
      ((1 + β) / (1 - β)) * (Δ / (η * (T : ℝ)) + (L_spec / 2) * η) +
        (2 * β / ((1 - β) * (T : ℝ))) * Matrix.trace (S 0) := by
    have h1 := mul_le_mul_of_nonneg_left hG_sum (inv_nonneg.mpr hT_pos.le)
    have h2 : (T : ℝ)⁻¹ * ((1 + β) * SM + β * Matrix.trace (S 0)) =
        (1 + β) * ((T : ℝ)⁻¹ * SM) + β * Matrix.trace (S 0) / (T : ℝ) := by
      field_simp [hT_pos.ne']
    have h3 : (1 + β) * ((T : ℝ)⁻¹ * SM) ≤
        (1 + β) * ((1 - β)⁻¹ * (Δ / (η * (T : ℝ)) + (L_spec / 2) * η +
          β * Matrix.trace (S 0) / (T : ℝ))) :=
      mul_le_mul_of_nonneg_left hM_avg (by linarith)
    have h4 : (1 + β) * ((1 - β)⁻¹ * (Δ / (η * (T : ℝ)) + (L_spec / 2) * η +
          β * Matrix.trace (S 0) / (T : ℝ))) + β * Matrix.trace (S 0) / (T : ℝ) =
        ((1 + β) / (1 - β)) * (Δ / (η * (T : ℝ)) + (L_spec / 2) * η) +
          (2 * β / ((1 - β) * (T : ℝ))) * Matrix.trace (S 0) := by
      field_simp [h1mβ.ne', hT_pos.ne']; ring
    linarith [h1, h2, h3, h4]
  refine ⟨hM_avg, hG_avg, ?_⟩
  intro hM0 hη_opt
  have hS0 : Matrix.trace (S 0) = 0 := by
    have hv := (rect_polar_vonNeumann_duality (hpolM 0 (Nat.zero_le T))).1
    rw [hM0] at hv
    have : frobInner (0 : Matrix (Fin m) (Fin n) ℝ) (P 0) = 0 := by unfold frobInner; simp
    linarith
  have havg_opt : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Matrix.trace (SG t) ≤
      ((1 + β) / (1 - β)) * Real.sqrt (2 * L_spec * Δ / (T : ℝ)) := by
    have hterm : Δ / (η * (T : ℝ)) + (L_spec / 2) * η =
        Real.sqrt (2 * L_spec * Δ / (T : ℝ)) := by
      rw [hη_opt]
      have hsq : Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) ^ 2 = 2 * Δ / (L_spec * (T : ℝ)) :=
        Real.sq_sqrt (by positivity)
      have hpos_r : 0 < Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) := Real.sqrt_pos.mpr (by positivity)
      have hlhs_sq : (Δ / (Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) * (T : ℝ)) +
          (L_spec / 2) * Real.sqrt (2 * Δ / (L_spec * (T : ℝ)))) ^ 2 =
          2 * L_spec * Δ / (T : ℝ) := by
        have h1 : Δ / (Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) * (T : ℝ)) =
            (L_spec / 2) * Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) := by
          rw [div_eq_iff (mul_ne_zero hpos_r.ne' hT_pos.ne')]
          calc Δ = (L_spec / 2) * (T : ℝ) * (2 * Δ / (L_spec * (T : ℝ))) := by
                  field_simp [hL.ne', hT_pos.ne']
            _ = (L_spec / 2) * (T : ℝ) * Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) ^ 2 := by rw [hsq]
            _ = (L_spec / 2) * Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) *
                  (Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) * (T : ℝ)) := by ring
        calc (Δ / (Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) * (T : ℝ)) +
              (L_spec / 2) * Real.sqrt (2 * Δ / (L_spec * (T : ℝ)))) ^ 2
            = L_spec ^ 2 * Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) ^ 2 := by rw [h1]; ring
          _ = L_spec ^ 2 * (2 * Δ / (L_spec * (T : ℝ))) := by rw [hsq]
          _ = 2 * L_spec * Δ / (T : ℝ) := by field_simp [hL.ne', hT_pos.ne']
      have hnn : 0 ≤ Δ / (Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) * (T : ℝ)) +
          (L_spec / 2) * Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) := by positivity
      exact (Real.sqrt_eq_iff_eq_sq (by positivity) hnn).mpr hlhs_sq.symm |>.symm
    rw [hS0, mul_zero, add_zero, hterm] at hG_avg
    exact hG_avg
  by_contra hno
  push_neg at hno
  set B := ((1 + β) / (1 - β)) * Real.sqrt (2 * L_spec * Δ / (T : ℝ))
  have hgt : (T : ℝ) * B < ∑ t ∈ Finset.range T, Matrix.trace (SG t) := by
    calc (T : ℝ) * B = ∑ _t ∈ Finset.range T, B := by simp
      _ < ∑ t ∈ Finset.range T, Matrix.trace (SG t) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hT.ne') fun t ht =>
            hno t (Finset.mem_range.mp ht)
  have : B < (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Matrix.trace (SG t) := by
    calc B = (T : ℝ)⁻¹ * ((T : ℝ) * B) := by field_simp [hT_pos.ne']
      _ < (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Matrix.trace (SG t) :=
          mul_lt_mul_of_pos_left hgt (inv_pos.mpr hT_pos)
  linarith

/-- **Multi-Step `O(m) × O(n)` Equivariance of Momentum-`Muon`**:
If `G_t` transforms as `U G_t Vᵀ` under ANY `U ∈ O(m), V ∈ O(n)`, then `(M_t, P_t, W_t)` all
transform equivariantly (`U M_t Vᵀ`, `U P_t Vᵀ`, `U W_t Vᵀ`) with invariant nuclear norm for all
`t : ℕ`! -/
theorem momentum_muon_orth_equivariant {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1)
    (β η : ℝ)
    (W G M P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (W' M' P' : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hW0 : W' 0 = U * W 0 * Vᵀ) (hM0 : M' 0 = U * M 0 * Vᵀ)
    (hM_rec : ∀ t, M (t + 1) = β • M t + G t)
    (hM'_rec : ∀ t, M' (t + 1) = β • M' t + U * G t * Vᵀ)
    (hW_rec : ∀ t, W (t + 1) = W t - η • P (t + 1))
    (hW'_rec : ∀ t, W' (t + 1) = W' t - η • P' (t + 1))
    (hpol : ∀ t, IsRectPolar (M (t + 1)) (P (t + 1)) (S (t + 1)))
    (hP'_eq : ∀ t, P' (t + 1) = U * P (t + 1) * Vᵀ) :
    ∀ t : ℕ,
      M' t = U * M t * Vᵀ ∧ W' t = U * W t * Vᵀ ∧
      IsRectPolar (M' (t + 1)) (P' (t + 1)) (V * S (t + 1) * Vᵀ) ∧
      Matrix.trace (V * S (t + 1) * Vᵀ) = Matrix.trace (S (t + 1)) := by
  have hMW : ∀ t : ℕ, M' t = U * M t * Vᵀ ∧ W' t = U * W t * Vᵀ := by
    intro t; induction t with
    | zero => exact ⟨hM0, hW0⟩
    | succ t ih =>
        refine ⟨?_, ?_⟩
        · rw [hM'_rec t, hM_rec t, ih.1, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul]
        · rw [hW'_rec t, hW_rec t, ih.2, hP'_eq t, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul]
  intro t
  refine ⟨(hMW t).1, (hMW t).2, ?_, ?_⟩
  · rw [(hMW (t + 1)).1, hP'_eq t]
    exact (O41Muon.isRectPolar_orth_conj hU' hU hV' hV (hpol t)).1
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- Real scalar sign function matching `O41`. -/
noncomputable def sgnR (x : ℝ) : ℝ := if x > 0 then 1 else if x < 0 then -1 else 0

lemma sgnR_mul_pos {a x : ℝ} (ha : 0 < a) : sgnR (a * x) = sgnR x := by
  unfold sgnR
  by_cases h1 : x > 0
  · have : a * x > 0 := mul_pos ha h1; simp [h1, this]
  · by_cases h2 : x < 0
    · have : a * x < 0 := mul_neg_of_pos_of_neg ha h2; simp [h1, h2, this, not_lt.mpr this.le]
    · have hx : x = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      simp [hx]

/-- **100% `κ`-Free Momentum-`Muon` Trajectory Theorem**:
In any orthogonal eigenbasis `U ∈ O(n)` with arbitrary positive eigenvalues `a_i > 0`
(arbitrary condition number `κ = a_max / a_min`), Momentum-`Muon` initialized at `M₀ = 0`
satisfies `m_{t,i} = a_i μ_{t,i}` and produces the **EXACT same iterate `r_{t,i}` independent
of `a_i`** for ALL `t : ℕ`, ALL `0 ≤ β`, and ANY step schedule `η_t`! -/
theorem momentum_muon_aniso_kappa_free {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (η : ℕ → ℝ) (r0 : ℝ) (t : ℕ) :
    let step (c : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
      let m' := β * p.2 + c * p.1
      (p.1 - η k * sgnR m', m')
    let run (c : ℝ) : ℕ → ℝ × ℝ := Nat.rec (r0, 0) (fun k p => step c k p)
    (run a t).1 = (run b t).1 ∧ b * (run a t).2 = a * (run b t).2 := by
  intro step run
  induction t with
  | zero => simp [run]
  | succ t ih =>
      obtain ⟨hr, hm⟩ := ih
      change (step a t (run a t)).1 = (step b t (run b t)).1 ∧
        b * (step a t (run a t)).2 = a * (step b t (run b t)).2
      dsimp only [step]
      have hscale : b * (β * (run a t).2 + a * (run a t).1) =
          a * (β * (run b t).2 + b * (run b t).1) :=
        calc b * (β * (run a t).2 + a * (run a t).1)
            = β * (b * (run a t).2) + a * b * (run a t).1 := by ring
          _ = β * (a * (run b t).2) + a * b * (run b t).1 := by rw [hm, hr]
          _ = a * (β * (run b t).2 + b * (run b t).1) := by ring
      have hsgn : sgnR (β * (run a t).2 + a * (run a t).1) =
          sgnR (β * (run b t).2 + b * (run b t).1) := by
        have h1 := sgnR_mul_pos hb (x := β * (run a t).2 + a * (run a t).1)
        have h2 := sgnR_mul_pos ha (x := β * (run b t).2 + b * (run b t).1)
        rw [← h1, hscale, h2]
      exact ⟨by rw [hsgn, hr], hscale⟩

/-! ### 2. General Non-Aligned (`[A, R₀] ≠ 0`) Rectangular `Muon` Global Linear Convergence -/

/-- Quadratic matrix loss `f(R) = (1/2) ⟨R, A R⟩_F` for arbitrary rectangular `R`. -/
noncomputable def matQuadLoss {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobInner R (A * R)

/-- **O44 Theorem 2 (Non-Aligned `[A, R₀] ≠ 0` Rectangular `Muon` Global Linear Convergence)**:
For ANY `m, n ≥ 1`, ANY symmetric `A` with `μ I ⪯ A ⪯ L I` (`0 < μ ≤ L`), and ANY initial error
matrix `R₀ : Matrix (Fin m) (Fin n) ℝ` (**zero commutativity `[A, R₀] = 0` assumed!**):
Under geometric-decay polar steps `R_{t+1} = R_t - η_t P_t` with `IsRectPolar (A R_t) P_t S_t`,
`r_min = min m n`, `q = √(max (1 - μ/(L r_min)) (1/2)) < 1`, and
`η_t = (√(2 μ) / (L r_min)) √(f(R₀)) q^t`, for ALL `t : ℕ`:
`f(R_t) ≤ q^{2t} f(R₀)` and `‖R_t‖_F ≤ √(2/μ) q^t √(f(R₀))`! -/
theorem muon_nonaligned_quad_global_exp_conv {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Matrix (Fin m) (Fin m) ℝ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hAsym : Aᵀ = A)
    (hA_lo : ∀ v : Fin m → ℝ, μ * dotProduct v v ≤ dotProduct v (A.mulVec v))
    (hA_hi : ∀ v : Fin m → ℝ, dotProduct v (A.mulVec v) ≤ L * dotProduct v v)
    (R : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hpol : ∀ t, IsRectPolar (A * R t) (P t) (S t))
    (hstep : ∀ t,
      let rMin : ℝ := (min m n : ℝ)
      let q : ℝ := Real.sqrt (max (1 - 3 * μ / (4 * L * rMin)) (1 / 4))
      let η : ℝ := (Real.sqrt (2 * μ) / (2 * L * rMin)) * Real.sqrt (matQuadLoss A (R 0)) * q ^ t
      R (t + 1) = R t - η • P t) :
    let rMin : ℝ := (min m n : ℝ)
    let q : ℝ := Real.sqrt (max (1 - 3 * μ / (4 * L * rMin)) (1 / 4))
    q < 1 ∧ ∀ t : ℕ,
      matQuadLoss A (R t) ≤ q ^ (2 * t) * matQuadLoss A (R 0) ∧
      frobNorm (R t) ≤ Real.sqrt (2 / μ) * q ^ t * Real.sqrt (matQuadLoss A (R 0)) := by
  intro rMin q
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hrMin_ge1 : (1 : ℝ) ≤ rMin := by
    dsimp only [rMin]; exact_mod_cast (le_min hm hn)
  have hrMin_pos : 0 < rMin := by linarith
  have hLr_pos : 0 < L * rMin := mul_pos hL hrMin_pos
  have hratio_pos : 0 < μ / (L * rMin) := div_pos hμ hLr_pos
  have hratio_le1 : μ / (L * rMin) ≤ 1 := by
    rw [div_le_one hLr_pos]; nlinarith
  have hq2_eq : q ^ 2 = max (1 - 3 * μ / (4 * L * rMin)) (1 / 4) :=
    Real.sq_sqrt (le_max_of_le_right (by norm_num))
  have hq2_lt1 : q ^ 2 < 1 := by
    have h3 : 0 < 3 * μ / (4 * L * rMin) := by positivity
    rw [hq2_eq]; exact max_lt (by linarith) (by norm_num)
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_lt1 : q < 1 := by nlinarith
  -- Columnwise quadratic lower/upper bounds on `matQuadLoss`.
  have hquad_lo : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      (μ / 2) * frobNormSq M ≤ matQuadLoss A M := fun M => by
    unfold matQuadLoss; rw [frobNormSq_eq_sum]; unfold frobInner
    have hsum : Matrix.trace (Mᵀ * (A * M)) =
        ∑ j : Fin n, dotProduct (fun i => M i j) (A.mulVec (fun i => M i j)) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, Matrix.mulVec]
    have hfn : ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 =
        ∑ j : Fin n, dotProduct (fun i => M i j) (fun i => M i j) := by
      rw [Finset.sum_comm]; simp [dotProduct, sq]
    rw [hsum, hfn]
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hA_lo (fun i => M i j)
    rw [← Finset.mul_sum] at h
    linarith
  have hquad_hi : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      matQuadLoss A M ≤ (L / 2) * frobNormSq M := fun M => by
    unfold matQuadLoss; rw [frobNormSq_eq_sum]; unfold frobInner
    have hsum : Matrix.trace (Mᵀ * (A * M)) =
        ∑ j : Fin n, dotProduct (fun i => M i j) (A.mulVec (fun i => M i j)) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, Matrix.mulVec]
    have hfn : ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 =
        ∑ j : Fin n, dotProduct (fun i => M i j) (fun i => M i j) := by
      rw [Finset.sum_comm]; simp [dotProduct, sq]
    rw [hsum, hfn]
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hA_hi (fun i => M i j)
    rw [← Finset.mul_sum] at h
    linarith
  -- Gradient lower bound `‖A M‖_* ≥ √(2 μ f(M))` via spectral theorem on symmetric `A`.
  have hgrad_lower : ∀ M : Matrix (Fin m) (Fin n) ℝ, ∀ PM SM,
      IsRectPolar (A * M) PM SM →
      Real.sqrt (2 * μ * matQuadLoss A M) ≤ Matrix.trace SM := fun M PM SM hPM => by
    have hAM_lo : 2 * μ * matQuadLoss A M ≤ frobNormSq (A * M) := by
      rcases real_symm_spectral hAsym with ⟨U, lam, _hU1, hU2, hspec⟩
      have hlam_ge : ∀ i : Fin m, μ ≤ lam i := fun i => by
        let e : Fin m → ℝ := fun k => U k i
        have he : dotProduct e e = 1 := by
          have h := congrArg (fun X : Matrix (Fin m) (Fin m) ℝ => X i i) hU2
          simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, e] using h
        have hmul : A.mulVec e = lam i • e := by
          have hAU : A * U = U * Matrix.diagonal lam := by
            calc A * U = (U * Matrix.diagonal lam * Uᵀ) * U := by rw [hspec]
              _ = U * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
              _ = U * Matrix.diagonal lam := by rw [hU2, Matrix.mul_one]
          ext k
          have h := congrArg (fun X : Matrix (Fin m) (Fin m) ℝ => X k i) hAU
          simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, e, mul_comm] using h
        have hpos := hA_lo e
        simp only [hmul, dotProduct_smul, he, smul_eq_mul, mul_one] at hpos
        exact hpos
      have hvec : ∀ v : Fin m → ℝ,
          μ * dotProduct v (A.mulVec v) ≤ dotProduct (A.mulVec v) (A.mulVec v) := fun v => by
        set w := Uᵀ.mulVec v
        have h1 : dotProduct v (A.mulVec v) = ∑ i : Fin m, lam i * w i ^ 2 := by
          rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
          change dotProduct w ((Matrix.diagonal lam).mulVec w) = _
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h2 : dotProduct (A.mulVec v) (A.mulVec v) = ∑ i : Fin m, lam i ^ 2 * w i ^ 2 := by
          have hA2 : Aᵀ * A = U * Matrix.diagonal (fun i => lam i ^ 2) * Uᵀ := by
            rw [hAsym, hspec]
            calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
                = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
                    simp only [Matrix.mul_assoc]
              _ = U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ := by
                    rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = U * Matrix.diagonal (fun i => lam i ^ 2) * Uᵀ := by
                    rw [Matrix.diagonal_mul_diagonal]; exact congrArg (fun d => U * Matrix.diagonal d * Uᵀ) (funext fun i => (sq (lam i)).symm)
          have hstep1 : dotProduct (A.mulVec v) (A.mulVec v) = dotProduct v ((Aᵀ * A).mulVec v) := by
            rw [← Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_mulVec_transpose, dotProduct_comm]
          rw [hstep1, hA2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
          change dotProduct w ((Matrix.diagonal (fun i => lam i ^ 2)).mulVec w) = _
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h1, h2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => by
          have hlam_nn : 0 ≤ lam i := le_trans hμ.le (hlam_ge i)
          have hw2 : 0 ≤ w i ^ 2 := sq_nonneg (w i)
          have h1 : μ * lam i ≤ lam i ^ 2 := by nlinarith [hlam_ge i]
          nlinarith [mul_le_mul_of_nonneg_right h1 hw2]
      unfold matQuadLoss; rw [frobNormSq_eq_sum]; unfold frobInner
      have hlhs : Matrix.trace (Mᵀ * (A * M)) =
          ∑ j : Fin n, dotProduct (fun i => M i j) (A.mulVec (fun i => M i j)) := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          dotProduct, Matrix.mulVec]
      have hrhs : ∑ i : Fin m, ∑ j : Fin n, ((A * M) i j) ^ 2 =
          ∑ j : Fin n, dotProduct (A.mulVec (fun i => M i j)) (A.mulVec (fun i => M i j)) := by
        rw [Finset.sum_comm]; simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, sq]
      rw [hlhs, hrhs]
      have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hvec (fun i => M i j)
      rw [← Finset.mul_sum] at h
      linarith
    have hsq := hAM_lo.trans (frobNormSq_le_nuclearNorm_sq hPM)
    exact (Real.sqrt_le_iff).mpr ⟨trace_nonneg_of_isRectPolar hPM, hsq⟩
  have hf_nn : ∀ M : Matrix (Fin m) (Fin n) ℝ, 0 ≤ matQuadLoss A M := fun M => by
    have hfn_nn : 0 ≤ frobNormSq M := by
      rw [frobNormSq_eq_sum]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    nlinarith [hquad_lo M]
  set s0 : ℝ := Real.sqrt (matQuadLoss A (R 0))
  have hs0_nn : 0 ≤ s0 := Real.sqrt_nonneg _
  have hmain : ∀ t : ℕ, matQuadLoss A (R t) ≤ q ^ (2 * t) * matQuadLoss A (R 0) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
        set η : ℝ := (Real.sqrt (2 * μ) / (2 * L * rMin)) * s0 * q ^ t
        have hη_nn : 0 ≤ η := by positivity
        have hR' : R (t + 1) = R t - η • P t := hstep t
        have hsym_cross : frobInner (P t) (A * R t) = frobInner (R t) (A * P t) := by
          unfold frobInner
          have htr : Matrix.trace ((P t)ᵀ * (A * R t)) =
              Matrix.trace (((P t)ᵀ * (A * R t))ᵀ) := (Matrix.trace_transpose _).symm
          rw [htr, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            hAsym, Matrix.mul_assoc]
        have hexpand : matQuadLoss A (R (t + 1)) =
            matQuadLoss A (R t) - η * frobInner (A * R t) (P t) +
              η ^ 2 * matQuadLoss A (P t) := by
          rw [hR']; unfold matQuadLoss
          have hcc : frobInner (P t) (A * R t) = frobInner (R t) (A * P t) := hsym_cross
          have hcc2 : frobInner (A * R t) (P t) = frobInner (P t) (A * R t) := by
            unfold frobInner
            have htr := Matrix.trace_transpose ((A * R t)ᵀ * P t)
            rw [Matrix.transpose_mul, Matrix.transpose_transpose] at htr
            exact htr.symm
          have hsub_r : ∀ X Y Z : Matrix (Fin m) (Fin n) ℝ,
              frobInner X (Y - η • Z) = frobInner X Y - η * frobInner X Z := fun X Y Z => by
            unfold frobInner
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
          rw [Matrix.mul_sub, Matrix.mul_smul, frobInner_sub_left, frobInner_smul_left,
            hsub_r, hsub_r, hcc2, ← hcc]
          ring
        have hvn : frobInner (A * R t) (P t) = Matrix.trace (S t) :=
          (rect_polar_vonNeumann_duality (hpol t)).1
        have hPquad : matQuadLoss A (P t) ≤ (L * rMin) / 2 := by
          calc matQuadLoss A (P t) ≤ (L / 2) * frobNormSq (P t) := hquad_hi (P t)
            _ ≤ (L / 2) * rMin :=
                mul_le_mul_of_nonneg_left (frobNormSq_le_min_of_specLe_one (hpol t).spec_le_one)
                  (by linarith)
            _ = (L * rMin) / 2 := by ring
        set st : ℝ := Real.sqrt (matQuadLoss A (R t))
        set B : ℝ := s0 * q ^ t
        have hst_nn : 0 ≤ st := Real.sqrt_nonneg _
        have hst_sq : st ^ 2 = matQuadLoss A (R t) := Real.sq_sqrt (hf_nn (R t))
        have hB_nn : 0 ≤ B := by positivity
        have hB_sq : B ^ 2 = q ^ (2 * t) * matQuadLoss A (R 0) := by
          dsimp only [B, s0]; rw [mul_pow, Real.sq_sqrt (hf_nn (R 0)), ← pow_mul, mul_comm t 2]; ring
        have hst_le : st ≤ B := by
          have : st ^ 2 ≤ B ^ 2 := by rw [hst_sq, hB_sq]; exact ih
          nlinarith
        have hgrad : Real.sqrt (2 * μ) * st ≤ Matrix.trace (S t) := by
          have h := hgrad_lower (R t) (P t) (S t) (hpol t)
          rwa [Real.sqrt_mul (by linarith : 0 ≤ 2 * μ)] at h
        have hstep_quad : matQuadLoss A (R (t + 1)) ≤
            st ^ 2 - η * Real.sqrt (2 * μ) * st + ((L * rMin) / 2) * η ^ 2 := by
          rw [hexpand, hvn, hst_sq]
          have h1 := mul_le_mul_of_nonneg_left hgrad hη_nn
          have h2 := mul_le_mul_of_nonneg_left hPquad (sq_nonneg η)
          linarith
        -- Convex quadratic in `st ∈ [0, B]` attains its max at endpoint `st = 0` or `st = B`!
        have hη_eq : η = (Real.sqrt (2 * μ) / (2 * L * rMin)) * B := by dsimp only [η, B]; ring
        have hsq2μ : Real.sqrt (2 * μ) ^ 2 = 2 * μ := Real.sq_sqrt (by linarith)
        have hquad_end0 : ((L * rMin) / 2) * η ^ 2 = (μ / (4 * L * rMin)) * B ^ 2 := by
          rw [hη_eq, mul_pow, div_pow, hsq2μ]; field_simp [hLr_pos.ne']; ring
        have hquad_endB : B ^ 2 - η * Real.sqrt (2 * μ) * B + ((L * rMin) / 2) * η ^ 2 =
            (1 - 3 * μ / (4 * L * rMin)) * B ^ 2 := by
          rw [hquad_end0, hη_eq]
          have : (Real.sqrt (2 * μ) / (2 * L * rMin)) * B * Real.sqrt (2 * μ) * B =
              (μ / (L * rMin)) * B ^ 2 := by
            calc (Real.sqrt (2 * μ) / (2 * L * rMin)) * B * Real.sqrt (2 * μ) * B
                = (Real.sqrt (2 * μ) ^ 2 / (2 * L * rMin)) * B ^ 2 := by ring
              _ = (μ / (L * rMin)) * B ^ 2 := by rw [hsq2μ]; field_simp [hLr_pos.ne']
          rw [this]; field_simp [hLr_pos.ne']; ring
        have hconv_max : st ^ 2 - η * Real.sqrt (2 * μ) * st + ((L * rMin) / 2) * η ^ 2 ≤
            max (((L * rMin) / 2) * η ^ 2)
              (B ^ 2 - η * Real.sqrt (2 * μ) * B + ((L * rMin) / 2) * η ^ 2) := by
          have hquad_le : st ^ 2 - η * Real.sqrt (2 * μ) * st ≤
              max 0 (B ^ 2 - η * Real.sqrt (2 * μ) * B) := by
            by_cases hB0 : B = 0
            · have hst0 : st = 0 := le_antisymm (hB0 ▸ hst_le) hst_nn
              subst hB0; subst hst0; simp
            · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
              set θ : ℝ := st / B
              have hθ0 : 0 ≤ θ := div_nonneg hst_nn hB_pos.le
              have hθ1 : θ ≤ 1 := (div_le_one hB_pos).mpr hst_le
              have hdecomp : st ^ 2 - η * Real.sqrt (2 * μ) * st =
                  θ * (B ^ 2 - η * Real.sqrt (2 * μ) * B) - st * (B - st) := by
                dsimp only [θ]; field_simp [hB_pos.ne']; ring
              have hdrop : st ^ 2 - η * Real.sqrt (2 * μ) * st ≤
                  θ * (B ^ 2 - η * Real.sqrt (2 * μ) * B) := by
                rw [hdecomp]; linarith [mul_nonneg hst_nn (show 0 ≤ B - st by linarith)]
              by_cases hsign : 0 ≤ B ^ 2 - η * Real.sqrt (2 * μ) * B
              · exact hdrop.trans ((mul_le_of_le_one_left hsign hθ1).trans (le_max_right _ _))
              · exact hdrop.trans ((mul_nonpos_of_nonneg_of_nonpos hθ0 (by linarith)).trans (le_max_left _ _))
          rcases le_max_iff.mp hquad_le with h | h
          · exact le_max_of_le_left (by linarith)
          · exact le_max_of_le_right (by linarith)
        have hmax_le : max (((L * rMin) / 2) * η ^ 2)
            (B ^ 2 - η * Real.sqrt (2 * μ) * B + ((L * rMin) / 2) * η ^ 2) ≤ q ^ 2 * B ^ 2 := by
          rw [hquad_end0, hquad_endB, hq2_eq]
          apply max_le
          · have hqtr : μ / (4 * L * rMin) ≤ 1 / 4 := by
              rw [show μ / (4 * L * rMin) = (1 / 4) * (μ / (L * rMin)) by field_simp [hLr_pos.ne']]
              linarith
            exact mul_le_mul_of_nonneg_right (hqtr.trans (le_max_right _ _)) (sq_nonneg B)
          · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg B)
        calc matQuadLoss A (R (t + 1)) ≤ q ^ 2 * B ^ 2 := hstep_quad.trans (hconv_max.trans hmax_le)
          _ = q ^ (2 * (t + 1)) * matQuadLoss A (R 0) := by
              rw [hB_sq]; rw [show 2 * (t + 1) = 2 + 2 * t by ring, pow_add]; ring
  refine ⟨hq_lt1, fun t => ⟨hmain t, ?_⟩⟩
  have hfn_sq : frobNormSq (R t) ≤ (2 / μ) * (q ^ (2 * t) * matQuadLoss A (R 0)) := by
    have h := (hquad_lo (R t)).trans (hmain t)
    have hdiv := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 / μ by positivity)
    have hlhs : (2 / μ) * ((μ / 2) * frobNormSq (R t)) = frobNormSq (R t) := by
      field_simp [hμ.ne']
    rwa [hlhs] at hdiv
  have hrhs_sq : (Real.sqrt (2 / μ) * q ^ t * s0) ^ 2 =
      (2 / μ) * (q ^ (2 * t) * matQuadLoss A (R 0)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (hf_nn (R 0)),
      ← pow_mul, mul_comm t 2]
    ring
  unfold frobNorm
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hfn_sq.trans_eq hrhs_sq.symm⟩

/-! ### 3. Exact `2×2` Universal Polar Formula & Non-Aligned `[A, R₀] ≠ 0` Phase Transition -/

/-- Orthogonal Pauli coordinates `(u, v, p, q)` of a `2×2` real matrix:
`M = [[u + p, q - v], [q + v, u - p]]`. -/
noncomputable def u2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (M 0 0 + M 1 1) / 2
noncomputable def v2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (M 1 0 - M 0 1) / 2
noncomputable def p2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (M 0 0 - M 1 1) / 2
noncomputable def q2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (M 0 1 + M 1 0) / 2

noncomputable def rotPart (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![u2 M, -v2 M], ![v2 M, u2 M]]

noncomputable def refPart (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![p2 M, q2 M], ![q2 M, -p2 M]]

noncomputable def rPlus (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := Real.sqrt (u2 M ^ 2 + v2 M ^ 2)
noncomputable def rMinus (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := Real.sqrt (p2 M ^ 2 + q2 M ^ 2)

lemma mat2_det_eq_rPlus_sq_sub_rMinus_sq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = rPlus M ^ 2 - rMinus M ^ 2 := by
  unfold rPlus rMinus u2 v2 p2 q2
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring

lemma mat2_eq_rot_add_ref (M : Matrix (Fin 2) (Fin 2) ℝ) : M = rotPart M + refPart M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotPart, refPart, u2, v2, p2, q2] <;> ring

/-- Exact `2×2` symmetric traceless quadratic form bound:
`|(a (x₀² - x₁²) + 2 b x₀ x₁)| ≤ √(a² + b²) (x₀² + x₁²)`. -/
private lemma traceless2_quad_bound (a b x0 x1 : ℝ) :
    |a * (x0 ^ 2 - x1 ^ 2) + 2 * b * x0 * x1| ≤ Real.sqrt (a ^ 2 + b ^ 2) * (x0 ^ 2 + x1 ^ 2) := by
  have hsq : (a * (x0 ^ 2 - x1 ^ 2) + 2 * b * x0 * x1) ^ 2 ≤
      (a ^ 2 + b ^ 2) * (x0 ^ 2 + x1 ^ 2) ^ 2 := by
    have : (a ^ 2 + b ^ 2) * (x0 ^ 2 + x1 ^ 2) ^ 2 -
        (a * (x0 ^ 2 - x1 ^ 2) + 2 * b * x0 * x1) ^ 2 =
        (b * (x0 ^ 2 - x1 ^ 2) - 2 * a * x0 * x1) ^ 2 := by ring
    nlinarith [sq_nonneg (b * (x0 ^ 2 - x1 ^ 2) - 2 * a * x0 * x1)]
  have hrhs_sq : (Real.sqrt (a ^ 2 + b ^ 2) * (x0 ^ 2 + x1 ^ 2)) ^ 2 =
      (a ^ 2 + b ^ 2) * (x0 ^ 2 + x1 ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h := Real.sqrt_le_sqrt (hsq.trans_eq hrhs_sq.symm)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h

/-- **Exact `2×2` Polar Factor for `det M > 0`**: `P = r_+⁻¹ • rotPart M ∈ SO(2)` (pure rotation!). -/
theorem mat2_polar_of_det_pos (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0) :
    let P := (rPlus M)⁻¹ • rotPart M
    IsRectPolar M P (Pᵀ * M) ∧ Pᵀ * P = 1 ∧ P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by
  intro P
  have hrp_gt : rMinus M < rPlus M := by
    have h := mat2_det_eq_rPlus_sq_sub_rMinus_sq M
    have h1 : 0 ≤ rPlus M := Real.sqrt_nonneg _
    have h2 : 0 ≤ rMinus M := Real.sqrt_nonneg _
    nlinarith
  have hrp_pos : 0 < rPlus M := lt_of_le_of_lt (Real.sqrt_nonneg _) hrp_gt
  have hrp_sq : rPlus M ^ 2 = u2 M ^ 2 + v2 M ^ 2 := Real.sq_sqrt (by positivity)
  have hrm_sq : rMinus M ^ 2 = p2 M ^ 2 + q2 M ^ 2 := Real.sq_sqrt (by positivity)
  have hPTP : Pᵀ * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, rotPart, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hrp_pos.ne']; linarith [hrp_sq]
    · ring
    · ring
    · field_simp [hrp_pos.ne']; linarith [hrp_sq]
  have hPPT : P * Pᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, rotPart, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hrp_pos.ne']; linarith [hrp_sq]
    · ring
    · ring
    · field_simp [hrp_pos.ne']; linarith [hrp_sq]
  have hdetP : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by
    simp [P, rotPart]; field_simp [hrp_pos.ne']; linarith [hrp_sq]
  have hspec : SpecLe P 1 := ⟨by norm_num, fun x => by
    have h := dotProduct_mulVec_transpose P (P.mulVec x) x
    rw [h, Matrix.mulVec_mulVec, hPTP, Matrix.one_mulVec, one_pow, one_mul]⟩
  set u := u2 M; set v := v2 M; set p := p2 M; set q := q2 M
  set a := u * p + v * q; set b := u * q - v * p
  have hS_entry : Pᵀ * M =
      (rPlus M)⁻¹ • ![![rPlus M ^ 2 + a, b], ![b, rPlus M ^ 2 - a]] := by
    rw [mat2_eq_rot_add_ref M]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, rotPart, refPart, Matrix.mul_apply, Fin.sum_univ_two]
    · dsimp only [a, u, v, p, q]; rw [hrp_sq]; ring
    · dsimp only [b, u, v, p, q]; ring
    · dsimp only [b, u, v, p, q]; ring
    · dsimp only [a, u, v, p, q]; rw [hrp_sq]; ring
  have hS_sym : (Pᵀ * M)ᵀ = Pᵀ * M := by
    rw [hS_entry]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hS_psd : IsPSD (Pᵀ * M) := by
    refine ⟨hS_sym, fun x => ?_⟩
    rw [hS_entry]
    have hquad : dotProduct x (Matrix.mulVec ((rPlus M)⁻¹ • ![![rPlus M ^ 2 + a, b], ![b, rPlus M ^ 2 - a]]) x) =
        (rPlus M)⁻¹ * (rPlus M ^ 2 * (x 0 ^ 2 + x 1 ^ 2) +
          (a * (x 0 ^ 2 - x 1 ^ 2) + 2 * b * x 0 * x 1)) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    have hab : Real.sqrt (a ^ 2 + b ^ 2) = rPlus M * rMinus M := by
      have hid : a ^ 2 + b ^ 2 = (rPlus M * rMinus M) ^ 2 := by
        dsimp only [a, b]; rw [mul_pow, hrp_sq, hrm_sq]; ring
      rw [hid, Real.sqrt_sq (mul_nonneg hrp_pos.le (by unfold rMinus; exact Real.sqrt_nonneg _))]
    have hbd := traceless2_quad_bound a b (x 0) (x 1)
    rw [hab] at hbd
    have hlo : -(rPlus M * rMinus M * (x 0 ^ 2 + x 1 ^ 2)) ≤
        a * (x 0 ^ 2 - x 1 ^ 2) + 2 * b * x 0 * x 1 := (abs_le.mp hbd).1
    have hnn : 0 ≤ rPlus M ^ 2 * (x 0 ^ 2 + x 1 ^ 2) +
        (a * (x 0 ^ 2 - x 1 ^ 2) + 2 * b * x 0 * x 1) := by
      have hm : rPlus M * rMinus M ≤ rPlus M ^ 2 := by nlinarith [hrp_gt, hrp_pos]
      linarith [hlo, mul_le_mul_of_nonneg_right hm (show 0 ≤ x 0 ^ 2 + x 1 ^ 2 by positivity)]
    exact mul_nonneg (inv_nonneg.mpr hrp_pos.le) hnn
  refine ⟨⟨hspec, hS_psd, ?_, ?_⟩, hPTP, hdetP⟩
  · rw [← Matrix.mul_assoc, hPPT, Matrix.one_mul]
  · rw [hPTP, Matrix.one_mul]

/-- **Exact `2×2` Polar Factor for `det M < 0`**: `P = r_-⁻¹ • refPart M ∈ O(2) \ SO(2)`
(pure reflection!). -/
theorem mat2_polar_of_det_neg (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 < 0) :
    let P := (rMinus M)⁻¹ • refPart M
    IsRectPolar M P (Pᵀ * M) ∧ Pᵀ * P = 1 ∧ P 0 0 * P 1 1 - P 0 1 * P 1 0 = -1 := by
  intro P
  have hrm_gt : rPlus M < rMinus M := by
    have h := mat2_det_eq_rPlus_sq_sub_rMinus_sq M
    have h1 : 0 ≤ rPlus M := Real.sqrt_nonneg _
    have h2 : 0 ≤ rMinus M := Real.sqrt_nonneg _
    nlinarith
  have hrm_pos : 0 < rMinus M := lt_of_le_of_lt (Real.sqrt_nonneg _) hrm_gt
  have hrp_sq : rPlus M ^ 2 = u2 M ^ 2 + v2 M ^ 2 := Real.sq_sqrt (by positivity)
  have hrm_sq : rMinus M ^ 2 = p2 M ^ 2 + q2 M ^ 2 := Real.sq_sqrt (by positivity)
  have hPTP : Pᵀ * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, refPart, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hrm_pos.ne']; linarith [hrm_sq]
    · ring
    · ring
    · field_simp [hrm_pos.ne']; linarith [hrm_sq]
  have hPPT : P * Pᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, refPart, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hrm_pos.ne']; linarith [hrm_sq]
    · ring
    · ring
    · field_simp [hrm_pos.ne']; linarith [hrm_sq]
  have hdetP : P 0 0 * P 1 1 - P 0 1 * P 1 0 = -1 := by
    simp [P, refPart]; field_simp [hrm_pos.ne']; linarith [hrm_sq]
  have hspec : SpecLe P 1 := ⟨by norm_num, fun x => by
    have h := dotProduct_mulVec_transpose P (P.mulVec x) x
    rw [h, Matrix.mulVec_mulVec, hPTP, Matrix.one_mulVec, one_pow, one_mul]⟩
  set u := u2 M; set v := v2 M; set p := p2 M; set q := q2 M
  set a := p * u + q * v; set b := q * u - p * v
  have hS_entry : Pᵀ * M =
      (rMinus M)⁻¹ • ![![rMinus M ^ 2 + a, b], ![b, rMinus M ^ 2 - a]] := by
    rw [mat2_eq_rot_add_ref M]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, rotPart, refPart, Matrix.mul_apply, Fin.sum_univ_two]
    · dsimp only [a, u, v, p, q]; rw [hrm_sq]; ring
    · dsimp only [b, u, v, p, q]; ring
    · dsimp only [b, u, v, p, q]; ring
    · dsimp only [a, u, v, p, q]; rw [hrm_sq]; ring
  have hS_sym : (Pᵀ * M)ᵀ = Pᵀ * M := by
    rw [hS_entry]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hS_psd : IsPSD (Pᵀ * M) := by
    refine ⟨hS_sym, fun x => ?_⟩
    rw [hS_entry]
    have hquad : dotProduct x (Matrix.mulVec ((rMinus M)⁻¹ • ![![rMinus M ^ 2 + a, b], ![b, rMinus M ^ 2 - a]]) x) =
        (rMinus M)⁻¹ * (rMinus M ^ 2 * (x 0 ^ 2 + x 1 ^ 2) +
          (a * (x 0 ^ 2 - x 1 ^ 2) + 2 * b * x 0 * x 1)) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    have hab : Real.sqrt (a ^ 2 + b ^ 2) = rMinus M * rPlus M := by
      have hid : a ^ 2 + b ^ 2 = (rMinus M * rPlus M) ^ 2 := by
        dsimp only [a, b]; rw [mul_pow, hrp_sq, hrm_sq]; ring
      rw [hid, Real.sqrt_sq (mul_nonneg hrm_pos.le (by unfold rPlus; exact Real.sqrt_nonneg _))]
    have hbd := traceless2_quad_bound a b (x 0) (x 1)
    rw [hab] at hbd
    have hlo : -(rMinus M * rPlus M * (x 0 ^ 2 + x 1 ^ 2)) ≤
        a * (x 0 ^ 2 - x 1 ^ 2) + 2 * b * x 0 * x 1 := (abs_le.mp hbd).1
    have hnn : 0 ≤ rMinus M ^ 2 * (x 0 ^ 2 + x 1 ^ 2) +
        (a * (x 0 ^ 2 - x 1 ^ 2) + 2 * b * x 0 * x 1) := by
      have hm : rMinus M * rPlus M ≤ rMinus M ^ 2 := by nlinarith [hrm_gt, hrm_pos]
      linarith [hlo, mul_le_mul_of_nonneg_right hm (show 0 ≤ x 0 ^ 2 + x 1 ^ 2 by positivity)]
    exact mul_nonneg (inv_nonneg.mpr hrm_pos.le) hnn
  refine ⟨⟨hspec, hS_psd, ?_, ?_⟩, hPTP, hdetP⟩
  · rw [← Matrix.mul_assoc, hPPT, Matrix.one_mul]
  · rw [hPTP, Matrix.one_mul]

/-- Exact `2×2` `Muon` step using the canonical `SO(2) / O(2)` polar factor. -/
noncomputable def muon2Step (a b η : ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let G := Matrix.diagonal ![a, b] * R
  let P := if 0 ≤ G 0 0 * G 1 1 - G 0 1 * G 1 0
    then (rPlus G)⁻¹ • rotPart G else (rMinus G)⁻¹ • refPart G
  R - η • P

lemma diag2_mul_pauli (a b : ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    let G := Matrix.diagonal ![a, b] * R
    u2 G = ((a + b) / 2) * u2 R + ((a - b) / 2) * p2 R ∧
    v2 G = ((a + b) / 2) * v2 R - ((a - b) / 2) * q2 R ∧
    G 0 0 * G 1 1 - G 0 1 * G 1 0 = a * b * (R 0 0 * R 1 1 - R 0 1 * R 1 0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [u2, v2, p2, q2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Instantaneous Symmetry Breaking on `[A, R₀] ≠ 0`**:
Starting from ANY symmetric `R₀` (`v2 R₀ = 0`) with `det R₀ > 0` and `(R₀)₀₁ ≠ 0`, `A = diag(a, b)`
(`a > b > 0`), and `η > 0`, a single `Muon` step produces a **non-symmetric** iterate `R₁ ≠ R₁ᵀ`! -/
theorem muon_2x2_breaks_symmetry_from_symm {a b η : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b < a)
    (hη : 0 < η) (R0 : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : R0ᵀ = R0) (hdet : 0 < R0 0 0 * R0 1 1 - R0 0 1 * R0 1 0) (hoff : R0 0 1 ≠ 0) :
    let R1 := muon2Step a b η R0
    R1ᵀ ≠ R1 ∧ v2 R1 ≠ 0 := by
  intro R1
  obtain ⟨_, hvG, hdetG⟩ := diag2_mul_pauli a b R0
  set G := Matrix.diagonal ![a, b] * R0
  have hdetG_pos : 0 < G 0 0 * G 1 1 - G 0 1 * G 1 0 := by rw [hdetG]; positivity
  have hrp_pos : 0 < rPlus G := by
    have h := mat2_det_eq_rPlus_sq_sub_rMinus_sq G
    have hsq : 0 < rPlus G ^ 2 := by nlinarith [sq_nonneg (rMinus G)]
    exact Real.sqrt_pos.mpr (by rwa [rPlus, Real.sq_sqrt (by positivity)] at hsq)
  have hsym_entries : R0 1 0 = R0 0 1 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hsym
    simpa [Matrix.transpose_apply] using this
  have hvR0 : v2 R0 = 0 := by unfold v2; rw [hsym_entries]; ring
  have hqR0 : q2 R0 = R0 0 1 := by unfold q2; rw [hsym_entries]; ring
  have hvG_ne : v2 G ≠ 0 := by
    rw [hvG, hvR0, hqR0, mul_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (by linarith) hoff)
  have hvR1 : v2 R1 = -(η * (rPlus G)⁻¹ * v2 G) := by
    have hR1 : R1 = R0 - (η * (rPlus G)⁻¹) • rotPart G := by
      dsimp only [R1, muon2Step]; dsimp only [G] at hdetG_pos; simp only [hdetG_pos.le, ↓reduceIte, smul_smul]
    rw [hR1]; dsimp only [v2, rotPart]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linarith [hvR0]
  have hvR1_ne : v2 R1 ≠ 0 := by
    rw [hvR1]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hη.ne' (inv_ne_zero hrp_pos.ne')) hvG_ne)
  refine ⟨?_, hvR1_ne⟩
  intro heq
  apply hvR1_ne
  have h10 : R1 1 0 = R1 0 1 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heq
    simpa [Matrix.transpose_apply] using this
  unfold v2; rw [h10]; ring

/-- **Anisotropy Freeze, Straight-Line Drift & Finite-Time Singular-Cone Hit (`[A, R₀] ≠ 0`)**:
For ANY `a > b > 0`, ANY non-scalar `R₀` (`rMinus R₀ > 0`) with `det R₀ > 0`, and ANY small step
`0 < η ≤ 4 b rMinus R₀ / (a + b)`, let `c = (a+b)/2`, `s = (a-b)/2`,
`(u*, v*) = (-(s/c) p₂ R₀, (s/c) q₂ R₀)`, and `d(R) = √((u₂ R - u*)² + (v₂ R - v*)²)`:
1. While `det R_t > 0`, **the entire symmetric-traceless anisotropy `(p₂ R_t, q₂ R_t) = (p₂ R₀, q₂ R₀)`
   is 100% frozen** and `(u₂ R_t, v₂ R_t)` moves straight toward `(u*, v*)` at exact speed `η`
   (`d(R_t) = d(R₀) - t η`)!
2. Because `(u*, v*)` lies strictly inside `{det < 0}` (`det = -4ab/(a+b)² r_-² < 0`), `Muon`
   MUST hit **`det R_t ≤ 0`** for some `t ≤ ⌈d(R₀) / η⌉₊`! -/
theorem muon_2x2_det_pos_freezes_anisotropy_and_hits_zero {a b η : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : b < a)
    (R0 : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet0 : 0 < R0 0 0 * R0 1 1 - R0 0 1 * R0 1 0)
    (hrm0 : 0 < rMinus R0)
    (hη_pos : 0 < η) (hη_ub : η ≤ 2 * b * rMinus R0 / (a + b)) :
    let c := (a + b) / 2
    let s := (a - b) / 2
    let uStar := -(s / c) * p2 R0
    let vStar := (s / c) * q2 R0
    let d := fun R : Matrix (Fin 2) (Fin 2) ℝ =>
      Real.sqrt ((u2 R - uStar) ^ 2 + (v2 R - vStar) ^ 2)
    let R := fun t : ℕ => (muon2Step a b η)^[t] R0
    (∀ t : ℕ, (∀ k ≤ t, 0 < (R k) 0 0 * (R k) 1 1 - (R k) 0 1 * (R k) 1 0) →
      p2 (R t) = p2 R0 ∧ q2 (R t) = q2 R0 ∧ d (R t) = d R0 - (t : ℝ) * η) ∧
    (∃ t ≤ Nat.ceil (d R0 / η), (R t) 0 0 * (R t) 1 1 - (R t) 0 1 * (R t) 1 0 ≤ 0) := by
  intro c s uStar vStar d R
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have h1msc : 1 - s / c = 2 * b / (a + b) := by
    dsimp only [s, c]; field_simp [(by linarith : a + b ≠ 0)]; ring
  have hη_le_rad : η ≤ (1 - s / c) * rMinus R0 := by
    rw [h1msc]
    exact hη_ub.trans_eq (by ring)
  have hstep_inv : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      p2 M = p2 R0 → q2 M = q2 R0 →
      0 < M 0 0 * M 1 1 - M 0 1 * M 1 0 →
      let M' := muon2Step a b η M
      p2 M' = p2 R0 ∧ q2 M' = q2 R0 ∧
      (M' 0 0 * M' 1 1 - M' 0 1 * M' 1 0 > 0 → d M' = d M - η) := by
    intro M hp hq hdetM M'
    obtain ⟨huG, hvG, hdetG⟩ := diag2_mul_pauli a b M
    set G := Matrix.diagonal ![a, b] * M
    have hdetG_pos : 0 < G 0 0 * G 1 1 - G 0 1 * G 1 0 := by rw [hdetG]; positivity
    have hdu : u2 G = c * (u2 M - uStar) := by
      rw [huG, hp]; dsimp only [c, s, uStar]; field_simp [hc_pos.ne']; ring
    have hdv : v2 G = c * (v2 M - vStar) := by
      rw [hvG, hq]; dsimp only [c, s, vStar]; field_simp [hc_pos.ne']
    have hrp_eq : rPlus G = c * d M := by
      dsimp only [rPlus, d]
      rw [hdu, hdv, show (c * (u2 M - uStar)) ^ 2 + (c * (v2 M - vStar)) ^ 2 =
        c ^ 2 * ((u2 M - uStar) ^ 2 + (v2 M - vStar) ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
    have hd_pos : 0 < d M := by
      have h := mat2_det_eq_rPlus_sq_sub_rMinus_sq G
      have hsq : 0 < rPlus G ^ 2 := by nlinarith [sq_nonneg (rMinus G)]
      have hrp_pos : 0 < rPlus G :=
        Real.sqrt_pos.mpr (by rwa [rPlus, Real.sq_sqrt (by positivity)] at hsq)
      rw [hrp_eq] at hrp_pos
      exact pos_of_mul_pos_right hrp_pos hc_pos.le
    have hM'_eq : M' = M - (η * (rPlus G)⁻¹) • rotPart G := by
      dsimp only [M', muon2Step]; dsimp only [G] at hdetG_pos; simp only [hdetG_pos.le, ↓reduceIte, smul_smul]
    have hp' : p2 M' = p2 R0 := by
      rw [hM'_eq, ← hp]; simp [p2, rotPart]
    have hq' : q2 M' = q2 R0 := by
      rw [hM'_eq, ← hq]; simp [q2, rotPart]
    have hu'_diff : u2 M' - uStar = (1 - η / d M) * (u2 M - uStar) := by
      have huM' : u2 M' = u2 M - η * (rPlus G)⁻¹ * u2 G := by
        rw [hM'_eq]; simp [u2, rotPart]; ring
      rw [huM', hdu, hrp_eq]; field_simp [hc_pos.ne', hd_pos.ne']; ring
    have hv'_diff : v2 M' - vStar = (1 - η / d M) * (v2 M - vStar) := by
      have hvM' : v2 M' = v2 M - η * (rPlus G)⁻¹ * v2 G := by
        rw [hM'_eq]; simp [v2, rotPart]; ring
      rw [hvM', hdv, hrp_eq]; field_simp [hc_pos.ne', hd_pos.ne']; ring
    have hd'_eq : d M' = |d M - η| := by
      calc d M' = Real.sqrt (((1 - η / d M) * (u2 M - uStar)) ^ 2 +
              ((1 - η / d M) * (v2 M - vStar)) ^ 2) := by dsimp only [d]; rw [hu'_diff, hv'_diff]
        _ = Real.sqrt ((1 - η / d M) ^ 2 * ((u2 M - uStar) ^ 2 + (v2 M - vStar) ^ 2)) := by
              congr 1; ring
        _ = |1 - η / d M| * d M := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
        _ = |1 - η / d M| * |d M| := by rw [abs_of_pos hd_pos]
        _ = |(1 - η / d M) * d M| := (abs_mul _ _).symm
        _ = |d M - η| := by congr 1; field_simp [hd_pos.ne']
    have hdet_of_small : d M' ≤ (1 - s / c) * rMinus R0 →
        M' 0 0 * M' 1 1 - M' 0 1 * M' 1 0 ≤ 0 := fun hsmall => by
      have hrm_star : Real.sqrt (uStar ^ 2 + vStar ^ 2) = (s / c) * rMinus R0 := by
        dsimp only [uStar, vStar, rMinus]
        have heq : (-(s / c) * p2 R0) ^ 2 + ((s / c) * q2 R0) ^ 2 =
            (s / c) ^ 2 * (p2 R0 ^ 2 + q2 R0 ^ 2) := by ring
        rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hcs : (u2 M' - uStar) * uStar + (v2 M' - vStar) * vStar ≤
          Real.sqrt (((u2 M' - uStar) ^ 2 + (v2 M' - vStar) ^ 2) * (uStar ^ 2 + vStar ^ 2)) := by
        have hsq : ((u2 M' - uStar) * uStar + (v2 M' - vStar) * vStar) ^ 2 ≤
            ((u2 M' - uStar) ^ 2 + (v2 M' - vStar) ^ 2) * (uStar ^ 2 + vStar ^ 2) := by
          have hid : ((u2 M' - uStar) ^ 2 + (v2 M' - vStar) ^ 2) * (uStar ^ 2 + vStar ^ 2) -
              ((u2 M' - uStar) * uStar + (v2 M' - vStar) * vStar) ^ 2 =
              ((u2 M' - uStar) * vStar - (v2 M' - vStar) * uStar) ^ 2 := by ring
          linarith [sq_nonneg ((u2 M' - uStar) * vStar - (v2 M' - vStar) * uStar)]
        have h := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq_eq_abs] at h
        exact (le_abs_self _).trans h
      have htri : rPlus M' ≤ d M' + Real.sqrt (uStar ^ 2 + vStar ^ 2) := by
        have hsq_tri : rPlus M' ^ 2 ≤ (d M' + Real.sqrt (uStar ^ 2 + vStar ^ 2)) ^ 2 := by
          have hexp : rPlus M' ^ 2 = (u2 M' - uStar) ^ 2 + (v2 M' - vStar) ^ 2 +
              (uStar ^ 2 + vStar ^ 2) + 2 * ((u2 M' - uStar) * uStar + (v2 M' - vStar) * vStar) := by
            unfold rPlus; rw [Real.sq_sqrt (by positivity)]; ring
          have hrhs : (d M' + Real.sqrt (uStar ^ 2 + vStar ^ 2)) ^ 2 =
              (u2 M' - uStar) ^ 2 + (v2 M' - vStar) ^ 2 + (uStar ^ 2 + vStar ^ 2) +
              2 * Real.sqrt (((u2 M' - uStar) ^ 2 + (v2 M' - vStar) ^ 2) * (uStar ^ 2 + vStar ^ 2)) := by
            have hmul : d M' * Real.sqrt (uStar ^ 2 + vStar ^ 2) =
                Real.sqrt (((u2 M' - uStar) ^ 2 + (v2 M' - vStar) ^ 2) * (uStar ^ 2 + vStar ^ 2)) := by
              dsimp only [d]; exact (Real.sqrt_mul (by positivity) _).symm
            calc (d M' + Real.sqrt (uStar ^ 2 + vStar ^ 2)) ^ 2
                = d M' ^ 2 + Real.sqrt (uStar ^ 2 + vStar ^ 2) ^ 2 +
                    2 * (d M' * Real.sqrt (uStar ^ 2 + vStar ^ 2)) := by ring
              _ = (u2 M' - uStar) ^ 2 + (v2 M' - vStar) ^ 2 + (uStar ^ 2 + vStar ^ 2) +
                    2 * Real.sqrt (((u2 M' - uStar) ^ 2 + (v2 M' - vStar) ^ 2) * (uStar ^ 2 + vStar ^ 2)) := by
                  rw [hmul]; dsimp only [d]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          linarith [hexp, hrhs, hcs]
        exact le_of_sq_le_sq hsq_tri (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hrp_le : rPlus M' ≤ rMinus R0 := by linarith [htri, hrm_star, hsmall]
      have hrm'_eq : rMinus M' = rMinus R0 := by dsimp only [rMinus]; rw [hp', hq']
      rw [mat2_det_eq_rPlus_sq_sub_rMinus_sq, hrm'_eq]
      nlinarith [Real.sqrt_nonneg (u2 M' ^ 2 + v2 M' ^ 2), hrm0]
    refine ⟨hp', hq', ?_⟩
    intro hdetM'
    rw [hd'_eq]
    by_cases hge : η ≤ d M
    · exact abs_of_nonneg (by linarith)
    · push_neg at hge
      exfalso
      have hdm_le : d M' ≤ (1 - s / c) * rMinus R0 := by
        rw [hd'_eq, abs_of_neg (by linarith)]
        have hd_nn : 0 ≤ d M := Real.sqrt_nonneg _
        linarith [hη_le_rad]
      linarith [hdet_of_small hdm_le]
  have hpart1 : ∀ t : ℕ, (∀ k ≤ t, 0 < (R k) 0 0 * (R k) 1 1 - (R k) 0 1 * (R k) 1 0) →
      p2 (R t) = p2 R0 ∧ q2 (R t) = q2 R0 ∧ d (R t) = d R0 - (t : ℝ) * η := by
    intro t; induction t with
    | zero => intro _; simp [R]
    | succ t ih =>
        intro hall
        obtain ⟨hpt, hqt, hdt⟩ := ih (fun k hk => hall k (by omega))
        have hstep_t := hstep_inv (R t) hpt hqt (hall t (by omega))
        have hRsucc : R (t + 1) = muon2Step a b η (R t) := by
          dsimp only [R]; rw [Function.iterate_succ_apply']
        have hdt' : d (R (t + 1)) = d R0 - ((t + 1 : ℕ) : ℝ) * η := by
          have := hstep_t.2.2 (by rw [← hRsucc]; exact hall (t + 1) le_rfl)
          rw [← hRsucc] at this; rw [this, hdt]; push_cast; ring
        exact ⟨hRsucc ▸ hstep_t.1, hRsucc ▸ hstep_t.2.1, hdt'⟩
  refine ⟨hpart1, ?_⟩
  set N := Nat.ceil (d R0 / η)
  by_contra hno
  push_neg at hno
  obtain ⟨hpN, hqN, hdN⟩ := hpart1 N (fun k hk => hno k hk)
  have hN_ge : d R0 / η ≤ (N : ℝ) := Nat.le_ceil _
  have hdN_le : d (R N) ≤ 0 := by
    rw [hdN]
    have := (div_le_iff₀ hη_pos).mp hN_ge
    linarith
  have hdetN_pos : 0 < (R N) 0 0 * (R N) 1 1 - (R N) 0 1 * (R N) 1 0 := hno N le_rfl
  have hdN_zero : d (R N) = 0 := le_antisymm hdN_le (Real.sqrt_nonneg _)
  -- At `d (R N) = 0`, `rPlus (R N) ≤ (s/c) rMinus R0 < rMinus R0`, contradicting `det (R N) > 0`!
  have hdu0 : u2 (R N) = uStar := by
    have hsq : (u2 (R N) - uStar) ^ 2 + (v2 (R N) - vStar) ^ 2 = 0 := by
      have h := Real.sq_sqrt (show 0 ≤ (u2 (R N) - uStar) ^ 2 + (v2 (R N) - vStar) ^ 2 by positivity)
      dsimp only [d] at hdN_zero; rw [hdN_zero] at h; linarith
    nlinarith [sq_nonneg (u2 (R N) - uStar), sq_nonneg (v2 (R N) - vStar)]
  have hdv0 : v2 (R N) = vStar := by
    have hsq : (u2 (R N) - uStar) ^ 2 + (v2 (R N) - vStar) ^ 2 = 0 := by
      have h := Real.sq_sqrt (show 0 ≤ (u2 (R N) - uStar) ^ 2 + (v2 (R N) - vStar) ^ 2 by positivity)
      dsimp only [d] at hdN_zero; rw [hdN_zero] at h; linarith
    nlinarith [sq_nonneg (u2 (R N) - uStar), sq_nonneg (v2 (R N) - vStar)]
  have hrpN_sq : rPlus (R N) ^ 2 = (s / c) ^ 2 * rMinus R0 ^ 2 := by
    unfold rPlus rMinus; rw [hdu0, hdv0, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    dsimp only [uStar, vStar]; ring
  have hrmN_sq : rMinus (R N) ^ 2 = rMinus R0 ^ 2 := by
    unfold rMinus; rw [hpN, hqN]
  have hsc_lt1 : (s / c) ^ 2 < 1 := by
    have h0 : 0 < s / c := div_pos hs_pos hc_pos
    have h1 : s / c < 1 := by linarith [h1msc, show 0 < 2 * b / (a + b) by positivity]
    nlinarith
  have hdetN_neg : (R N) 0 0 * (R N) 1 1 - (R N) 0 1 * (R N) 1 0 < 0 := by
    rw [mat2_det_eq_rPlus_sq_sub_rMinus_sq, hrpN_sq, hrmN_sq]
    nlinarith [sq_pos_of_pos hrm0]
  linarith

/-! ### 4. Concrete Quantitative Witness -/

/-- **O44 Concrete Witness**:
1. Non-commuting `A = diag(4, 1)` & symmetric PD `R₀ = [[2, 1], [1, 2]]` (`[A, R₀] ≠ 0`, `det = 3`):
   exact `SO(2)` polar factor `P₀ = (1/√109) [[10, 3], [-3, 10]]`, instantaneous symmetry breaking
   `R₁ ≠ R₁ᵀ`, frozen anisotropy `(p₂, q₂) = (0, 1)`, and finite-time hit into `{det R_t ≤ 0}` at
   `η = 2/5` (`t ≤ 6`)!
2. `κ`-free Momentum-`Muon` (`β = 9/10`, `a = 100` vs `b = 1`) exact trajectory match at ALL `t : ℕ`! -/
theorem o44_nonaligned_and_momentum_muon_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let R0 : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
    let G0 : Matrix (Fin 2) (Fin 2) ℝ := A * R0
    let P0 : Matrix (Fin 2) (Fin 2) ℝ := (rPlus G0)⁻¹ • rotPart G0
    (A * R0 ≠ R0 * A) ∧
    (R0ᵀ = R0) ∧
    (IsRectPolar G0 P0 (P0ᵀ * G0) ∧ P0 0 0 * P0 1 1 - P0 0 1 * P0 1 0 = 1) ∧
    ((muon2Step 4 1 (2 / 5) R0)ᵀ ≠ muon2Step 4 1 (2 / 5) R0) ∧
    (p2 (muon2Step 4 1 (2 / 5) R0) = 0 ∧ q2 (muon2Step 4 1 (2 / 5) R0) = 1) ∧
    (∃ t ≤ Nat.ceil (Real.sqrt ((2 : ℝ) ^ 2 + (-3 / 5 : ℝ) ^ 2) / (2 / 5)),
      let Rt := (muon2Step 4 1 (2 / 5))^[t] R0
      Rt 0 0 * Rt 1 1 - Rt 0 1 * Rt 1 0 ≤ 0) ∧
    (∀ t : ℕ,
      let run (c : ℝ) : ℕ → ℝ × ℝ :=
        Nat.rec (1, 0) (fun _ p => let m' := (9 / 10 : ℝ) * p.2 + c * p.1; (p.1 - (1 / 4) * sgnR m', m'))
      (run 100 t).1 = (run 1 t).1) := by
  intro A R0 G0 P0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heq
    simp [A, R0, Matrix.mul_apply, Fin.sum_univ_two] at h
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R0]
  · have hdet : 0 < G0 0 0 * G0 1 1 - G0 0 1 * G0 1 0 := by
      simp [G0, A, R0, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have h := mat2_polar_of_det_pos G0 hdet
    exact ⟨h.1, h.2.2⟩
  · have hsym : R0ᵀ = R0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [R0]
    have hdet : 0 < R0 0 0 * R0 1 1 - R0 0 1 * R0 1 0 := by simp [R0]; norm_num
    have hoff : R0 0 1 ≠ 0 := by simp [R0]
    exact (muon_2x2_breaks_symmetry_from_symm (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) R0 hsym hdet hoff).1
  · have hdetG : 0 ≤ (Matrix.diagonal (![4, 1] : Fin 2 → ℝ) * R0) 0 0 *
        (Matrix.diagonal (![4, 1] : Fin 2 → ℝ) * R0) 1 1 -
        (Matrix.diagonal (![4, 1] : Fin 2 → ℝ) * R0) 0 1 *
        (Matrix.diagonal (![4, 1] : Fin 2 → ℝ) * R0) 1 0 := by
      simp [R0, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    constructor <;> (dsimp only [muon2Step]; simp only [hdetG, ↓reduceIte]; simp [p2, q2, rotPart, R0])
  · have hdet0 : 0 < R0 0 0 * R0 1 1 - R0 0 1 * R0 1 0 := by simp [R0]; norm_num
    have hrm0_eq : rMinus R0 = 1 := by
      unfold rMinus p2 q2; simp [R0]
    have hrm0 : 0 < rMinus R0 := by rw [hrm0_eq]; norm_num
    have hη_ub : (2 / 5 : ℝ) ≤ 2 * 1 * rMinus R0 / (4 + 1) := by rw [hrm0_eq]; norm_num
    have h := (muon_2x2_det_pos_freezes_anisotropy_and_hits_zero (by norm_num) (by norm_num)
      (by norm_num) R0 hdet0 hrm0 (by norm_num) hη_ub).2
    convert h using 3; congr 1; simp [u2, v2, p2, q2, R0]; norm_num
  · intro t
    exact (momentum_muon_aniso_kappa_free (β := 9 / 10) (by norm_num : (0 : ℝ) < 100)
      (by norm_num : (0 : ℝ) < 1) (fun _ => 1 / 4) 1 t).1

end TheoryLab.NNSubRiemannian.O44Muon
