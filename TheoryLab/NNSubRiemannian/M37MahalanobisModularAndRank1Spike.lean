import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A15MoDGELURMSNorm
import TheoryLab.NNSubRiemannian.M01ModularOperatorGeometry
import TheoryLab.NNSubRiemannian.O07ModularSteepestDescent
import TheoryLab.NNSubRiemannian.O45AsymmetricPolarAndShapedWD

/-!
# M37 (`M × A` | `M01 × A15 × A39 × O07` | Motivated by `P01`):
# Data-Weighted Mahalanobis Modular Norm, Two-Sided Finsler Duality
# & Rank-1 Pre-RMSNorm Spike Separation

Generalizes `M01.modular_deep_perturbation_bound` and `O07.rect_polar_vonNeumann_duality`
to arbitrary layerwise data covariance metrics `C_k = S_k² ≻ 0`, and analyzes the exact
`μ / σ` slowdown of isotropic Muon plus zero-error `O(d_in)` rank-1 deflation on the
Pre-RMSNorm mean-spike covariance `C = σ² I + μ² u uᵀ` (bridging `A15.rmsnorm_vs_layernorm_separation`):

1. **Mahalanobis / Data-Weighted Operator Norm & Deep Composition**
   - `DataOpLe S_out_inv S_in W c := SpecLe (S_out_inv * W * S_in) c`.
   - `dataOpLe_iff_mahal`: exact variational equivalence
     `yᵀ C_out⁻¹ y ≤ c² xᵀ C_in⁻¹ x` for all `x ∈ ℝ^n`.
   - `dataOpLe_iff_directional_cov`: `SpecLe (W * S_in) c ↔ ∀ u, uᵀ (W C_in Wᵀ) u ≤ c² ‖u‖₂²`,
     i.e., worst-case directional RMS output perturbation under input covariance `C_in`.
   - `dataOpLe_eq_rmsOpLe`: exact recovery of `M01.RmsOpLe` at `S_in = √n • I_n`,
     `S_out_inv = (1 / √m) • I_m`.
   - `mahalanobis_deep_perturbation_bound`: exact width-, depth-, AND covariance-independent
     `L`-layer perturbation bound `(1 + δ)^L - 1 ≤ exp η - 1` at `δ = η / L` for ALL finite
     widths `dims : ℕ → ℕ`, ALL depths `L ≥ 1`, and ALL symmetric invertible square roots `(S k, Sinv k)`.
   - `dataOpLe_dual_pairing`: exact two-sided Finsler duality coupling `O07.rect_polar_vonNeumann_duality`:
     for `IsRectPolar (S_out * M * S_in_inv) P S`, the step `V* = S_out * P * S_in_inv` satisfies
     `DataOpLe S_out_inv S_in V* 1`, `⟨M, V*⟩_F = tr(S)`, and maximizes `⟨M, V⟩_F` over
     `{V | DataOpLe S_out_inv S_in V 1}`.

2. **Pre-RMSNorm Mean Spike (`A15` Bridge) & Zero-Error `O(d_in)` Rank-1 Deflation**
   - `pre_rmsnorm_mean_spike_split`: exact Pythagorean projection of any token `x ∈ ℝ^d` onto
     `u = (1 / √d) • 1` recovering `d * (lnMean x)²` along `u` and `d * lnVar x` on `u⊥`
     (reusing `A15.rmsnorm_vs_layernorm_separation`).
   - `spikeCov_action_and_cond`: exact eigen-action of `C = σ² I + μ² u uᵀ` and condition number
     `√(σ² + μ²) / σ > μ / σ`.
   - `rank1Deflation_eq_orthDiag_pow`: exact **zero-error** matrix equality between the `O(d_in)`
     rank-1 deflation `rank1Deflation σ μ a u` and full `O(d_in³)` spectral power
     `orthDiag Q (fun i => (c i)^(-a))` for ANY orthogonal basis `Q ∈ O(n)` having column `i₀`
     equal to `u`, ANY `σ > 0, μ ≥ 0, a : ℝ`, plus exact positive-scalar factorization
     `rank1Deflation σ μ a u = σ^(-2a) • rank1DeflationUnit σ μ a u`.
   - `mul_rank1Deflation_apply`: exact `O(m n)` matvec rule
     `M * R_a = σ^(-2a) • M + ((σ² + μ²)^(-a) - σ^(-2a)) • (M u) uᵀ`.
   - `rank1Deflation_mul_and_whitening_unique`: exact semigroup law `R_a * R_b = R_{a+b}`
     (so `R_{-1/2}² = C`, `R_{1/2} C R_{1/2} = I`), and whitening uniqueness
     `R_a C R_a = I ↔ a = 1/2` for all `n ≥ 2, σ > 0, μ > 0`.

3. **Exact `μ / σ` Slowdown of Isotropic Muon vs. Rank-1 Deflated Polar & Sharp Failure**
   - `iso_muon_vs_rank1_spike_slowdown`: on equal-loss-energy error
     `E = (e₀ / r) a uᵀ + (e₀ / σ) a vᵀ` (`r = √(σ² + μ²)`, `u ⟂ v`), isotropic Muon obeys
     `Δu / Δv = r / σ > μ / σ`, `Δv < σ / μ`, and loss-drop ratio `Δ_u L / Δ_v L = (r / σ)² = 1 + μ² / σ²`
     (with unit-Mahalanobis-budget `v`-drop `≤ e₀ σ² / r²`), whereas rank-1 deflated symmetric polar
     `D_r1 = polar(G R_{1/2}) R_{1/2}` achieves unit Mahalanobis norm `DataOpLe 1 S_C D_r1 1` and
     exact `1:1` equal loss-energy drop `Δ_u L = Δ_v L = e₀ / √2` independent of `μ / σ`!
   - `rank1Deflation_fails_anisotropic_perp`: when `C = diag(c₀, c₁, c₂)` has `c₁ ≠ c₂` on `u⊥`,
     NO rank-1 deflation `α • I + β • e₀ e₀ᵀ` can whiten `C` (`R C R = τ I`) for any `α, β ∈ ℝ, τ > 0`.

4. **Concrete Quantitative Witnesses (`mahalanobis_spike_m37_witness`)**
   - `n = 2, σ = 1, μ = 10` (`r/σ = √101 > 10`, `Δv < 1/10` vs. exact `1:1` rank-1 deflation);
   - `A15` mean-spike token `x = [11, 9]` (`lnMean = 10, lnVar = 1, rmsSq = 101`);
   - `n = 3` anisotropic-`u⊥` impossibility on `diag(100, 4, 1)`;
   - `L`-layer `C_k = diag(100, 1)` depth-invariant `exp η - 1` witness.
-/

open scoped BigOperators Matrix
open Real TheoryLab.NNSubRiemannian TheoryLab.NNSubRiemannian.O45AsymmetricPolar

namespace TheoryLab.NNSubRiemannian.M37Mahalanobis

/-! ### 1. Basic `SpecLe` Composition Helpers -/

lemma specLe_one {n : ℕ} : SpecLe (1 : Matrix (Fin n) (Fin n) ℝ) 1 :=
  ⟨by norm_num, fun v => by simp⟩

lemma specLe_mul {m r n : ℕ}
    {A : Matrix (Fin m) (Fin r) ℝ} {B : Matrix (Fin r) (Fin n) ℝ} {a b : ℝ}
    (hA : SpecLe A a) (hB : SpecLe B b) : SpecLe (A * B) (a * b) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec, mul_pow, mul_assoc]
  exact le_trans (hA.2 (B.mulVec v)) (mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg a))

lemma vecMulVec_mulVec_eq {m n : ℕ} (a : Fin m → ℝ) (u v : Fin n → ℝ) :
    (Matrix.vecMulVec a u).mulVec v = (dotProduct u v) • a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma frobInner_vecMulVec {m n : ℕ} (a₁ a₂ : Fin m → ℝ) (b₁ b₂ : Fin n → ℝ) :
    frobInner (Matrix.vecMulVec a₁ b₁) (Matrix.vecMulVec a₂ b₂) =
      dotProduct a₁ a₂ * dotProduct b₁ b₂ := by
  unfold frobInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, dotProduct]
  calc ∑ j : Fin n, ∑ i : Fin m, (a₁ i * b₁ j) * (a₂ i * b₂ j)
      = ∑ j : Fin n, (∑ i : Fin m, a₁ i * a₂ i) * (b₁ j * b₂ j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ i : Fin m, a₁ i * a₂ i) * ∑ j : Fin n, b₁ j * b₂ j := by
          rw [← Finset.mul_sum]

lemma frobInner_add_left {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

lemma frobInner_add_right {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add]

lemma frobInner_smul_left {m n : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

lemma frobInner_smul_right {m n : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Exact polar decomposition of any rank-1 matrix `a wᵀ` (`‖a‖₂ = 1`, `w ≠ 0`). -/
lemma isRectPolar_vecMulVec {m n : ℕ} {a : Fin m → ℝ} {w : Fin n → ℝ}
    (ha : dotProduct a a = 1) (hw : 0 < dotProduct w w) :
    let ρ := Real.sqrt (dotProduct w w)
    IsRectPolar (Matrix.vecMulVec a w)
      (Matrix.vecMulVec a (ρ⁻¹ • w))
      (ρ⁻¹ • Matrix.vecMulVec w w) := by
  intro ρ
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hw
  have hρ_sq : ρ ^ 2 = dotProduct w w := Real.sq_sqrt hw.le
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  set P := Matrix.vecMulVec a (ρ⁻¹ • w)
  set S := ρ⁻¹ • Matrix.vecMulVec w w
  have hPspec : SpecLe P 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    rw [one_pow, one_mul, vecMulVec_mulVec_eq, smul_dotProduct, dotProduct_smul, ha,
      smul_eq_mul, smul_eq_mul, mul_one]
    have hdot_w : dotProduct (ρ⁻¹ • w) v = ρ⁻¹ * dotProduct w v := by
      rw [smul_dotProduct, smul_eq_mul]
    rw [hdot_w]
    have hcs : (dotProduct w v) ^ 2 ≤ dotProduct w w * dotProduct v v := dotProduct_sq_le w v
    calc (ρ⁻¹ * dotProduct w v) * (ρ⁻¹ * dotProduct w v)
        = (ρ ^ 2)⁻¹ * (dotProduct w v) ^ 2 := by ring
      _ ≤ (ρ ^ 2)⁻¹ * (dotProduct w w * dotProduct v v) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = dotProduct v v := by rw [hρ_sq]; field_simp [hw.ne']
  have hSpsd : IsPSD S := by
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      simp [S, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
    · rw [Matrix.smul_mulVec, dotProduct_smul, vecMulVec_mulVec_eq, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, dotProduct_comm v w, ← sq]
      exact mul_nonneg (inv_nonneg.mpr hρ_pos.le) (sq_nonneg _)
  have hPS : Matrix.vecMulVec a w = P * S := by
    ext i j
    simp only [P, S, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    calc a i * w j
        = a i * w j * (ρ⁻¹ * ρ⁻¹ * dotProduct w w) := by
            rw [← hρ_sq]; field_simp [hρ_ne]
      _ = ∑ k : Fin n, a i * (ρ⁻¹ * w k) * (ρ⁻¹ * (w k * w j)) := by
            simp only [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
  have horth : Pᵀ * P * S = S := by
    have hPTP : Pᵀ * P = (ρ ^ 2)⁻¹ • Matrix.vecMulVec w w := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ k : Fin m, a k * (ρ⁻¹ * w i) * (a k * (ρ⁻¹ * w j))
          = (∑ k : Fin m, a k * a k) * ((ρ ^ 2)⁻¹ * (w i * w j)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = (ρ ^ 2)⁻¹ * (w i * w j) := by
              change dotProduct a a * _ = _
              rw [ha, one_mul]
    rw [hPTP]
    ext i j
    simp only [S, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    calc ∑ k : Fin n, (ρ ^ 2)⁻¹ * (w i * w k) * (ρ⁻¹ * (w k * w j))
        = (ρ ^ 2)⁻¹ * dotProduct w w * (ρ⁻¹ * (w i * w j)) := by
            simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ρ⁻¹ * (w i * w j) := by
            rw [hρ_sq, inv_mul_cancel₀ hw.ne', one_mul]
  exact ⟨hPspec, hSpsd, hPS, horth⟩

/-! ### 2. Data-Weighted Mahalanobis Modular Norm, Deep Bound & Two-Sided Duality -/

/-- Mahalanobis quadratic form `xᵀ C⁻¹ x`. -/
def mahalSq {n : ℕ} (Cinv : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct x (Cinv.mulVec x)

/-- Data-weighted operator norm bound `‖W‖_{C_in → C_out} = ‖S_out⁻¹ W S_in‖_op ≤ c`
where `C_in = S_in²` and `C_out⁻¹ = (S_out⁻¹)²`. -/
def DataOpLe {m n : ℕ}
    (S_out_inv : Matrix (Fin m) (Fin m) ℝ)
    (S_in : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) : Prop :=
  SpecLe (S_out_inv * W * S_in) c

/-- **M37 Theorem 1a (`dataOpLe_iff_mahal`)**:
For symmetric `S_out_inv` and symmetric invertible `S_in` (`S_in * S_in_inv = 1, S_in_inv * S_in = 1`),
`DataOpLe S_out_inv S_in W c` holds iff `0 ≤ c` and for every input `x ∈ ℝ^n`,
`‖W x‖_{C_out⁻¹}² ≤ c² ‖x‖_{C_in⁻¹}²`. -/
theorem dataOpLe_iff_mahal {m n : ℕ}
    {S_out_inv : Matrix (Fin m) (Fin m) ℝ}
    {S_in S_in_inv : Matrix (Fin n) (Fin n) ℝ}
    (W : Matrix (Fin m) (Fin n) ℝ) {c : ℝ}
    (hSout_sym : S_out_invᵀ = S_out_inv)
    (hSin_sym : S_in_invᵀ = S_in_inv)
    (hLR : S_in * S_in_inv = 1) (hRL : S_in_inv * S_in = 1) :
    DataOpLe S_out_inv S_in W c ↔
      0 ≤ c ∧ ∀ x : Fin n → ℝ,
        mahalSq (S_out_inv * S_out_inv) (W.mulVec x) ≤
          c ^ 2 * mahalSq (S_in_inv * S_in_inv) x := by
  have hlhs : ∀ y : Fin m → ℝ,
      dotProduct (S_out_inv.mulVec y) (S_out_inv.mulVec y) =
        mahalSq (S_out_inv * S_out_inv) y := fun y => by
    unfold mahalSq
    rw [← Matrix.mulVec_mulVec]
    have h := dotProduct_mulVec_transpose S_out_inv y (S_out_inv.mulVec y)
    rw [hSout_sym] at h
    exact h.symm
  have hrhs : ∀ x : Fin n → ℝ,
      dotProduct (S_in_inv.mulVec x) (S_in_inv.mulVec x) =
        mahalSq (S_in_inv * S_in_inv) x := fun x => by
    unfold mahalSq
    rw [← Matrix.mulVec_mulVec]
    have h := dotProduct_mulVec_transpose S_in_inv x (S_in_inv.mulVec x)
    rw [hSin_sym] at h
    exact h.symm
  constructor
  · rintro ⟨hc, hspec⟩
    refine ⟨hc, fun x => ?_⟩
    have hx := hspec (S_in_inv.mulVec x)
    have harg : (S_out_inv * W * S_in).mulVec (S_in_inv.mulVec x) =
        S_out_inv.mulVec (W.mulVec x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mulVec_mulVec, hLR,
        Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [harg, hlhs, hrhs] at hx
    exact hx
  · rintro ⟨hc, hmahal⟩
    refine ⟨hc, fun z => ?_⟩
    have hz := hmahal (S_in.mulVec z)
    have harg : S_in_inv.mulVec (S_in.mulVec z) = z := by
      rw [Matrix.mulVec_mulVec, hRL, Matrix.one_mulVec]
    have harg2 : S_out_inv.mulVec (W.mulVec (S_in.mulVec z)) =
        (S_out_inv * W * S_in).mulVec z := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [← hlhs, ← hrhs, harg, harg2] at hz
    exact hz

/-- **M37 Theorem 1b (`dataOpLe_iff_directional_cov`)**:
Right-weighted spectral norm `‖W S_in‖_op ≤ c` equals the worst-case directional output
variance bound `sup_{‖u‖=1} uᵀ (W C_in Wᵀ) u ≤ c²` (`C_in = S_in²`, `S_in` symmetric). -/
theorem dataOpLe_iff_directional_cov {m n : ℕ}
    {S_in : Matrix (Fin n) (Fin n) ℝ} (W : Matrix (Fin m) (Fin n) ℝ) {c : ℝ}
    (hSin_sym : S_inᵀ = S_in) :
    SpecLe (W * S_in) c ↔
      0 ≤ c ∧ ∀ u : Fin m → ℝ,
        dotProduct u ((W * (S_in * S_in) * Wᵀ).mulVec u) ≤ c ^ 2 * dotProduct u u := by
  have heq : ∀ u : Fin m → ℝ,
      dotProduct ((W * S_in)ᵀ.mulVec u) ((W * S_in)ᵀ.mulVec u) =
        dotProduct u ((W * (S_in * S_in) * Wᵀ).mulVec u) := fun u => by
    have h := dotProduct_mulVec_transpose (W * S_in) u ((W * S_in)ᵀ.mulVec u)
    rw [← h, Matrix.mulVec_mulVec, Matrix.transpose_mul, hSin_sym]
    simp only [Matrix.mul_assoc]
  constructor
  · rintro ⟨hc, hspec⟩
    have ht := (specLe_transpose ⟨hc, hspec⟩).2
    refine ⟨hc, fun u => ?_⟩
    linarith [ht u, heq u]
  · rintro ⟨hc, hcov⟩
    have hspec : SpecLe (W * S_in)ᵀ c := ⟨hc, fun u => by linarith [hcov u, heq u]⟩
    simpa only [Matrix.transpose_transpose] using specLe_transpose hspec

/-- **M37 Theorem 1c (`dataOpLe_eq_rmsOpLe`)**:
Exact recovery of `M01.RmsOpLe`: at isotropic width-scaled metrics `S_in = √n • 1`
and `S_out_inv = (1 / √m) • 1`, `DataOpLe` reduces identically to `M01.RmsOpLe`. -/
theorem dataOpLe_eq_rmsOpLe {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (W : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} :
    DataOpLe ((Real.sqrt (m : ℝ))⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
      (Real.sqrt (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) W c ↔
      RmsOpLe W c := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm'
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  have hmat : ((Real.sqrt (m : ℝ))⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) * W *
      (Real.sqrt (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)) • W := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 1
  rw [DataOpLe, hmat, rmsOpLe_iff_specLe hm hn]
  have hratio_pos : 0 < Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ) := div_pos hsqn hsqm
  have hcancel : (Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ)) *
      (Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)) = 1 := by
    field_simp [hsqm.ne', hsqn.ne']
  rw [Real.sqrt_div hm'.le]
  constructor
  · intro h
    have hs := specLe_smul (Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ)) h
    rw [smul_smul, hcancel, one_smul] at hs
    have hmul : |Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ)| * c =
        c * (Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ)) := by
      rw [abs_of_pos (div_pos hsqm hsqn), mul_comm]
    rwa [hmul] at hs
  · intro h
    have hs := specLe_smul (Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)) h
    have hmul : |Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)| *
        (c * (Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ))) = c := by
      rw [abs_of_pos hratio_pos]
      field_simp [hsqm.ne', hsqn.ne']
    rwa [hmul] at hs

lemma dataOpLe_mono {m n : ℕ}
    {S_out_inv : Matrix (Fin m) (Fin m) ℝ} {S_in : Matrix (Fin n) (Fin n) ℝ}
    {W : Matrix (Fin m) (Fin n) ℝ} {a b : ℝ}
    (hW : DataOpLe S_out_inv S_in W a) (hab : a ≤ b) :
    DataOpLe S_out_inv S_in W b :=
  specLe_mono hW hab

lemma dataOpLe_add {m n : ℕ}
    {S_out_inv : Matrix (Fin m) (Fin m) ℝ} {S_in : Matrix (Fin n) (Fin n) ℝ}
    {A B : Matrix (Fin m) (Fin n) ℝ} {a b : ℝ}
    (hA : DataOpLe S_out_inv S_in A a) (hB : DataOpLe S_out_inv S_in B b) :
    DataOpLe S_out_inv S_in (A + B) (a + b) := by
  unfold DataOpLe at hA hB ⊢
  rw [Matrix.mul_add, Matrix.add_mul]
  exact specLe_add hA hB

lemma dataOpLe_one {n : ℕ}
    {S Sinv : Matrix (Fin n) (Fin n) ℝ} (hLR : Sinv * S = 1) :
    DataOpLe Sinv S (1 : Matrix (Fin n) (Fin n) ℝ) 1 := by
  unfold DataOpLe
  rw [Matrix.mul_one, hLR]
  exact specLe_one

lemma dataOpLe_mul {m r n : ℕ}
    {S2_inv : Matrix (Fin m) (Fin m) ℝ}
    {S1 S1_inv : Matrix (Fin r) (Fin r) ℝ}
    {S0 : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin r) ℝ} {B : Matrix (Fin r) (Fin n) ℝ}
    {a b : ℝ}
    (hMid : S1 * S1_inv = 1)
    (hA : DataOpLe S2_inv S1 A a) (hB : DataOpLe S1_inv S0 B b) :
    DataOpLe S2_inv S0 (A * B) (a * b) := by
  unfold DataOpLe at hA hB ⊢
  have heq : (S2_inv * A * S1) * (S1_inv * B * S0) = S2_inv * (A * B) * S0 := by
    calc (S2_inv * A * S1) * (S1_inv * B * S0)
        = S2_inv * A * (S1 * S1_inv) * B * S0 := by simp only [Matrix.mul_assoc]
      _ = S2_inv * (A * B) * S0 := by rw [hMid, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [← heq]
  exact specLe_mul hA hB

lemma dataOpLe_prod_sub {m r n : ℕ}
    {S2_inv : Matrix (Fin m) (Fin m) ℝ}
    {S1 S1_inv : Matrix (Fin r) (Fin r) ℝ}
    {S0 : Matrix (Fin n) (Fin n) ℝ}
    {A ΔA : Matrix (Fin m) (Fin r) ℝ} {B ΔB : Matrix (Fin r) (Fin n) ℝ}
    {a δa b δb : ℝ}
    (hMid : S1 * S1_inv = 1)
    (hA : DataOpLe S2_inv S1 A a) (hΔA : DataOpLe S2_inv S1 ΔA δa)
    (hB : DataOpLe S1_inv S0 B b) (hΔB : DataOpLe S1_inv S0 ΔB δb) :
    DataOpLe S2_inv S0 ((A + ΔA) * (B + ΔB) - A * B) (a * δb + δa * b + δa * δb) := by
  have hexpand : (A + ΔA) * (B + ΔB) - A * B = A * ΔB + ΔA * B + ΔA * ΔB := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  rw [hexpand]
  exact dataOpLe_add
    (dataOpLe_add (dataOpLe_mul hMid hA hΔB) (dataOpLe_mul hMid hΔA hB))
    (dataOpLe_mul hMid hΔA hΔB)

/-- **M37 Theorem 2 (`mahalanobis_deep_perturbation_bound`)**:
Width-, depth-, AND covariance-independent generalization of `M01.modular_deep_perturbation_bound`!
For ANY sequence of finite widths `dims : ℕ → ℕ`, ANY invertible layerwise covariance square roots
`(S k, Sinv k)` (`S k * Sinv k = 1`, `Sinv k * S k = 1`), ANY base weights with
`DataOpLe (Sinv (k+1)) (S k) (W k) 1`, and ANY layerwise perturbations with
`DataOpLe (Sinv (k+1)) (S k) (ΔW k) δ`:
1. `DataOpLe (Sinv L) (S 0) (modProd W L) 1`;
2. `DataOpLe (Sinv L) (S 0) (modProd (W + ΔW) L - modProd W L) ((1 + δ)^L - 1)`;
3. At `δ = η / L` (`η ≥ 0, L ≥ 1`): end-to-end perturbation is bounded by `exp η - 1`
   uniformly across ALL widths, ALL depths `L ≥ 1`, and ALL covariances `C_k = S_k²`! -/
theorem mahalanobis_deep_perturbation_bound {dims : ℕ → ℕ}
    (S Sinv : ∀ k : ℕ, Matrix (Fin (dims k)) (Fin (dims k)) ℝ)
    (hLR : ∀ k, S k * Sinv k = 1) (hRL : ∀ k, Sinv k * S k = 1)
    (W ΔW : ∀ k : ℕ, Matrix (Fin (dims (k + 1))) (Fin (dims k)) ℝ) {δ : ℝ}
    (hW : ∀ k, DataOpLe (Sinv (k + 1)) (S k) (W k) 1)
    (hΔW : ∀ k, DataOpLe (Sinv (k + 1)) (S k) (ΔW k) δ) :
    ∀ L : ℕ,
      DataOpLe (Sinv L) (S 0) (modProd W L) 1 ∧
      DataOpLe (Sinv L) (S 0) (modProd (fun k => W k + ΔW k) L - modProd W L)
        ((1 + δ) ^ L - 1) ∧
      (∀ η : ℝ, 0 ≤ η → 1 ≤ L → δ = η / (L : ℝ) →
        DataOpLe (Sinv L) (S 0) (modProd (fun k => W k + ΔW k) L - modProd W L)
          (Real.exp η - 1)) := by
  have hbase : ∀ L : ℕ, DataOpLe (Sinv L) (S 0) (modProd W L) 1 := by
    intro L
    induction L with
    | zero => exact dataOpLe_one (hRL 0)
    | succ L ih =>
        simpa only [modProd, mul_one] using dataOpLe_mul (hLR L) (hW L) ih
  have hpert : ∀ L : ℕ,
      DataOpLe (Sinv L) (S 0) (modProd (fun k => W k + ΔW k) L - modProd W L)
        ((1 + δ) ^ L - 1) := by
    intro L
    induction L with
    | zero =>
        simp only [modProd, sub_self, pow_zero, DataOpLe]
        refine ⟨by norm_num, fun v => ?_⟩
        simp
    | succ L ih =>
        have hstep : modProd (fun k => W k + ΔW k) (L + 1) - modProd W (L + 1) =
            (W L + ΔW L) * (modProd W L + (modProd (fun k => W k + ΔW k) L - modProd W L)) -
              W L * modProd W L := by
          simp only [modProd, add_sub_cancel]
        rw [hstep]
        have h2 := dataOpLe_prod_sub (hLR L) (hW L) (hΔW L) (hbase L) ih
        have hbound : 1 * ((1 + δ) ^ L - 1) + δ * 1 + δ * ((1 + δ) ^ L - 1) =
            (1 + δ) ^ (L + 1) - 1 := by
          rw [pow_succ]; ring
        rwa [hbound] at h2
  intro L
  refine ⟨hbase L, hpert L, fun η hη hL hδ_eq => ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h1le : (1 + δ) ^ L ≤ Real.exp η := by
    rw [hδ_eq]
    have hstep : 1 + η / (L : ℝ) ≤ Real.exp (η / (L : ℝ)) := by
      linarith [Real.add_one_le_exp (η / (L : ℝ))]
    calc (1 + η / (L : ℝ)) ^ L
        ≤ (Real.exp (η / (L : ℝ))) ^ L := pow_le_pow_left₀ (by positivity) hstep L
      _ = Real.exp ((L : ℝ) * (η / (L : ℝ))) := (Real.exp_nat_mul _ L).symm
      _ = Real.exp η := by congr 1; field_simp [hLpos.ne']
  exact dataOpLe_mono (hpert L) (by linarith)

/-- **M37 Theorem 3 (`dataOpLe_dual_pairing`)**:
Exact two-sided Mahalanobis Finsler steepest-descent duality coupling `O07.rect_polar_vonNeumann_duality`:
for symmetric invertible `(S_out, S_out_inv)` and `(S_in, S_in_inv)` and any rectangular polar
decomposition `IsRectPolar (S_out * M * S_in_inv) P S`, the step `V* = S_out * P * S_in_inv`
satisfies:
1. `DataOpLe S_out_inv S_in V* 1`;
2. `frobInner M V* = Matrix.trace S`;
3. For every `c ≥ 0` and `V` with `DataOpLe S_out_inv S_in V c`, `frobInner M V ≤ c * Matrix.trace S`!
(When `S_out = 1, S_in = C^{1/2}`, this recovers `V* = polar(M C^{-1/2}) C^{-1/2}`.) -/
theorem dataOpLe_dual_pairing {m n : ℕ}
    {S_out S_out_inv : Matrix (Fin m) (Fin m) ℝ}
    {S_in S_in_inv : Matrix (Fin n) (Fin n) ℝ}
    {M P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hSout_sym : S_outᵀ = S_out) (hSin_inv_sym : S_in_invᵀ = S_in_inv)
    (hOutLR : S_out * S_out_inv = 1) (hOutRL : S_out_inv * S_out = 1)
    (hInLR : S_in * S_in_inv = 1) (hInRL : S_in_inv * S_in = 1)
    (hpol : IsRectPolar (S_out * M * S_in_inv) P S) :
    let Vstar := S_out * P * S_in_inv
    DataOpLe S_out_inv S_in Vstar 1 ∧
    frobInner M Vstar = Matrix.trace S ∧
    (∀ {c : ℝ}, 0 ≤ c → ∀ V : Matrix (Fin m) (Fin n) ℝ,
      DataOpLe S_out_inv S_in V c → frobInner M V ≤ c * Matrix.trace S) := by
  intro Vstar
  have hinner : ∀ V : Matrix (Fin m) (Fin n) ℝ,
      frobInner M V = frobInner (S_out * M * S_in_inv) (S_out_inv * V * S_in) := fun V => by
    unfold frobInner
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hSin_inv_sym, hSout_sym]
    calc Matrix.trace (Mᵀ * V)
        = Matrix.trace (Mᵀ * (S_out * S_out_inv) * V * (S_in * S_in_inv)) := by
            rw [hOutLR, hInLR, Matrix.mul_one, Matrix.mul_one]
      _ = Matrix.trace ((Mᵀ * S_out * S_out_inv * V * S_in) * S_in_inv) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (S_in_inv * (Mᵀ * S_out * S_out_inv * V * S_in)) :=
            Matrix.trace_mul_comm _ S_in_inv
      _ = Matrix.trace ((S_in_inv * (Mᵀ * S_out)) * (S_out_inv * V * S_in)) := by
            simp only [Matrix.mul_assoc]
  have hVstar_norm : S_out_inv * Vstar * S_in = P := by
    dsimp only [Vstar]
    calc S_out_inv * (S_out * P * S_in_inv) * S_in
        = (S_out_inv * S_out) * P * (S_in_inv * S_in) := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hOutRL, hInRL, Matrix.one_mul, Matrix.mul_one]
  have hvn := rect_polar_vonNeumann_duality hpol
  refine ⟨?_, ?_, ?_⟩
  · unfold DataOpLe; rw [hVstar_norm]; exact hpol.spec_le_one
  · rw [hinner Vstar, hVstar_norm]; exact hvn.1
  · intro c hc V hV
    rw [hinner V]
    exact hvn.2.2 hc (S_out_inv * V * S_in) hV

/-! ### 3. Pre-RMSNorm Mean Spike (`A15` Bridge) & Exact Zero-Error Rank-1 Deflation -/

/-- **M37 Theorem 4 (`pre_rmsnorm_mean_spike_split`)**:
Direct bridge to `A15.rmsnorm_vs_layernorm_separation`: along the unit all-ones mean direction
`u = (1 / √d) • 1` (`d ≥ 1`), any activation vector `x ∈ ℝ^d` decomposes orthogonally into
mean-spike energy `d * (lnMean x)²` and orthogonal variance energy `d * lnVar x`. -/
theorem pre_rmsnorm_mean_spike_split {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    let u : Fin d → ℝ := fun _ => (Real.sqrt (d : ℝ))⁻¹
    let x_perp : Fin d → ℝ := x - (dotProduct u x) • u
    dotProduct u u = 1 ∧
    dotProduct u x_perp = 0 ∧
    (dotProduct u x) ^ 2 = (d : ℝ) * lnMean x ^ 2 ∧
    dotProduct x_perp x_perp = (d : ℝ) * lnVar x ∧
    dotProduct x x = (d : ℝ) * (lnVar x + lnMean x ^ 2) := by
  intro u x_perp
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd'.le
  have hsq_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd').ne'
  have huu : dotProduct u u = 1 := by
    simp only [dotProduct, u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹ = ((Real.sqrt (d : ℝ)) ^ 2)⁻¹ by ring,
      hsq, mul_inv_cancel₀ hd'.ne']
  have hux : dotProduct u x = Real.sqrt (d : ℝ) * lnMean x := by
    simp only [dotProduct, u, lnMean, ← Finset.mul_sum]
    field_simp [hd'.ne', hsq_ne]
    rw [hsq]; ring
  have hux_perp : dotProduct u x_perp = 0 := by
    simp only [x_perp, dotProduct_sub, dotProduct_smul, huu, smul_eq_mul, mul_one, sub_self]
  have hmean_sq : (dotProduct u x) ^ 2 = (d : ℝ) * lnMean x ^ 2 := by
    rw [hux, mul_pow, hsq]
  have hnorm_x : dotProduct x x = (d : ℝ) * (lnVar x + lnMean x ^ 2) := by
    have ha15 := (rmsnorm_vs_layernorm_separation hd x).2.1
    unfold rmsSq at ha15
    have hdot : dotProduct x x = ∑ i : Fin d, x i ^ 2 := by
      simp only [dotProduct, sq]
    rw [hdot]
    have := (div_eq_iff hd'.ne').mp ha15
    linarith
  have hperp_sq : dotProduct x_perp x_perp = (d : ℝ) * lnVar x := by
    have hexp : dotProduct x_perp x_perp = dotProduct x x - (dotProduct u x) ^ 2 := by
      simp only [x_perp, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        huu, smul_eq_mul, mul_one]
      rw [dotProduct_comm x u]
      ring
    rw [hexp, hnorm_x, hmean_sq]
    ring
  exact ⟨huu, hux_perp, hmean_sq, hperp_sq, hnorm_x⟩

/-- Spiked input second-moment matrix `C = σ² I + μ² u uᵀ`. -/
def spikeCov {n : ℕ} (σ μ : ℝ) (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + μ ^ 2 • Matrix.vecMulVec u u

/-- Exact `O(d_in)` rank-1 deflation matrix `R_a = σ^{-2a} I + ((σ² + μ²)^{-a} - σ^{-2a}) u uᵀ`. -/
noncomputable def rank1Deflation {n : ℕ} (σ μ a : ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  σ ^ (-2 * a) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    ((σ ^ 2 + μ ^ 2) ^ (-a) - σ ^ (-2 * a)) • Matrix.vecMulVec u u

/-- Normalized rank-1 deflation `I + ((σ² / (σ² + μ²))^a - 1) u uᵀ` (leaves `u⊥` untouched). -/
noncomputable def rank1DeflationUnit {n : ℕ} (σ μ a : ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) +
    ((σ ^ 2 / (σ ^ 2 + μ ^ 2)) ^ a - 1) • Matrix.vecMulVec u u

/-- Exact spectral action of `spikeCov` and its condition-number lower bound `√(σ² + μ²)/σ > μ/σ`. -/
theorem spikeCov_action_and_cond {n : ℕ} {σ μ : ℝ} {u v : Fin n → ℝ}
    (hσ : 0 < σ) (hμ : 0 ≤ μ) (hu : dotProduct u u = 1) (huv : dotProduct u v = 0) :
    (spikeCov σ μ u).mulVec u = (σ ^ 2 + μ ^ 2) • u ∧
    (spikeCov σ μ u).mulVec v = σ ^ 2 • v ∧
    μ / σ < Real.sqrt (σ ^ 2 + μ ^ 2) / σ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold spikeCov
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      vecMulVec_mulVec_eq, hu, one_smul, ← add_smul]
  · unfold spikeCov
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      vecMulVec_mulVec_eq, huv, zero_smul, smul_zero, add_zero]
  · apply div_lt_div_of_pos_right _ hσ
    have hlt : μ ^ 2 < σ ^ 2 + μ ^ 2 := by nlinarith
    calc μ = Real.sqrt (μ ^ 2) := (Real.sqrt_sq hμ).symm
      _ < Real.sqrt (σ ^ 2 + μ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg μ) hlt

private lemma orthDiag_single_spike {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ1 : Q * Qᵀ = 1) (i₀ : Fin n) (u : Fin n → ℝ) (hcol : ∀ j, Q j i₀ = u j)
    (lam₀ lam₁ : ℝ) :
    orthDiag Q (fun i => if i = i₀ then lam₁ else lam₀) =
      lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ) + (lam₁ - lam₀) • Matrix.vecMulVec u u := by
  ext j k
  simp only [orthDiag, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hQ_jk : ∑ i : Fin n, Q j i * Q k i = if j = k then 1 else 0 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j k) hQ1
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  calc ∑ l : Fin n, (∑ i : Fin n, Q j i * if i = l then (if i = i₀ then lam₁ else lam₀) else 0) * Q k l
      = ∑ l : Fin n, Q j l * (if l = i₀ then lam₁ else lam₀) * Q k l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 1
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = ∑ l : Fin n, (lam₀ * (Q j l * Q k l) + (if l = i₀ then (lam₁ - lam₀) * (Q j l * Q k l) else 0)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases h : l = i₀ <;> simp [h] <;> ring
    _ = lam₀ * (∑ l : Fin n, Q j l * Q k l) + (lam₁ - lam₀) * (Q j i₀ * Q k i₀) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
          simp
    _ = lam₀ * (if j = k then 1 else 0) + (lam₁ - lam₀) * (u j * u k) := by
          rw [hQ_jk, hcol j, hcol k]

/-- **M37 Theorem 5a (`rank1Deflation_eq_orthDiag_pow`)**:
Exact zero-error matrix equivalence between `O(d_in)` rank-1 deflation `rank1Deflation σ μ a u`
and full `O(d_in³)` spectral preconditioning `orthDiag Q (fun i => (c i)^(-a))`, for ANY
orthogonal basis `Q ∈ O(n)` having column `i₀` equal to `u`, ANY `σ > 0, μ ≥ 0, a : ℝ`! -/
theorem rank1Deflation_eq_orthDiag_pow {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ1 : Q * Qᵀ = 1)
    (i₀ : Fin n) (u : Fin n → ℝ) (hcol : ∀ j, Q j i₀ = u j)
    {σ μ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    let c : Fin n → ℝ := fun i => if i = i₀ then σ ^ 2 + μ ^ 2 else σ ^ 2
    orthDiag Q c = spikeCov σ μ u ∧
    orthDiag Q (fun i => (c i) ^ (-a)) = rank1Deflation σ μ a u ∧
    rank1Deflation σ μ a u = σ ^ (-2 * a) • rank1DeflationUnit σ μ a u := by
  intro c
  have hσ2_pos : 0 < σ ^ 2 := by positivity
  have hr2_pos : 0 < σ ^ 2 + μ ^ 2 := by positivity
  have hpow_base : (σ ^ 2) ^ (-a) = σ ^ (-2 * a) := by
    rw [show σ ^ 2 = σ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hσ.le]
    congr 1; ring
  have hpow_fun : (fun i => (c i) ^ (-a)) =
      fun i => if i = i₀ then (σ ^ 2 + μ ^ 2) ^ (-a) else σ ^ (-2 * a) := by
    funext i
    dsimp only [c]
    split_ifs <;> [rfl; exact hpow_base]
  refine ⟨?_, ?_, ?_⟩
  · have h := orthDiag_single_spike Q hQ1 i₀ u hcol (σ ^ 2) (σ ^ 2 + μ ^ 2)
    rw [add_sub_cancel_left] at h
    exact h
  · rw [hpow_fun]
    exact orthDiag_single_spike Q hQ1 i₀ u hcol (σ ^ (-2 * a)) ((σ ^ 2 + μ ^ 2) ^ (-a))
  · unfold rank1Deflation rank1DeflationUnit
    rw [smul_add, smul_smul]
    congr 2
    have hinv : σ ^ (-2 * a) * ((σ ^ 2 / (σ ^ 2 + μ ^ 2)) ^ a - 1) =
        σ ^ (-2 * a) * (σ ^ 2 / (σ ^ 2 + μ ^ 2)) ^ a - σ ^ (-2 * a) := by ring
    rw [hinv]
    congr 1
    rw [← hpow_base, Real.div_rpow hσ2_pos.le hr2_pos.le, Real.rpow_neg hσ2_pos.le,
      Real.rpow_neg hr2_pos.le]
    field_simp [(Real.rpow_pos_of_pos hσ2_pos a).ne', (Real.rpow_pos_of_pos hr2_pos a).ne']

/-- **M37 Theorem 5b (`mul_rank1Deflation_apply`)**:
Exact `O(m n)` matrix-vector implementation of `M * rank1Deflation σ μ a u` requiring zero
`n × n` matrix storage or inversion! -/
theorem mul_rank1Deflation_apply {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (σ μ a : ℝ) (u : Fin n → ℝ) :
    M * rank1Deflation σ μ a u =
      σ ^ (-2 * a) • M +
        ((σ ^ 2 + μ ^ 2) ^ (-a) - σ ^ (-2 * a)) • Matrix.vecMulVec (M.mulVec u) u := by
  unfold rank1Deflation
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  congr 2
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **M37 Theorem 5c (`rank1Deflation_mul_and_whitening_unique`)**:
Exact semigroup law `R_a * R_b = R_{a+b}` (so `R_{-1/2}² = C`, `R_{1/2} C R_{1/2} = 1`),
and whitening uniqueness `R_a C R_a = 1 ↔ a = 1/2` for all `n ≥ 2, σ > 0, μ > 0`. -/
theorem rank1Deflation_mul_and_whitening_unique {n : ℕ} {σ μ : ℝ}
    {u : Fin n → ℝ} (hσ : 0 < σ) (hu : dotProduct u u = 1) :
    (∀ a b : ℝ, rank1Deflation σ μ a u * rank1Deflation σ μ b u =
        rank1Deflation σ μ (a + b) u) ∧
    (rank1Deflation σ μ (-1 / 2) u * rank1Deflation σ μ (-1 / 2) u = spikeCov σ μ u) ∧
    (rank1Deflation σ μ (1 / 2) u * spikeCov σ μ u * rank1Deflation σ μ (1 / 2) u = 1) ∧
    (∀ (v : Fin n → ℝ) (a : ℝ), 0 < μ → dotProduct v v = 1 → dotProduct u v = 0 →
      (rank1Deflation σ μ a u * spikeCov σ μ u * rank1Deflation σ μ a u = 1 ↔ a = 1 / 2)) := by
  have hσ2_pos : 0 < σ ^ 2 := by positivity
  have hr2_pos : 0 < σ ^ 2 + μ ^ 2 := by positivity
  have hvv : Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ k : Fin n, u i * u k * (u k * u j)
        = (∑ k : Fin n, u k * u k) * (u i * u j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = u i * u j := by change dotProduct u u * _ = _; rw [hu, one_mul]
  have hmul : ∀ a b : ℝ, rank1Deflation σ μ a u * rank1Deflation σ μ b u =
      rank1Deflation σ μ (a + b) u := fun a b => by
    unfold rank1Deflation
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hvv]
    simp only [smul_smul]
    have hs : σ ^ (-2 * a) * σ ^ (-2 * b) = σ ^ (-2 * (a + b)) := by
      rw [← Real.rpow_add hσ]; congr 1; ring
    have hr : (σ ^ 2 + μ ^ 2) ^ (-a) * (σ ^ 2 + μ ^ 2) ^ (-b) =
        (σ ^ 2 + μ ^ 2) ^ (-(a + b)) := by
      rw [← Real.rpow_add hr2_pos]; congr 1; ring
    have hcoeff :
        σ ^ (-2 * a) * ((σ ^ 2 + μ ^ 2) ^ (-b) - σ ^ (-2 * b)) +
          (((σ ^ 2 + μ ^ 2) ^ (-a) - σ ^ (-2 * a)) * σ ^ (-2 * b) +
            ((σ ^ 2 + μ ^ 2) ^ (-a) - σ ^ (-2 * a)) * ((σ ^ 2 + μ ^ 2) ^ (-b) - σ ^ (-2 * b))) =
        (σ ^ 2 + μ ^ 2) ^ (-(a + b)) - σ ^ (-2 * (a + b)) := by
      calc _ = (σ ^ 2 + μ ^ 2) ^ (-a) * (σ ^ 2 + μ ^ 2) ^ (-b) - σ ^ (-2 * a) * σ ^ (-2 * b) := by ring
        _ = (σ ^ 2 + μ ^ 2) ^ (-(a + b)) - σ ^ (-2 * (a + b)) := by rw [hr, hs]
    rw [hs]
    simp only [← add_smul]
    rw [hcoeff]
  have hR_neg1 : rank1Deflation σ μ (-1) u = spikeCov σ μ u := by
    unfold rank1Deflation spikeCov
    have h1 : σ ^ (-2 * (-1 : ℝ)) = σ ^ 2 := by norm_num
    have h2 : (σ ^ 2 + μ ^ 2) ^ (-(-1 : ℝ)) = σ ^ 2 + μ ^ 2 := by norm_num
    rw [h1, h2, add_sub_cancel_left]
  have hR_zero : rank1Deflation σ μ 0 u = 1 := by
    unfold rank1Deflation
    simp
  have hsqrt : rank1Deflation σ μ (-1 / 2) u * rank1Deflation σ μ (-1 / 2) u = spikeCov σ μ u := by
    rw [hmul, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by norm_num, hR_neg1]
  have hwhiten : ∀ a : ℝ, rank1Deflation σ μ a u * spikeCov σ μ u * rank1Deflation σ μ a u =
      rank1Deflation σ μ (2 * a - 1) u := fun a => by
    rw [← hR_neg1, hmul, hmul]
    congr 1; ring
  refine ⟨hmul, hsqrt, ?_, ?_⟩
  · rw [hwhiten, show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, hR_zero]
  · intro v a hμ hv huv
    rw [hwhiten]
    constructor
    · intro h1
      have hact : (rank1Deflation σ μ (2 * a - 1) u).mulVec u = u := by
        rw [h1, Matrix.one_mulVec]
      have hact2 : (rank1Deflation σ μ (2 * a - 1) u).mulVec u =
          (σ ^ 2 + μ ^ 2) ^ (-(2 * a - 1)) • u := by
        unfold rank1Deflation
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          vecMulVec_mulVec_eq, hu, one_smul, ← add_smul]
        congr 1; ring
      have heq_u : (σ ^ 2 + μ ^ 2) ^ (-(2 * a - 1)) = 1 := by
        have hdot := congrArg (dotProduct u) (hact2.symm.trans hact)
        simpa [dotProduct_smul, hu] using hdot
      have hgt1 : 1 < σ ^ 2 + μ ^ 2 ∨ σ ^ 2 + μ ^ 2 < 1 ∨ σ ^ 2 + μ ^ 2 = 1 := by
        rcases lt_trichotomy (σ ^ 2 + μ ^ 2) 1 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      rcases hgt1 with hgt | hlt | heq1
      · have hexp : -(2 * a - 1) = 0 := by
          have := congrArg Real.log heq_u
          rw [Real.log_rpow hr2_pos, Real.log_one] at this
          exact (mul_eq_zero.mp this).resolve_right (Real.log_pos hgt).ne'
        linarith
      · have hexp : -(2 * a - 1) = 0 := by
          have := congrArg Real.log heq_u
          rw [Real.log_rpow hr2_pos, Real.log_one] at this
          exact (mul_eq_zero.mp this).resolve_right (Real.log_neg hr2_pos hlt).ne
        linarith
      · -- Even if σ² + μ² = 1, σ² < 1 because μ > 0, so v-eigenvalue catches it!
        have hσ2_lt : σ ^ 2 < 1 := by nlinarith
        have hactv : (rank1Deflation σ μ (2 * a - 1) u).mulVec v = v := by
          rw [h1, Matrix.one_mulVec]
        have hactv2 : (rank1Deflation σ μ (2 * a - 1) u).mulVec v =
            σ ^ (-2 * (2 * a - 1)) • v := by
          unfold rank1Deflation
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            vecMulVec_mulVec_eq, huv, zero_smul, smul_zero, add_zero]
        have heq_v : σ ^ (-2 * (2 * a - 1)) = 1 := by
          have hdot := congrArg (dotProduct v) (hactv2.symm.trans hactv)
          simpa [dotProduct_smul, hv] using hdot
        have hσ_lt1 : σ < 1 := by nlinarith
        have hexp : -2 * (2 * a - 1) = 0 := by
          have := congrArg Real.log heq_v
          rw [Real.log_rpow hσ, Real.log_one] at this
          exact (mul_eq_zero.mp this).resolve_right (Real.log_neg hσ hσ_lt1).ne
        linarith
    · intro ha; rw [ha, show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, hR_zero]

/-! ### 4. Exact `μ / σ` Slowdown of Isotropic Muon vs. Rank-1 Deflated Polar & Sharp Failure -/

/-- **M37 Theorem 6 (`iso_muon_vs_rank1_spike_slowdown`)**:
On `C = spikeCov σ μ u` (`σ > 0, μ ≥ 0`, orthonormal `u, v : Fin n → ℝ`, unit `a : Fin m → ℝ`),
consider ANY equal-loss-energy error `E = (e₀ / r) a uᵀ + (e₀ / σ) a vᵀ` (`e₀ > 0`, `r = √(σ² + μ²)`):
1. Loss splits 50/50 (`½ e₀²` on `u`, `½ e₀²` on `v`), exact gradient `G = E * C = e₀ a (r u + σ v)ᵀ`;
2. Isotropic Muon polar step `P_iso` (`IsRectPolar G P_iso S_iso`) satisfies:
   - `⟨a uᵀ, P_iso⟩_F = r / √(r² + σ²)`, `⟨a vᵀ, P_iso⟩_F = σ / √(r² + σ²)`;
   - Exact update ratio `⟨a uᵀ, P_iso⟩_F / ⟨a vᵀ, P_iso⟩_F = r / σ > μ / σ`;
   - `0 < μ → ⟨a vᵀ, P_iso⟩_F < σ / μ`;
   - Exact 1st-order loss-drop ratio `Δ_u L / Δ_v L = (r / σ)² = 1 + μ² / σ²`;
   - Rescaled to unit Mahalanobis norm `c_iso := √((r⁴ + σ⁴) / (r² + σ²))`, `DataOpLe 1 S_C (c_iso⁻¹ • P_iso) 1`
     has `u⊥` loss drop `≤ e₀ * (σ² / r²)`;
3. Zero-error `O(m n)` rank-1 deflated symmetric polar `D_r1 = P_r1 * R_{1/2}`
   (`IsRectPolar (G * R_{1/2}) P_r1 S_r1`) satisfies `DataOpLe 1 S_C D_r1 1` and achieves
   **exact `1:1` equal loss-energy drop `Δ_u L = Δ_v L = e₀ / √2` independent of `μ / σ`**! -/
theorem iso_muon_vs_rank1_spike_slowdown {m n : ℕ}
    {σ μ e₀ : ℝ} {a : Fin m → ℝ} {u v : Fin n → ℝ}
    (hσ : 0 < σ) (hμ : 0 ≤ μ) (he₀ : 0 < e₀)
    (ha : dotProduct a a = 1)
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) (huv : dotProduct u v = 0) :
    let r := Real.sqrt (σ ^ 2 + μ ^ 2)
    let C := spikeCov σ μ u
    let S_C := rank1Deflation σ μ (-1 / 2) u
    let R_half := rank1Deflation σ μ (1 / 2) u
    let E := (e₀ / r) • Matrix.vecMulVec a u + (e₀ / σ) • Matrix.vecMulVec a v
    let G := E * C
    let Eu := Matrix.vecMulVec a u
    let Ev := Matrix.vecMulVec a v
    let w_iso := r • u + σ • v
    let ρ_iso := Real.sqrt (r ^ 2 + σ ^ 2)
    let P_iso := Matrix.vecMulVec a (ρ_iso⁻¹ • w_iso)
    let S_iso := (e₀ / ρ_iso) • Matrix.vecMulVec w_iso w_iso
    let c_iso := Real.sqrt ((r ^ 4 + σ ^ 4) / (r ^ 2 + σ ^ 2))
    let P_r1 := Matrix.vecMulVec a ((Real.sqrt 2)⁻¹ • (u + v))
    let S_r1 := (e₀ / Real.sqrt 2) • Matrix.vecMulVec (u + v) (u + v)
    let D_r1 := P_r1 * R_half
    -- 1. Equal-energy split & exact gradient
    (S_C * S_C = C ∧
     frobInner (E * S_C) (E * S_C) = 2 * e₀ ^ 2 ∧
     frobInner (E * S_C) Eu = e₀ ∧
     frobInner (E * S_C) Ev = e₀ ∧
     G = e₀ • Matrix.vecMulVec a w_iso) ∧
    -- 2. Isotropic Muon exact slowdown
    (IsRectPolar G P_iso S_iso ∧
     frobInner Eu P_iso = r / ρ_iso ∧
     frobInner Ev P_iso = σ / ρ_iso ∧
     frobInner Eu P_iso / frobInner Ev P_iso = r / σ ∧
     μ / σ < r / σ ∧
     (0 < μ → frobInner Ev P_iso < σ / μ) ∧
     (frobInner ((e₀ * r) • Eu) P_iso) / (frobInner ((e₀ * σ) • Ev) P_iso) = 1 + μ ^ 2 / σ ^ 2 ∧
     DataOpLe (1 : Matrix (Fin m) (Fin m) ℝ) S_C (c_iso⁻¹ • P_iso) 1 ∧
     frobInner ((e₀ * σ) • Ev) (c_iso⁻¹ • P_iso) ≤ e₀ * (σ ^ 2 / r ^ 2)) ∧
    -- 3. Rank-1 deflated symmetric polar exact 1:1 energy drop
    (IsRectPolar (G * R_half) P_r1 S_r1 ∧
     DataOpLe (1 : Matrix (Fin m) (Fin m) ℝ) S_C D_r1 1 ∧
     frobInner ((e₀ * r) • Eu) (Matrix.vecMulVec a ((Real.sqrt 2 * r)⁻¹ • u)) = e₀ / Real.sqrt 2 ∧
     frobInner ((e₀ * σ) • Ev) (Matrix.vecMulVec a ((Real.sqrt 2 * σ)⁻¹ • v)) = e₀ / Real.sqrt 2 ∧
     D_r1 = Matrix.vecMulVec a ((Real.sqrt 2 * r)⁻¹ • u) +
       Matrix.vecMulVec a ((Real.sqrt 2 * σ)⁻¹ • v)) := by
  intro r C S_C R_half E G Eu Ev w_iso ρ_iso P_iso S_iso c_iso P_r1 S_r1 D_r1
  have hr2 : r ^ 2 = σ ^ 2 + μ ^ 2 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hvu : dotProduct v u = 0 := by rwa [dotProduct_comm]
  have hρ_pos : 0 < ρ_iso := Real.sqrt_pos.mpr (by positivity)
  have hρ2 : ρ_iso ^ 2 = r ^ 2 + σ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hSC_sym : S_Cᵀ = S_C := by
    ext i j
    simp [S_C, rank1Deflation, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, eq_comm, mul_comm]
  have hR_sym : R_halfᵀ = R_half := by
    ext i j
    simp [R_half, rank1Deflation, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, eq_comm, mul_comm]
  have hSC_u : S_C.mulVec u = r • u := by
    unfold S_C rank1Deflation
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      vecMulVec_mulVec_eq, hu, one_smul, ← add_smul]
    congr 1
    have h1 : (σ ^ 2 + μ ^ 2) ^ (-(-1 / 2 : ℝ)) = r := by
      dsimp only [r]; rw [Real.sqrt_eq_rpow]; congr 1; ring
    linarith
  have hSC_v : S_C.mulVec v = σ • v := by
    unfold S_C rank1Deflation
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      vecMulVec_mulVec_eq, huv, zero_smul, smul_zero, add_zero]
    congr 1
    rw [show -2 * (-1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hR_u : R_half.mulVec u = r⁻¹ • u := by
    unfold R_half rank1Deflation
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      vecMulVec_mulVec_eq, hu, one_smul, ← add_smul]
    congr 1
    have h1 : (σ ^ 2 + μ ^ 2) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
      dsimp only [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    linarith
  have hR_v : R_half.mulVec v = σ⁻¹ • v := by
    unfold R_half rank1Deflation
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      vecMulVec_mulVec_eq, huv, zero_smul, smul_zero, add_zero]
    congr 1
    rw [show -2 * (1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hmul_sym : ∀ (x : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      Bᵀ = B → Matrix.vecMulVec a x * B = Matrix.vecMulVec a (B.mulVec x) := fun x B hB => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hjk : B k j = B j k := by
      have := congrArg (fun M => M j k) hB
      simpa [Matrix.transpose_apply] using this
    rw [hjk]; ring
  have hE_SC : E * S_C = e₀ • Matrix.vecMulVec a (u + v) := by
    dsimp only [E]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hmul_sym u S_C hSC_sym,
      hmul_sym v S_C hSC_sym, hSC_u, hSC_v]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp [hr_pos.ne', hσ.ne']
  have hC_action := spikeCov_action_and_cond hσ hμ hu huv
  have hC_sym : Cᵀ = C := by
    ext i j
    simp [C, spikeCov, Matrix.transpose_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      eq_comm, mul_comm]
  have hG_eq : G = e₀ • Matrix.vecMulVec a w_iso := by
    dsimp only [G, E, C]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hmul_sym u _ hC_sym,
      hmul_sym v _ hC_sym, hC_action.1, hC_action.2.1]
    ext i j
    simp only [w_iso, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [← hr2]
    field_simp [hr_pos.ne', hσ.ne']
  have hsm := rank1Deflation_mul_and_whitening_unique (μ := μ) hσ hu
  have huv_norm : dotProduct (u + v) (u + v) = 2 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hu, hv, huv, hvu]
    norm_num
  have hw_norm : dotProduct w_iso w_iso = r ^ 2 + σ ^ 2 := by
    dsimp only [w_iso]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, hu, hv, huv, hvu]
    simp only [smul_eq_mul]; ring
  have hG_pol : IsRectPolar G P_iso S_iso := by
    rw [hG_eq]
    have h0 := isRectPolar_vecMulVec ha (by rw [hw_norm]; positivity : 0 < dotProduct w_iso w_iso)
    have hρw : Real.sqrt (dotProduct w_iso w_iso) = ρ_iso := by rw [hw_norm]
    rw [hρw] at h0
    refine ⟨h0.spec_le_one, ?_, ?_, ?_⟩
    · refine ⟨?_, fun x => ?_⟩
      · ext i j
        simp [S_iso, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
      · dsimp only [S_iso]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hpos := h0.psd.2 x
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hpos
        rw [show e₀ / ρ_iso = e₀ * ρ_iso⁻¹ by ring, mul_assoc]
        exact mul_nonneg he₀.le hpos
    · rw [h0.eq_mul]
      dsimp only [S_iso, P_iso]
      rw [Matrix.mul_smul, Matrix.mul_smul, smul_smul, div_eq_mul_inv]
    · dsimp only [S_iso]
      rw [show e₀ / ρ_iso = e₀ * ρ_iso⁻¹ by ring,
        show (e₀ * ρ_iso⁻¹) • Matrix.vecMulVec w_iso w_iso =
          e₀ • (ρ_iso⁻¹ • Matrix.vecMulVec w_iso w_iso) by rw [smul_smul],
        Matrix.mul_smul, h0.orth_on_S]
  have hfEu : frobInner Eu P_iso = r / ρ_iso := by
    dsimp only [Eu, P_iso, w_iso]
    rw [frobInner_vecMulVec, ha, one_mul, dotProduct_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul, hu, huv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hfEv : frobInner Ev P_iso = σ / ρ_iso := by
    dsimp only [Ev, P_iso, w_iso]
    rw [frobInner_vecMulVec, ha, one_mul, dotProduct_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul, hvu, hv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hc_pos : 0 < c_iso := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c_iso ^ 2 = (r ^ 4 + σ ^ 4) / (r ^ 2 + σ ^ 2) := Real.sq_sqrt (by positivity)
  have hPiso_mahal : DataOpLe (1 : Matrix (Fin m) (Fin m) ℝ) S_C (c_iso⁻¹ • P_iso) 1 := by
    unfold DataOpLe
    rw [Matrix.one_mul, Matrix.smul_mul]
    have hPS : P_iso * S_C = Matrix.vecMulVec a (ρ_iso⁻¹ • (r ^ 2 • u + σ ^ 2 • v)) := by
      dsimp only [P_iso]
      rw [hmul_sym _ S_C hSC_sym, Matrix.mulVec_smul, show w_iso = r • u + σ • v from rfl,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hSC_u, hSC_v]
      congr 2; ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hPS]
    refine ⟨by norm_num, fun x => ?_⟩
    rw [one_pow, one_mul, Matrix.smul_mulVec, vecMulVec_mulVec_eq, smul_smul,
      smul_dotProduct, dotProduct_smul, ha, smul_eq_mul, smul_eq_mul, mul_one]
    set z := r ^ 2 • u + σ ^ 2 • v
    have hz_norm : dotProduct z z = r ^ 4 + σ ^ 4 := by
      dsimp only [z]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, hu, hv, huv, hvu]
      simp only [smul_eq_mul]; ring
    have hdot_z : dotProduct (ρ_iso⁻¹ • z) x = ρ_iso⁻¹ * dotProduct z x := by
      rw [smul_dotProduct, smul_eq_mul]
    rw [hdot_z]
    have hcs := dotProduct_sq_le z x
    rw [hz_norm] at hcs
    calc (c_iso⁻¹ * (ρ_iso⁻¹ * dotProduct z x)) * (c_iso⁻¹ * (ρ_iso⁻¹ * dotProduct z x))
        = (c_iso ^ 2 * ρ_iso ^ 2)⁻¹ * (dotProduct z x) ^ 2 := by ring
      _ ≤ (c_iso ^ 2 * ρ_iso ^ 2)⁻¹ * ((r ^ 4 + σ ^ 4) * dotProduct x x) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = dotProduct x x := by
          rw [hc2, hρ2]
          field_simp [(by positivity : r ^ 2 + σ ^ 2 ≠ 0), (by positivity : r ^ 4 + σ ^ 4 ≠ 0)]
  have hGR : G * R_half = e₀ • Matrix.vecMulVec a (u + v) := by
    rw [hG_eq, Matrix.smul_mul, hmul_sym w_iso R_half hR_sym]
    dsimp only [w_iso]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hR_u, hR_v,
      smul_smul, smul_smul, mul_inv_cancel₀ hr_pos.ne', mul_inv_cancel₀ hσ.ne', one_smul, one_smul]
  have hPr1_pol : IsRectPolar (G * R_half) P_r1 S_r1 := by
    rw [hGR]
    have h0 := isRectPolar_vecMulVec ha (by rw [huv_norm]; norm_num : 0 < dotProduct (u + v) (u + v))
    rw [huv_norm] at h0
    refine ⟨h0.spec_le_one, ?_, ?_, ?_⟩
    · refine ⟨?_, fun x => ?_⟩
      · ext i j
        simp [S_r1, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
      · dsimp only [S_r1]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hpos := h0.psd.2 x
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hpos
        rw [show e₀ / Real.sqrt 2 = e₀ * (Real.sqrt 2)⁻¹ by ring, mul_assoc]
        exact mul_nonneg he₀.le hpos
    · rw [h0.eq_mul]
      dsimp only [S_r1, P_r1]
      rw [Matrix.mul_smul, Matrix.mul_smul, smul_smul, div_eq_mul_inv]
    · dsimp only [S_r1]
      rw [show e₀ / Real.sqrt 2 = e₀ * (Real.sqrt 2)⁻¹ by ring,
        show (e₀ * (Real.sqrt 2)⁻¹) • Matrix.vecMulVec (u + v) (u + v) =
          e₀ • ((Real.sqrt 2)⁻¹ • Matrix.vecMulVec (u + v) (u + v)) by rw [smul_smul],
        Matrix.mul_smul, h0.orth_on_S]
  have hDr1_eq : D_r1 = Matrix.vecMulVec a ((Real.sqrt 2 * r)⁻¹ • u) +
      Matrix.vecMulVec a ((Real.sqrt 2 * σ)⁻¹ • v) := by
    dsimp only [D_r1, P_r1]
    rw [hmul_sym _ R_half hR_sym, Matrix.mulVec_smul, Matrix.mulVec_add, hR_u, hR_v]
    ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hsq2_pos.ne', hr_pos.ne', hσ.ne']
  have hDr1_mahal : DataOpLe (1 : Matrix (Fin m) (Fin m) ℝ) S_C D_r1 1 := by
    unfold DataOpLe
    rw [Matrix.one_mul]
    have hRS : R_half * S_C = 1 := by
      have := hsm.1 (1 / 2) (-1 / 2)
      rw [show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num] at this
      have h0 : rank1Deflation σ μ 0 u = 1 := by unfold rank1Deflation; simp
      exact this.trans h0
    rw [show D_r1 * S_C = P_r1 * (R_half * S_C) by rw [Matrix.mul_assoc], hRS, Matrix.mul_one]
    exact hPr1_pol.spec_le_one
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hsm.2.1, ?_, ?_, ?_, hG_eq⟩
    · rw [hE_SC, frobInner_smul_left, frobInner_smul_right, frobInner_vecMulVec, ha, huv_norm]
      ring
    · rw [hE_SC, frobInner_smul_left, frobInner_vecMulVec, ha, one_mul, add_dotProduct, hu, hvu]
      ring
    · rw [hE_SC, frobInner_smul_left, frobInner_vecMulVec, ha, one_mul, add_dotProduct, huv, hv]
      ring
  · refine ⟨hG_pol, hfEu, hfEv, ?_, hC_action.2.2, ?_, ?_, hPiso_mahal, ?_⟩
    · rw [hfEu, hfEv]; field_simp [hρ_pos.ne', hσ.ne']
    · intro hμ_pos
      rw [hfEv]
      apply div_lt_div_of_pos_left hσ hμ_pos
      have hlt : μ ^ 2 < r ^ 2 + σ ^ 2 := by rw [hr2]; nlinarith
      calc μ = Real.sqrt (μ ^ 2) := (Real.sqrt_sq hμ_pos.le).symm
        _ < Real.sqrt (r ^ 2 + σ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg μ) hlt
    · rw [frobInner_smul_left, frobInner_smul_left, hfEu, hfEv]
      field_simp [he₀.ne', hρ_pos.ne', hσ.ne']
      rw [hr2]
      field_simp [hσ.ne']
    · rw [frobInner_smul_left, frobInner_smul_right, hfEv]
      have hden_eq : c_iso * ρ_iso = Real.sqrt (r ^ 4 + σ ^ 4) := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ (r ^ 4 + σ ^ 4) / (r ^ 2 + σ ^ 2))]
        congr 1
        field_simp [(by positivity : r ^ 2 + σ ^ 2 ≠ 0)]
      have hge : r ^ 2 ≤ c_iso * ρ_iso := by
        rw [hden_eq]
        calc r ^ 2 = Real.sqrt ((r ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ = Real.sqrt (r ^ 4) := by ring_nf
          _ ≤ Real.sqrt (r ^ 4 + σ ^ 4) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
      calc e₀ * σ * (c_iso⁻¹ * (σ / ρ_iso))
          = e₀ * σ ^ 2 / (c_iso * ρ_iso) := by ring
        _ ≤ e₀ * σ ^ 2 / r ^ 2 := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hge
        _ = e₀ * (σ ^ 2 / r ^ 2) := by ring
  · refine ⟨hPr1_pol, hDr1_mahal, ?_, ?_, hDr1_eq⟩
    · rw [frobInner_smul_left, frobInner_vecMulVec, ha, one_mul, dotProduct_smul, hu, smul_eq_mul,
        mul_one]
      field_simp [hsq2_pos.ne', hr_pos.ne']
    · rw [frobInner_smul_left, frobInner_vecMulVec, ha, one_mul, dotProduct_smul, hv, smul_eq_mul,
        mul_one]
      field_simp [hsq2_pos.ne', hσ.ne']

/-- **M37 Theorem 7 (`rank1Deflation_fails_anisotropic_perp`)**:
Sharp failure boundary: whenever `C = diag(c₀, c₁, c₂)` is anisotropic on `u⊥` (`c₁ ≠ c₂`),
NO rank-1 deflation matrix `R = α • I₃ + β • e₀ e₀ᵀ` can whiten `C` (`R * C * R = τ • I₃`)
for ANY `α, β ∈ ℝ` and `τ > 0`! -/
theorem rank1Deflation_fails_anisotropic_perp
    {c₀ c₁ c₂ : ℝ} (hc12 : c₁ ≠ c₂) :
    let e₀ : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![c₀, c₁, c₂]
    ∀ (α β τ : ℝ), 0 < τ →
      let R : Matrix (Fin 3) (Fin 3) ℝ :=
        α • (1 : Matrix (Fin 3) (Fin 3) ℝ) + β • Matrix.vecMulVec e₀ e₀
      R * C * R ≠ τ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro e₀ C α β τ hτ R hEq
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) hEq
  have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) hEq
  simp [R, C, e₀, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
    Fin.sum_univ_three] at h11 h22
  have hα_ne : α ≠ 0 := by
    intro h0; subst h0; linarith
  have hc_eq : α ^ 2 * c₁ = α ^ 2 * c₂ := by linarith
  exact hc12 (mul_left_cancel₀ (pow_ne_zero 2 hα_ne) hc_eq)

/-! ### 5. Concrete Quantitative Witnesses (`mahalanobis_spike_m37_witness`) -/

/-- **M37 Concrete Witnesses**:
1. **`A15` Pre-RMSNorm mean-spike token** `x = ![11, 9]`: `lnMean = 10, lnVar = 1, ‖x‖² = 202 = 2 · (1 + 100)`.
2. **Exact `μ / σ = 10` slowdown vs. `1:1` rank-1 deflation** (`n = m = 2, σ = 1, μ = 10, e₀ = 1`):
   `r = √101 > 10`, isotropic Muon gives `Δu / Δv = √101 > 10`, `Δv < 1/10`, and
   `Δ_u L / Δ_v L = 101`, whereas `rank1Deflation 1 10 (1/2) e₀` gives exact `Δ_u L = Δ_v L = 1/√2`
   and matches `orthDiag 1 (c^(-1/2))` identically.
3. **Anisotropic `u⊥` impossibility** on `diag(100, 4, 1)`: no rank-1 deflation along `e₀` whitens `C`.
4. **Depth-invariant Mahalanobis modular bound** on `C_k = diag(100, 1)` for all `L ≥ 1`. -/
theorem mahalanobis_spike_m37_witness :
    -- 1. A15 bridge on x = [11, 9]
    (lnMean ![11, 9] = 10 ∧ lnVar ![11, 9] = 1 ∧
      dotProduct (![11, 9] : Fin 2 → ℝ) ![11, 9] = 202) ∧
    -- 2. σ = 1, μ = 10 spike slowdown vs rank-1 deflation
    (let u : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
     let v : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
     let r := Real.sqrt (1 ^ 2 + 10 ^ 2)
     let ρ := Real.sqrt (r ^ 2 + 1 ^ 2)
     10 < r ∧ 1 / ρ < 1 / 10 ∧
     rank1Deflation 1 10 (1 / 2) u * spikeCov 1 10 u * rank1Deflation 1 10 (1 / 2) u = 1 ∧
     orthDiag (1 : Matrix (Fin 2) (Fin 2) ℝ)
       (fun i => (if i = 0 then 1 ^ 2 + 10 ^ 2 else 1 ^ 2) ^ (-(1 / 2 : ℝ))) =
       rank1Deflation 1 10 (1 / 2) u ∧
     (r / ρ) / (1 / ρ) = r ∧
     frobInner (((1 : ℝ) * 1) • Matrix.vecMulVec u v)
       (Matrix.vecMulVec u ((Real.sqrt 2 * 1)⁻¹ • v)) = 1 / Real.sqrt 2 ∧
     frobInner (((1 : ℝ) * r) • Matrix.vecMulVec u u)
       (Matrix.vecMulVec u ((Real.sqrt 2 * r)⁻¹ • u)) = 1 / Real.sqrt 2) ∧
    -- 3. Anisotropic u⊥ failure on diag(100, 4, 1)
    (∀ α β τ : ℝ, 0 < τ →
      let e₀ : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
      let R := α • (1 : Matrix (Fin 3) (Fin 3) ℝ) + β • Matrix.vecMulVec e₀ e₀
      R * Matrix.diagonal ![100, 4, 1] * R ≠ τ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    -- 4. L-layer Mahalanobis bound on C_k = diag(100, 1)
    (∀ (L : ℕ) (η : ℝ), 0 ≤ η → 1 ≤ L →
      let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
      let Sinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 1]
      let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
      let ΔW : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => (η / (L : ℝ)) • 1
      DataOpLe Sinv S (modProd (dims := fun _ => 2) (fun k => W k + ΔW k) L - modProd (dims := fun _ => 2) W L) (Real.exp η - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := pre_rmsnorm_mean_spike_split (by norm_num : 0 < 2) ![11, 9]
    have hm : lnMean ![11, 9] = 10 := by
      unfold lnMean; simp [Fin.sum_univ_two]; norm_num
    have hv : lnVar ![11, 9] = 1 := by
      unfold lnVar lnCenter; rw [hm]; simp [Fin.sum_univ_two]; norm_num
    refine ⟨hm, hv, ?_⟩
    rw [h.2.2.2.2, hm, hv]; norm_num
  · intro u v r ρ
    have hu : dotProduct u u = 1 := by simp [u, dotProduct, Fin.sum_univ_two]
    have hv : dotProduct v v = 1 := by simp [v, dotProduct, Fin.sum_univ_two]
    have huv : dotProduct u v = 0 := by simp [u, v, dotProduct, Fin.sum_univ_two]
    have hslow := iso_muon_vs_rank1_spike_slowdown (m := 2) (n := 2)
      (σ := 1) (μ := 10) (e₀ := 1) (a := u) (u := u) (v := v)
      (by norm_num) (by norm_num) (by norm_num) hu hu hv huv
    have hwh := (rank1Deflation_mul_and_whitening_unique (σ := 1) (μ := 10) (by norm_num) hu).2.2.1
    have hcol : ∀ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) j 0 = u j := fun j => by
      simp [Matrix.one_apply, u]
    have heq := (rank1Deflation_eq_orthDiag_pow (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (by simp) 0 u hcol (σ := 1) (μ := 10) (by norm_num) (1 / 2)).2.1
    have hratio : r / ρ / (1 / ρ) = r := by
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
      field_simp [hρ_pos.ne']
    have hlt10 : 10 < r := by
      simpa only [div_one] using hslow.2.1.2.2.2.2.1
    have hlt_inv10 : 1 / ρ < 1 / 10 := by
      have h := hslow.2.1.2.2.2.2.2.1 (by norm_num)
      rw [hslow.2.1.2.2.1] at h
      exact h
    exact ⟨hlt10, hlt_inv10, hwh, heq, hratio, hslow.2.2.2.2.2.1, hslow.2.2.2.2.1⟩
  · intro α β τ hτ
    exact rank1Deflation_fails_anisotropic_perp (c₀ := 100) (c₁ := 4) (c₂ := 1) (by norm_num) α β τ hτ
  · intro L η hη hL S Sinv W ΔW
    have hLR : S * Sinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Sinv, Matrix.mul_apply, Fin.sum_univ_two]
    have hRL : Sinv * S = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Sinv, Matrix.mul_apply, Fin.sum_univ_two]
    have hW1 : ∀ _ : ℕ, DataOpLe Sinv S (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := fun _ => dataOpLe_one hRL
    have hΔW1 : ∀ _ : ℕ, DataOpLe Sinv S ((η / (L : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (η / (L : ℝ)) := fun _ => by
      unfold DataOpLe
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRL]
      have h := specLe_smul (η / (L : ℝ)) (specLe_one (n := 2))
      rwa [mul_one, abs_of_nonneg (by positivity)] at h
    exact (mahalanobis_deep_perturbation_bound (dims := fun _ => 2)
      (fun _ => S) (fun _ => Sinv) (fun _ => hLR) (fun _ => hRL)
      (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ => (η / (L : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      hW1 hΔW1 L).2.2 η hη hL rfl

end TheoryLab.NNSubRiemannian.M37Mahalanobis

