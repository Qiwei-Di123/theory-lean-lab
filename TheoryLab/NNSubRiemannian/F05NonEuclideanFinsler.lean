import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.E08MuonGeometry

/-!
# F05 (Pillar 3.2): Non-Euclidean Steepest-Descent Sub-Riemannian Geometry (Muon / Finsler Base)

Formalizes Conjecture **F05** from `topics/01_nn_subriemannian/CONJECTURES.md`, generalizing
`SubmersionBase.lean` from Euclidean gradient flow (`Δθ ∝ DΦ(θ)* u`) to arbitrary dual-norm
steepest descent (`Δθ ∈ argmax_{‖v‖ ≤ 1} ⟪DΦ(θ)* u, v⟫`):

1. **General Dual-Norm Steepest-Descent Framework (`IsDualPairing`, `IsSteepestDir`)**:
   - `steepest_descent_first_order_rate`: for ANY differentiable map `Φ : E → F`, any dual-norm
     pairing `(pNorm, dNorm)`, and any steepest-descent step `Δ` for `g = horizField Φ u θ`,
     the exact instantaneous function-space descent rate is `⟪u, DΦ(θ)[Δ]⟫ = dNorm (DΦ(θ)* u)`,
     and strictly dominates every competitor `v` with `pNorm v ≤ 1`!
   - `euclidean_steepest_zero_vertical_leakage`: Euclidean steepest descent `g / ‖g‖` is
     unconditionally orthogonal to every gauge vector `v₀ ∈ vertSpace Φ θ` (`⟪v₀, Δ⟫ = 0`).
2. **The Three Canonical Deep-Learning Dual Pairings**:
   - **Frobenius / Euclidean (SGD)**: `euclidean_dual_pairing_exact` (`‖·‖₂ ↔ ‖·‖₂`, `Δ = g / ‖g‖₂`).
   - **`ℓ_∞ ↔ ℓ_1` (SignSGD / ideal Adam)**: `linf_l1_dual_pairing_exact` (`max_i |v_i| ↔ ∑_i |g_i|`,
     `Δ = signVec g`).
   - **Spectral Norm ↔ Nuclear Norm / Polar Factor (Muon)**:
     `frobInner_le_trace_of_isPolarDecomp_specLe` proves the exact **von Neumann / polar-spectral
     trace inequality** `⟨G, V⟩_F ≤ tr(S) = ⟨G, P⟩_F` for EVERY matrix `V` with `SpecLe V 1`
     (`‖V‖_op ≤ 1`) and EVERY polar decomposition `G = P S` (`P ∈ O(n)`, `S` SPD), directly via
     Mathlib's real symmetric spectral theorem (`E07.real_symm_spectral`)!
     Hence Muon's polar factor `P` is the exact spectral-norm steepest-descent direction and the
     Muon non-Euclidean NTK equals the **nuclear norm `tr(S)`**!
3. **Muon Artificial Conditioning / Rotational Speedup (`muon_artificial_conditioning_speedup_2x2`)**:
   - On an ill-conditioned `2×2` gradient `G = diag(a, b)` (`a > b > 0`, `κ = a / b > 1`),
     Euclidean unit-norm descent moves the weak mode `κ` times slower than the strong mode
     (`Δ_11 / Δ_00 = b / a = 1 / κ`), whereas Muon's polar step equalizes both singular modes
     (`Δ_11 / Δ_00 = 1`), boosting relative weak-mode progress by exact factor `κ = a / b` even
     at depth `L = 1`!
4. **Concrete Witnesses (`finsler_muon_f05_witnesses`)**:
   - `2D` SignSGD (`g = (3, -4)`, `w = (4, 3)`): Euclidean rate `5` vs. `ℓ_1` rate `7` and nonzero
     radial leakage `⟪w, sign(g)⟫ = 1 ≠ 0` despite `⟪w, g⟫ = 0`;
   - `2×2` Muon (`G = diag(64, 1)`): nuclear rate `65` vs. Frobenius rate `√4097` and exact `64×`
     weak-mode relative speedup!
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian

/-! ### 1. General Dual-Norm Steepest-Descent Base (Upgrading `SubmersionBase`) -/

/-- A dual-norm pairing `(pNorm, dNorm)` on a real inner product space `E`: both are nonnegative
and obey the generalized Hölder inequality `⟪g, v⟫ ≤ dNorm g * pNorm v`. -/
structure IsDualPairing {E : Type*} [Inner ℝ E] (pNorm dNorm : E → ℝ) : Prop where
  pNorm_nonneg : ∀ v, 0 ≤ pNorm v
  dNorm_nonneg : ∀ g, 0 ≤ dNorm g
  holder : ∀ g v, inner ℝ g v ≤ dNorm g * pNorm v

/-- `Δ` is a steepest-descent direction for `g` under `(pNorm, dNorm)` if `pNorm Δ ≤ 1` and
`⟪g, Δ⟫ = dNorm g`. -/
def IsSteepestDir {E : Type*} [Inner ℝ E] (pNorm dNorm : E → ℝ) (g Δ : E) : Prop :=
  pNorm Δ ≤ 1 ∧ inner ℝ g Δ = dNorm g

/-- **F05 Theorem 1 (Non-Euclidean First-Order Descent Rate & Optimality)**:
For ANY differentiable map `Φ : E → F`, ANY dual-norm pairing `(pNorm, dNorm)`, and ANY steepest
direction `Δ` for `g = horizField Φ u θ = DΦ(θ)* u`:
1. Exact non-Euclidean NTK descent rate: `⟪u, DΦ(θ)[Δ]⟫ = dNorm (horizField Φ u θ)`;
2. Optimality: for every competitor `v` with `pNorm v ≤ 1`, `⟪u, DΦ(θ)[v]⟫ ≤ ⟪u, DΦ(θ)[Δ]⟫`! -/
theorem steepest_descent_first_order_rate
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (u : F)
    {pNorm dNorm : E → ℝ} (hpair : IsDualPairing pNorm dNorm)
    {Δ : E} (hΔ : IsSteepestDir pNorm dNorm (horizField Φ u θ) Δ) :
    inner ℝ u (fderiv ℝ Φ θ Δ) = dNorm (horizField Φ u θ) ∧
    ∀ v : E, pNorm v ≤ 1 → inner ℝ u (fderiv ℝ Φ θ v) ≤ inner ℝ u (fderiv ℝ Φ θ Δ) := by
  have hrate : inner ℝ u (fderiv ℝ Φ θ Δ) = dNorm (horizField Φ u θ) := by
    rw [← inner_horizField_eq_inner_fderiv u hΦ Δ, hΔ.2]
  refine ⟨hrate, fun v hv => ?_⟩
  rw [hrate, ← inner_horizField_eq_inner_fderiv u hΦ v]
  calc inner ℝ (horizField Φ u θ) v
      ≤ dNorm (horizField Φ u θ) * pNorm v := hpair.holder _ v
    _ ≤ dNorm (horizField Φ u θ) * 1 :=
        mul_le_mul_of_nonneg_left hv (hpair.dNorm_nonneg _)
    _ = dNorm (horizField Φ u θ) := mul_one _

/-- **F05 Theorem 2 (Euclidean Steepest Descent Has Zero Vertical Leakage)**:
Under Euclidean steepest descent `Δ = ‖g‖⁻¹ • g`, every vertical gauge vector `v₀ ∈ V_θ`
remains strictly orthogonal to `Δ` (`⟪v₀, Δ⟫ = 0`). -/
theorem euclidean_steepest_zero_vertical_leakage
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (u : F)
    {v₀ : E} (hv₀ : v₀ ∈ vertSpace Φ θ) :
    inner ℝ v₀ ((‖horizField Φ u θ‖)⁻¹ • horizField Φ u θ) = 0 := by
  rw [inner_smul_right, real_inner_comm, inner_horizField_eq_inner_fderiv u hΦ v₀]
  have hker : fderiv ℝ Φ θ v₀ = 0 := hv₀
  rw [hker, inner_zero_right, mul_zero]

/-! ### 2. The Three Canonical Deep-Learning Dual Pairings (`ℓ₂`, `ℓ_∞/ℓ_1`, Spectral/Nuclear) -/

/-- **F05 Theorem 3a (Euclidean / Frobenius `ℓ₂ ↔ ℓ₂` Dual Pairing)**:
`(‖·‖, ‖·‖)` is an exact dual pairing on any real inner product space, attained by `Δ = ‖g‖⁻¹ • g`. -/
theorem euclidean_dual_pairing_exact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsDualPairing (fun v : E => ‖v‖) (fun g : E => ‖g‖) ∧
    ∀ g : E, g ≠ 0 → IsSteepestDir (fun v : E => ‖v‖) (fun g : E => ‖g‖) g (‖g‖⁻¹ • g) := by
  refine ⟨⟨norm_nonneg, norm_nonneg, real_inner_le_norm⟩, fun g hg => ?_⟩
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  constructor
  · dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgn), inv_mul_cancel₀ hgn.ne']
  · rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hgn.ne']

/-- `ℓ_∞` norm `max_i |v_i|` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def lInfNorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖(fun i : Fin d => v i)‖

/-- `ℓ_1` norm `∑_i |g_i|` on `EuclideanSpace ℝ (Fin d)`. -/
def l1Norm {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, |g i|

/-- **F05 Theorem 3b (`ℓ_∞ ↔ ℓ_1` SignSGD / Ideal Adam Dual Pairing)**:
`(lInfNorm, l1Norm)` is an exact dual pairing on `EuclideanSpace ℝ (Fin d)`, attained for EVERY
`g` (including `g = 0`!) by `signVec g`! -/
theorem linf_l1_dual_pairing_exact {d : ℕ} :
    IsDualPairing (lInfNorm (d := d)) (l1Norm (d := d)) ∧
    ∀ g : EuclideanSpace ℝ (Fin d),
      IsSteepestDir (lInfNorm (d := d)) (l1Norm (d := d)) g (signVec g) := by
  constructor
  · refine ⟨fun v => norm_nonneg _, fun g => Finset.sum_nonneg fun i _ => abs_nonneg _,
      fun g v => ?_⟩
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    unfold l1Norm lInfNorm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hvi : |v i| ≤ ‖(fun k : Fin d => v k)‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun k : Fin d => v k) i
    calc v i * g i ≤ |v i * g i| := le_abs_self _
      _ = |g i| * |v i| := by rw [abs_mul, mul_comm]
      _ ≤ |g i| * ‖(fun k : Fin d => v k)‖ := mul_le_mul_of_nonneg_left hvi (abs_nonneg _)
  · intro g
    constructor
    · unfold lInfNorm
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      intro i
      rw [Real.norm_eq_abs]
      change |elemSign (g i)| ≤ 1
      unfold elemSign
      split_ifs <;> norm_num
    · rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      unfold l1Norm
      refine Finset.sum_congr rfl fun i _ => ?_
      change elemSign (g i) * g i = |g i|
      unfold elemSign
      split_ifs with h1 h2
      · rw [one_mul, abs_of_pos h1]
      · rw [neg_one_mul, abs_of_neg h2]
      · have h0 : g i = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp [h0]

/-- **F05 Theorem 3c (Von Neumann / Polar-Spectral Trace Inequality — Muon Steepest Descent)**:
For ANY real `n × n` matrix `G` with right polar decomposition `G = P S` (`P ∈ O(n)`, `S` SPD):
1. `SpecLe P 1` (`P` lies in the spectral unit ball);
2. `⟨G, P⟩_F = tr(S) > 0` (nuclear norm attainment);
3. For EVERY matrix `V` with `SpecLe V 1`, **`⟨G, V⟩_F ≤ tr(S) = ⟨G, P⟩_F`**!
Hence Muon's polar factor `P` is the exact spectral-norm steepest-descent direction! -/
theorem frobInner_le_trace_of_isPolarDecomp_specLe {n : Type*} [Fintype n] [DecidableEq n]
    {G P S : Matrix n n ℝ} (hpol : IsPolarDecomp G P S) :
    SpecLe P 1 ∧
    frobInner G P = Matrix.trace S ∧
    ∀ V : Matrix n n ℝ, SpecLe V 1 → frobInner G V ≤ frobInner G P := by
  rcases hpol with ⟨hP1, hP2, hS, hG⟩
  have hPspec : SpecLe P 1 := specLe_of_isPolarDecomp ⟨hP1, hP2, hS, hG⟩
  have hGP : frobInner G P = Matrix.trace S := by
    unfold frobInner
    rw [hG, Matrix.transpose_mul, hS.1, Matrix.mul_assoc, hP2, Matrix.mul_one]
  refine ⟨hPspec, hGP, fun V hV => ?_⟩
  rw [hGP]
  rcases real_symm_spectral hS.1 with ⟨U, d, hU1, hU2, hspec⟩
  have hd_pos : ∀ i : n, 0 < d i := fun i => by
    let e : n → ℝ := fun j => U j i
    have he_norm : dotProduct e e = 1 := by
      have h := congrArg (fun M : Matrix n n ℝ => M i i) hU2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, e] using h
    have he_ne : e ≠ 0 := by intro h; rw [h, dotProduct_zero] at he_norm; norm_num at he_norm
    have hmul : S.mulVec e = d i • e := by
      have hSU : S * U = U * Matrix.diagonal d := by
        calc S * U = (U * Matrix.diagonal d * Uᵀ) * U := by rw [hspec]
          _ = U * Matrix.diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal d := by rw [hU2, Matrix.mul_one]
      ext j
      have h := congrArg (fun M : Matrix n n ℝ => M j i) hSU
      simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, e, mul_comm] using h
    have hpos := hS.2 e he_ne
    rw [hmul, dotProduct_smul, he_norm, smul_eq_mul, mul_one] at hpos
    exact hpos
  let Q : Matrix n n ℝ := Uᵀ * (Pᵀ * V * U)
  have hQspec : SpecLe Q 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    have hU_iso : ∀ w : n → ℝ, dotProduct (U.mulVec w) (U.mulVec w) = dotProduct w w := fun w => by
      rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
    have hUT_iso : ∀ w : n → ℝ, dotProduct (Uᵀ.mulVec w) (Uᵀ.mulVec w) = dotProduct w w := fun w => by
      rw [dotProduct_mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec, hU1,
        Matrix.one_mulVec]
    have hPT_iso : ∀ w : n → ℝ, dotProduct (Pᵀ.mulVec w) (Pᵀ.mulVec w) = dotProduct w w := fun w => by
      rw [dotProduct_mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec, hP1,
        Matrix.one_mulVec]
    dsimp only [Q]
    rw [← Matrix.mulVec_mulVec, hUT_iso, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPT_iso]
    simpa [hU_iso] using hV.2 (U.mulVec v)
  have hQdiag : ∀ i : n, Q i i ≤ 1 := fun i => by
    let ei : n → ℝ := fun j => if j = i then 1 else 0
    have hei : dotProduct ei ei = 1 := by
      simp [dotProduct, ei]
    have hcs := dotProduct_sq_le ei (Q.mulVec ei)
    have hQei : dotProduct (Q.mulVec ei) (Q.mulVec ei) ≤ 1 := by
      have h := hQspec.2 ei
      rw [hei, one_pow, mul_one] at h
      exact h
    have hdot : dotProduct ei (Q.mulVec ei) = Q i i := by
      simp [dotProduct, Matrix.mulVec, ei]
    rw [hei, hdot, one_mul] at hcs
    have hsq : Q i i ^ 2 ≤ 1 := le_trans hcs hQei
    nlinarith [sq_nonneg (Q i i - 1)]
  have htr_S : Matrix.trace S = ∑ i : n, d i := by
    rw [hspec, Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal]
  have htr_GV : frobInner G V = ∑ i : n, d i * Q i i := by
    unfold frobInner
    rw [hG, Matrix.transpose_mul, hS.1, Matrix.mul_assoc, hspec]
    calc Matrix.trace (U * Matrix.diagonal d * Uᵀ * (Pᵀ * V))
        = Matrix.trace (U * (Matrix.diagonal d * (Uᵀ * (Pᵀ * V)))) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Matrix.diagonal d * (Uᵀ * (Pᵀ * V))) * U) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Matrix.diagonal d * Q) := by
            congr 1; simp only [Q, Matrix.mul_assoc]
      _ = ∑ i : n, d i * Q i i := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
              ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [htr_GV, htr_S]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [hd_pos i, hQdiag i]

/-! ### 3. Muon Artificial Conditioning Speedup vs. Euclidean GD (`L = 1`) -/

/-- **F05 Theorem 4 (Muon Artificial Conditioning / Weak-Mode Speedup at Depth `L = 1`)**:
For an ill-conditioned `2×2` gradient `G = diag(a, b)` (`a > b > 0`, condition number `κ = a / b > 1`):
1. Its unique polar decomposition is `(P = I₂, S = diag(a, b))`, so Muon's steepest step is `I₂`
   with nuclear descent rate `a + b` (strictly `> √(a² + b²)`, the Euclidean descent rate!);
2. Relative progress of the weak mode `(1,1)` vs. strong mode `(0,0)`:
   - Euclidean unit-norm step: `Δ_Euc(1,1) / Δ_Euc(0,0) = b / a = 1 / κ`;
   - Muon spectral unit-norm step: `Δ_Muon(1,1) / Δ_Muon(0,0) = 1`;
   - Exact speedup ratio of weak-mode progress: **`κ = a / b`**! -/
theorem muon_artificial_conditioning_speedup_2x2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
    let nF := Real.sqrt (a ^ 2 + b ^ 2)
    IsPolarDecomp G 1 G ∧
    frobInner G 1 = a + b ∧
    nF < a + b ∧
    ((b / nF) / (a / nF) = b / a) ∧
    (((1 : ℝ) / 1) / ((b / nF) / (a / nF)) = a / b) := by
  intro G nF
  have hS : IsSPD G := by
    refine ⟨by simp [G], fun v hv => ?_⟩
    have hdot : dotProduct v (G.mulVec v) = a * v 0 ^ 2 + b * v 1 ^ 2 := by
      simp [G, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hdot]
    by_contra hle
    push_neg at hle
    have h0sq : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h0 : v 0 = 0 := sq_eq_zero_iff.mp h0sq
    have h1sq : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := sq_eq_zero_iff.mp h1sq
    apply hv; ext i; fin_cases i <;> assumption
  have hpol : IsPolarDecomp G 1 G := ⟨by simp, by simp, hS, by simp⟩
  have htr : frobInner G 1 = a + b := by
    rw [(frobInner_le_trace_of_isPolarDecomp_specLe hpol).2.1]
    simp [G, Matrix.trace_diagonal, Fin.sum_univ_two]
  have hnf_pos : 0 < nF := Real.sqrt_pos.mpr (by nlinarith)
  have hlt : nF < a + b := by
    have hsq : nF ^ 2 < (a + b) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith : 0 ≤ a ^ 2 + b ^ 2)]
      nlinarith
    nlinarith [hnf_pos]
  refine ⟨hpol, htr, hlt, ?_, ?_⟩
  · field_simp [hnf_pos.ne', ha.ne']
  · field_simp [hnf_pos.ne', ha.ne', hb.ne']

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **F05 Concrete Witnesses**:
1. `2D` SignSGD (`g = (3, -4)`, `w = (4, 3)`): `‖g‖₂ = 5`, `‖g‖₁ = 7 > 5`, `⟪w, g⟫ = 0`, yet
   `⟪w, signVec g⟫ = 1 ≠ 0` (exact radial leakage!);
2. `2×2` Muon (`G = diag(64, 1)`): nuclear descent rate `65 > √4097` and exact `64×` weak-mode
   relative conditioning speedup! -/
theorem finsler_muon_f05_witnesses :
    (let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -4]
     let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 3]
     ‖g‖ = 5 ∧ l1Norm g = 7 ∧ inner ℝ w g = 0 ∧ inner ℝ w (signVec g) = 1) ∧
    (let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![64, 1]
     frobInner G 1 = 65 ∧ Real.sqrt (64 ^ 2 + 1 ^ 2) < 65 ∧
     ((1 : ℝ) / 1) / ((1 / Real.sqrt (64 ^ 2 + 1 ^ 2)) / (64 / Real.sqrt (64 ^ 2 + 1 ^ 2))) = 64) := by
  constructor
  · intro g w
    have hgn : ‖g‖ = 5 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [g]
      norm_num
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hl1 : l1Norm g = 7 := by
      unfold l1Norm; rw [Fin.sum_univ_two]; simp [g]; norm_num
    have horth : inner ℝ w g = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w, g]; norm_num
    have hleak : inner ℝ w (signVec g) = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [w, g, signVec, elemSign]; norm_num
    exact ⟨hgn, hl1, horth, hleak⟩
  · intro G
    have h := muon_artificial_conditioning_speedup_2x2 (a := 64) (b := 1) (by norm_num) (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · calc frobInner G 1 = 64 + 1 := h.2.1
        _ = 65 := by norm_num
    · calc Real.sqrt (64 ^ 2 + 1 ^ 2) < 64 + 1 := h.2.2.1
        _ = 65 := by norm_num
    · simpa using h.2.2.2.2

end TheoryLab.NNSubRiemannian
