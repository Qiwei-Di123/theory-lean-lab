# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: Recent-6 Statement-Level Anti-Cheat, Novelty & Assumption Audit
> **Primary Audit Criteria**:
> - Audit each of the 6 newest modules' exact Lean `theorem` statements (hypotheses & conclusions) for vacuousness, over-strong restrictions, or degenerate regimes;
> - Explicitly detect template loops (e.g., swapping one activation or wrapping an old Lipschitz bound into `exp/log` certificates);
> - Classify each of the 6 modules into [Genuine Novelty / Solid Incremental / Low-Value Boilerplate] and give concrete stop/pivot orders.
>
> ### Output your referee report in exactly these 4 structured sections (in English):
> 1. **🔴 Red-Flag Audit (Boilerplate, Trivial Wrappers & Over-Strong Assumptions)**: Call out specific modules or theorem statements that are mechanical template repetitions, cosmetic swaps, or weakened by overly restrictive hypotheses that disconnect them from real neural networks.
> 2. **⚖️ First-Principles Critique of Core Assumptions & Architecture**: Step back and critique the theoretical framework itself — which foundational assumptions are unnatural, brittle, or overly idealized for explaining real deep learning phenomena?
> 3. **🧭 Top 3 High-Leverage Blind Spots**: Identify the 3 highest-impact missing theoretical primitives that, if established, would unlock rigorous counterparts to the widest range of real ML papers.
> 4. **📋 Actionable Handoff Block (Ready to Paste Back into the Research System)**:
>    - Specific patterns/modules to pause, prune, or refactor;
>    - Exactly 3 concrete, high-value conjectures ready for `CONJECTURES.md` (for each: target pillar `A/O/D/M`, exact mathematical claim, why it is grounded in real ML, and the subtlest hidden assumption to watch out for).

---
## Repository Snapshot (Machine-Extracted)
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `d46b5f5`, committed `2026-12-31 14:20:24 +0000`)
- **Generated**: `2026-12-31 14:29 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 313 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `313` Lean files (`324,462` lines), **`2216`** public `theorem` declarations, **`1595`** public `lemma` declarations, **`1`** audited real paper(s) (`9` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=45 (Architecture) | `O`=53 (Optimizers) | `D`=47 (Dynamics & Generalization) | `M`=42 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O46` — O46-R Final Closure (`O46WidePolarMatrixAe.lean` | Reuses Immutable ID `O46`): — Unconditional General `m × n` Lebesgue-a.e. Principal-Subspace Convergence — for Wide Asymmetric Po
*File*: `TheoryLab/NNSubRiemannian/O46WidePolarMatrixAe.lean` (1473 lines | 1 theorems, 19 lemmas, 11 defs)

**Definitions**: `Mat`, `toMat`, `ofMat`, `sylvesterMat`, `sylvesterInvCLM`, `polarMat`, `polarStepMat`, `fullRankSet`, `matInvDerivCLM`, `matVecCLE`, `regSetMat`

```lean
theorem quasiMeasurePreserving_polarStepMat {m n : ℕ} (hmn : m ≤ n)
    (lam k : Fin n → ℝ) (c : ℝ) (hlam1 : ∀ j, lam j < 1) :
    Measure.QuasiMeasurePreserving (polarStepMat (m

```

### `O46` — O46-R Final Closure (`O46WidePolarMatrixAeConv.lean` | Reuses Immutable ID `O46`): — Non-Principal Saddle Exclusion (`O(m)` Quotient + Cone-Tonelli + Finite Cayley Cover) — and Unc
*File*: `TheoryLab/NNSubRiemannian/O46WidePolarMatrixAeConv.lean` (3121 lines | 2 theorems, 1 lemmas, 1 defs)

**Definitions**: `topSet`

```lean
theorem nonprincipal_saddle_set_volume_zero {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (lam k : Fin n → ℝ) {c : ℝ}
    (hlam0 : ∀ j, 0 < lam j) (hlam1 : ∀ j, lam j < 1)
    (hk : ∀ j, 0 < k j) (hc : 0 < c)
    (hμ : StrictAnti (fun j => k j / (2 - lam j)))
    (S : Finset (Fin n)) (hScard : S.card = m) (hSne : S ≠ topSet m n) :
    let G := polarStepMat (m := m) (n := n) lam k c
    let μ : Fin n → ℝ := fun j => k j / (2 - lam j)
    ∃ W : Set (Mat m n),
      IsOpen W ∧
      (∀ P : Mat m n, O46WidePolarMatrixAe.toMat P * (O46WidePolarMatrixAe.toMat P)ᵀ = 1 →
        (O46WidePolarMatrixAe.toMat P)ᵀ * O46WidePolarMatrixAe.toMat P = Matrix.diagonal (fun j => if j ∈ S then (1 : ℝ) else 0) →
        (fun i j => c * P i j * μ j) ∈ W) ∧
      (volume : Measure (Mat m n)) (⋂ t : ℕ, G^[t] ⁻¹' W) = 0

theorem wide_polar_matrix_ae_principal_convergence {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (lam k : Fin n → ℝ) {η s : ℝ}
    (hlam0 : ∀ j, 0 < lam j) (hlam1 : ∀ j, lam j < 1)
    (hk : ∀ j, 0 < k j) (hη : 0 < η) (hs : 0 < s)
    (hμ : StrictAnti (fun j => k j / (2 - lam j))) :
    let c : ℝ := η * s
    let μ : Fin n → ℝ := fun j => k j / (2 - lam j)
    let G := polarStepMat (m := m) (n := n) lam k c
    let T := topSet m n
    ∀ᵐ Y₀ : Mat m n ∂(volume : Measure (Mat m n)),
      let U : ℕ → Mat m n := fun t => G^[t] (fun i j => Y₀ i j * k j)
      let Y : ℕ → Mat m n := fun t i j => U t i j / k j
      let P : ℕ → Mat m n := fun t => polarMat (U t)
      let Z : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t =>
        Matrix.of fun i j => U t i j / Real.sqrt (k j)
      let Λs : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j => Real.sqrt (lam j))
      let V : ℕ → ℝ := fun t =>
        frobInner (Z t) (Z t) - (1 / 2) * frobInner (Z t * Λs) (Z t * Λs) -
        c * Matrix.trace ((O46WidePolarMatrixAe.toMat (U t))ᵀ * (spdSqrt (O46WidePolarMatrixAe.toMat (U t) * (O46WidePolarMatrixAe.toMat (U t))ᵀ))⁻¹ * O46WidePolarMatrixAe.toMat (U t))
      (∀ t i j, Y (t + 1) i j = (1 - lam j) * Y t i j - c * P t i j) ∧
      (∀ t : ℕ, (O46WidePolarMatrixAe.toMat (U t) * (O46WidePolarMatrixAe.toMat (U t))ᵀ).det ≠ 0) ∧
      (∀ j : Fin n, m ≤ j.val → ∀ i : Fin m, Filter.Tendsto (fun t => Y t i j) Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun t => (O46WidePolarMatrixAe.toMat (P t))ᵀ * O46WidePolarMatrixAe.toMat (P t)) Filter.atTop
        (nhds (Matrix.diagonal (fun j : Fin n => if j ∈ T then (1 : ℝ) else 0))) ∧
      Filter.Tendsto (fun t => (O46WidePolarMatrixAe.toMat (Y t))ᵀ * O46WidePolarMatrixAe.toMat (Y t)) Filter.atTop
        (nhds (Matrix.diagonal (fun j : Fin n => if j.val < m then (c / (2 - lam j)) ^ 2 else 0))) ∧
      Filter.Tendsto V Filter.atTop (nhds (-(c ^ 2 / 2) * ∑ j ∈ T, μ j))

```

### `O46` — O46-R Closure (`O46WidePolarOneByNAe.lean` | Reuses Immutable ID `O46`): — Unconditional Lebesgue-a.e. Top-Mode Convergence for `1 × n` Wide Asymmetric Polar Descent
*File*: `TheoryLab/NNSubRiemannian/O46WidePolarOneByNAe.lean` (722 lines | 3 theorems, 0 lemmas, 0 defs)

```lean
theorem quasiMeasurePreserving_polarStepU {n : ℕ} (hn : 0 < n) (lam k : Fin n → ℝ) {c : ℝ}
    (hlam1 : ∀ j, lam j < 1) (hk : ∀ j, 0 < k j) (hc : 0 < c) :
    Measure.QuasiMeasurePreserving (polarStepU lam k c) (volume : Measure (Fin n → ℝ)) volume

theorem wide_polar_1xn_ae_top_mode_convergence {n : ℕ} (hn : 0 < n)
    (lam k : Fin n → ℝ) {η s : ℝ}
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s)
    (htop : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → k i / (2 - lam i) < k ⟨0, hn⟩ / (2 - lam ⟨0, hn⟩)) :
    let step : (Fin n → ℝ) → (Fin n → ℝ) := fun y i =>
      (1 - lam i) * y i - (η * s) * (k i * y i / O45AsymmetricPolar.vecNorm2 (fun j => k j * y j))
    let b : Fin n → ℝ := fun i => 2 - lam i
    let μ : Fin n → ℝ := fun i => k i / b i
    ∀ᵐ Y₀ ∂(volume : Measure (Fin n → ℝ)),
      let Y : ℕ → (Fin n → ℝ) := fun t => step^[t] Y₀
      let α : ℕ → ℝ := fun t => (η * s) / O45AsymmetricPolar.vecNorm2 (fun j => k j * Y t j)
      (∀ t : ℕ, Y t ⟨0, hn⟩ ≠ 0) ∧
      Filter.Tendsto α Filter.atTop (nhds (1 / μ ⟨0, hn⟩)) ∧
      (∀ i : Fin n, i ≠ ⟨0, hn⟩ → Filter.Tendsto (fun t => Y t i) Filter.atTop (nhds 0)) ∧
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        Filter.Tendsto (fun t => (-1 : ℝ) ^ t * Y t ⟨0, hn⟩) Filter.atTop
          (nhds (σ * (η * s / b ⟨0, hn⟩))))

theorem wide_polar_1xn_counterexample_on_null_sphere :
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let k : Fin 2 → ℝ := ![2, 1]
    let Y₀ : Fin 2 → ℝ := ![Real.sqrt 15 / 2, 1]
    let u₀ : Fin 2 → ℝ := fun j => k j * Y₀ j
    uNorm u₀ = 4 ∧
    phi lam k 1 0 (uNorm u₀) = 0 ∧
    (volume : Measure (Fin 2 → ℝ)) {u | u ≠ 0 ∧ phi lam k 1 0 (uNorm u) = 0} = 0

```

### `M37` — M37-R Closure (`M37WidePolarGaussianLaw.lean` | Reuses Immutable ID `M37`): — Genuine Mathlib Gaussian Random-Matrix Law, A.S. Full Rank & Eigenspace Mixing, — and Exact Identifica
*File*: `TheoryLab/NNSubRiemannian/M37WidePolarGaussianLaw.lean` (1563 lines | 11 theorems, 6 lemmas, 6 defs)

**Definitions**: `gaussX`, `gaussZ`, `noisyGrad`, `rotVecMap`, `rotEquiv`, `orthRightEquiv`

```lean
theorem orthEquiv_measurePreserving_stdGauss {k : ℕ} (T : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    (hnorm : ∀ z, sqNormVec (T z) = sqNormVec z) :
    MeasurePreserving T (stdGaussMeasure k) (stdGaussMeasure k)

theorem mvPolynomial_zero_set_volume_zero :
    ∀ (k : ℕ) (p : MvPolynomial (Fin k) ℝ), p ≠ 0 →
      (volume : Measure (Fin k → ℝ)) {z | MvPolynomial.eval z p = 0} = 0
  | 0, p, hp => by
      have hempty : {z : Fin 0 → ℝ | MvPolynomial.eval z p = 0} = ∅

theorem stdGaussMeasure_mvPoly_zero_null {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (hp : p ≠ 0) :
    stdGaussMeasure k {z | MvPolynomial.eval z p = 0} = 0

theorem noisyGrad_law_eq_gaussX {m n : ℕ} {B τ : ℝ} (hB : 0 < B) :
    let μ := stdGaussMeasure (m * n + m * n)
    let Nfun : (Fin (m * n + m * n) → ℝ) → (Fin m → Fin n → ℝ) := fun z i j => noisyGrad B τ z i j
    let Xfun : (Fin (m * n + m * n) → ℝ) → (Fin m → Fin n → ℝ) := fun z i j => gaussX z i j
    μ.map Nfun = μ.map Xfun

theorem noisyGrad_cov_exact {m n : ℕ} {B τ : ℝ} (hB : 0 < B)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    let μ := stdGaussMeasure (m * n + m * n)
    ∫ z, noisyGrad B τ z i₁ j₁ ∂μ = 0 ∧
    ∫ z, noisyGrad B τ z i₁ j₁ * noisyGrad B τ z i₂ j₂ ∂μ =
      if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0

theorem noisyGrad_posterior_condExp {m n : ℕ} {B τ : ℝ} (hB : 0 < B)
    (i : Fin m) (j : Fin n) :
    let μ := stdGaussMeasure (m * n + m * n)
    let N := noisyGrad (m := m) (n := n) B τ
    μ[fun z => gaussX z i j | matComap N] =ᵐ[μ] fun z => batchSignalFactor B τ * N z i j

theorem gaussian_postStepRisk_eq_oneStepRisk {m n : ℕ} {B τ h : ℝ} (hB : 0 < B)
    (P : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (hPm : ∀ i j, Measurable (fun M => P M i j))
    (hPbd : ∀ M, SpecLe (P M) 1)
    (Rmat : Matrix (Fin n) (Fin n) ℝ) :
    let μ := stdGaussMeasure (m * n + m * n)
    let N := noisyGrad (m := m) (n := n) B τ
    let f_val : ℝ := ∫ z, frobInner (gaussX z) (P (fun i j => gaussX z i j) * Rmat) ∂μ
    let g_val : ℝ := ∫ z, frobNorm (P (fun i j => gaussX z i j) * Rmat) ^ 2 ∂μ
    ∫ z, (1 / 2 : ℝ) * frobNorm (gaussX z - h • (P (fun i j => N z i j) * Rmat)) ^ 2 ∂μ =
      oneStepRisk (m * n : ℝ) B τ h (fun _ => f_val) (fun _ => g_val) 0

theorem noisyGrad_as_full_row_rank {m n : ℕ} (hmn : m ≤ n) {B τ a : ℝ} (hB : 0 < B)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * n)),
      let A := noisyGrad B τ z * orthDiag Q (fun j => c j ^ (1 / 2 - a))
      IsUnit (A * Aᵀ).det

theorem noisyGrad_as_full_col_rank {m n : ℕ} (hnm : n ≤ m) {B τ a : ℝ} (hB : 0 < B)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * n)),
      let A := noisyGrad B τ z * orthDiag Q (fun j => c j ^ (1 / 2 - a))
      IsUnit (Aᵀ * A).det

theorem wide_noisyGrad_as_eigenspace_mixing {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {B τ a : ℝ} (hB : 0 < B)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * n)),
      let A := noisyGrad B τ z * orthDiag Q (fun j => c j ^ (1 / 2 - a))
      let Proj := Aᵀ * (A * Aᵀ)⁻¹ * A
      IsUnit (A * Aᵀ).det ∧ (Qᵀ * Proj * Q) i₀ j₀ ≠ 0

theorem gaussian_wide_1x2_end_to_end_witness :
    let μ := stdGaussMeasure (1 * 2 + 1 * 2)
    let c : Fin 2 → ℝ := ![4, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Rmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let P_a : ℝ → (Fin 1 → Fin 2 → ℝ) → Matrix (Fin 1) (Fin 2) ℝ := fun a M =>
      let a₀ := M 0 0 * (2 : ℝ) ^ (1 - 2 * a)
      let a₁ := M 0 1
      let nm := Real.sqrt (a₀ ^ 2 + a₁ ^ 2)
      Matrix.of fun _ j => if j = 0 then a₀ / nm else a₁ / nm
    let f_indep : ℝ → ℝ := fun a => ∫ z, frobInner (gaussX z) (P_a a (fun i j => gaussX z i j) * Rmat) ∂μ
    let g_indep : ℝ → ℝ := fun a => ∫ z, frobNorm (P_a a (fun i j => gaussX z i j) * Rmat) ^ 2 ∂μ
    (∀ B > 0, ∀ j : Fin 2,
      μ[fun z => gaussX z 0 j | matComap (noisyGrad (m

```

### `M39` — M39 (`M-SAMPLE-POLAR` | `M37 × O45 × O07 × D42` | Motivated by `P01`): — Same-Batch Covariance Estimation Breaks the Gaussian Batch-Size No-Go — via Posterior Spectral Shrinkage
*File*: `TheoryLab/NNSubRiemannian/M39SampleBatchPosteriorPolar.lean` (2514 lines | 14 theorems, 43 lemmas, 22 defs)

**Definitions**: `matComap`, `sqNormVec`, `dotVec`, `stdGaussPdf1`, `stdGaussDensity`, `stdGaussMeasure`, `householderVec`, `householderLM`, `eIdx`, `xiIdx`, `gaussE`, `gaussXi`, `sampleCov`, `sameBatchG`, `gVec`, `rVec`, `shrink`, `tauEig`, ... (+4 more)

```lean
theorem condExp_dot_eq_zero_of_orth {k : ℕ} {α : Type*} [mα : MeasurableSpace α]
    (u : Fin k → ℝ) (G : (Fin k → ℝ) → α)
    (hGm : Measurable G)
    (hGinv : u ≠ 0 → ∀ z, G (householderVec u z) = G z) :
    (stdGaussMeasure k)[fun z => dotVec u z | MeasurableSpace.comap G mα] =ᵐ[stdGaussMeasure k] 0

theorem same_batch_gaussian_posterior_condExp {m n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (i : Fin m) (j : Fin n) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let K := (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    let G := sameBatchG (m := m) X σ_w σ_ε
    μ[fun z => gaussE σ_w z i j | matComap G] =ᵐ[μ] fun z => (G z * K) i j

theorem same_batch_residual_covariance {m n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let K := (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    let R := fun z => gaussE σ_w z - sameBatchG (m := m) X σ_w σ_ε z * K
    ∫ z, R z i₁ j₁ * R z i₂ j₂ ∂μ =
      (if i₁ = i₂ then 1 else 0) * ((σ_ε ^ 2 / (N : ℝ)) * K j₁ j₂)

theorem same_batch_expected_risk_tower {m n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (P : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (hPm : ∀ i j, Measurable (fun M => P M i j))
    (hPbd : ∀ M, SpecLe (P M) 1)
    (Rmat : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let K := (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    let G := sameBatchG (m := m) X σ_w σ_ε
    ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE σ_w z - h • (P (fun i j => G z i j) * Rmat)) ^ 2 ∂μ =
      (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) -
        h * ∫ z, frobInner (G z * K) (P (fun i j => G z i j) * Rmat) ∂μ +
        (h ^ 2 / 2) * ∫ z, frobNorm (P (fun i j => G z i j) * Rmat) ^ 2 ∂μ

theorem cauchy_quadForm_nonneg_and_eq_zero_iff {n : ℕ} (σ u : Fin n → ℝ) (hσ : ∀ i, 0 ≤ σ i) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, (σ i * σ j / (σ i + σ j)) * u i * u j ∧
    ((∑ i : Fin n, ∑ j : Fin n, (σ i * σ j / (σ i + σ j)) * u i * u j) = 0 →
      ∀ c : ℝ, 0 < c → (∑ i : Fin n with σ i = c, u i) = 0)

theorem cauchy_comonotone_nonneg {n : ℕ} (σ τ l : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hτ : Monotone τ) (hl : Monotone l) :
    let Tt := Wᵀ * Matrix.diagonal τ * W
    let Lt := Wᵀ * Matrix.diagonal l * W
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i

theorem cauchy_anticomonotone_nonpos {n : ℕ} (σ τ l : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hτ : Antitone τ) (hl : Monotone l) :
    let Tt := Wᵀ * Matrix.diagonal τ * W
    let Lt := Wᵀ * Matrix.diagonal l * W
    ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i ≤ 0

theorem two_eigenvalue_exact_global_max {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    {b s_H s_L δ : ℝ} (hsL : 0 < s_L) (hLH : s_L < s_H) (hδ : 0 < δ)
    (hs : ∀ i, s i = s_L ∨ s i = s_H)
    (G : Matrix (Fin m) (Fin n) ℝ) (a : ℝ)
    (P_a P_star : Matrix (Fin m) (Fin n) ℝ) (S_a S_star : Matrix (Fin n) (Fin n) ℝ)
    (hpol_a : IsRectPolar (G * orthDiag Q (fun i => s i ^ (-a))) P_a S_a)
    (hpol_star : IsRectPolar (G * orthDiag Q (fun i => s i ^ (-(twoEigOpt b s_H s_L δ)))) P_star S_star) :
    let B₀ := G * orthDiag Q (fun i => s i ^ (-b) / (s i + δ))
    frobInner B₀ P_a ≤ frobInner B₀ P_star

theorem two_eigenvalue_bounds_and_mono_N {b s_H s_L σ_w σ_ε : ℝ}
    (hsL : 0 < s_L) (hLH : s_L < s_H) (hσw : 0 < σ_w) (hσε : 0 < σ_ε) :
    let δ : ℕ → ℝ := fun N => σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    (∀ N : ℕ, 0 < N →
      b + shrink s_L (δ N) < twoEigOpt b s_H s_L (δ N) ∧
      twoEigOpt b s_H s_L (δ N) < b + shrink s_H (δ N) ∧
      b + shrink s_H (δ N) < b + 1) ∧
    (∀ N₁ N₂ : ℕ, 0 < N₁ → N₁ < N₂ →
      twoEigOpt b s_H s_L (δ N₁) < twoEigOpt b s_H s_L (δ N₂)) ∧
    Tendsto (fun N : ℕ => twoEigOpt b s_H s_L (δ N)) atTop (nhds (b + 1))

theorem exponent_localization_of_const_g {f : ℝ → ℝ} {c₀ g₀ h b pMin pMax aStar : ℝ}
    (hh : 0 < h)
    (hinc : StrictMonoOn f (Set.Iic (b + pMin)))
    (hdec : StrictAntiOn f (Set.Ici (b + pMax)))
    (hopt : ∀ a : ℝ, c₀ - h * f aStar + h ^ 2 / 2 * g₀ ≤ c₀ - h * f a + h ^ 2 / 2 * g₀) :
    aStar ∈ Set.Icc (b + pMin) (b + pMax)

theorem wide_same_batch_curvature_cost_hasDerivAt {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (Proj : ℝ → Matrix (Fin n) (Fin n) ℝ) {b a₀ : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ i, 0 < s i) (hb : 0 < b)
    (hP_symm : (Proj a₀)ᵀ = Proj a₀) (hP_idem : Proj a₀ * Proj a₀ = Proj a₀)
    (hP_deriv : HasMatDerivAt Proj
      (-(Proj a₀ * orthDiag Q (fun i => Real.log (s i)) * (1 - Proj a₀) +
        (1 - Proj a₀) * orthDiag Q (fun i => Real.log (s i)) * Proj a₀)) a₀) :
    let M := orthDiag Q (fun i => s i ^ (-2 * b))
    let g' := -∑ i : Fin n, ∑ j : Fin n,
      (s i ^ (-2 * b) - s j ^ (-2 * b)) * (Real.log (s i) - Real.log (s j)) *
        (Qᵀ * Proj a₀ * Q) i j ^ 2
    HasDerivAt (fun a => (M * Proj a).trace) g' a₀ ∧
    0 ≤ g' ∧
    ((∃ i j, s i ≠ s j ∧ (Qᵀ * Proj a₀ * Q) i j ≠ 0) → 0 < g')

theorem wide_strict_downward_correction_fixed_h {f g : ℝ → ℝ} {c₀ h aRef df dg aStar : ℝ}
    (hh : 0 < h)
    (hf_deriv : HasDerivAt f df aRef) (hg_deriv : HasDerivAt g dg aRef)
    (hdf : df ≤ 0) (hdg : 0 < dg)
    (hf_anti : AntitoneOn f (Set.Ici aRef))
    (hg_mono : MonotoneOn g (Set.Ici aRef))
    (hopt : ∀ a : ℝ, c₀ - h * f aStar + h ^ 2 / 2 * g aStar ≤ c₀ - h * f a + h ^ 2 / 2 * g a) :
    aStar < aRef

theorem wide_strict_downward_correction_lr_opt {f g : ℝ → ℝ} {c₀ aRef df dg aStar : ℝ}
    (hf_pos : ∀ a, 0 < f a) (hg_pos : ∀ a, 0 < g a)
    (hf_deriv : HasDerivAt f df aRef) (hg_deriv : HasDerivAt g dg aRef)
    (hdf : df ≤ 0) (hdg : 0 < dg)
    (hf_anti : AntitoneOn f (Set.Ici aRef))
    (hg_mono : MonotoneOn g (Set.Ici aRef))
    (hopt : ∀ a : ℝ, c₀ - (1 / 2 : ℝ) * (f aStar ^ 2 / g aStar) ≤
      c₀ - (1 / 2 : ℝ) * (f a ^ 2 / g a)) :
    aStar < aRef

theorem m39_same_batch_wide_1x2_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 * Real.sqrt 2, Real.sqrt 2]
    let μ := stdGaussMeasure (1 * 2 + 1 * 2)
    let K := (sampleCov X + (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹
    let G := sameBatchG (m := 1) X 1 1
    let Rmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), 1]
    let R_exp : ℝ → ℝ → ℝ := fun h a =>
      ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE 1 z - h • (witnessP1x2 a (fun i j => G z i j) * Rmat)) ^ 2 ∂μ
    let f_exp : ℝ → ℝ := fun a => ∫ z, witnessF1x2 (G z 0 0) (G z 0 1) a ∂μ
    let g_exp : ℝ → ℝ := fun a => ∫ z, witnessG1x2 (G z 0 0) (G z 0 1) a ∂μ
    sampleCov X = Matrix.diagonal ![4, 1] ∧
    (∀ j : Fin 2, μ[fun z => gaussE 1 z 0 j | matComap G] =ᵐ[μ] fun z => (G z * K) 0 j) ∧
    (∫ z, (gaussE 1 z - G z * K) 0 0 * (gaussE 1 z - G z * K) 0 0 ∂μ = 1 / 9 ∧
     ∫ z, (gaussE 1 z - G z * K) 0 1 * (gaussE 1 z - G z * K) 0 1 ∂μ = 1 / 3) ∧
    (twoEigOpt (1 / 2) 4 1 (1 / 2) = 1 / 2 + Real.log 3 / Real.log 4 ∧
     7 / 6 < twoEigOpt (1 / 2) 4 1 (1 / 2) ∧
     twoEigOpt (1 / 2) 4 1 (1 / 2) < twoEigOpt (1 / 2) 4 1 (1 / 4) ∧
     twoEigOpt (1 / 2) 4 1 (1 / 4) < 25 / 18 ∧
     (25 / 18 : ℝ) < 3 / 2 ∧
     Tendsto (fun N : ℕ => twoEigOpt (1 / 2) 4 1 (1 / (N : ℝ))) atTop (nhds (3 / 2))) ∧
    (∀ h a, R_exp h a = 1 - h * f_exp a + h ^ 2 / 2 * g_exp a) ∧
    (∀ h > 0, ∀ aStar, (∀ a, R_exp h aStar ≤ R_exp h a) → aStar < twoEigOpt (1 / 2) 4 1 (1 / 2)) ∧
    (∀ aStar, (∀ a, 1 - (1 / 2 : ℝ) * (f_exp aStar ^ 2 / g_exp aStar) ≤
        1 - (1 / 2 : ℝ) * (f_exp a ^ 2 / g_exp a)) → aStar < twoEigOpt (1 / 2) 4 1 (1 / 2))

```

### `A45` — A45 (`A-ATTN-TRUE-PL` | `A43 × A39 × C04 × O07 × O45`): — Aggregate Token-Frame Conditioning & Finite-Step Asymmetric Polar Training — With True End-to-End Backpropagated Gradients
*File*: `TheoryLab/NNSubRiemannian/A45AttnTruePLAsymPolar.lean` (2281 lines | 6 theorems, 32 lemmas, 11 defs)

**Definitions**: `tokInner`, `attnFeat`, `featM`, `featK`, `deltaFromTopR`, `deltaAtR`, `AggFrameCond`, `kantRho`, `progQ`, `radiusStar`, `AsymPolarStepSpec`

```lean
theorem attnFeat_frob_lip {T d : ℕ} {ε : ℝ} (hT : 0 < T) (hd : 0 < d) (hε : 0 < ε)
    (B : Matrix (Fin d) (Fin d) ℝ) (X X' : Fin T → Euc d) :
    Real.sqrt (tokNormSq (fun i => attnFeat ε B X i - attnFeat ε B X' i)) ≤
      featK d T ε (frobNorm B) * Real.sqrt (tokNormSq (fun i => X i - X' i))

theorem hasDerivAt_preNormAttn_inner_W_line {T d L : ℕ} {ε : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (B W ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (X₀ r : Fin T → Euc d) (s : ℝ) :
    let Ws : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => W ℓ + s • ΔW ℓ
    HasDerivAt
      (fun τ => tokInner r (preNormAttnState ε (1 / (L : ℝ)) B (fun ℓ => W ℓ + τ • ΔW ℓ) X₀ L))
      (∑ ℓ : Fin L,
        frobInner (layerGradW (L

theorem preNorm_attn_aggFrame_true_pl {T d L : ℕ} {ε M_B r l u σ : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B)
    (hframe : AggFrameCond ε B X₀ σ)
    (hW : ∀ ℓ, SpecLe (W ℓ) (radiusStar d T ε M_B r l u σ)) :
    (σ ^ 2 / (2 * (L : ℝ))) * preNormAttnLoss ε B W X₀ YStar ≤
      ∑ ℓ : Fin L, frobNorm (exactGradW ε B W X₀ YStar ℓ) ^ 2

theorem asymPolar_one_step_progress {T d L : ℕ} {ε M_B r l u σ h : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u) (hh0 : 0 < h)
    (B W W' : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B)
    (hframe : AggFrameCond ε B X₀ σ)
    (hW : ∀ ℓ, SpecLe (W ℓ) (radiusStar d T ε M_B r l u σ))
    (hW' : ∀ ℓ, SpecLe (W' ℓ) (radiusStar d T ε M_B r l u σ))
    (hstep : AsymPolarStepSpec ε B X₀ YStar r l u h W W')
    (he_gt : 4 * h * featM d T ^ 2 / progQ d T r l u σ <
      Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i))) :
    Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W' X₀ L i - YStar i)) ≤
      Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i)) -
        h * progQ d T r l u σ / 2

theorem preNorm_attn_aggFrame_asymPolar_hitting {T d L : ℕ} {ε M_B r l u σ h : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u) (hh0 : 0 < h)
    (B : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (W : ℕ → Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B)
    (hframe : AggFrameCond ε B X₀ σ)
    (hW0 : ∀ ℓ, W 0 ℓ = 0)
    (hstep : ∀ t, Nonempty (AsymPolarStepSpec ε B X₀ YStar r l u h (W t) (W (t + 1))))
    (he0_pos : 0 < Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)))
    (he0_le : Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) ≤
      progQ d T r l u σ * radiusStar d T ε M_B r l u σ / 4)
    (hh_lt : h < progQ d T r l u σ * Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) /
      (4 * featM d T ^ 2)) :
    let e : ℕ → ℝ := fun t =>
      Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B (W t) X₀ L i - YStar i))
    let τ_bound := ⌈2 * e 0 / (h * progQ d T r l u σ)⌉₊
    ∃ τ ≤ τ_bound,
      e τ ≤ 4 * h * featM d T ^ 2 / progQ d T r l u σ ∧
      (∀ t < τ, 4 * h * featM d T ^ 2 / progQ d T r l u σ < e t ∧
        e (t + 1) ≤ e t - h * progQ d T r l u σ / 2) ∧
      (∀ t ≤ τ, ∀ ℓ, SpecLe (W t ℓ) (radiusStar d T ε M_B r l u σ))

theorem a45_t_gt_d_complementary_attn_witness :
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun ℓ => if ℓ = 0 then 0 else 1
    let X₀ : Fin 2 → Euc 1 := fun i =>
      (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => if i = 0 then 1 else 2)
    (1 < 2) ∧
    (∀ ℓ : Fin 2, ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ∑ i : Fin 2, v i • attnFeat 1 (B ℓ) X₀ i = 0) ∧
    ∃ σ > 0, AggFrameCond 1 B X₀ σ ∧
      ∃ (YStar : Fin 2 → Euc 1) (h : ℝ) (W : ℕ → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
        0 < h ∧
        W 0 = 0 ∧
        (∀ t, Nonempty (AsymPolarStepSpec 1 B X₀ YStar 1 (1 / 2) (1 / 2) h (W t) (W (t + 1)))) ∧
        (∀ t, (∀ ℓ, SpecLe (W t ℓ) (radiusStar 1 2 1 1 1 (1 / 2) (1 / 2) σ)) →
          (σ ^ 2 / 4) * preNormAttnLoss 1 B (W t) X₀ YStar ≤
            ∑ ℓ : Fin 2, frobNorm (exactGradW 1 B (W t) X₀ YStar ℓ) ^ 2) ∧
        ∃ τ ≤ ⌈2 * Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) /
            (h * progQ 1 2 1 (1 / 2) (1 / 2) σ)⌉₊,
          Real.sqrt (tokNormSq (fun i => preNormAttnState 1 (1 / 2) B (W τ) X₀ 2 i - YStar i)) ≤
            4 * h * featM 1 2 ^ 2 / progQ 1 2 1 (1 / 2) (1 / 2) σ ∧
          (∀ t ≤ τ, ∀ ℓ, SpecLe (W t ℓ) (radiusStar 1 2 1 1 1 (1 / 2) (1 / 2) σ))

```
