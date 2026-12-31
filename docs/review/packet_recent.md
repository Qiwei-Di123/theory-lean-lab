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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `5752dc9`, committed `2026-12-31 17:57:33 +0000`)
- **Generated**: `2026-12-31 18:11 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 314 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `314` Lean files (`328,051` lines), **`2219`** public `theorem` declarations, **`1610`** public `lemma` declarations, **`1`** audited real paper(s) (`9` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=45 (Architecture) | `O`=53 (Optimizers) | `D`=48 (Dynamics & Generalization) | `M`=42 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `D45` — D45 Stage 2 (`D-5` | `D43 × D45 Stage 1`): — Autonomous End-to-End 3-Phase Grokking Closure on the Full `(N + 2)`-Parameter — Softmax-Attention vs. Lookup-Memorizer System
*File*: `TheoryLab/NNSubRiemannian/D45AttnGrokFullGrokking.lean` (3492 lines | 3 theorems, 15 lemmas, 9 defs)

**Definitions**: `grokCe`, `grokPtgt`, `grokBtgt`, `grokD`, `grokEst`, `grokEhi`, `InP1Inv`, `InP2Inv`, `InP3Inv`

```lean
theorem phase1_exit {N : ℕ} (hN : 65536 ≤ N) {η lam : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam)
    (hlam : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤ 1 / 100) :
    ∃ t₁ : ℕ, (t₁ : ℝ) ≤ 6 * (N : ℝ) / η + 1 ∧
      let s₁ := (attnGrokRedStep N N η lam)^[t₁] (0, 0, 0)
      (3 / 4 : ℝ) ≤ s₁.2.2 ∧ s₁.2.2 ≤ 13 / 16 ∧
      (1 / 8 : ℝ) ≤ s₁.1 ∧ s₁.1 ≤ 5 / 8 ∧
      0 ≤ s₁.2.1 ∧ s₁.2.1 ≤ 1 ∧
      s₁.1 ≤ s₁.2.1 ^ 2 ∧ s₁.2.1 ^ 2 ≤ 3 * s₁.1 + 1 ∧
      (1 / 8 : ℝ) ≤ 1 - s₁.2.1 * attnProb N s₁.1 - s₁.2.2 ∧
      grokCe N * grokEst N lam s₁.1 (attnProb N s₁.1) s₁.2.1 ≤
        1 - s₁.2.1 * attnProb N s₁.1 - s₁.2.2 ∧
      redTrainLoss N s₁ ≤ 1 / 32

theorem attnGrokFull_autonomous_three_phase_grokking {N : ℕ} (hN : 65536 ≤ N) {η lam : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam)
    (hlam : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 ≤ 1 / 100000) :
    ∃ t₁ t₂ t₃ t₄ : ℕ,
      t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ t₃ ≤ t₄ ∧
      (t₁ : ℝ) ≤ 6 * (N : ℝ) / η + 1 ∧
      ((t₂ - t₁ : ℕ) : ℝ) ≤ 320 * (7 + Real.log (N : ℝ)) / (η * lam) + 2 ∧
      ((t₃ - t₂ : ℕ) : ℝ) ≤
        4 * Real.log (N : ℝ) / η *
          Real.log (1 / (lam * Real.log (N : ℝ) * (2 + Real.log (N : ℝ)))) + 1 ∧
      ((t₄ - t₃ : ℕ) : ℝ) ≤ 6 / (η * lam) + 1 ∧
      let f₁ := (attnGrokFullStep N N η lam)^[t₁] (0, 0, fun _ => 0)
      let f₄ := (attnGrokFullStep N N η lam)^[t₄] (0, 0, fun _ => 0)
      redTrainLoss N ((attnGrokRedStep N N η lam)^[t₁] (0, 0, 0)) ≤ 1 / 32 ∧
      (3 / 4 : ℝ) ≤ f₁.2.2 ⟨0, by omega⟩ ∧
      (∀ k : ℕ, (k : ℝ) * η * lam ≤ 1 / 4 →
        let fk := (attnGrokFullStep N N η lam)^[t₁ + k] (0, 0, fun _ => 0)
        (1 / 8 : ℝ) < attnGrokTestLoss N fk.1 fk.2.1) ∧
      attnGrokTestLoss N f₄.1 f₄.2.1 ≤ 1 / 50

theorem d45_full_grokking_witness :
    ∃ t₁ t₄ : ℕ, t₁ ≤ 1572865 ∧ t₁ ≤ t₄ ∧
      redTrainLoss 65536
        ((attnGrokRedStep 65536 65536 (1 / 4) (1 / 200000000000000))^[t₁] (0, 0, 0)) ≤ 1 / 32 ∧
      (∀ k : ℕ, k ≤ 200000000000000 →
        let fk := (attnGrokFullStep 65536 65536 (1 / 4) (1 / 200000000000000))^[t₁ + k] (0, 0, fun _ => 0)
        (1 / 8 : ℝ) < attnGrokTestLoss 65536 fk.1 fk.2.1) ∧
      let f₄ := (attnGrokFullStep 65536 65536 (1 / 4) (1 / 200000000000000))^[t₄] (0, 0, fun _ => 0)
      attnGrokTestLoss 65536 f₄.1 f₄.2.1 ≤ 1 / 50

```

### `M37` — M37 Full-Target Generalization (`M37WidePolarGeneralTarget.lean` | Reuses Immutable ID `M37`): — General `1 ≤ m < n` Wide-Matrix & `1 ≤ n ≤ m` Tall/Square-Matrix — `stdGaussMeasure
*File*: `TheoryLab/NNSubRiemannian/M37WidePolarGeneralTarget.lean` (1571 lines | 4 theorems, 14 lemmas, 9 defs)

**Definitions**: `scaleMat`, `widePolarOp`, `wideProjOp`, `fIndepWide`, `gIndepWide`, `gDerivWide`, `tallPolarOp`, `fIndepTall`, `gIndepTall`

```lean
theorem fIndepWide_pos_and_kantorovich_zero_deriv {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b : ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j) :
    0 < fIndepWide (m

theorem gIndepWide_hasDerivAt_neg_and_strictAnti {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b : ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    (hnonscalar : ∃ i₀ j₀ : Fin n, c i₀ ≠ c j₀) (hb : b < 1 / 2) :
    (∀ a : ℝ, 0 < gIndepWide (m

theorem m37_wide_gaussian_full_target {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b : ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    (hnonscalar : ∃ i₀ j₀ : Fin n, c i₀ ≠ c j₀) (hb : b < 1 / 2) :
    let μ := stdGaussMeasure (m * n + m * n)
    let Rmat := scaleMat Q c (1 / 2 - b)
    let f := fIndepWide (m := m) Q c b
    let g := gIndepWide (m := m) Q c b
    (∀ B > 0, ∀ τ : ℝ, ∀ i : Fin m, ∀ j : Fin n,
      μ[fun z => gaussX z i j | matComap (noisyGrad (m

theorem m37_tall_square_gaussian_full_target {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b : ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    (hnonscalar : ∃ i₀ j₀ : Fin n, c i₀ ≠ c j₀) :
    let μ := stdGaussMeasure (m * n + m * n)
    let Rmat := scaleMat Q c (1 / 2 - b)
    let f := fIndepTall (m := m) Q c b
    let g := gIndepTall (m := m) Q c b
    (∀ B > 0, ∀ τ : ℝ, ∀ i : Fin m, ∀ j : Fin n,
      μ[fun z => gaussX z i j | matComap (noisyGrad (m

```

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
