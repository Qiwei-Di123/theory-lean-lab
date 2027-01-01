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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `8fb5d9b`, committed `2027-01-01 03:41:53 +0000`)
- **Generated**: `2027-01-01 03:47 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 326 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `326` Lean files (`345,800` lines), **`2356`** public `theorem` declarations, **`1720`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=48 (Architecture) | `O`=56 (Optimizers) | `D`=51 (Dynamics & Generalization) | `M`=45 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `D49` — D49 (`D-4` | `D47 × D48`): — Random-Design Gaussian Label-Noise Cross-Term Concentration, — End-to-End Noisy Ridge Regression Excess Risk & Exact Minimax `p / n` Variance
*File*: `TheoryLab/NNSubRiemannian/D49RandomDesignRidgeNoise.lean` (1051 lines | 6 theorems, 1 lemmas, 0 defs)

```lean
theorem stdGaussMeasure_chiSq_subset_upper_tail {n p : ℕ} (S : Finset (Fin n))
    (hcard : S.card ≤ p) {s : ℝ} (hs : 0 ≤ s) :
    stdGaussMeasure n {z : Fin n → ℝ |
      (p : ℝ) + 2 * Real.sqrt ((p : ℝ) * s) + 2 * s ≤ ∑ i ∈ S, z i ^ 2} ≤
      ENNReal.ofReal (Real.exp (-s))

theorem fixed_design_noise_tail {n p : ℕ} (hn : 1 ≤ n) (_hp : 1 ≤ p)
    (X : Matrix (Fin n) (Fin p) ℝ) {M s : ℝ} (hM : 0 ≤ M)
    (hOp : OpNormLe (sampleCov n p X) M) (hs : 0 ≤ s) :
    stdGaussMeasure n {ε : Fin n → ℝ |
      Real.sqrt (M * ((p : ℝ) + 2 * Real.sqrt ((p : ℝ) * s) + 2 * s) / (n : ℝ)) <
        euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)} ≤ ENNReal.ofReal (Real.exp (-s))

theorem ridge_random_noise_decomp {n p : ℕ}
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hPSD : IsMatrixPSD Sig)
    (X : Matrix (Fin n) (Fin p) ℝ)
    {L L_Δ lam σ : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hLΔ : 0 ≤ L_Δ)
    (hDiff : OpNormLe (sampleCov n p X - Sig) L_Δ) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (βStar βPop βHat : Fin p → ℝ) (ε : Fin n → ℝ)
    (hPop : (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar)
    (hHat : (sampleCov n p X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
      (n : ℝ)⁻¹ • Xᵀ.mulVec (X.mulVec βStar + σ • ε)) :
    euclNorm (βStar - βPop) ≤ euclNorm βStar ∧
    euclNorm (βHat - βPop) ≤
      lam⁻¹ * (L_Δ * euclNorm (βStar - βPop) + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)) ∧
    0 ≤ dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ∧
    dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ≤
      L * (lam⁻¹ * (L_Δ * euclNorm βStar + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε))) ^ 2

theorem random_design_ridge_full_hp {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lam σ sX sε : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hsX : 0 ≤ sX) (hsε : 0 ≤ sε) (βStar : Fin p → ℝ) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (p : ℝ) * Real.log 9 + sX
      let εX : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
      let ηX : ℝ := L * εX
      let δEps : ℝ := Real.sqrt (L * (1 + εX) * ((p : ℝ) + 2 * Real.sqrt ((p : ℝ) * sε) + 2 * sε) / (n : ℝ))
      let Xof : (Fin (n * p) → ℝ) → Matrix (Fin n) (Fin p) ℝ := fun z => matOfVec n p z * B
      let μ := (stdGaussMeasure (n * p)).prod (stdGaussMeasure n)
      ENNReal.ofReal (1 - 2 * Real.exp (-sX) - Real.exp (-sε)) ≤
        μ {pair : (Fin (n * p) → ℝ) × (Fin n → ℝ) |
          OpNormLe (sampleCov n p (Xof pair.1) - Sig) ηX ∧
          euclNorm ((n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2) ≤ δEps ∧
          (∃! βPop : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar) ∧
          (∃! βHat : Fin p → ℝ,
            (sampleCov n p (Xof pair.1) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
              (n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec βStar + σ • pair.2)) ∧
          (∀ βPop βHat : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar →
            (sampleCov n p (Xof pair.1) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
              (n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec βStar + σ • pair.2) →
            euclNorm (βHat - βPop) ≤ lam⁻¹ * (ηX * euclNorm βStar + σ * δEps) ∧
            0 ≤ dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ∧
            dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ≤
              L * (lam⁻¹ * (ηX * euclNorm βStar + σ * δEps)) ^ 2)}

theorem isotropic_cross_term_variance_exact {n p : ℕ} (hn : 1 ≤ n) (_hp : 1 ≤ p) :
    ∫ pair : (Fin (n * p) → ℝ) × (Fin n → ℝ),
      euclNormSq ((n : ℝ)⁻¹ • (matOfVec n p pair.1)ᵀ.mulVec pair.2)
      ∂((stdGaussMeasure (n * p)).prod (stdGaussMeasure n)) = (p : ℝ) / (n : ℝ)

theorem d49_random_design_ridge_witness :
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    (∫ pair : (Fin (1000 * 2) → ℝ) × (Fin 1000 → ℝ),
      euclNormSq ((1000 : ℝ)⁻¹ • (matOfVec 1000 2 pair.1)ᵀ.mulVec pair.2)
      ∂((stdGaussMeasure (1000 * 2)).prod (stdGaussMeasure 1000)) = 1 / 500) ∧
    (∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm ∧ B * B = Sig ∧
      let Xof : (Fin (1000 * 2) → ℝ) → Matrix (Fin 1000) (Fin 2) ℝ := fun z => matOfVec 1000 2 z * B
      ENNReal.ofReal (1 - 3 * Real.exp (-2)) ≤
        ((stdGaussMeasure (1000 * 2)).prod (stdGaussMeasure 1000)) {pair |
          euclNorm ((1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2) ≤ 1 / 4 ∧
          (∃! βPop : Fin 2 → ℝ,
            (Sig + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βPop = Sig.mulVec ![1, 0]) ∧
          (∃! βHat : Fin 2 → ℝ,
            (sampleCov 1000 2 (Xof pair.1) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βHat =
              (1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec ![1, 0] + (1 : ℝ) • pair.2)) ∧
          (∀ βPop βHat : Fin 2 → ℝ,
            (Sig + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βPop = Sig.mulVec ![1, 0] →
            (sampleCov 1000 2 (Xof pair.1) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βHat =
              (1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec ![1, 0] + (1 : ℝ) • pair.2) →
            euclNorm (βHat - βPop) ≤ 9 / 4)})

```

### `M41` — M41 (`M-1` | `D48 × M39-R`): — Random-Batch Gaussian Wishart Polar Shrinkage Concentration, — Unconditional High-Probability Exponent Localization & `O(1/N)` Asymptotic Law
*File*: `TheoryLab/NNSubRiemannian/M41RandomWishartPolarShrinkage.lean` (542 lines | 6 theorems, 1 lemmas, 0 defs)

```lean
theorem pairShrinkSlope_mvt_bounds {s₁ s₂ δ : ℝ}
    (hs₁ : 0 < s₁) (h12 : s₁ < s₂) (hδ : 0 < δ) :
    s₁ / (s₁ + δ) < pairShrinkSlope s₁ s₂ δ ∧
    pairShrinkSlope s₁ s₂ δ < s₂ / (s₂ + δ)

theorem pMin_pMax_in_band {n : ℕ} {s : Fin n → ℝ} {δ sLo sHi : ℝ}
    (hsLo : 0 < sLo) (hδ : 0 < δ) (hns : ∃ i j : Fin n, s i < s j)
    (hband : ∀ j : Fin n, sLo ≤ s j ∧ s j ≤ sHi) :
    sLo / (sLo + δ) < pMinEig s δ hns ∧
    pMaxEig s δ hns < sHi / (sHi + δ)

theorem eigs_in_band_and_nonscalar_of_opNorm {n : ℕ}
    {S Sig Q : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    {lamMin lamMax η : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hS : S = orthDiag Q s)
    (hOp : OpNormLe (S - Sig) η)
    (hRay : ∀ v : Fin n → ℝ, euclNormSq v = 1 →
      lamMin ≤ dotProduct v (Sig.mulVec v) ∧ dotProduct v (Sig.mulVec v) ≤ lamMax)
    (uMin uMax : Fin n → ℝ) (huMin : euclNormSq uMin = 1) (huMax : euclNormSq uMax = 1)
    (hAtMin : dotProduct uMin (Sig.mulVec uMin) = lamMin)
    (hAtMax : dotProduct uMax (Sig.mulVec uMax) = lamMax)
    (hη_pos : η < lamMin) (hη_gap : 2 * η < lamMax - lamMin) :
    (∀ j : Fin n, 0 < s j ∧ lamMin - η ≤ s j ∧ s j ≤ lamMax + η) ∧
    (∃ i j : Fin n, s i < s j)

theorem m41_random_wishart_tall_polar_hp {m n N : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hN : 1 ≤ N)
    {Sig : Matrix (Fin n) (Fin n) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lamMin lamMax s σ_w σ_ε : ℝ}
    (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hs : 0 ≤ s)
    (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (hRay : ∀ v : Fin n → ℝ, euclNormSq v = 1 →
      lamMin ≤ dotProduct v (Sig.mulVec v) ∧ dotProduct v (Sig.mulVec v) ≤ lamMax)
    (uMin uMax : Fin n → ℝ) (huMin : euclNormSq uMin = 1) (huMax : euclNormSq uMax = 1)
    (hAtMin : dotProduct uMin (Sig.mulVec uMin) = lamMin)
    (hAtMax : dotProduct uMax (Sig.mulVec uMax) = lamMax)
    (hsmall :
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      L * ε < lamMin ∧ 2 * (L * ε) < lamMax - lamMin)
    (b : ℝ) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      let η : ℝ := L * ε
      let δ : ℝ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
      let Xof : (Fin (N * n) → ℝ) → Matrix (Fin n) (Fin N) ℝ := fun z => (matOfVec N n z * B)ᵀ
      let Good : Set (Fin (N * n) → ℝ) := {z |
        ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (ev : Fin n → ℝ),
          Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
          (∀ j, 0 < ev j ∧ lamMin - η ≤ ev j ∧ ev j ≤ lamMax + η) ∧
          (∃ i j, ev i < ev j) ∧
          M39SampleBatchPolar.sampleCov (Xof z) = orthDiag Q ev ∧
          (∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
            (∀ a : ℝ,
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (tallPolarOp Q ev (aStar + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N)) ≤
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (tallPolarOp Q ev (a + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N))) →
            b + (lamMin - η) / (lamMin - η + δ) < aStar ∧
            aStar < b + (lamMax + η) / (lamMax + η + δ))}
      stdGaussMeasure (N * n) Goodᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s))

theorem m41_random_wishart_wide_polar_hp {m n N : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) (hN : 1 ≤ N)
    {Sig : Matrix (Fin n) (Fin n) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lamMin lamMax s σ_w σ_ε : ℝ}
    (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hs : 0 ≤ s)
    (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (hRay : ∀ v : Fin n → ℝ, euclNormSq v = 1 →
      lamMin ≤ dotProduct v (Sig.mulVec v) ∧ dotProduct v (Sig.mulVec v) ≤ lamMax)
    (uMin uMax : Fin n → ℝ) (huMin : euclNormSq uMin = 1) (huMax : euclNormSq uMax = 1)
    (hAtMin : dotProduct uMin (Sig.mulVec uMin) = lamMin)
    (hAtMax : dotProduct uMax (Sig.mulVec uMax) = lamMax)
    (hsmall :
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      L * ε < lamMin ∧ 2 * (L * ε) < lamMax - lamMin)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      let η : ℝ := L * ε
      let δ : ℝ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
      let Xof : (Fin (N * n) → ℝ) → Matrix (Fin n) (Fin N) ℝ := fun z => (matOfVec N n z * B)ᵀ
      let Good : Set (Fin (N * n) → ℝ) := {z |
        ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (ev : Fin n → ℝ),
          Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
          (∀ j, 0 < ev j ∧ lamMin - η ≤ ev j ∧ ev j ≤ lamMax + η) ∧
          (∃ i j, ev i < ev j) ∧
          M39SampleBatchPolar.sampleCov (Xof z) = orthDiag Q ev ∧
          (b = 0 → ∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
            (∀ a : ℝ,
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (widePolarOp Q ev (aStar + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N)) ≤
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (widePolarOp Q ev (a + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N))) →
            (lamMin - η) / (lamMin - η + δ) < aStar ∧
            aStar < (lamMax + η) / (lamMax + η + δ)) ∧
          (0 < b →
            (∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
              (∀ a : ℝ,
                ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                  h • (widePolarOp Q ev (aStar + 1 / 2)
                    (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                    orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N)) ≤
                ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                  h • (widePolarOp Q ev (a + 1 / 2)
                    (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                    orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N))) →
              aStar < b + (lamMax + η) / (lamMax + η + δ)) ∧
            (∀ aStar : ℝ,
              (∀ a : ℝ,
                (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) -
                  (1 / 2 : ℝ) * (sameBatchFWide (m

theorem m41_random_wishart_polar_witness :
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let x : ℝ := 2 * Real.log 9 + 2
    let ε : ℝ := 2 * (2 * Real.sqrt (x / 70000) + 2 * x / 70000)
    let η : ℝ := 4 * ε
    η < 1 / 2 ∧
    (∀ (s₁ s₂ : ℝ), 1 / 2 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 2 →
      (35000 / 35001 : ℝ) < pairShrinkSlope s₁ s₂ (1 / 70000) ∧
      pairShrinkSlope s₁ s₂ (1 / 70000) < 1) ∧
    (∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm ∧ B * B = Sig ∧
      let Xof : (Fin (70000 * 2) → ℝ) → Matrix (Fin 2) (Fin 70000) ℝ :=
        fun z => (matOfVec 70000 2 z * B)ᵀ
      stdGaussMeasure (70000 * 2) {z |
        ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (ev : Fin 2 → ℝ),
          Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
          (∀ j, 0 < ev j ∧ 1 - η ≤ ev j ∧ ev j ≤ 4 + η) ∧
          (∃ i j, ev i < ev j) ∧
          M39SampleBatchPolar.sampleCov (Xof z) = orthDiag Q ev ∧
          (∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
            (∀ a : ℝ,
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE (m

```

### `O52` — O52 (`O-2` | `O03 × O39 × O43`): — General Non-Cyclic `O(d)` Rotating-Eigenspace EoS Bounds, — Unconditional `z > 0` Super-EoS Self-Stabilization (`u = η S - 2 - 2 η² z r`), — and 
*File*: `TheoryLab/NNSubRiemannian/O52GeneralRotAndBilinearEoS.lean` (1207 lines | 12 theorems, 1 lemmas, 3 defs)

**Definitions**: `genMonoMat`, `denseSO3`, `bilinearEoSU`

```lean
theorem general_rot_eos_sufficient_of_max_lt_one {d : ℕ} {η ρ : ℝ} {lam : Fin d → ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hlam : ∀ i, |1 - η * lam i| ≤ ρ) :
    let M := genMonoMat η lam R
    (∀ k x₀, dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀) ≤
      ρ ^ (2 * k) * dotProduct x₀ x₀) ∧
    (∀ x₀, Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀))
      atTop (nhds 0))

theorem general_rot_eos_geom_mean_necessary {d : ℕ} (hd : 1 ≤ d) {η : ℝ} {lam : Fin d → ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) :
    let M := genMonoMat η lam R
    let μ := ∏ i : Fin d, |1 - η * lam i|
    (1 ≤ μ → ¬ (∀ x₀, Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀))
      atTop (nhds 0))) ∧
    (1 < μ → ∀ B : ℝ, 0 ≤ B → ∃ k : ℕ, ∃ i j : Fin d, B < |(M ^ k) i j|)

theorem frob_pow_lt_one_implies_tendsto_zero {d m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin d) (Fin d) ℝ)
    (hfrob : ∑ i : Fin d, ∑ j : Fin d, (M ^ m) i j ^ 2 < 1) (x₀ : Fin d → ℝ) :
    Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀)) atTop (nhds 0)

theorem blockDiag_rot_eos_iff {m : ℕ} (ω : Fin m → ℝ) (η : ℝ) (lam1 lam2 : Fin m → ℝ) :
    (∀ x₀ : Fin m → (Fin 2 → ℝ), ∀ j : Fin m,
      Tendsto (fun k => dotProduct (((monoMat (ω j) η (lam1 j) (lam2 j)) ^ k).mulVec (x₀ j))
        (((monoMat (ω j) η (lam1 j) (lam2 j)) ^ k).mulVec (x₀ j))) atTop (nhds 0)) ↔
    (∀ j : Fin m,
      |(1 - η * lam1 j) * (1 - η * lam2 j)| < 1 ∧
      |((1 - η * lam1 j) + (1 - η * lam2 j)) * Real.cos (ω j)| <
        1 + (1 - η * lam1 j) * (1 - η * lam2 j))

theorem noncyclic_so3_super_eos_witness :
    (∀ i j : Fin 3, denseSO3 i j ≠ 0) ∧
    (∀ i : Fin 3, 0 < (![(5 / 2 : ℝ), 3 / 4, 3 / 4] : Fin 3 → ℝ) i) ∧
    (∀ x₀ : Fin 3 → ℝ,
      Tendsto (fun k => dotProduct (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)
        (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)) atTop (nhds 0))

theorem noncyclic_geom_mean_not_sufficient_witness :
    let R : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]]
    let lam : Fin 3 → ℝ := ![5 / 2, 3 / 4, 3 / 4]
    let M := genMonoMat 1 lam R
    Rᵀ * R = 1 ∧ Matrix.det R = 1 ∧
    (∏ i : Fin 3, |1 - 1 * lam i|) = 3 / 32 ∧
    (∀ k : ℕ, dotProduct ((M ^ k).mulVec ![1, 0, 0]) ((M ^ k).mulVec ![1, 0, 0]) = (9 / 4 : ℝ) ^ k) ∧
    Tendsto (fun k => dotProduct ((M ^ k).mulVec ![1, 0, 0]) ((M ^ k).mulVec ![1, 0, 0]))
      atTop atTop

theorem bilinearVec_eos_u_exact_step {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) :
    let (a', b') := bilinearVecStep η z (a, b)
    let r := bilinearRes z a b
    let u := bilinearEoSU η z a b
    bilinearEoSU η z a' b' =
      (1 + 2 * η ^ 2 * z * r + η ^ 2 * r ^ 2) * u - 2 * (1 - η ^ 2 * z ^ 2) * (η ^ 2 * r ^ 2) ∧
    η * bilinearRes z a' b' = -(η * r) * (1 + u + η ^ 2 * z * r - η ^ 2 * r ^ 2) ∧
    1 + 2 * η ^ 2 * z * r + η ^ 2 * r ^ 2 = (η * r + η * z) ^ 2 + (1 - η ^ 2 * z ^ 2)

theorem bilinear_nonzero_target_u_nonpos_invariant {d : ℕ} {η z : ℝ}
    (hz_lt : |η * z| < 1) {a₀ b₀ : Fin d → ℝ}
    (hu₀ : bilinearEoSU η z a₀ b₀ ≤ 0) :
    ∀ t : ℕ, bilinearEoSU η z (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2 ≤ 0

theorem bilinear_nonzero_target_unconditional_eos_self_stab {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hηz : η * z ≤ 1 / 2)
    {a₀ b₀ : Fin d → ℝ}
    (hr₀ : |bilinearRes z a₀ b₀| ≤ z)
    (hu₀ : bilinearEoSU η z a₀ b₀ ≤ 0)
    (hS₀ : z ≤ bilinearSharp a₀ b₀) :
    let traj := bilinearVecIter η z a₀ b₀
    let r := fun t => bilinearRes z (traj t).1 (traj t).2
    let S := fun t => bilinearSharp (traj t).1 (traj t).2
    let C := fun t => bilinearImb (traj t).1 (traj t).2
    let P := fun t => bilinearAlpha (traj t).1 (traj t).2 * bilinearBeta (traj t).1 (traj t).2
    (∀ t, bilinearEoSU η z (traj t).1 (traj t).2 ≤ 0 ∧ |r t| ≤ z ∧ z ≤ S t ∧
      P (t + 1) ≤ P t ∧ |C (t + 1)| ≤ |C t|) ∧
    Tendsto r atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    (∃ P_inf : ℝ, 0 ≤ P_inf ∧ Tendsto P atTop (nhds P_inf) ∧
      Tendsto S atTop (nhds (2 * Real.sqrt (P_inf + z ^ 2))) ∧
      2 * Real.sqrt (P_inf + z ^ 2) ≤ 2 / η)

theorem bilinear_super_eos_no_nonzero_conv {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hsuper : 1 < η * z)
    {a₀ b₀ : Fin d → ℝ} :
    let traj := bilinearVecIter η z a₀ b₀
    let r := fun t => bilinearRes z (traj t).1 (traj t).2
    ¬ (Tendsto r atTop (nhds 0) ∧ ∃ T₀ : ℕ, ∀ t ≥ T₀, r t ≠ 0)

theorem bilinear_super_eos_exact_period2_cycle {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hsuper : 1 < η * z) (e : Fin d → ℝ) (he : dotProduct e e = 1) :
    let μ := η * z
    let Δ := Real.sqrt ((μ - 1) * (μ + 3))
    let u₁ := (μ + 1 + Δ) / 2
    let u₂ := (μ + 1 - Δ) / 2
    let a₁ := Real.sqrt (u₁ / η) • e
    let a₂ := Real.sqrt (u₂ / η) • e
    let g := fun u : ℝ => u * (1 + μ - u) ^ 2
    let gd := fun u : ℝ => (1 + μ - u) * (1 + μ - 3 * u)
    0 < u₂ ∧ u₂ < 1 ∧ 1 < u₁ ∧ μ < u₁ ∧ u₁ + u₂ = μ + 1 ∧ u₁ * u₂ = 1 ∧
    bilinearVecStep η z (a₁, a₁) = (a₂, a₂) ∧
    bilinearVecStep η z (a₂, a₂) = (a₁, a₁) ∧
    (∀ k, bilinearVecIter η z a₁ a₁ (2 * k) = (a₁, a₁) ∧
          bilinearVecIter η z a₁ a₁ (2 * k + 1) = (a₂, a₂)) ∧
    g u₁ = u₂ ∧ g u₂ = u₁ ∧
    gd u₁ * gd u₂ = 9 - 2 * (μ + 1) ^ 2 ∧
    (|gd u₁ * gd u₂| < 1 ↔ μ < Real.sqrt 5 - 1) ∧
    (μ < Real.sqrt 5 - 1 → (1 - (u₁ - μ) ^ 2) ^ 2 * (1 - (u₂ - μ) ^ 2) ^ 2 < 1)

theorem o52_general_rot_and_bilinear_eos_witness :
    (∀ x₀ : Fin 3 → ℝ,
      Tendsto (fun k => dotProduct (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)
        (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)) atTop (nhds 0)) ∧
    (∃ (R : Matrix (Fin 3) (Fin 3) ℝ), Rᵀ * R = 1 ∧ Matrix.det R = 1 ∧
      (∏ i : Fin 3, |1 - 1 * (![(5 / 2 : ℝ), 3 / 4, 3 / 4] : Fin 3 → ℝ) i|) = 3 / 32 ∧
      Tendsto (fun k => dotProduct (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] R) ^ k).mulVec ![1, 0, 0])
        (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] R) ^ k).mulVec ![1, 0, 0])) atTop atTop) ∧
    (bilinearSharp ![1, 1] ![1 / 2, 1 / 2] = 5 / 2 ∧
      bilinearImb ![1, 1] ![1 / 2, 1 / 2] = 3 / 2 ∧
      Tendsto (fun t => bilinearRes (1 / 2)
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).1
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).2) atTop (nhds 0) ∧
      ∃ P_inf ≥ 0, Tendsto (fun t => bilinearSharp
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).1
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).2)
        atTop (nhds (2 * Real.sqrt (P_inf + (1 / 2) ^ 2))) ∧
        2 * Real.sqrt (P_inf + (1 / 2) ^ 2) ≤ 2) ∧
    (bilinearVecStep 3 (13 / 36) (![2 / 3, 0], ![2 / 3, 0]) = (![1 / 2, 0], ![1 / 2, 0]) ∧
      bilinearVecStep 3 (13 / 36) (![1 / 2, 0], ![1 / 2, 0]) = (![2 / 3, 0], ![2 / 3, 0]) ∧
      9 - 2 * ((3 : ℝ) * (13 / 36) + 1) ^ 2 = 23 / 72 ∧
      (1 - ((4 / 3 : ℝ) - 13 / 12) ^ 2) ^ 2 * (1 - ((3 / 4 : ℝ) - 13 / 12) ^ 2) ^ 2 = 25 / 36)

```

### `A48` — A48 (`A-4` | `A38 × D-1 × O-2`): — Unpaired SwiGLU Conditional Feature Selection, Norm-vs-Leakage Separation, — Global Gradient-Flow Convergence & Late-Stage Curvature Growth (EoS)
*File*: `TheoryLab/NNSubRiemannian/A48SwiGLUGatedSelectionAndMultiFeature.lean` (1558 lines | 23 theorems, 24 lemmas, 12 defs)

**Definitions**: `swigluNet`, `swigluEmpLoss`, `bilinLoss`, `sgnR`, `condSelLoss`, `condSelGradC`, `condSelGradS`, `condSelOptU`, `condSelHessCC`, `multiCondSelTarget`, `multiCondSelPred`, `multiCondSelLoss`

```lean
theorem silu_neg_eq_neg_exp_mul_silu (s : ℝ) :
    silu (-s) = -Real.exp (-s) * silu s

theorem hasDerivAt_swigluEmpLoss_a {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) :
    HasDerivAt (fun t : ℝ => swigluEmpLoss lam x y (Function.update a j t) g v)
      ((1 / (N : ℝ)) * ∑ i : Fin N,
          (swigluNet a g v (x i) - y i) * swiglu (vdot (g j) (x i)) (vdot (v j) (x i)) +
        lam * a j) (a j)

theorem hasDerivAt_swigluEmpLoss_g {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) (k : Fin d) :
    HasDerivAt (fun t : ℝ => swigluEmpLoss lam x y a (Function.update g j (Function.update (g j) k t)) v)
      ((1 / (N : ℝ)) * ∑ i : Fin N,
          (swigluNet a g v (x i) - y i) * a j * siluDeriv (vdot (g j) (x i)) * vdot (v j) (x i) * x i k +
        lam * g j k) (g j k)

theorem hasDerivAt_swigluEmpLoss_v {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) (k : Fin d) :
    HasDerivAt (fun t : ℝ => swigluEmpLoss lam x y a g (Function.update v j (Function.update (v j) k t)))
      ((1 / (N : ℝ)) * ∑ i : Fin N,
          (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * x i k +
        lam * v j k) (v j k)

theorem swiglu_emp_readout_value_balance_identity {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) :
    let gA : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N,
      (swigluNet a g v (x i) - y i) * swiglu (vdot (g j) (x i)) (vdot (v j) (x i)) + lam * a j
    let gV : Fin d → ℝ := fun k => (1 / (N : ℝ)) * ∑ i : Fin N,
      (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * x i k + lam * v j k
    (∑ k : Fin d, v j k * gV k) - a j * gA =
      lam * ((∑ k : Fin d, v j k ^ 2) - a j ^ 2)

theorem swiglu_bilin_odd_even_decomp (s t x1 x2 : ℝ) (hx2 : x2 = 1 ∨ x2 = -1) :
    swiglu (s * x2) (t * x1) =
      (s * t / 2) * (x1 * x2) + s * t * (sigmoid s - 1 / 2) * x1

theorem swiglu_bilin_opt_floor (a s t : ℝ) :
    let α : ℝ := sigmoid s - 1 / 2
    2 * α ^ 2 / (1 + 4 * α ^ 2) ≤ bilinLoss a s t

theorem swiglu_bilin_wd_strict_pos_floor {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧
      ∀ a s t : ℝ, c ≤ bilinLoss a s t + (lam / 2) * (a ^ 2 + s ^ 2 + t ^ 2)

theorem a38_antipodal_zero_loss_norm_six :
    ∀ x1 x2 : ℝ,
      1 * swiglu (1 * x2) (1 * x1) + 1 * swiglu ((-1) * x2) ((-1) * x1) = x1 * x2 ∧
      (1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + (-1) ^ 2 + (-1) ^ 2 = 6

theorem linear_mse_ge_eighth_condSel {d : ℕ} (hd : 2 ≤ d) (b : ℝ) (w : Fin d → ℝ) :
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let mse := (1 / (2 : ℝ) ^ d) * ∑ x : Fin d → Bool,
      (1 / 2 : ℝ) * ((b + ∑ k : Fin d, w k * sgnR (x k)) -
        sgnR (x i0) * (if x i1 then 1 else 0)) ^ 2
    1 / 8 ≤ mse

theorem linear_raw_mse_ge_quarter_condSel {d : ℕ} (hd : 2 ≤ d) (b : ℝ) (w : Fin d → ℝ) :
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let rawMse := (1 / (2 : ℝ) ^ d) * ∑ x : Fin d → Bool,
      ((b + ∑ k : Fin d, w k * sgnR (x k)) - sgnR (x i0) * (if x i1 then 1 else 0)) ^ 2
    1 / 4 ≤ rawMse

theorem swiglu_condSel_nuisance_grad_zero {d : ℕ} (hd : 2 ≤ d) (a s t : ℝ) :
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let g : Fin d → ℝ := Pi.single i1 s
    let v : Fin d → ℝ := Pi.single i0 t
    let r : (Fin d → Bool) → ℝ := fun x =>
      a * swiglu (vdot g (fun k => sgnR (x k))) (vdot v (fun k => sgnR (x k))) -
        sgnR (x i0) * (if x i1 then 1 else 0)
    (∀ k : Fin d, k ≠ i1 →
      ∑ x : Fin d → Bool, r x * a * siluDeriv (vdot g (fun l => sgnR (x l))) *
        vdot v (fun l => sgnR (x l)) * sgnR (x k) = 0) ∧
    (∀ k : Fin d, k ≠ i0 →
      ∑ x : Fin d → Bool, r x * a * silu (vdot g (fun l => sgnR (x l))) * sgnR (x k) = 0) ∧
    ((a = 0 ∨ t = 0) →
      ∀ k : Fin d,
        ∑ x : Fin d → Bool, r x * a * siluDeriv (vdot g (fun l => sgnR (x l))) *
          vdot v (fun l => sgnR (x l)) * sgnR (x k) = 0)

theorem condSelLoss_ge_quarter_of_nonpos {c s : ℝ} (hs : s ≤ 0) :
    1 / 4 ≤ condSelLoss c s

theorem condSelLoss_lower_sigma (c s : ℝ) :
    (1 / 4 : ℝ) * sigmoid (-2 * s) ≤ condSelLoss c s

theorem condSelGradS_at_opt {c s : ℝ} (hs : 0 < s) (hc : c ^ 2 = condSelOptU s) :
    condSelGradS c s = -(1 / 2 : ℝ) * sigmoid (-2 * s) * sigmoid (2 * s)

theorem condSelGradS_neg_of_u_le_opt {c s : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hle : c ^ 2 ≤ condSelOptU s) :
    condSelGradS c s < 0

theorem condSel_no_critical_point {c s : ℝ} (hc : 0 < c) :
    ¬ (condSelGradC c s = 0 ∧ condSelGradS c s = 0)

theorem swiglu_condSel_gf_global_conv {c s : ℝ → ℝ}
    (hc0 : 0 < c 0) (hL0 : condSelLoss (c 0) (s 0) < 1 / 8)
    (hc_ode : ∀ t : ℝ, 0 ≤ t → HasDerivAt c (-condSelGradC (c t) (s t)) t)
    (hs_ode : ∀ t : ℝ, 0 ≤ t → HasDerivAt s (-condSelGradS (c t) (s t)) t) :
    (∀ t : ℝ, 0 ≤ t → condSelLoss (c t) (s t) ≤ condSelLoss (c 0) (s 0)) ∧
    (∀ t : ℝ, 0 ≤ t → 0 < c t ∧ 0 < s t) ∧
    Tendsto s atTop atTop ∧
    Tendsto (fun t => condSelLoss (c t) (s t)) atTop (nhds 0)

theorem condSel_eos_curvature_growth {s : ℝ} (hs : 2 ≤ s) :
    s ≤ condSelHessCC (Real.sqrt (condSelOptU s)) s

theorem multiCondSel_loss_eq_sum {k : ℕ} (w c s : Fin k → ℝ) :
    multiCondSelLoss w c s = ∑ r : Fin k, w r ^ 2 * condSelLoss (c r) (s r)

theorem multiCondSel_linear_floor {k : ℕ} (w : Fin k → ℝ) (b : ℝ) (u v : Fin k → ℝ) :
    (1 / 8 : ℝ) * ∑ r : Fin k, w r ^ 2 ≤
      (1 / (4 : ℝ) ^ k) * ∑ x : Fin k → Bool × Bool,
        (1 / 2 : ℝ) * ((b + ∑ r : Fin k, (u r * sgnR (x r).1 + v r * sgnR (x r).2)) -
          multiCondSelTarget w x) ^ 2

theorem multiCondSel_gf_global_conv {k : ℕ} {w : Fin k → ℝ} (hw : ∀ r, w r ≠ 0)
    {c s : Fin k → ℝ → ℝ}
    (hc0 : ∀ r, 0 < c r 0) (hL0 : ∀ r, condSelLoss (c r 0) (s r 0) < 1 / 8)
    (hc_ode : ∀ r t, 0 ≤ t → HasDerivAt (c r) (-(w r ^ 2 * condSelGradC (c r t) (s r t))) t)
    (hs_ode : ∀ r t, 0 ≤ t → HasDerivAt (s r) (-(w r ^ 2 * condSelGradS (c r t) (s r t))) t) :
    (∀ r, Tendsto (s r) atTop atTop) ∧
    Tendsto (fun t => multiCondSelLoss w (fun r => c r t) (fun r => s r t)) atTop (nhds 0)

theorem a48_swiglu_witness :
    (∀ b : ℝ, ∀ w : Fin 2 → ℝ,
      1 / 8 ≤ (1 / (2 : ℝ) ^ 2) * ∑ x : Fin 2 → Bool,
        (1 / 2 : ℝ) * ((b + ∑ k : Fin 2, w k * sgnR (x k)) -
          sgnR (x ⟨0, by norm_num⟩) * (if x ⟨1, by norm_num⟩ then 1 else 0)) ^ 2) ∧
    (∀ b : ℝ, ∀ w : Fin 2 → ℝ,
      1 / 4 ≤ (1 / (2 : ℝ) ^ 2) * ∑ x : Fin 2 → Bool,
        ((b + ∑ k : Fin 2, w k * sgnR (x k)) -
          sgnR (x ⟨0, by norm_num⟩) * (if x ⟨1, by norm_num⟩ then 1 else 0)) ^ 2) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ a s t : ℝ, c ≤ bilinLoss a s t + (1 / 2 : ℝ) * (a ^ 2 + s ^ 2 + t ^ 2)) ∧
    condSelLoss (Real.sqrt (condSelOptU 3)) 3 < 1 / 400 ∧
    4 ≤ condSelHessCC (Real.sqrt (condSelOptU 4)) 4 ∧
    (∀ c s : Fin 2 → ℝ, multiCondSelLoss ![2, 1] c s =
      4 * condSelLoss (c 0) (s 0) + condSelLoss (c 1) (s 1))

```

### `D48` — D48 (`D-4` | `D47 × M37` | Reuses `M56`): — Finite-Sample Gaussian Wishart Operator-Norm Concentration & — End-to-End Sample-Covariance Ridge Excess-Risk Stability
*File*: `TheoryLab/NNSubRiemannian/D48WishartConcentrationAndRidgeStability.lean` (1400 lines | 11 theorems, 5 lemmas, 2 defs)

**Definitions**: `matOfVec`, `sampleCov`

```lean
theorem lintegral_exp_chiSq_stdGaussMeasure (n : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (t * sqNormVec z)) ∂stdGaussMeasure n =
      ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * Real.log (1 - 2 * t)))

theorem stdGaussMeasure_chiSq_upper_tail (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    stdGaussMeasure n {z : Fin n → ℝ |
      2 * Real.sqrt ((n : ℝ) * x) + 2 * x ≤ sqNormVec z - (n : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-x))

theorem stdGaussMeasure_chiSq_lower_tail {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    stdGaussMeasure n {z : Fin n → ℝ |
      sqNormVec z - (n : ℝ) ≤ -2 * Real.sqrt ((n : ℝ) * x)} ≤
      ENNReal.ofReal (Real.exp (-x))

theorem wishart_unit_quad_tail {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {u : Fin p → ℝ} (hu : sqNormVec u = 1) {x : ℝ} (hx : 0 ≤ x) :
    let t : ℝ := 2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ)
    stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
      t < |dotProduct u ((sampleCov n p (matOfVec n p z) - 1).mulVec u)|} ≤
      ENNReal.ofReal (2 * Real.exp (-x))

theorem exists_sphere_quarter_net (p : ℕ) :
    ∃ N : Finset (Fin p → ℝ),
      (∀ u ∈ N, euclNorm u = 1) ∧
      (∀ v : Fin p → ℝ, euclNorm v = 1 → ∃ u ∈ N, euclNorm (v - u) ≤ 1 / 4) ∧
      (N.card : ℝ) ≤ 9 ^ p

theorem opNormLe_of_quarter_net {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) {N : Finset (Fin p → ℝ)}
    (hNu : ∀ u ∈ N, euclNorm u = 1)
    (hcov : ∀ v : Fin p → ℝ, euclNorm v = 1 → ∃ u ∈ N, euclNorm (v - u) ≤ 1 / 4)
    {η : ℝ} (hη : 0 ≤ η) (hnet : ∀ u ∈ N, |dotProduct u (M.mulVec u)| ≤ η) :
    OpNormLe M (2 * η)

theorem wishart_isotropic_opNorm_concentration {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {s : ℝ} (hs : 0 ≤ s) :
    let x : ℝ := (p : ℝ) * Real.log 9 + s
    let ε : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
    stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
      ¬ OpNormLe (sampleCov n p (matOfVec n p z) - 1) ε} ≤
      ENNReal.ofReal (2 * Real.exp (-s))

theorem wishart_anisotropic_opNorm_concentration {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) {s : ℝ} (hs : 0 ≤ s) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (p : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
      stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
        ¬ OpNormLe (sampleCov n p (matOfVec n p z * B) - Sig) (L * ε)} ≤
        ENNReal.ofReal (2 * Real.exp (-s))

theorem wishart_end_to_end_ridge_risk_stability {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lam s : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hlam : 0 < lam) (hs : 0 ≤ s)
    (w : Fin p → ℝ) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (p : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
      ENNReal.ofReal (1 - 2 * Real.exp (-s)) ≤
        stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
          ∃ β βhat : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w ∧
            (sampleCov n p (matOfVec n p z * B) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βhat = w ∧
            euclNorm (βhat - β) ≤ ((L * ε) / lam ^ 2) * euclNorm w ∧
            0 ≤ dotProduct (βhat - β) (Sig.mulVec (βhat - β)) ∧
            dotProduct (βhat - β) (Sig.mulVec (βhat - β)) ≤
              L ^ 3 * (ε / lam ^ 2) ^ 2 * euclNorm w ^ 2}

theorem chiSq_sample_var_exact_p1 {n : ℕ} (hn : 1 ≤ n) :
    ∫ z : Fin n → ℝ, (sqNormVec z / (n : ℝ) - 1) ^ 2 ∂stdGaussMeasure n = 2 / (n : ℝ)

theorem d48_wishart_ridge_witness :
    let x : ℝ := (2 : ℝ) * Real.log 9 + 2
    let ε : ℝ := 2 * (2 * Real.sqrt (x / 1000) + 2 * x / 1000)
    ε < 1 / 2 ∧
    (∫ z : Fin 1000 → ℝ, (sqNormVec z / 1000 - 1) ^ 2 ∂stdGaussMeasure 1000 = 1 / 500) ∧
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsSymm ∧ B * B = Matrix.diagonal ![4, 1] ∧
      ENNReal.ofReal (1 - 2 * Real.exp (-2)) ≤
        stdGaussMeasure (1000 * 2) {z : Fin (1000 * 2) → ℝ |
          ∃ β βhat : Fin 2 → ℝ,
            (Matrix.diagonal ![4, 1] + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec β = ![1, 0] ∧
            (sampleCov 1000 2 (matOfVec 1000 2 z * B) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βhat = ![1, 0] ∧
            euclNorm (βhat - β) ≤ 2}

```

### `M40` — M40 (`M-5` | `M38 × C01`): — Multi-Lag Causal Induction Heads, Factored `(Q₂, K₂, W_O, W_V)` `C01` Balance & — Asymmetric Escape, and Duplicate-Token Conflicting-Target Bayes Floor
*File*: `TheoryLab/NNSubRiemannian/M40MultiLagFactoredInductionHead.lean` (2113 lines | 14 theorems, 19 lemmas, 16 defs)

**Definitions**: `mlAttn1`, `mlSVal`, `mlSValDeriv`, `mlAttn2`, `mlOutZ`, `mlOutQ`, `mlOutQOff`, `mlLossAt`, `mlPopCE`, `mlDelta`, `mlGradW`, `mlGradB`, `mlGradA`, `factIndGD`, `binEntropy`, `dupCE`

```lean
theorem mlSVal_diag_gt_off {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, hm⟩) {u k : Fin m} (hk : k ≠ u) :
    mlSVal a u k < mlSVal a u u

theorem mlDelta_lower_and_pos {m d : ℕ} (hm : 0 < m) (hmd : m < d) {a : Fin m → ℝ}
    {β w : ℝ} (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, hm⟩) (hβ : 0 ≤ β) (u : Fin m) :
    mlAttn2 a β u u * ((d : ℝ) - (m : ℝ)) * mlOutQOff m d a β w u ≤ mlDelta m d a β w u ∧
    0 < mlDelta m d a β w u

theorem hasDerivAt_mlPopCE_a {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (a : Fin m → ℝ) (β w : ℝ) (Δ : Fin m) :
    HasDerivAt (fun x => mlPopCE m d (Function.update a Δ x) β w) (mlGradA m d a β w Δ) (a Δ)

theorem hasDerivAt_mlPopCE_beta {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (a : Fin m → ℝ) (β w : ℝ) :
    HasDerivAt (fun b => mlPopCE m d a b w) (mlGradB m d a β w) β

theorem hasDerivAt_mlPopCE_w {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (a : Fin m → ℝ) (β w : ℝ) :
    HasDerivAt (fun v => mlPopCE m d a β v) (mlGradW m d a β w) w

theorem mlGradA_sum_zero {m d : ℕ} (a : Fin m → ℝ) (β w : ℝ) :
    ∑ Δ : Fin m, mlGradA m d a β w Δ = 0

theorem mlPopCE_grad_signs_and_lag1_dominance {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {a : Fin m → ℝ} {β w : ℝ}
    (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, by omega⟩) (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    mlGradW m d a β w < 0 ∧
    mlGradB m d a β w ≤ 0 ∧
    (0 < w → mlGradB m d a β w < 0) ∧
    mlGradA m d a β w ⟨0, by omega⟩ ≤ 0 ∧
    (0 < β → 0 < w → mlGradA m d a β w ⟨0, by omega⟩ < 0) ∧
    (0 < β → 0 < w → ∀ Δ : Fin m, Δ ≠ ⟨0, by omega⟩ →
      mlGradA m d a β w ⟨0, by omega⟩ < mlGradA m d a β w Δ)

theorem mlGradA_distractor_negative_counterexample :
    let a : Fin 3 → ℝ := ![0, Real.log 10, 0]
    mlGradA 3 4 a 2 4 ⟨2, by omega⟩ < 0

theorem factored_ind_imbalance_const
    {d rB rW : Type*} [Fintype d] [Fintype rB] [Fintype rW]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W₁B : ℝ → Matrix rB d ℝ) (W₂B : ℝ → Matrix d rB ℝ) (UB : ℝ → Matrix d d ℝ)
    (W₁W : ℝ → Matrix rW d ℝ) (W₂W : ℝ → Matrix d rW ℝ) (UW : ℝ → Matrix d d ℝ)
    (h1B : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁B τ i j) (horizStep1 (W₂B t) (UB t) i j) t)
    (h2B : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₂B τ i j) (horizStep2 (W₁B t) (UB t) i j) t)
    (h1W : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁W τ i j) (horizStep1 (W₂W t) (UW t) i j) t)
    (h2W : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₂W τ i j) (horizStep2 (W₁W t) (UW t) i j) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    imbalance (W₁B t₁) (W₂B t₁) = imbalance (W₁B t₂) (W₂B t₂) ∧
    imbalance (W₁W t₁) (W₂W t₁) = imbalance (W₁W t₂) (W₂W t₂)

theorem factored_zero_init_saddle {m d : ℕ} (hm : 0 < m) (hmd : m < d) (η : ℝ) :
    ∀ t : ℕ,
      factIndGD m d η 0 0 0 0 t = (fun _ => 0, 0, 0, 0, 0) ∧
      mlPopCE m d (factIndGD m d η 0 0 0 0 t).1 0 0 = Real.log (d : ℝ)

theorem factored_multiLag_3stage_and_global_conv {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {η q₀ u₀ : ℝ} (hη : 0 < η) (hq₀ : 0 < q₀) (hu₀ : 0 < u₀) :
    let tr := factIndGD m d η q₀ 0 u₀ 0
    (0 < (tr 1).2.2.2.1 * (tr 1).2.2.2.2 ∧ (tr 1).2.1 * (tr 1).2.2.1 = 0 ∧
      (tr 1).1 = fun _ => 0) ∧
    (0 < (tr 2).2.1 * (tr 2).2.2.1 ∧ (tr 2).1 = fun _ => 0) ∧
    (∀ t : ℕ, 3 ≤ t → ∀ Δ : Fin m, Δ ≠ ⟨0, by omega⟩ →
      (tr t).1 Δ < (tr t).1 ⟨0, by omega⟩) ∧
    (∀ t : ℕ, 2 ≤ t → ∀ u k : Fin m, k ≠ u →
      mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u k <
        mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u u) ∧
    Filter.Tendsto (fun t => (tr t).2.2.2.1 * (tr t).2.2.2.2) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun t =>
      mlPopCE m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1) ((tr t).2.2.2.1 * (tr t).2.2.2.2))
      Filter.atTop (nhds 0)

theorem dupToken_ce_eq_entropy_add_kl {p r q₁ q₂ : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hsum : q₁ + q₂ ≤ 1) :
    let π := p / (p + r)
    let kl := π * Real.log (π / q₁) + (1 - π) * Real.log ((1 - π) / q₂)
    dupCE p r q₁ q₂ = binEntropy π + kl ∧
    binEntropy π ≤ dupCE p r q₁ q₂ ∧
    (dupCE p r q₁ q₂ = binEntropy π ↔ q₁ = π ∧ q₂ = 1 - π)

theorem dupToken_top1_phase_transition {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    (p > r → 1 / 2 < p / (p + r) ∧ r / (p + r) < 1 / 2) ∧
    (p = r → p / (p + r) = 1 / 2 ∧ r / (p + r) = 1 / 2) ∧
    (p < r → p / (p + r) < 1 / 2 ∧ 1 / 2 < r / (p + r))

theorem m40_multilag_factored_dup_witness :
    (∀ t : ℕ, mlPopCE 3 4 (factIndGD 3 4 1 0 0 0 0 t).1 0 0 = Real.log 4) ∧
    (let tr := factIndGD 3 4 1 1 0 1 0
     0 < (tr 1).2.2.2.1 * (tr 1).2.2.2.2 ∧
     0 < (tr 2).2.1 * (tr 2).2.2.1 ∧
     (∀ Δ : Fin 3, Δ ≠ ⟨0, by omega⟩ → (tr 3).1 Δ < (tr 3).1 ⟨0, by omega⟩) ∧
     (∀ t : ℕ, 2 ≤ t → ∀ u k : Fin 3, k ≠ u →
       mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u k <
         mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u u) ∧
     Filter.Tendsto (fun t =>
       mlPopCE 3 4 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) ((tr t).2.2.2.1 * (tr t).2.2.2.2))
       Filter.atTop (nhds 0)) ∧
    (mlGradA 3 4 ![0, Real.log 10, 0] 2 4 ⟨2, by omega⟩ < 0) ∧
    (dupCE (3 / 4) (1 / 4) (3 / 4) (1 / 4) = binEntropy (3 / 4) ∧
      binEntropy (3 / 4) < dupCE (3 / 4) (1 / 4) (1 / 2) (1 / 2) ∧
      (1 / 2 : ℝ) < (3 / 4 : ℝ) / (3 / 4 + 1 / 4) ∧ (1 / 4 : ℝ) / (3 / 4 + 1 / 4) < 1 / 2)

```
