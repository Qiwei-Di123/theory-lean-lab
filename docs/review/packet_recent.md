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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `6d35871`, committed `2026-12-31 22:19:48 +0000`)
- **Generated**: `2026-12-31 22:24 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 318 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `318` Lean files (`335,000` lines), **`2249`** public `theorem` declarations, **`1667`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=46 (Architecture) | `O`=54 (Optimizers) | `D`=49 (Dynamics & Generalization) | `M`=43 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `D47` — D47 (`D-4` | `D42 × D39`): — General Anisotropic Signal-Prior Double Descent, Exact Optimal-Ridge Phase Separation, — Non-Asymptotic Effective-Rank Benign Overfitting & PSD Resolve
*File*: `TheoryLab/NNSubRiemannian/D47AnisotropicSignalPriorAndEffRank.lean` (1101 lines | 14 theorems, 8 lemmas, 11 defs)

**Definitions**: `silvS3`, `silvB0`, `silvB3`, `tailSum`, `tailSqSum`, `headInvSignal`, `tailSignal`, `euclNormSq`, `euclNorm`, `IsMatrixPSD`, `OpNormLe`

```lean
theorem hasDerivAt_anisoRisk_v {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    (β : Fin p → ℝ) {γ σ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hF : 0 ≤ D42AnisoDD.silvF s γ v) :
    HasDerivAt (fun w => D42AnisoDD.anisoRisk s β γ σ w)
      ((2 / D42AnisoDD.silvD s γ v) *
        ((γ / (p : ℝ)) * v * (D42AnisoDD.anisoRisk s β γ σ v + σ ^ 2) * silvS3 s v -
          silvB3 s β v)) v

theorem hasDerivAt_anisoRisk_v_weighted_sum {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ}
    (hs : ∀ k, 0 < s k) (β : Fin p → ℝ) {γ σ v : ℝ} (hγ : 0 < γ) (hv : 0 < v)
    (hF : 0 ≤ D42AnisoDD.silvF s γ v) :
    HasDerivAt (fun w => D42AnisoDD.anisoRisk s β γ σ w)
      ((2 / ((p : ℝ) * D42AnisoDD.silvD s γ v)) *
        ∑ k : Fin p, (s k ^ 2 / (1 + s k * v) ^ 3) *
          (γ * v * (D42AnisoDD.anisoRisk s β γ σ v + σ ^ 2) - (p : ℝ) * β k ^ 2)) v

theorem anisoRisk_deriv_v_iso_bridge {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    (β : Fin p → ℝ) {γ σ r lam v : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hv : 0 < v)
    (hFv : D42AnisoDD.silvF s γ v = lam) (hβ : ∀ k, β k ^ 2 = r ^ 2 / (p : ℝ)) :
    HasDerivAt (fun w => D42AnisoDD.anisoRisk s β γ σ w)
      ((2 * γ / ((p : ℝ) * D42AnisoDD.silvD s γ v ^ 2)) *
        (σ ^ 2 - r ^ 2 * lam / γ) * v * silvS3 s v) v

theorem blt_ridge_v_sandwich {p n k : ℕ} (hn : 0 < n) (hnp : n < p) (h2k : 2 * k ≤ n)
    {s : Fin p → ℝ} (hs : ∀ j, 0 < s j) {sTail lam v : ℝ}
    (hsTail_pos : 0 < sTail) (hsTail : ∀ j : Fin p, k ≤ j.val → s j ≤ sTail)
    (hlam : 0 ≤ lam) (hr1 : 2 * (n : ℝ) * sTail ≤ tailSum s k + (n : ℝ) * lam)
    (hv : 0 < v) (hFv : D42AnisoDD.silvF s ((p : ℝ) / (n : ℝ)) v = lam) :
    let effS := tailSum s k + (n : ℝ) * lam
    0 < effS ∧
    (n : ℝ) / (2 * effS) ≤ v ∧
    v ≤ 2 * (n : ℝ) / effS

theorem blt_ridge_effRank_risk_bound {p n k : ℕ} (hn : 0 < n) (hnp : n < p) (h4k : 4 * k ≤ n)
    {s : Fin p → ℝ} (hs : ∀ j, 0 < s j) (β : Fin p → ℝ) {σ sTail lam v : ℝ}
    (hsTail_pos : 0 < sTail) (hsTail : ∀ j : Fin p, k ≤ j.val → s j ≤ sTail)
    (hlam : 0 ≤ lam) (hr1 : 2 * (n : ℝ) * sTail ≤ tailSum s k + (n : ℝ) * lam)
    (hr2 : 16 * (n : ℝ) * tailSqSum s k ≤ (tailSum s k + (n : ℝ) * lam) ^ 2)
    (hv : 0 < v) (hFv : D42AnisoDD.silvF s ((p : ℝ) / (n : ℝ)) v = lam) :
    let γ := (p : ℝ) / (n : ℝ)
    let effS := tailSum s k + (n : ℝ) * lam
    let varRate := (k : ℝ) / (n : ℝ) + 4 * (n : ℝ) * tailSqSum s k / effS ^ 2
    let biasRate := (4 / (n : ℝ) ^ 2) * effS ^ 2 * headInvSignal s β k + tailSignal s β k
    (1 / 2 : ℝ) ≤ D42AnisoDD.silvD s γ v ∧
    D42AnisoDD.anisoVar s γ σ v ≤ 2 * σ ^ 2 * varRate ∧
    D42AnisoDD.anisoBias s β γ v ≤ 2 * biasRate ∧
    D42AnisoDD.anisoRisk s β γ σ v ≤ 2 * biasRate + 2 * σ ^ 2 * varRate

theorem blt_ridgeless_exists_and_risk_bound {p n k : ℕ} (hn : 0 < n) (hnp : n < p) (h4k : 4 * k ≤ n)
    {s : Fin p → ℝ} (hs : ∀ j, 0 < s j) (β : Fin p → ℝ) {σ sTail : ℝ}
    (hsTail_pos : 0 < sTail) (hsTail : ∀ j : Fin p, k ≤ j.val → s j ≤ sTail)
    (hr1 : 2 * (n : ℝ) * sTail ≤ tailSum s k)
    (hr2 : 16 * (n : ℝ) * tailSqSum s k ≤ tailSum s k ^ 2) :
    let γ := (p : ℝ) / (n : ℝ)
    let S := tailSum s k
    let varRate := (k : ℝ) / (n : ℝ) + 4 * (n : ℝ) * tailSqSum s k / S ^ 2
    let biasRate := (4 / (n : ℝ) ^ 2) * S ^ 2 * headInvSignal s β k + tailSignal s β k
    ∃! v₀ : ℝ, 0 < v₀ ∧ D42AnisoDD.silvF s γ v₀ = 0 ∧
      (1 / 2 : ℝ) ≤ D42AnisoDD.silvD s γ v₀ ∧
      D42AnisoDD.anisoVar s γ σ v₀ ≤ 2 * σ ^ 2 * varRate ∧
      D42AnisoDD.anisoBias s β γ v₀ ≤ 2 * biasRate ∧
      D42AnisoDD.anisoRisk s β γ σ v₀ ≤ 2 * biasRate + 2 * σ ^ 2 * varRate

theorem twoEig_ridgeless_exact {a : ℝ} (ha : 0 < a) (σ : ℝ) :
    let s : Fin 2 → ℝ := ![a ^ 2, 1]
    D42AnisoDD.silvF s 2 a⁻¹ = 0 ∧
    D42AnisoDD.silvD s 2 a⁻¹ = 2 * a / (1 + a) ^ 2 ∧
    D42AnisoDD.anisoRisk s ![1, 0] 2 σ a⁻¹ = a / 2 + σ ^ 2 * (a ^ 2 + 1) / (2 * a) ∧
    D42AnisoDD.anisoRisk s ![0, 1] 2 σ a⁻¹ = a / 2 + σ ^ 2 * (a ^ 2 + 1) / (2 * a)

theorem twoEig_aligned_ridgeless_strictly_optimal :
    let s : Fin 2 → ℝ := ![100, 1]
    let β : Fin 2 → ℝ := ![1, 0]
    D42AnisoDD.silvF s 2 (1 / 10) = 0 ∧
    D42AnisoDD.anisoRisk s β 2 (1 / 2) (1 / 10) = 501 / 80 ∧
    ∀ lam v : ℝ, 0 < lam → 0 < v → D42AnisoDD.silvF s 2 v = lam →
      D42AnisoDD.anisoRisk s β 2 (1 / 2) (1 / 10) < D42AnisoDD.anisoRisk s β 2 (1 / 2) v

theorem twoEig_zero_noise_ridge_beats_ridgeless {a : ℝ} (ha : 8 / 3 < a) :
    let s : Fin 2 → ℝ := ![a ^ 2, 1]
    let β : Fin 2 → ℝ := ![0, 1]
    let v : ℝ := (a ^ 2)⁻¹
    let lam : ℝ := a ^ 2 * (a ^ 2 - 1) / (2 * (a ^ 2 + 1))
    0 < lam ∧ 0 < v ∧
    D42AnisoDD.silvF s 2 v = lam ∧
    D42AnisoDD.anisoRisk s β 2 0 v = 4 * a ^ 4 / (3 * (a ^ 2 + 1) ^ 2 - 4) ∧
    D42AnisoDD.anisoRisk s β 2 0 v < 4 / 3 ∧
    4 / 3 < D42AnisoDD.anisoRisk s β 2 0 a⁻¹

theorem ridge_linear_system_exists_unique {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsMatrixPSD A) {lam : ℝ} (hlam : 0 < lam) (w : Fin p → ℝ) :
    ∃! β : Fin p → ℝ,
      (A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w ∧
      euclNorm β ≤ lam⁻¹ * euclNorm w

theorem ridge_estimator_and_risk_stability {p : ℕ}
    {A Ahat : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsMatrixPSD A) (hAhat : IsMatrixPSD Ahat)
    {ε L_A lam : ℝ} (hε : 0 ≤ ε) (hLA : 0 ≤ L_A) (hlam : 0 < lam)
    (hdiff : OpNormLe (A - Ahat) ε) (hboundA : OpNormLe A L_A) (w : Fin p → ℝ) :
    ∃ β βhat : Fin p → ℝ,
      (A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w ∧
      (Ahat + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βhat = w ∧
      euclNorm (βhat - β) ≤ (ε / lam ^ 2) * euclNorm w ∧
      0 ≤ dotProduct (βhat - β) (A.mulVec (βhat - β)) ∧
      dotProduct (βhat - β) (A.mulVec (βhat - β)) ≤
        L_A * (ε / lam ^ 2) ^ 2 * euclNorm w ^ 2

theorem d47_multispike_blt_witness :
    let p : ℕ := 2 + 256
    let γ : ℝ := (p : ℝ) / 16
    let s : Fin p → ℝ := fun j => if j.val = 0 then 4 else if j.val = 1 then 1 else (256 : ℝ)⁻¹
    let β : Fin p → ℝ := fun j => if j.val = 0 then 1 else 0
    ∃ v₀ : ℝ, 0 < v₀ ∧ D42AnisoDD.silvF s γ v₀ = 0 ∧
      D42AnisoDD.anisoRisk s β γ 1 v₀ ≤ 97 / 128 ∧
      (121 / 129 : ℝ) ≤ D39DoubleDescent.ridgelessRisk γ 1 1 ∧
      (97 / 128 : ℝ) < 121 / 129

theorem d47_ridge_rescue_witness :
    let p : ℕ := 1 + 16
    let γ : ℝ := (p : ℝ) / 16
    let s : Fin p → ℝ := fun j => if j.val = 0 then 1 else (16 : ℝ)⁻¹
    tailSum s 1 < 2 * (16 : ℝ) * (16 : ℝ)⁻¹ ∧
    ∃ v : ℝ, 0 < v ∧ D42AnisoDD.silvF s γ v = 1 ∧ D42AnisoDD.anisoVar s γ 1 v ≤ 1 / 6

theorem d47_phase_separation_and_resolvent_witness :
    (∃ v : ℝ, 0 < v ∧ D42AnisoDD.silvF ![100, 1] 2 v = 1 / 2 ∧
      D42AnisoDD.anisoRisk ![100, 1] ![1, 0] 2 (1 / 2) (1 / 10) <
        D42AnisoDD.anisoRisk ![100, 1] ![1, 0] 2 (1 / 2) v) ∧
    (D42AnisoDD.silvF ![16, 1] 2 (1 / 16) = 120 / 17 ∧
      D42AnisoDD.anisoRisk ![16, 1] ![0, 1] 2 0 (1 / 16) = 1024 / 863 ∧
      D42AnisoDD.anisoRisk ![16, 1] ![0, 1] 2 0 (1 / 4) = 2 ∧
      (1024 / 863 : ℝ) < 2) ∧
    (∃ β βhat : Fin 2 → ℝ,
      (Matrix.diagonal ![4, 1] + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec β = ![1, 0] ∧
      (Matrix.diagonal ![41 / 10, 9 / 10] + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βhat = ![1, 0] ∧
      euclNorm (βhat - β) ≤ 1 / 10)

```

### `M39` — M39-R (`M-1` | `M39 × M37-R × O46` | Motivated by `P01`): — Unconditional General `(m, n)` Same-Batch Covariance Posterior Polar `FULL_TARGET`
*File*: `TheoryLab/NNSubRiemannian/M39SameBatchGeneralTarget.lean` (3154 lines | 4 theorems, 17 lemmas, 6 defs)

**Definitions**: `pairShrinkSlope`, `pMinEig`, `pMaxEig`, `sameBatchFTall`, `sameBatchFWide`, `sameBatchGWide`

```lean
theorem cauchy_comonotone_pos_of_cut {n : ℕ} (σ τ l : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hτ : Monotone τ) (hl : Monotone l)
    (p₀ : Fin n) (hp₀ : p₀.val + 1 < n)
    (hτ_st : τ p₀ < τ ⟨p₀.val + 1, hp₀⟩) (hl_st : l p₀ < l ⟨p₀.val + 1, hp₀⟩)
    (i₀ j₀ : Fin n) (hσ_ne : σ i₀ ≠ σ j₀)
    (hcut_ne : (Wᵀ * Matrix.diagonal (fun k => if p₀ < k then (1 : ℝ) else 0) * W) i₀ j₀ ≠ 0) :
    let Tt := Wᵀ * Matrix.diagonal τ * W
    let Lt := Wᵀ * Matrix.diagonal l * W
    0 < ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i

theorem sameBatchG_ae_mvPoly_ne_zero {m n N : ℕ} {X : Matrix (Fin n) (Fin N) ℝ} {σ_w σ_ε : ℝ}
    (hσw : 0 < σ_w) (hS : IsSPD (sampleCov X))
    (p : MvPolynomial (Fin (m * n)) ℝ) (hp : p ≠ 0) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * N)),
      MvPolynomial.eval (fun t => sameBatchG X σ_w σ_ε z
        (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) p ≠ 0

theorem m39_tall_square_gaussian_full_target {m n N : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ j, 0 < s j)
    (hns : ∃ i j : Fin n, s i < s j)
    (hS : sampleCov X = orthDiag Q s) (b : ℝ) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let pMin := pMinEig s δ hns
    let pMax := pMaxEig s δ hns
    let Rmat := orthDiag Q (fun j => s j ^ (-b))
    let f := sameBatchFTall (m := m) X σ_w σ_ε Q s δ b
    let g₀ := ∑ j : Fin n, s j ^ (-2 * b)
    (∀ h a : ℝ,
      ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE σ_w z -
        h • (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat)) ^ 2 ∂μ =
      (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g₀) ∧
    (0 < pMin ∧ pMin ≤ pMax ∧ pMax < 1) ∧
    (∀ a : ℝ, 0 < f a) ∧
    StrictMonoOn f (Set.Iic (b + pMin)) ∧
    StrictAntiOn f (Set.Ici (b + pMax)) ∧
    (∀ h > 0, ∀ aStar : ℝ,
      (∀ a : ℝ, (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f aStar + (h ^ 2 / 2) * g₀ ≤
        (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g₀) →
      aStar ∈ Set.Icc (b + pMin) (b + pMax))

theorem m39_wide_gaussian_full_target {m n N : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ j, 0 < s j)
    (hns : ∃ i j : Fin n, s i < s j)
    (hS : sampleCov X = orthDiag Q s) (b : ℝ) (hb : 0 ≤ b) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let pMin := pMinEig s δ hns
    let pMax := pMaxEig s δ hns
    let Rmat := orthDiag Q (fun j => s j ^ (-b))
    let f := sameBatchFWide (m := m) X σ_w σ_ε Q s δ b
    let g := sameBatchGWide (m := m) X σ_w σ_ε Q s b
    (∀ h a : ℝ,
      ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE σ_w z -
        h • (widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat)) ^ 2 ∂μ =
      (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g a) ∧
    (0 < pMin ∧ pMin ≤ pMax ∧ pMax < 1) ∧
    (∀ a : ℝ, 0 < f a) ∧
    (∀ a : ℝ, 0 < g a) ∧
    StrictMonoOn f (Set.Iic (b + pMin)) ∧
    StrictAntiOn f (Set.Ici (b + pMax)) ∧
    (b = 0 → ∀ h > 0, ∀ aStar : ℝ,
      (∀ a : ℝ, (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f aStar + (h ^ 2 / 2) * g aStar ≤
        (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g a) →
      aStar ∈ Set.Icc pMin pMax) ∧
    (0 < b →
      StrictMono g ∧
      (∀ h > 0, ∀ aStar : ℝ,
        (∀ a : ℝ, (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f aStar + (h ^ 2 / 2) * g aStar ≤
          (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g a) →
        aStar < b + pMax) ∧
      (∀ aStar : ℝ,
        (∀ a : ℝ, (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - (1 / 2 : ℝ) * (f aStar ^ 2 / g aStar) ≤
          (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - (1 / 2 : ℝ) * (f a ^ 2 / g a)) →
        aStar < b + pMax))

```

### `O50` — O50 (`O-4` | `O49 × D04 × O37`): — Stateful Random-Reshuffling (RR) Epochs: Exact Permutation-Prefix Variance, — Mishchenko–Khaled–Richtárik Non-Convex `μ`-PL `Õ(1/(K² n))` Converg
*File*: `TheoryLab/NNSubRiemannian/O50RandomReshufflingEpochs.lean` (1193 lines | 6 theorems, 11 lemmas, 5 defs)

**Definitions**: `permExpect`, `rrInner`, `rrEpoch`, `avgGrad`, `rrTrajExpect`

```lean
theorem rr_prefix_variance_and_decomp {n k : ℕ} (h2 : 2 ≤ n) (hk : k ≤ n) (g : Fin n → E) :
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < k)
    let μ := empMean g
    permExpect (fun π : Equiv.Perm (Fin n) => ‖∑ j ∈ S, (g (π j) - μ)‖ ^ 2) =
      ((k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1)) * empVar g ∧
    permExpect (fun π : Equiv.Perm (Fin n) => ‖∑ j ∈ S, g (π j)‖ ^ 2) =
      (k : ℝ) ^ 2 * ‖μ‖ ^ 2 +
        ((k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1)) * empVar g

theorem rr_one_epoch_descent_pl {n : ℕ} (h2 : 2 ≤ n)
    {L μ fStar σSq η : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 ≤ σSq)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * L * (n : ℝ)))
    (fi : Fin n → E → ℝ) (grad : Fin n → E → E)
    (hsm : ∀ i, IsLSmooth L (fi i) (grad i))
    (hlip : ∀ i x y, ‖grad i y - grad i x‖ ≤ L * ‖y - x‖)
    (hpl : IsMuPL μ fStar (fun x => (∑ i : Fin n, fi i x) / (n : ℝ)) (avgGrad grad))
    (x0 : E) (hvar : empVar (fun i => grad i x0) ≤ σSq) :
    let f := fun x => (∑ i : Fin n, fi i x) / (n : ℝ)
    permExpect (fun π : Equiv.Perm (Fin n) => f (rrEpoch grad η π x0) - fStar) ≤
      (1 - μ * η * (n : ℝ) / 2) * (f x0 - fStar) +
        (4 / 9 : ℝ) * η ^ 3 * L ^ 2 * (n : ℝ) ^ 2 * σSq

theorem rr_multi_epoch_global_conv_pl {n : ℕ} (h2 : 2 ≤ n)
    {L μ fStar σSq η : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 ≤ σSq)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * L * (n : ℝ))) (hμ_le_L : μ ≤ L)
    (fi : Fin n → E → ℝ) (grad : Fin n → E → E)
    (hsm : ∀ i, IsLSmooth L (fi i) (grad i))
    (hlip : ∀ i x y, ‖grad i y - grad i x‖ ≤ L * ‖y - x‖)
    (hpl : IsMuPL μ fStar (fun x => (∑ i : Fin n, fi i x) / (n : ℝ)) (avgGrad grad))
    (hvar : ∀ x, empVar (fun i => grad i x) ≤ σSq)
    (K : ℕ) (x0 : E) :
    let f := fun x => (∑ i : Fin n, fi i x) / (n : ℝ)
    let r := 1 - μ * η * (n : ℝ) / 2
    let floor := (8 / 9 : ℝ) * η ^ 2 * L ^ 2 * (n : ℝ) * σSq / μ
    rrTrajExpect grad η (fun x => f x - fStar) K x0 ≤
      r ^ K * (f x0 - fStar) + (1 - r ^ K) * floor

theorem rr_tuned_rate_pl {n K : ℕ} (h2 : 2 ≤ n) (hK : 1 ≤ K)
    {L μ fStar σSq : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 ≤ σSq) (hμ_le_L : μ ≤ L)
    (fi : Fin n → E → ℝ) (grad : Fin n → E → E)
    (hsm : ∀ i, IsLSmooth L (fi i) (grad i))
    (hlip : ∀ i x y, ‖grad i y - grad i x‖ ≤ L * ‖y - x‖)
    (hpl : IsMuPL μ fStar (fun x => (∑ i : Fin n, fi i x) / (n : ℝ)) (avgGrad grad))
    (hvar : ∀ x, empVar (fun i => grad i x) ≤ σSq) (x0 : E)
    (hgap_nn : 0 ≤ (∑ i : Fin n, fi i x0) / (n : ℝ) - fStar) :
    let f := fun x => (∑ i : Fin n, fi i x) / (n : ℝ)
    let η := min (1 / (2 * L * (n : ℝ))) (2 * Real.log ((K : ℝ) ^ 2 * (n : ℝ)) / (μ * (n : ℝ) * (K : ℝ)))
    rrTrajExpect grad η (fun x => f x - fStar) K x0 ≤
      (Real.exp (-μ * (K : ℝ) / (4 * L)) + 1 / ((K : ℝ) ^ 2 * (n : ℝ))) * (f x0 - fStar) +
      (32 / 9 : ℝ) * L ^ 2 * σSq * (Real.log ((K : ℝ) ^ 2 * (n : ℝ))) ^ 2 /
        (μ ^ 3 * (K : ℝ) ^ 2 * (n : ℝ))

theorem rr_vs_wr_vs_cyclic_quadratic_witness {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    let grad : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then x - 1 else x + 1
    let loss : ℝ → ℝ := fun x => x ^ 2 / 2
    let rrVal := permExpect (fun π : Equiv.Perm (Fin 2) => loss (rrEpoch grad η π 0))
    let wrVal := (∑ s : Fin 2 → Fin 2, loss ((fun x i => x - η * grad i x)
      ((fun x i => x - η * grad i x) 0 (s 0)) (s 1))) / 4
    let xFix := -η / (2 - η)
    rrVal = η ^ 4 / 2 ∧
    wrVal = η ^ 2 * (1 - η + η ^ 2 / 2) ∧
    rrVal < wrVal ∧
    rrVal / wrVal = η ^ 2 / (2 - 2 * η + η ^ 2) ∧
    rrEpoch grad η (Equiv.refl (Fin 2)) xFix = xFix ∧
    rrVal < loss xFix

theorem nonconvex_pl_rr_epoch_witness (K : ℕ) (hK : 1 ≤ K) (x0 : ℝ) :
    let fi : Fin 2 → ℝ → ℝ := fun i x =>
      2 * nonconvexPLObj x + (if i = 0 then x else -x)
    let grad : Fin 2 → ℝ → ℝ := fun i x =>
      2 * nonconvexPLGrad x + (if i = 0 then 1 else -1)
    let f : ℝ → ℝ := fun x => (∑ i : Fin 2, fi i x) / 2
    let η := min (1 / (2 * 6 * (2 : ℝ))) (2 * Real.log ((K : ℝ) ^ 2 * 2) / ((2 / 27) * 2 * (K : ℝ)))
    (∃ x : ℝ, deriv (avgGrad grad) x < 0) ∧
    (∀ x : ℝ, empVar (fun i => grad i x) = 1) ∧
    rrTrajExpect grad η f K x0 ≤
      (Real.exp (-(2 / 27 : ℝ) * (K : ℝ) / (4 * 6)) + 1 / ((K : ℝ) ^ 2 * 2)) * f x0 +
      (32 / 9 : ℝ) * 6 ^ 2 * 1 * (Real.log ((K : ℝ) ^ 2 * 2)) ^ 2 /
        ((2 / 27 : ℝ) ^ 3 * (K : ℝ) ^ 2 * 2)

```

### `A46` — A46 (`A-3` | `A39 × A41 × A43 × A44`): — Arbitrary-Dimension Large-Logit Post-Norm Self-Attention Contraction, — Universal `2 / sinh(2t)` Hilbert-Cone Collapse & Sharp Small-`t` Fa
*File*: `TheoryLab/NNSubRiemannian/A46PostNormGeneralDContraction.lean` (1501 lines | 6 theorems, 21 lemmas, 6 defs)

**Definitions**: `InPosCone`, `tokMax2`, `postNormAttnLayer`, `postNormAttnStack`, `cTanh`, `stepCone`

```lean
theorem postNorm_global_cone_collapse_of_W_eq_alpha_id {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {α : ℝ} (hα : 0 < α) (B : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X₀ : Fin T → Euc d) (hX₀ : ∀ i k, 0 < X₀ i k) :
    ∀ (i : Fin T) (k : Fin d),
      Tendsto (fun ℓ => postNormAttnStack 0 B (fun _ => α • 1) ℓ X₀ i k) atTop (𝓝 1)

theorem postNorm_cone_invariance_general_d {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {ε α : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hα : 20 ≤ α)
    (B W : Matrix (Fin d) (Fin d) ℝ)
    (hW_row : ∀ k : Fin d, ∑ r : Fin d, |(W - α • (1 : Matrix (Fin d) (Fin d) ℝ)) k r| ≤ α / 100)
    {X : Fin T → Euc d} (hX : InPosCone (6 / 5) (99 / 100) X) :
    (∀ i k, (14 : ℝ) ≤ (X i + matCLM W (tanhVec (attnAvg B X i))) k) ∧
    InPosCone (6 / 5) (99 / 100) (postNormAttnLayer ε B W X)

theorem postNorm_attn_learnedB_contraction_general_d {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hα : 20 ≤ α)
    (B W : Matrix (Fin d) (Fin d) ℝ)
    (hB : ‖matCLM B‖ ≤ 1 / (500 * (d : ℝ)))
    (hW_row : ∀ k : Fin d, ∑ r : Fin d, |(W - α • (1 : Matrix (Fin d) (Fin d) ℝ)) k r| ≤ α / 100)
    (hW_op : ‖matCLM (W - α • (1 : Matrix (Fin d) (Fin d) ℝ))‖ ≤ α / 100) :
    (∀ X : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X →
      InPosCone (6 / 5) (99 / 100) (postNormAttnLayer ε B W X)) ∧
    (∀ X X' : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X → InPosCone (6 / 5) (99 / 100) X' →
      tokMax2 hT (fun i => postNormAttnLayer ε B W X' i - postNormAttnLayer ε B W X i) ≤
        (9 / 10 : ℝ) * tokMax2 hT (fun i => X' i - X i))

theorem postNorm_depth_L_token_collapse_and_sensitivity {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hα : 20 ≤ α)
    (B W : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ, ‖matCLM (B ℓ)‖ ≤ 1 / (500 * (d : ℝ)))
    (hW_row : ∀ ℓ (k : Fin d),
      ∑ r : Fin d, |(W ℓ - α • (1 : Matrix (Fin d) (Fin d) ℝ)) k r| ≤ α / 100)
    (hW_op : ∀ ℓ, ‖matCLM (W ℓ - α • (1 : Matrix (Fin d) (Fin d) ℝ))‖ ≤ α / 100)
    (L : ℕ) :
    (∀ X : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X →
      InPosCone (6 / 5) (99 / 100) (postNormAttnStack ε B W L X)) ∧
    (∀ X X' : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X → InPosCone (6 / 5) (99 / 100) X' →
      tokMax2 hT (fun i => postNormAttnStack ε B W L X' i - postNormAttnStack ε B W L X i) ≤
        (9 / 10 : ℝ) ^ L * tokMax2 hT (fun i => X' i - X i)) ∧
    (∀ X : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X → ∀ i j : Fin T,
      ‖postNormAttnStack ε B W L X i - postNormAttnStack ε B W L X j‖ ≤
        2 * (9 / 10 : ℝ) ^ L * tokMax2 hT (fun r => X r - X ⟨0, hT⟩))

theorem postNorm_small_t_expansion_counterexample :
    ∃ (δ : ℝ), 0 < δ ∧
      let x0 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2, 1 / 2]
      let x1 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2 + δ, 1 / 2 - δ]
      let W : Matrix (Fin 2) (Fin 2) ℝ := (1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let layer := postNormAttnLayer (T := 1) (1 / 4) (0 : Matrix (Fin 2) (Fin 2) ℝ) W
      (3 / 2 : ℝ) * tokMax2 (by norm_num : 0 < 1) (fun i => x1 i - x0 i) <
        tokMax2 (by norm_num : 0 < 1) (fun i => layer x1 i - layer x0 i)

theorem a46_postNorm_general_d_witness :
    let B : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.diagonal (fun k : Fin 4 => ![1, -1, 1 / 2, -1 / 2] k / 2000)
    let W : Matrix (Fin 4) (Fin 4) ℝ :=
      (40 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        Matrix.diagonal (fun k : Fin 4 => ![1, -1, 1 / 2, -1 / 2] k / 4)
    let X₀ : Fin 3 → Euc 4 := fun i =>
      match i with
      | 0 => WithLp.toLp 2 ![1, 1, 1, 1]
      | 1 => WithLp.toLp 2 ![104 / 100, 95 / 100, 1, 1]
      | 2 => WithLp.toLp 2 ![95 / 100, 104 / 100, 1, 1]
    (InPosCone (6 / 5) (99 / 100) X₀ ∧
      attnProb B X₀ 0 0 < attnProb B X₀ 0 1) ∧
    (∀ (L : ℕ) (i j : Fin 3),
      ‖postNormAttnStack (1 / 10) (fun _ => B) (fun _ => W) L X₀ i -
        postNormAttnStack (1 / 10) (fun _ => B) (fun _ => W) L X₀ j‖ ≤
      2 * (9 / 10 : ℝ) ^ L *
        tokMax2 (by norm_num : 0 < 3) (fun r => X₀ r - X₀ 0)) ∧
    (∀ (i : Fin 3) (k : Fin 4),
      Tendsto (fun ℓ =>
        postNormAttnStack 0 (fun _ => B) (fun _ => (1 : ℝ) • 1) ℓ
          (fun _ => WithLp.toLp 2 ![1, 10, 2, 5]) i k) atTop (𝓝 1)) ∧
    (∃ δ : ℝ, 0 < δ ∧
      let x0 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2, 1 / 2]
      let x1 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2 + δ, 1 / 2 - δ]
      let layer := postNormAttnLayer (T := 1) (1 / 4) (0 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (3 / 2 : ℝ) * tokMax2 (by norm_num : 0 < 1) (fun i => x1 i - x0 i) <
        tokMax2 (by norm_num : 0 < 1) (fun i => layer x1 i - layer x0 i))

```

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
