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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `ecc9107`, committed `2026-12-29 03:56:18 +0000`)
- **Generated**: `2026-12-29 04:01 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 252 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `252` Lean files (`219,154` lines), **`1561`** public `theorem` declarations, **`853`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=55 (Architecture) | `O`=55 (Optimizers) | `D`=54 (Dynamics & Generalization) | `M`=55 (Macro Effective Theory) | Base=2

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `A57` — A57 (`A-21` | NEW Level-2 Frontier — Opening Tier-21 Pillar `A`, 252nd Lean File!)
*File*: `TheoryLab/NNSubRiemannian/A57SSMTustinLovaszOMPKruskalFFT.lean` (2184 lines | 4 theorems, 0 lemmas, 22 defs)

**Definitions**: `tustinScalar`, `tustinMatA`, `tustinMatB`, `frobNormSq`, `IsIndepV`, `indepNumV`, `IsOrthoRepV`, `lovaszValV`, `strongProdV`, `strongPowV`, `c5Adj`, `colSubmat`, `gramSub`, `colGram`, `ercVec`, `khatriRao`, `HasKRank`, `sylvester`, ... (+4 more)

```lean
theorem ssm_tustin_jury_lyapunov_and_hankel :
    (∀ {Δ : ℝ} {s : ℂ}, 0 < Δ →
      (s.re ≤ 0 → 1 - ((Δ / 2 : ℝ) : ℂ) * s ≠ 0) ∧
      (1 - ((Δ / 2 : ℝ) : ℂ) * s ≠ 0 →
        (s.re < 0 ↔ ‖tustinScalar Δ s‖ < 1) ∧
        (s.re = 0 ↔ ‖tustinScalar Δ s‖ = 1) ∧
        (0 < s.re ↔ 1 < ‖tustinScalar Δ s‖))) ∧
    (∀ {n m : ℕ} (Δ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
      (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin n) ℝ),
      0 < Δ → IsUnit (1 - (Δ / 2) • A).det →
      (A * W + W * Aᵀ + B * Bᵀ = 0 ↔
        tustinMatA Δ A * W * (tustinMatA Δ A)ᵀ - W +
          tustinMatB Δ A B * (tustinMatB Δ A B)ᵀ = 0)) ∧
    (∀ a₁ a₀ : ℝ,
      (∀ z : ℂ, z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
        |a₀| < 1 ∧ 0 < 1 + a₁ + a₀ ∧ 0 < 1 - a₁ + a₀) ∧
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
      |b * c| / (1 - |a|) ≤ 2 * σH)

theorem lovasz_theta_shannon_capacity_and_c5 :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}
      (adj : V → V → Bool) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthoRepV adj u c → (indepNumV adj : ℝ) ≤ lovaszValV u c) ∧
    (∀ {V : Type*} [Fintype V] [Nonempty V] {k : ℕ}
      (adj : V → V → Bool) (col : V → Fin k),
      (∀ i j : V, i ≠ j → col i = col j → adj i j = true) →
      ∃ (u : V → Fin k → ℝ) (c : Fin k → ℝ),
        IsOrthoRepV adj u c ∧ lovaszValV u c = (k : ℝ)) ∧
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
    ((∃ (u : ZMod 5 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
        IsOrthoRepV c5Adj u c ∧ lovaszValV u c = Real.sqrt 5) ∧
      indepNumV c5Adj = 2 ∧
      indepNumV (strongProdV c5Adj c5Adj) = 5 ∧
      (∀ k : ℕ, 1 ≤ k → indepNumV (strongPowV c5Adj (2 * k)) = 5 ^ k) ∧
      IsGreatest {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧
        r = (indepNumV (strongPowV c5Adj k) : ℝ) ^ (1 / (k : ℝ))} (Real.sqrt 5))

theorem omp_erc_coherence_and_khatri_rao.{u} :
    (∀ {d m : ℕ} (D : Matrix (Fin d) (Fin m) ℝ) (S : Finset (Fin m)) (c : {i : Fin m // i ∈ S} → ℝ),
      S.Nonempty → IsUnit (gramSub D S).det →
      (∀ j : Fin m, j ∉ S → ∑ i : {i : Fin m // i ∈ S}, |ercVec D S j i| < 1) →
      let r := (colSubmat D S).mulVec c
      r ≠ 0 →
      (∃ i ∈ S, 0 < |dotProduct (fun k => D k i) r|) ∧
      (∀ j : Fin m, j ∉ S → ∃ i ∈ S,
        |dotProduct (fun k => D k j) r| < |dotProduct (fun k => D k i) r|)) ∧
    (∀ {d m : ℕ} (D : Matrix (Fin d) (Fin m) ℝ) (S : Finset (Fin m)) (μ : ℝ),
      0 ≤ μ → (∀ i : Fin m, colGram D i i = 1) →
      (∀ i j : Fin m, i ≠ j → |colGram D i j| ≤ μ) →
      (2 * (S.card : ℝ) - 1) * μ < 1 →
      IsUnit (gramSub D S).det ∧
      (∀ j : Fin m, j ∉ S → ∑ i : {i : Fin m // i ∈ S}, |ercVec D S j i| < 1)) ∧
    (∀ {K : Type u} [Field K] {m₁ m₂ R kA kB : ℕ}
      (A : Matrix (Fin m₁) (Fin R) K) (B : Matrix (Fin m₂) (Fin R) K),
      1 ≤ kA → 1 ≤ kB → HasKRank A kA → HasKRank B kB →
      HasKRank (khatriRao A B) (min R (kA + kB - 1))) ∧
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
        (∀ i j k, b 1 i * d 1 j * f 1 k = a 0 i * c 0 j * e 0 k)))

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
    (tustinScalar 2 (-1) = 0 ∧ ‖tustinScalar 2 Complex.I‖ = 1 ∧
      ((|(1 / 4 : ℝ)| < 1 ∧ 0 < 1 + (1 / 2 : ℝ) + 1 / 4 ∧ 0 < 1 - (1 / 2 : ℝ) + 1 / 4) ∧
        ¬ (|(1 : ℝ)| < 1 ∧ 0 < 1 + (2 : ℝ) + 1 ∧ 0 < 1 - (2 : ℝ) + 1)) ∧
      ((Real.sqrt (|(1 / 2 : ℝ)| / |(3 : ℝ)|)) ^ 2 * ((3 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2)) = 2)) ∧
    (fwhtOps 3 = 24 ∧ 24 < (2 ^ 3) ^ 2 ∧ fftOps 2 = 4 ∧ 4 < (2 ^ 2) ^ 2) ∧
    (Real.sqrt 5 ^ 2 = 5 ∧ (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (3 : ℝ))

```

### `M56` — M56 (`M-21` | NEW Level-2 Frontier — Opening Tier-21, 251st Lean File!)
*File*: `TheoryLab/NNSubRiemannian/M56MacWilliamsNullstellensatzPoissonEfron.lean` (2965 lines | 4 theorems, 17 lemmas, 26 defs)

**Definitions**: `binWt`, `binChar`, `binPair`, `dualCode`, `codeFinset`, `codeCard`, `weightEnum`, `codeOfParity`, `poisPMF`, `berPMF`, `pmfConv`, `tvDist`, `poisBinomPMF`, `stdGaussPdf`, `GaussSpace`, `stdGaussMeas`, `gaussProdMeas`, `chiSqFun`, ... (+8 more)

```lean
theorem macwilliams_and_linear_code_duality {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (∀ x y : ℝ,
      (codeCard C : ℝ) * weightEnum (dualCode C) x y = weightEnum C (x + y) (x - y)) ∧
    (∀ x y : ℝ,
      weightEnum (dualCode C) x y =
        (1 / (codeCard C : ℝ)) * weightEnum C (x + y) (x - y)) ∧
    codeCard C * codeCard (dualCode C) = 2 ^ n ∧
    dualCode (dualCode C) = C ∧
    (dualCode C = C →
      codeCard C ^ 2 = 2 ^ n ∧
      ∀ x y : ℝ, (codeCard C : ℝ) * weightEnum C x y = weightEnum C (x + y) (x - y)) ∧
    (∀ {r : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) (d : ℕ),
      M51.HasMinDist (codeFinset (codeOfParity H)) d ↔
        ∀ S : Finset (Fin n), S.Nonempty → S.card < d →
          (∑ i ∈ S, fun k : Fin r => H k i) ≠ 0)

theorem combinatorial_nullstellensatz_chevalley_warning_and_cauchy_davenport.{u} :
    (∀ {K : Type u} [Field K] {n : ℕ}
      (f : MvPolynomial (Fin n) K) (t : Fin n → ℕ) (S : Fin n → Finset K),
        f.totalDegree ≤ ∑ i : Fin n, t i →
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm t) f ≠ 0 →
        (∀ i : Fin n, t i < (S i).card) →
        ∃ a : Fin n → K, (∀ i : Fin n, a i ∈ S i) ∧ MvPolynomial.eval a f ≠ 0) ∧
    (∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ}
      (f : Fin m → MvPolynomial (Fin n) F),
        (∑ j : Fin m, (f j).totalDegree) < n →
        ringChar F ∣ (Finset.univ.filter fun a : Fin n → F =>
          ∀ j : Fin m, MvPolynomial.eval a (f j) = 0).card) ∧
    (∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ}
      (f : Fin m → MvPolynomial (Fin n) F),
        (∑ j : Fin m, (f j).totalDegree) < n →
        (∃ a : Fin n → F, ∀ j : Fin m, MvPolynomial.eval a (f j) = 0) →
        ∃ a b : Fin n → F, a ≠ b ∧
          (∀ j : Fin m, MvPolynomial.eval a (f j) = 0) ∧
          (∀ j : Fin m, MvPolynomial.eval b (f j) = 0)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
      A.Nonempty → B.Nonempty →
      min p (A.card + B.card - 1) ≤ (A.image₂ (· + ·) B).card)

theorem lecam_poisson_stein_and_laurent_massart :
    (∀ {lam : ℝ}, 0 ≤ lam →
      (∀ g : ℕ → ℝ, (∃ B : ℝ, ∀ k, |g k| ≤ B) →
        ∑' k : ℕ, poisPMF lam k * (lam * g (k + 1) - (k : ℝ) * g k) = 0)) ∧
    (∀ {lam : ℝ} {p : ℕ → ℝ}, 0 ≤ lam → (∀ k, 0 ≤ p k) → HasSum p 1 →
      (∀ m : ℕ,
        ∑' k : ℕ, p k * (lam * (if k + 1 = m + 1 then (1 : ℝ) else 0) -
          (k : ℝ) * (if k = m + 1 then (1 : ℝ) else 0)) = 0) →
      ∀ k : ℕ, p k = poisPMF lam k) ∧
    (∀ {n : ℕ} (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      tvDist (poisBinomPMF p) (poisPMF (∑ i : Fin n, p i)) ≤ ∑ i : Fin n, (p i) ^ 2) ∧
    (∀ {d t : ℝ}, 0 ≤ d → 0 ≤ t → t < 1 / 2 →
      -(d / 2) * Real.log (1 - 2 * t) - d * t ≤ d * t ^ 2 / (1 - 2 * t)) ∧
    (∀ {d t : ℝ}, 0 ≤ d → 0 ≤ t →
      -(d / 2) * Real.log (1 + 2 * t) + d * t ≤ d * t ^ 2) ∧
    (∀ (d : ℕ) {x : ℝ}, 0 ≤ x →
      stdGaussN d {v : Fin d → ℝ |
        2 * Real.sqrt ((d : ℝ) * x) + 2 * x ≤ (∑ i : Fin d, (v i) ^ 2) - (d : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-x)) ∧
      (1 ≤ d → stdGaussN d {v : Fin d → ℝ |
        (∑ i : Fin d, (v i) ^ 2) - (d : ℝ) ≤ -2 * Real.sqrt ((d : ℝ) * x)} ≤
          ENNReal.ofReal (Real.exp (-x))))

theorem efron_stein_paley_zygmund_and_m56_witness :
    (∀ {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
      (p : Fin n → α → ℝ) (_hnn : ∀ i a, 0 ≤ p i a) (hsum : ∀ i, ∑ a : α, p i a = 1)
      (f : (Fin n → α) → ℝ) (i : Fin n),
        efronSteinDiff p i f = prodExp p (condVarCoord p i f)) ∧
    (∀ {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
      (p : Fin n → α → ℝ) (hnn : ∀ i a, 0 ≤ p i a) (hsum : ∀ i, ∑ a : α, p i a = 1)
      (f : (Fin n → α) → ℝ),
        prodVar p f ≤ ∑ i : Fin n, prodExp p (condVarCoord p i f) ∧
        prodVar p f ≤ ∑ i : Fin n, efronSteinDiff p i f) ∧
    (∀ {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
      (p : Fin n → α → ℝ) (hsum : ∀ i, ∑ a : α, p i a = 1)
      (g : Fin n → α → ℝ),
        prodVar p (fun x => ∑ i : Fin n, g i (x i)) =
          ∑ i : Fin n, prodExp p (condVarCoord p i (fun x => ∑ j : Fin n, g j (x j)))) ∧
    (∀ {Ω : Type*} [Fintype Ω] (p Z : Ω → ℝ) (θ : ℝ),
      (∀ ω, 0 ≤ p ω) → ∑ ω : Ω, p ω = 1 → (∀ ω, 0 ≤ Z ω) → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) ^ 2 * (∑ ω : Ω, p ω * Z ω) ^ 2 ≤
        (∑ ω : Ω, if θ * (∑ ω' : Ω, p ω' * Z ω') ≤ Z ω then p ω else 0) *
          (∑ ω : Ω, p ω * (Z ω) ^ 2)) ∧
    (∀ {Ω : Type*} [Fintype Ω] (p Z : Ω → ℝ) (m M : ℝ),
      (∀ ω, 0 ≤ p ω) → ∑ ω : Ω, p ω = 1 → (∀ ω, m ≤ Z ω ∧ Z ω ≤ M) →
      (∑ ω : Ω, p ω * (Z ω - ∑ ω' : Ω, p ω' * Z ω') ^ 2) ≤
        (M - ∑ ω : Ω, p ω * Z ω) * ((∑ ω : Ω, p ω * Z ω) - m)) ∧
    (∃ (C : Submodule (ZMod 2) (Fin 8 → ZMod 2)),
      dualCode C = C ∧ codeCard C = 16 ∧
      (∀ x y : ℝ, weightEnum C x y = x ^ 8 + 14 * x ^ 4 * y ^ 4 + y ^ 8) ∧
      M51.HasMinDist (codeFinset C) 4) ∧
    (let A : Finset (ZMod 5) := {0, 1}
     let B1 : Finset (ZMod 5) := {0, 2}
     let B2 : Finset (ZMod 5) := {0, 1}
     (A.image₂ (· + ·) B1).card = 4 ∧ (A.image₂ (· + ·) B2).card = 3) ∧
    (tvDist (poisBinomPMF (fun _ : Fin 10 => (1 / 100 : ℝ))) (poisPMF (1 / 10 : ℝ)) ≤
      (1 / 1000 : ℝ)) ∧
    ((4 : ℝ) * (1 / 4 : ℝ) ^ 2 / (1 - 2 * (1 / 4 : ℝ)) - (1 / 4 : ℝ) * (2 * Real.sqrt (4 * 1) + 2 * 1) = -1) ∧
    (let p : Fin 2 → Bool → ℝ := fun _ _ => 1 / 2
     let f : (Fin 2 → Bool) → ℝ := fun x => if x 0 = true ∨ x 1 = true then 1 else 0
     prodVar p f = 3 / 16 ∧ ∑ i : Fin 2, efronSteinDiff p i f = 1 / 4) ∧
    (let p : Fin 2 → ℝ := ![2 / 3, 1 / 3]
     let Z : Fin 2 → ℝ := ![0, 3]
     let μ := ∑ i : Fin 2, p i * Z i
     μ = 1 ∧ (∑ i : Fin 2, p i * (Z i - μ) ^ 2) = 2 ∧
     (3 - μ) * (μ - 0) = 2 ∧
     (1 - (1 / 2 : ℝ)) ^ 2 * μ ^ 2 / (∑ i : Fin 2, p i * (Z i) ^ 2) = 1 / 12)

```

### `O56` — O56 (`O-20` — **250th Lean File Milestone**, Completing Tier-20 Quartet `{M-20, A-20, D-20, O-20}`!)
*File*: `TheoryLab/NNSubRiemannian/O56SelfConcBregmanPDHGAndAssignment.lean` (1994 lines | 5 theorems, 0 lemmas, 12 defs)

**Definitions**: `IsSPD`, `quadNorm`, `newtonDec`, `polyBarrier`, `polyBarrierGrad`, `polyBarrierHess`, `polyBarrierD3`, `bregman`, `egSeq`, `pdhgMetric`, `saddleLag`, `assignCost`

```lean
theorem multidim_self_concordant_newton_and_barrier :
    (∀ {n : ℕ} (H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
      (D3 : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
      (x v : Fin n → ℝ) (φv' φv'' : ℝ → ℝ),
      IsSPD (H x) →
      quadNorm (H x) v < 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsSPD (H (x + t • v)) ∧
        φv'' t = v ⬝ᵥ (H (x + t • v)).mulVec v ∧
        HasDerivAt φv' (φv'' t) t ∧
        HasDerivAt φv'' (D3 (x + t • v) v v) t ∧
        (∀ w : Fin n → ℝ,
          HasDerivAt (fun s => w ⬝ᵥ (H (x + s • v)).mulVec w) (D3 (x + t • v) v w) t ∧
          |D3 (x + t • v) v w| ≤ 2 * quadNorm (H (x + t • v)) v * (w ⬝ᵥ (H (x + t • v)).mulVec w))) →
      let r := quadNorm (H x) v
      ∀ w : Fin n → ℝ,
        (1 - r) ^ 2 * (w ⬝ᵥ (H x).mulVec w) ≤ w ⬝ᵥ (H (x + v)).mulVec w ∧
        w ⬝ᵥ (H (x + v)).mulVec w ≤ (1 / (1 - r) ^ 2) * (w ⬝ᵥ (H x).mulVec w)) ∧
    (∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
      (φ φ' φ'' φ''' : ℝ → ℝ),
      IsSPD H →
      let lam := newtonDec H g
      let tStar := 1 / (1 + lam)
      φ' 0 = -(lam ^ 2) → φ'' 0 = lam ^ 2 →
      O48.IsSelfConcordant1D φ φ' φ'' φ''' (Set.Icc 0 tStar) →
      ContinuousOn φ' (Set.Icc 0 tStar) → ContinuousOn φ'' (Set.Icc 0 tStar) →
      φ tStar - φ 0 ≤ -O48.scOmega lam ∧
      φ tStar - φ 0 ≤ -(lam ^ 2 / (2 * (1 + lam)))) ∧
    (∀ {n : ℕ} (H0 H1 : Matrix (Fin n) (Fin n) ℝ) (Ht : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (g0 g1 : Fin n → ℝ),
      IsSPD H0 → IsSPD H1 →
      let lam0 := newtonDec H0 g0
      let d := -(H0⁻¹.mulVec g0)
      lam0 < 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (Ht t).IsSymm ∧
        ∀ w : Fin n → ℝ,
          (1 - t * lam0) ^ 2 * (w ⬝ᵥ H0.mulVec w) ≤ w ⬝ᵥ (Ht t).mulVec w ∧
          w ⬝ᵥ (Ht t).mulVec w ≤ (1 / (1 - t * lam0) ^ 2) * (w ⬝ᵥ H0.mulVec w)) →
      (∀ w : Fin n → ℝ,
        (1 - lam0) ^ 2 * (w ⬝ᵥ H0.mulVec w) ≤ w ⬝ᵥ H1.mulVec w) →
      (∀ w : Fin n → ℝ,
        ContinuousOn (fun t => w ⬝ᵥ (Ht t - H0).mulVec d) (Set.Icc 0 1) ∧
        w ⬝ᵥ g1 = ∫ t in (0 : ℝ)..1, w ⬝ᵥ (Ht t - H0).mulVec d) →
      newtonDec H1 g1 ≤ (lam0 / (1 - lam0)) ^ 2 ∧
      (0 < lam0 → lam0 < (3 - Real.sqrt 5) / 2 → (lam0 / (1 - lam0)) ^ 2 < lam0)) ∧
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ),
      (∀ i : Fin m, A i ⬝ᵥ x < b i) →
      (∀ v w : Fin n → ℝ,
        HasDerivAt (fun t : ℝ => polyBarrier A b (x + t • v)) (polyBarrierGrad A b x ⬝ᵥ v) 0 ∧
        |polyBarrierD3 A b x v w| ≤
          2 * quadNorm (polyBarrierHess A b x) v * (w ⬝ᵥ (polyBarrierHess A b x).mulVec w)) ∧
      ((∀ v : Fin n → ℝ, v ≠ 0 → ∃ i : Fin m, A i ⬝ᵥ v ≠ 0) →
        IsSPD (polyBarrierHess A b x)) ∧
      ((∀ v : Fin n → ℝ, v ≠ 0 → ∃ i : Fin m, A i ⬝ᵥ v ≠ 0) →
        polyBarrierGrad A b x = 0 →
        ∀ y : Fin n → ℝ, (∀ i : Fin m, A i ⬝ᵥ y < b i) → y ≠ x →
          polyBarrier A b x < polyBarrier A b y))

theorem bregman_omd_and_exponentiated_gradient :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : E → ℝ) (g : E → E) (x y z : E),
      bregman φ g x z + bregman φ g z y - bregman φ g x y = ⟪g y - g z, x - z⟫) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : E → ℝ) (g : E → E) (C : Set E) (u xPlus y : E),
      (0 ≤ ⟪g xPlus - g y, u - xPlus⟫) →
      bregman φ g u xPlus + bregman φ g xPlus y ≤ bregman φ g u y) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : E → ℝ) (g : E → E) (pNorm dNorm : E → ℝ) (C : Set E)
      (grad : ℕ → E) (x : ℕ → E) (u : E) (μ η : ℝ) (T : ℕ),
      0 < μ → 0 < η → u ∈ C →
      (∀ a : E, pNorm (-a) = pNorm a) →
      (∀ a b : E, ⟪a, b⟫ ≤ dNorm a * pNorm b) →
      (∀ a b : E, (μ / 2) * (pNorm (a - b)) ^ 2 ≤ bregman φ g a b) →
      (∀ a b : E, 0 ≤ bregman φ g a b) →
      (∀ t : ℕ, x (t + 1) ∈ C ∧
        0 ≤ ⟪g (x (t + 1)) - (g (x t) - η • grad t), u - x (t + 1)⟫) →
      ∑ t ∈ Finset.range T, ⟪grad t, x t - u⟫ ≤
        bregman φ g u (x 0) / η + (η / (2 * μ)) * ∑ t ∈ Finset.range T, (dNorm (grad t)) ^ 2) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : E → ℝ) (g : E → E) (pNorm dNorm : E → ℝ) (C : Set E)
      (f : E → ℝ) (grad : ℕ → E) (x : ℕ → E) (u : E) (μ D0 G : ℝ) (T : ℕ),
      0 < μ → 0 < D0 → 0 < G → 1 ≤ T → u ∈ C →
      (∀ a : E, pNorm (-a) = pNorm a) →
      (∀ a : E, 0 ≤ dNorm a) →
      (∀ a b : E, ⟪a, b⟫ ≤ dNorm a * pNorm b) →
      (∀ a b : E, (μ / 2) * (pNorm (a - b)) ^ 2 ≤ bregman φ g a b) →
      (∀ a b : E, 0 ≤ bregman φ g a b) →
      bregman φ g u (x 0) ≤ D0 →
      (∀ t < T, dNorm (grad t) ≤ G ∧ f (x t) - f u ≤ ⟪grad t, x t - u⟫) →
      let η := Real.sqrt (2 * μ * D0 / ((T : ℝ) * G ^ 2))
      (∀ t : ℕ, 0 ≤ ⟪g (x (t + 1)) - (g (x t) - η • grad t), u - x (t + 1)⟫) →
      (∑ t ∈ Finset.range T, (f (x t) - f u)) / (T : ℝ) ≤
        G * Real.sqrt (2 * D0 / (μ * (T : ℝ)))) ∧
    (∀ {d T : ℕ} (grad : ℕ → Fin d → ℝ) (u : Fin d → ℝ) (G η : ℝ),
      0 < d → D40.IsSimplex u → 0 ≤ G → 0 < η →
      (∀ t < T, ∀ i : Fin d, |grad t i| ≤ G) →
      ∑ t ∈ Finset.range T, ∑ i : Fin d, grad t i * (egSeq grad η t i - u i) ≤
        Real.log (d : ℝ) / η + (η / 2) * (T : ℝ) * G ^ 2) ∧
    (∀ {d T : ℕ} (grad : ℕ → Fin d → ℝ) (u : Fin d → ℝ) (G : ℝ),
      2 ≤ d → 1 ≤ T → D40.IsSimplex u → 0 < G →
      (∀ t < T, ∀ i : Fin d, |grad t i| ≤ G) →
      let ηStar := Real.sqrt (2 * Real.log (d : ℝ) / ((T : ℝ) * G ^ 2))
      ∑ t ∈ Finset.range T, ∑ i : Fin d, grad t i * (egSeq grad ηStar t i - u i) ≤
        G * Real.sqrt (2 * (T : ℝ) * Real.log (d : ℝ)) ∧
      G * Real.sqrt (2 * (T : ℝ) * Real.log (d : ℝ)) <
        G * Real.sqrt (2 * (d : ℝ) * (T : ℝ)))

theorem chambolle_pock_pdhg_and_saddle_gap :
    (∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (K : E →ₗ[ℝ] F) (τ σ L : ℝ),
      0 < τ → 0 < σ → 0 ≤ L → (∀ x : E, ‖K x‖ ≤ L * ‖x‖) →
      ∀ (x : E) (y : F),
        (1 - Real.sqrt (τ * σ) * L) * (‖x‖ ^ 2 / (2 * τ) + ‖y‖ ^ 2 / (2 * σ)) ≤
          pdhgMetric τ σ K x y) ∧
    (∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (K : E →ₗ[ℝ] F) (τ σ L : ℝ) (x0 : E),
      0 < τ → 0 < σ → 0 < L → 1 < τ * σ * L ^ 2 → x0 ≠ 0 → ‖K x0‖ = L * ‖x0‖ →
      ∃ y0 : F, pdhgMetric τ σ K x0 y0 < 0) ∧
    (∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (g : E → ℝ) (fConj : F → ℝ) (K : E →ₗ[ℝ] F) (Kstar : F →ₗ[ℝ] E)
      (x : ℕ → E) (y : ℕ → F) (τ σ L : ℝ) (T : ℕ),
      0 < τ → 0 < σ → 0 ≤ L → τ * σ * L ^ 2 ≤ 1 → 1 ≤ T →
      (∀ u v, ⟪K u, v⟫ = ⟪u, Kstar v⟫) →
      (∀ u, ‖K u‖ ≤ L * ‖u‖) →
      ConvexOn ℝ Set.univ g → ConvexOn ℝ Set.univ fConj →
      (∀ k < T, ∀ v : F,
        fConj (y (k + 1)) - fConj v ≤
          ⟪(1 / σ) • (y k - y (k + 1)) + K (if k = 0 then x 0 else (2 : ℝ) • x k - x (k - 1)),
            y (k + 1) - v⟫) →
      (∀ k < T, ∀ u : E,
        g (x (k + 1)) - g u ≤
          ⟪(1 / τ) • (x k - x (k + 1)) - Kstar (y (k + 1)), x (k + 1) - u⟫) →
      ∀ (u : E) (v : F),
        (∑ k ∈ Finset.range T, (saddleLag g fConj K (x (k + 1)) v -
            saddleLag g fConj K u (y (k + 1)))) ≤
          ‖x 0 - u‖ ^ 2 / (2 * τ) + ‖y 0 - v‖ ^ 2 / (2 * σ) -
            ‖x T - u‖ ^ 2 / (2 * τ) - (1 - τ * σ * L ^ 2) * (‖y T - v‖ ^ 2 / (2 * σ)) ∧
        saddleLag g fConj K ((1 / (T : ℝ)) • ∑ k ∈ Finset.range T, x (k + 1)) v -
          saddleLag g fConj K u ((1 / (T : ℝ)) • ∑ k ∈ Finset.range T, y (k + 1)) ≤
          (‖x 0 - u‖ ^ 2 / (2 * τ) + ‖y 0 - v‖ ^ 2 / (2 * σ)) / (T : ℝ)) ∧
    (∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (g : E → ℝ) (fConj : F → ℝ) (K : E →ₗ[ℝ] F) (Kstar : F →ₗ[ℝ] E)
      (x : ℕ → E) (y : ℕ → F) (xStar : E) (yStar : F)
      (τ σ L μg μf θ : ℝ) (T : ℕ),
      0 < τ → 0 < σ → 0 ≤ L → 0 < μg → 0 < μf →
      0 < θ → θ < 1 →
      1 ≤ θ * (1 + τ * μg) → 1 ≤ θ * (1 + σ * μf) → τ * σ * L ^ 2 ≤ 1 →
      1 ≤ T →
      (∀ u v, ⟪K u, v⟫ = ⟪u, Kstar v⟫) →
      (∀ u, ‖K u‖ ≤ L * ‖u‖) →
      (∀ u v, saddleLag g fConj K xStar v ≤ saddleLag g fConj K u yStar) →
      (∀ k < T,
        fConj (y (k + 1)) - fConj yStar + (μf / 2) * ‖y (k + 1) - yStar‖ ^ 2 ≤
          ⟪(1 / σ) • (y k - y (k + 1)) +
            K (if k = 0 then x 0 else x k + θ • (x k - x (k - 1))),
            y (k + 1) - yStar⟫) →
      (∀ k < T,
        g (x (k + 1)) - g xStar + (μg / 2) * ‖x (k + 1) - xStar‖ ^ 2 ≤
          ⟪(1 / τ) • (x k - x (k + 1)) - Kstar (y (k + 1)), x (k + 1) - xStar⟫) →
      (1 + τ * μg) * (‖x T - xStar‖ ^ 2 / (2 * τ)) +
        (1 + σ * μf - τ * σ * L ^ 2) * (‖y T - yStar‖ ^ 2 / (2 * σ)) ≤
        θ ^ (T - 1) * (‖x 0 - xStar‖ ^ 2 / (2 * τ) + ‖y 0 - yStar‖ ^ 2 / (2 * σ)))

theorem monge_kantorovich_assignment_and_birkhoff :
    (∀ {n : ℕ} (C P : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ),
      M53.IsDoublyStoch P → (∀ i j : Fin n, u i + v j ≤ C i j) →
      (∑ i : Fin n, u i) + (∑ j : Fin n, v j) ≤ assignCost C P ∧
      (assignCost C P = (∑ i : Fin n, u i) + (∑ j : Fin n, v j) ↔
        ∀ i j : Fin n, 0 < P i j → C i j = u i + v j)) ∧
    (∀ {n : ℕ} (C P : Matrix (Fin n) (Fin n) ℝ),
      1 ≤ n → M53.IsDoublyStoch P →
      ∃ σ : Equiv.Perm (Fin n), assignCost C (M53.permMat σ) ≤ assignCost C P) ∧
    (∀ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ),
      1 ≤ n →
      ∃ σStar : Equiv.Perm (Fin n),
        ∀ P : Matrix (Fin n) (Fin n) ℝ, M53.IsDoublyStoch P →
          assignCost C (M53.permMat σStar) ≤ assignCost C P) ∧
    (∀ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
      (S T : Finset (Fin n)) (δ : ℝ),
      (∀ i j : Fin n, u i + v j ≤ C i j) →
      (∀ i ∈ S, ∀ j : Fin n, u i + v j = C i j → j ∈ T) →
      0 < δ →
      (∀ i ∈ S, ∀ j ∉ T, δ ≤ C i j - u i - v j) →
      let u' : Fin n → ℝ := fun i => if i ∈ S then u i + δ else u i
      let v' : Fin n → ℝ := fun j => if j ∈ T then v j - δ else v j
      (∀ i j : Fin n, u' i + v' j ≤ C i j) ∧
      (∀ i j : Fin n, (i ∈ S ↔ j ∈ T) → (u' i + v' j = C i j ↔ u i + v j = C i j)) ∧
      ((∑ i : Fin n, u' i) + (∑ j : Fin n, v' j)) -
        ((∑ i : Fin n, u i) + (∑ j : Fin n, v j)) =
        δ * ((S.card : ℝ) - (T.card : ℝ)) ∧
      (T.card < S.card →
        (∑ i : Fin n, u i) + (∑ j : Fin n, v j) <
          (∑ i : Fin n, u' i) + (∑ j : Fin n, v' j)))

theorem selfconc_bregman_pdhg_assign_o56_witness :
    (let A : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
     let b : Fin 4 → ℝ := ![1, 1, 1, 1]
     polyBarrier A b ![0, 0] = 0 ∧
     polyBarrierGrad A b ![0, 0] = 0 ∧
     polyBarrierHess A b ![0, 0] = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
     IsSPD (polyBarrierHess A b ![0, 0]) ∧
     polyBarrier A b ![0, 0] < polyBarrier A b ![1 / 2, 0]) ∧
    (Real.sqrt (2 * (100 : ℝ) * Real.log 8) < Real.sqrt (2 * (8 : ℝ) * 100)) ∧
    ((∀ x y : ℝ, (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) ≤ pdhgMetric (1 / 2) (1 / 2) LinearMap.id x y) ∧
     pdhgMetric 2 2 LinearMap.id (1 : ℝ) (1 : ℝ) = -1 / 2) ∧
    (let C : Matrix (Fin 3) (Fin 3) ℝ := ![![4, 1, 3], ![2, 0, 5], ![3, 2, 2]]
     let u : Fin 3 → ℝ := ![1, 0, 1]
     let v : Fin 3 → ℝ := ![2, 0, 1]
     let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     (∀ i j : Fin 3, u i + v j ≤ C i j) ∧
     (∑ i : Fin 3, u i) + (∑ j : Fin 3, v j) = 5 ∧
     assignCost C (M53.permMat σ) = 5 ∧
     ∀ P : Matrix (Fin 3) (Fin 3) ℝ, M53.IsDoublyStoch P →
       assignCost C (M53.permMat σ) ≤ assignCost C P)

```

### `D56` — D56 (`D-20`): Hyperbolic Conservation Laws & Harten TVD, Bendixson–Dulac / Van der Pol &
*File*: `TheoryLab/NNSubRiemannian/D56BurgersShadowingErgodicAndPeskun.lean` (2053 lines | 5 theorems, 0 lemmas, 13 defs)

**Definitions**: `rhSpeed`, `burgersRaref`, `periodicTV`, `hartenStep`, `vdpHarmonicIntegral`, `ergMaxPos`, `ergSum`, `circleSupDisp`, `rotationNumber`, `binomPMF`, `kimuraFix`, `mhAccept`, `mhKernel`

```lean
theorem burgers_shock_rh_lax_and_harten_tvd :
    (∀ m : ℝ, m < 0 →
      let tStar := -1 / m
      0 < tStar ∧
      (∀ t ∈ Set.Ico (0 : ℝ) tStar,
        0 < 1 + t * m ∧
        HasDerivAt (fun s : ℝ => m / (1 + s * m)) (-(m ^ 2) / (1 + t * m) ^ 2) t ∧
        -(m ^ 2) / (1 + t * m) ^ 2 < 0) ∧
      Tendsto (fun t : ℝ => m / (1 + t * m)) (nhdsWithin tStar (Set.Iio tStar)) atBot) ∧
    (∀ m t : ℝ, 0 ≤ m → 0 ≤ t →
      1 ≤ 1 + t * m ∧ 0 ≤ m / (1 + t * m) ∧ m / (1 + t * m) ≤ m) ∧
    (∀ (f : ℝ → ℝ) (uL uR s a b t : ℝ), uL ≠ uR → a < s * t → s * t < b →
      (HasDerivAt (fun τ : ℝ => ∫ x in a..b, if x < s * τ then uL else uR) (f uL - f uR) t ↔
        s = rhSpeed f uL uR)) ∧
    (∀ (f f' : ℝ → ℝ) (uL uR : ℝ),
      StrictConvexOn ℝ Set.univ f → (∀ u : ℝ, HasDerivAt f (f' u) u) → uL ≠ uR →
      (f' uR < rhSpeed f uL uR ∧ rhSpeed f uL uR < f' uL ↔ uR < uL)) ∧
    (∀ (f f' η η' η'' q : ℝ → ℝ) (uL uR : ℝ),
      (∀ u : ℝ, HasDerivAt f (f' u) u) → Continuous f' →
      (∀ u : ℝ, HasDerivAt η (η' u) u) → (∀ u : ℝ, HasDerivAt η' (η'' u) u) → Continuous η'' →
      (∀ u : ℝ, HasDerivAt q (η' u * f' u) u) →
      let s := rhSpeed f uL uR
      s * (η uL - η uR) + (q uR - q uL) =
        ∫ u in uR..uL, η'' u * (f u - f uR - s * (u - uR))) ∧
    (∀ (f f' η η' η'' q : ℝ → ℝ) (uL uR : ℝ),
      StrictConvexOn ℝ Set.univ f → (∀ u : ℝ, HasDerivAt f (f' u) u) → Continuous f' →
      (∀ u : ℝ, HasDerivAt η (η' u) u) → (∀ u : ℝ, HasDerivAt η' (η'' u) u) →
      Continuous η'' → (∀ u : ℝ, 0 < η'' u) →
      (∀ u : ℝ, HasDerivAt q (η' u * f' u) u) →
      let s := rhSpeed f uL uR
      (uR < uL → s * (η uL - η uR) + (q uR - q uL) < 0) ∧
      (uL < uR → 0 < s * (η uL - η uR) + (q uR - q uL))) ∧
    (∀ x t : ℝ, 0 < t →
      (x < 0 → burgersRaref x t = 0) ∧
      (0 < x → x < t → burgersRaref x t = x / t ∧
        HasDerivAt (fun τ : ℝ => burgersRaref x τ) (-(x / t ^ 2)) t ∧
        HasDerivAt (fun ξ : ℝ => burgersRaref ξ t) (1 / t) x ∧
        (-(x / t ^ 2)) + burgersRaref x t * (1 / t) = 0) ∧
      (t < x → burgersRaref x t = 1)) ∧
    (∀ a b t : ℝ, a < 0 → 0 < t → t < b →
      HasDerivAt (fun τ : ℝ => ∫ x in a..b, (burgersRaref x τ) ^ 2 / 2) (-1 / 3) t) ∧
    (∀ {N : ℕ} (C D u : Fin (N + 1) → ℝ),
      (∀ i, 0 ≤ C i) → (∀ i, 0 ≤ D i) → (∀ i, C i + D i ≤ 1) →
      periodicTV (hartenStep C D u) ≤ periodicTV u) ∧
    (∀ {N : ℕ} (C D u : Fin (N + 1) → ℝ) (m M : ℝ),
      (∀ i, 0 ≤ C i) → (∀ i, 0 ≤ D i) → (∀ i, C i + D (i - 1) ≤ 1) →
      (∀ i, m ≤ u i ∧ u i ≤ M) →
      ∀ i, m ≤ hartenStep C D u i ∧ hartenStep C D u i ≤ M)

theorem bendixson_dulac_lienard_and_shadowing :
    (∀ (ρF1 ρF2 Px Qy : ℝ × ℝ → ℝ) (a b c d : ℝ), a < b → c < d →
      (∀ x y : ℝ, HasDerivAt (fun x' => ρF1 (x', y)) (Px (x, y)) x) →
      (∀ x y : ℝ, HasDerivAt (fun y' => ρF2 (x, y')) (Qy (x, y)) y) →
      Continuous Px → Continuous Qy →
      (∫ x in a..b, ∫ y in c..d, (Px (x, y) + Qy (x, y))) =
        (∫ y in c..d, (ρF1 (b, y) - ρF1 (a, y))) +
        (∫ x in a..b, (ρF2 (x, d) - ρF2 (x, c))) ∧
      ((∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, 0 < Px (x, y) + Qy (x, y)) →
        (∫ y in c..d, (ρF1 (b, y) - ρF1 (a, y))) +
        (∫ x in a..b, (ρF2 (x, d) - ρF2 (x, c))) ≠ 0) ∧
      ((∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, Px (x, y) + Qy (x, y) < 0) →
        (∫ y in c..d, (ρF1 (b, y) - ρF1 (a, y))) +
        (∫ x in a..b, (ρF2 (x, d) - ρF2 (x, c))) ≠ 0)) ∧
    (∀ (V V' : ℝ → ℝ) (T : ℝ), 0 < T →
      (∀ t : ℝ, HasDerivAt V (V' t) t) → Continuous V' →
      (∀ t ∈ Set.Icc (0 : ℝ) T, V' t ≤ 0) →
      (∃ t ∈ Set.Ioo (0 : ℝ) T, V' t < 0) →
      V T ≠ V 0) ∧
    (∀ (x y x' y' : ℝ → ℝ) (μ : ℝ),
      (∀ t : ℝ, HasDerivAt x (x' t) t ∧ HasDerivAt y (y' t) t ∧
        x' t = y t ∧ y' t = -x t + μ * (1 - x t ^ 2) * y t) →
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => (x s ^ 2 + y s ^ 2) / 2)
        (μ * (1 - x t ^ 2) * y t ^ 2) t) ∧
    (∀ (x y : ℝ → ℝ) (μ T : ℝ), 0 < T → μ ≠ 0 →
      (∀ t : ℝ, HasDerivAt x (y t) t ∧ HasDerivAt y (-x t + μ * (1 - x t ^ 2) * y t) t) →
      Continuous (fun t : ℝ => (1 - x t ^ 2) * y t ^ 2) →
      x T = x 0 → y T = y 0 →
      (∫ t in (0 : ℝ)..T, (1 - x t ^ 2) * y t ^ 2) = 0 ∧
      ((∀ t ∈ Set.Icc (0 : ℝ) T, |x t| < 1) → ∀ t ∈ Set.Icc (0 : ℝ) T, y t = 0) ∧
      ((∀ t ∈ Set.Icc (0 : ℝ) T, 1 < |x t|) → ∀ t ∈ Set.Icc (0 : ℝ) T, y t = 0)) ∧
    (∀ r : ℝ, vdpHarmonicIntegral r = Real.pi * (1 - r ^ 2 / 4) ∧
      (0 < r → r < 2 → 0 < vdpHarmonicIntegral r) ∧
      (r = 2 → vdpHarmonicIntegral r = 0) ∧
      (2 < r → vdpHarmonicIntegral r < 0)) ∧
    (∀ {X : Type*} [MetricSpace X] [CompleteSpace X]
      (f : X → X) (lam ε : ℝ), 1 < lam → 0 ≤ ε →
      Function.Surjective f →
      (∀ x y : X, lam * dist x y ≤ dist (f x) (f y)) →
      ∀ x : ℕ → X, (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ ε) →
      ∃! y0 : X, ∀ n : ℕ, dist (f^[n] y0) (x n) ≤ ε / (lam - 1)) ∧
    (∀ {Xs Xu : Type*} [MetricSpace Xs] [CompleteSpace Xs]
      [MetricSpace Xu] [CompleteSpace Xu]
      (fs : Xs → Xs) (fu : Xu → Xu) (μ ε : ℝ), 0 ≤ μ → μ < 1 → 0 ≤ ε →
      (∀ a b : Xs, dist (fs a) (fs b) ≤ μ * dist a b) →
      Function.Surjective fu →
      (∀ a b : Xu, dist a b ≤ μ * dist (fu a) (fu b)) →
      ∀ (xs : ℤ → Xs) (xu : ℤ → Xu),
      (∀ n : ℤ, dist (fs (xs n)) (xs (n + 1)) ≤ ε) →
      (∀ n : ℤ, dist (fu (xu n)) (xu (n + 1)) ≤ ε) →
      ∃! y : ℤ → Xs × Xu,
        (∀ n : ℤ, y (n + 1) = (fs (y n).1, fu (y n).2)) ∧
        (∀ n : ℤ, dist (y n).1 (xs n) ≤ ε / (1 - μ) ∧
          dist (y n).2 (xu n) ≤ μ * ε / (1 - μ))) ∧
    (∀ lam ε : ℝ, 1 < lam → 0 ≤ ε →
      let f : ℝ → ℝ := fun x => lam * x
      let x : ℕ → ℝ := fun n => ε * (lam ^ n - 1) / (lam - 1)
      let y0 : ℝ := ε / (lam - 1)
      (∀ n : ℕ, dist (f (x n)) (x (n + 1)) = ε) ∧
      (∀ n : ℕ, dist (f^[n] y0) (x n) = ε / (lam - 1)))

theorem poincare_recurrence_hopf_ergodic_and_rotation :
    (∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (T : α → α) (A : Set α), MeasurePreserving T μ μ → MeasurableSet A →
      μ (A ∩ {x : α | ∀ n : ℕ, 1 ≤ n → T^[n] x ∉ A}) = 0 ∧
      μ (A ∩ {x : α | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → T^[n] x ∉ A}) = 0) ∧
    (∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (T : α → α) (f : α → ℝ) (N : ℕ), MeasurePreserving T μ μ → Measurable f → Integrable f μ →
      (∀ x : α, 0 < ergMaxPos T f N x ↔ ∃ k ∈ Finset.Icc 1 N, 0 < ergSum T f k x) ∧
      0 ≤ ∫ x in {x : α | 0 < ergMaxPos T f N x}, f x ∂μ) ∧
    (∀ (f : ℝ → ℝ), Monotone f → (∀ x : ℝ, f (x + 1) = f x + 1) →
      Tendsto (fun n : ℕ => circleSupDisp f n / (n : ℝ)) atTop (nhds (rotationNumber f)) ∧
      (∀ (n : ℕ) (x : ℝ), 1 ≤ n → |(f^[n] x - x) / (n : ℝ) - rotationNumber f| ≤ 1 / (n : ℝ)) ∧
      (∀ x : ℝ, Tendsto (fun n : ℕ => (f^[n] x - x) / (n : ℝ)) atTop (nhds (rotationNumber f))) ∧
      (∀ k : ℕ, 1 ≤ k → rotationNumber (f^[k]) = (k : ℝ) * rotationNumber f) ∧
      (∀ (x : ℝ) (p : ℤ) (q : ℕ), 1 ≤ q → f^[q] x = x + p →
        rotationNumber f = (p : ℝ) / (q : ℝ)) ∧
      (Irrational (rotationNumber f) →
        ∀ (x : ℝ) (p : ℤ) (q : ℕ), 1 ≤ q → f^[q] x ≠ x + p)) ∧
    (∀ (f g h : ℝ → ℝ),
      Monotone f → (∀ x : ℝ, f (x + 1) = f x + 1) →
      Monotone g → (∀ x : ℝ, g (x + 1) = g x + 1) →
      Monotone h → (∀ x : ℝ, h (x + 1) = h x + 1) →
      (∀ x : ℝ, h (f x) = g (h x)) →
      rotationNumber f = rotationNumber g)

theorem fisher_ess_wright_fisher_and_peskun :
    (∀ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (p : ℝ → Fin n → ℝ) (t : ℝ),
      Wᵀ = W → ∑ i : Fin n, p t i = 1 →
      (∀ i : Fin n, HasDerivAt (fun s => p s i)
        (p t i * ((W.mulVec (p t)) i - p t ⬝ᵥ W.mulVec (p t))) t) →
      let wbar := fun s => p s ⬝ᵥ W.mulVec (p s)
      let varW := ∑ i : Fin n, p t i * ((W.mulVec (p t)) i - wbar t) ^ 2
      HasDerivAt wbar (2 * varW) t ∧
      ((∀ i, 0 ≤ p t i) → 0 ≤ 2 * varW)) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (pStar : Fin n → ℝ) (p : ℝ → Fin n → ℝ) (t : ℝ),
      (∀ i, 0 ≤ pStar i) → ∑ i, pStar i = 1 →
      (∀ i, 0 < pStar i → 0 < p t i) →
      (∀ i, HasDerivAt (fun s => p s i)
        (p t i * ((A.mulVec (p t)) i - p t ⬝ᵥ A.mulVec (p t))) t) →
      HasDerivAt (fun s => ∑ i : Fin n, if 0 < pStar i then -pStar i * Real.log (p s i) else 0)
        (p t ⬝ᵥ A.mulVec (p t) - pStar ⬝ᵥ A.mulVec (p t)) t) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (pStar : Fin n → ℝ),
      (∀ i, 0 ≤ pStar i) → ∑ i, pStar i = 1 →
      (∀ q : Fin n → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → q ≠ pStar →
        q ⬝ᵥ A.mulVec pStar ≤ pStar ⬝ᵥ A.mulVec pStar ∧
        (q ⬝ᵥ A.mulVec pStar = pStar ⬝ᵥ A.mulVec pStar →
          q ⬝ᵥ A.mulVec q < pStar ⬝ᵥ A.mulVec q)) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → p ≠ pStar →
        (∑ i : Fin n, |p i - pStar i|) < δ → p ⬝ᵥ A.mulVec p < pStar ⬝ᵥ A.mulVec p) ∧
    (∀ V C : ℝ, 0 < V → 0 < C →
      let A : Matrix (Fin 2) (Fin 2) ℝ := ![![(V - C) / 2, V], ![0, V / 2]]
      (V < C → ∀ q : Fin 2 → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → q ≠ ![V / C, 1 - V / C] →
        q ⬝ᵥ A.mulVec ![V / C, 1 - V / C] = (![V / C, 1 - V / C] : Fin 2 → ℝ) ⬝ᵥ A.mulVec ![V / C, 1 - V / C] ∧
        q ⬝ᵥ A.mulVec q < (![V / C, 1 - V / C] : Fin 2 → ℝ) ⬝ᵥ A.mulVec q) ∧
      (C ≤ V → ∀ q : Fin 2 → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → q ≠ ![1, 0] →
        q ⬝ᵥ A.mulVec ![1, 0] ≤ (![1, 0] : Fin 2 → ℝ) ⬝ᵥ A.mulVec ![1, 0] ∧
        (q ⬝ᵥ A.mulVec ![1, 0] = (![1, 0] : Fin 2 → ℝ) ⬝ᵥ A.mulVec ![1, 0] →
          q ⬝ᵥ A.mulVec q < (![1, 0] : Fin 2 → ℝ) ⬝ᵥ A.mulVec q))) ∧
    (∀ (M : ℕ) (p : ℝ), 1 ≤ M →
      ∑ k ∈ Finset.range (M + 1), binomPMF M p k = 1 ∧
      ∑ k ∈ Finset.range (M + 1), ((k : ℝ) / M) * binomPMF M p k = p ∧
      ∑ k ∈ Finset.range (M + 1),
        (2 * ((k : ℝ) / M) * (1 - (k : ℝ) / M)) * binomPMF M p k =
        (1 - 1 / (M : ℝ)) * (2 * p * (1 - p))) ∧
    (∀ s p : ℝ,
      kimuraFix s 0 = 0 ∧ kimuraFix s 1 = 1 ∧
      HasDerivAt (fun q => kimuraFix s q)
        (if s = 0 then 1 else 2 * s * Real.exp (-2 * s * p) / (1 - Real.exp (-2 * s))) p ∧
      HasDerivAt (fun q => if s = 0 then 1 else 2 * s * Real.exp (-2 * s * q) / (1 - Real.exp (-2 * s)))
        (if s = 0 then 0 else -4 * s ^ 2 * Real.exp (-2 * s * p) / (1 - Real.exp (-2 * s))) p ∧
      (1 / 2 : ℝ) * (if s = 0 then 0 else -4 * s ^ 2 * Real.exp (-2 * s * p) / (1 - Real.exp (-2 * s))) +
        s * (if s = 0 then 1 else 2 * s * Real.exp (-2 * s * p) / (1 - Real.exp (-2 * s))) = 0 ∧
      Tendsto (fun σ : ℝ => kimuraFix σ p) (nhds 0) (nhds p) ∧
      (0 < s → 0 < p → p < 1 → p < kimuraFix s p)) ∧
    (∀ {S : Type*} [Fintype S] (π : S → ℝ) (P1 P2 : S → S → ℝ),
      (∀ x, 0 < π x) →
      (∀ x y, 0 ≤ P1 x y) → (∀ x, ∑ y : S, P1 x y = 1) → (∀ x y, π x * P1 x y = π y * P1 y x) →
      (∀ x y, 0 ≤ P2 x y) → (∀ x, ∑ y : S, P2 x y = 1) → (∀ x y, π x * P2 x y = π y * P2 y x) →
      (∀ x y, x ≠ y → P2 x y ≤ P1 x y) →
      (∀ f : S → ℝ, TheoryLab.NNSubRiemannian.D45.dirichlet P2 π f ≤
        TheoryLab.NNSubRiemannian.D45.dirichlet P1 π f) ∧
      (∀ (f g1 g2 : S → ℝ),
        (∀ x, g1 x - TheoryLab.NNSubRiemannian.D45.markovApply P1 g1 x = f x) →
        (∀ x, g2 x - TheoryLab.NNSubRiemannian.D45.markovApply P2 g2 x = f x) →
        2 * TheoryLab.NNSubRiemannian.D45.piInner π f g1 - TheoryLab.NNSubRiemannian.D45.piInner π f f ≤
        2 * TheoryLab.NNSubRiemannian.D45.piInner π f g2 - TheoryLab.NNSubRiemannian.D45.piInner π f f)) ∧
    (∀ {S : Type*} [Fintype S] [DecidableEq S] (π : S → ℝ) (Q α : S → S → ℝ),
      (∀ x, 0 < π x) →
      (∀ x y, 0 ≤ Q x y) → (∀ x, ∑ y : S, Q x y = 1) →
      (∀ x y, 0 ≤ α x y ∧ α x y ≤ 1) →
      (∀ x y, π x * Q x y * α x y = π y * Q y x * α y x) →
      (∀ x, ∑ y : S, mhKernel π Q x y = 1) ∧
      (∀ x y, π x * mhKernel π Q x y = π y * mhKernel π Q y x) ∧
      (∀ x y, x ≠ y → Q x y * α x y ≤ mhKernel π Q x y) ∧
      (∀ r : ℝ, 0 < r → r / (1 + r) < min 1 r))

theorem burgers_shadowing_ergodic_peskun_d56_witness :
    ((let f : ℝ → ℝ := fun u => u ^ 2 / 2
      let η : ℝ → ℝ := fun u => u ^ 2 / 2
      let q : ℝ → ℝ := fun u => u ^ 3 / 3
      rhSpeed f 1 0 = 1 / 2 ∧
      rhSpeed f 1 0 * (η 1 - η 0) + (q 0 - q 1) = -1 / 12 ∧
      rhSpeed f 0 1 * (η 0 - η 1) + (q 1 - q 0) = 1 / 12) ∧
    (vdpHarmonicIntegral 1 = 3 * Real.pi / 4 ∧
     vdpHarmonicIntegral 2 = 0 ∧
     vdpHarmonicIntegral 3 = -5 * Real.pi / 4) ∧
    (1 / 2 < kimuraFix 1 (1 / 2)) ∧
    (let π : Fin 2 → ℝ := ![1 / 3, 2 / 3]
     let Q : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
     let barker : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else π j / (π i + π j)
     let f : Fin 2 → ℝ := ![2, -1]
     mhKernel π Q 1 0 = 1 / 2 ∧ barker 1 0 = 1 / 3 ∧
     TheoryLab.NNSubRiemannian.D45.dirichlet barker π f <
       TheoryLab.NNSubRiemannian.D45.dirichlet (mhKernel π Q) π f))

```

### `A56` — A56 (`A-20` | NEW Level-2 Frontier: Hyperbolic / Poincaré Ball & Gromov `2 log 2`-Hyperbolicity, Converse Cayley `O(n) \ {-1} → so(n)` [Closing `A55` Gap!] + Rodrigues & Quaternion
*File*: `TheoryLab/NNSubRiemannian/A56HyperbolicQuaternionStiefelChebyshev.lean` (2527 lines | 5 theorems, 0 lemmas, 28 defs)

**Definitions**: `arcoshR`, `lorentzInner`, `IsHyperboloid`, `hypDist`, `lorentzToPoincare`, `poincareToLorentz`, `poincareDist`, `IsGromovHyperbolic`, `eucDist2`, `starDist`, `cross3`, `hat3`, `rodrigues`, `Quat4`, `qMul`, `qNeg`, `qNormSq`, `quatToMat`, ... (+10 more)

```lean
theorem hyperbolic_lorentz_poincare_and_gromov :
    (∀ {d : ℕ} (u v w : Fin (d + 1) → ℝ),
      IsHyperboloid u → IsHyperboloid v → IsHyperboloid w →
      lorentzInner u v ≤ -1 ∧
      0 ≤ hypDist u v ∧ (hypDist u v = 0 ↔ u = v) ∧
      hypDist u v = hypDist v u ∧
      hypDist u w ≤ hypDist u v + hypDist v w) ∧
    (∀ {d : ℕ} (u : Fin (d + 1) → ℝ), IsHyperboloid u →
      ∑ i : Fin d, (lorentzToPoincare u i) ^ 2 < 1 ∧
      poincareToLorentz (lorentzToPoincare u) = u) ∧
    (∀ {d : ℕ} (x y : Fin d → ℝ),
      ∑ i : Fin d, x i ^ 2 < 1 → ∑ i : Fin d, y i ^ 2 < 1 →
      IsHyperboloid (poincareToLorentz x) ∧
      lorentzToPoincare (poincareToLorentz x) = x ∧
      hypDist (poincareToLorentz x) (poincareToLorentz y) = poincareDist x y) ∧
    (∀ {d : ℕ} (u v z w : Fin (d + 1) → ℝ),
      IsHyperboloid u → IsHyperboloid v → IsHyperboloid z → IsHyperboloid w →
      Real.sinh (hypDist u z / 2) * Real.sinh (hypDist v w / 2) ≤
        Real.sinh (hypDist u v / 2) * Real.sinh (hypDist z w / 2) +
        Real.sinh (hypDist u w / 2) * Real.sinh (hypDist v z / 2)) ∧
    (∀ {d : ℕ} (u v z w : Fin (d + 1) → ℝ),
      IsHyperboloid u → IsHyperboloid v → IsHyperboloid z → IsHyperboloid w →
      hypDist u z + hypDist v w ≤
        max (hypDist u v + hypDist z w) (hypDist u w + hypDist z v) + 4 * Real.log 2) ∧
    (∀ {k : ℕ} (w : Fin k → ℝ), (∀ i, 0 ≤ w i) → IsGromovHyperbolic (starDist w) 0) ∧
    (∀ δ : ℝ, 0 ≤ δ → ¬ IsGromovHyperbolic eucDist2 δ)

theorem converse_cayley_rodrigues_and_quaternion_so3 :
    (∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ),
      Qᵀ * Q = 1 → IsUnit (1 + Q) →
      let A := A55.cayley Q
      Aᵀ = -A ∧ IsUnit (1 + A) ∧ A55.cayley A = Q ∧ Q.det = 1) ∧
    (∀ u v : Fin 3 → ℝ,
      (hat3 u)ᵀ = -hat3 u ∧
      (hat3 u).mulVec v = cross3 u v ∧
      hat3 u * hat3 v - hat3 v * hat3 u = hat3 (cross3 u v)) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = -A → ∃! u : Fin 3 → ℝ, hat3 u = A) ∧
    (∀ (u : Fin 3 → ℝ) (θ θ₁ θ₂ : ℝ), u ⬝ᵥ u = 1 →
      (∀ v : Fin 3 → ℝ, (rodrigues u θ).mulVec v =
        Real.cos θ • v + Real.sin θ • cross3 u v + ((1 - Real.cos θ) * (u ⬝ᵥ v)) • u) ∧
      (rodrigues u θ)ᵀ * rodrigues u θ = 1 ∧ (rodrigues u θ).det = 1 ∧
      rodrigues u 0 = 1 ∧
      rodrigues u θ₁ * rodrigues u θ₂ = rodrigues u (θ₁ + θ₂) ∧
      (rodrigues u θ).mulVec u = u ∧
      (rodrigues u θ).trace = 1 + 2 * Real.cos θ) ∧
    (∀ p q : Quat4,
      qNormSq (qMul p q) = qNormSq p * qNormSq q ∧
      quatToMat (qMul p q) = quatToMat p * quatToMat q) ∧
    (∀ q : Quat4, qNormSq q = 1 →
      (quatToMat q)ᵀ * quatToMat q = 1 ∧ (quatToMat q).det = 1 ∧
      (quatToMat q = 1 ↔ q = (1, 0, 0, 0) ∨ q = (-1, 0, 0, 0))) ∧
    (∀ q₁ q₂ : Quat4, qNormSq q₁ = 1 → qNormSq q₂ = 1 →
      (quatToMat q₁ = quatToMat q₂ ↔ q₁ = q₂ ∨ q₁ = qNeg q₂)) ∧
    (∀ (u : Fin 3 → ℝ) (θ : ℝ), u ⬝ᵥ u = 1 →
      quatToMat (Real.cos (θ / 2), Real.sin (θ / 2) * u 0,
        Real.sin (θ / 2) * u 1, Real.sin (θ / 2) * u 2) = rodrigues u θ)

theorem stiefel_and_grassmannian_geometry :
    (∀ {n p : ℕ} (U G H Z : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U →
      IsStiefelTan U (stiefelProj U G) ∧
      stiefelProj U (stiefelProj U G) = stiefelProj U G ∧
      frobInner (stiefelProj U G) H = frobInner G (stiefelProj U H) ∧
      (IsStiefelTan U Z →
        frobInner (G - stiefelProj U G) Z = 0 ∧
        frobInner G Z = frobInner (stiefelProj U G) Z) ∧
      frobNormSq G = frobNormSq (stiefelProj U G) + frobNormSq (G - stiefelProj U G)) ∧
    (∀ {n p : ℕ} (Q W : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin p) (Fin p) ℝ),
      IsStiefel Q → IsStiefel W → S.IsHermitian →
      (∀ v : Fin p → ℝ, 0 ≤ v ⬝ᵥ S.mulVec v) →
      frobNormSq (Q - Q * S) ≤ frobNormSq (W - Q * S) ∧
      ((∀ v : Fin p → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S.mulVec v) →
        (frobNormSq (Q - Q * S) = frobNormSq (W - Q * S) ↔ W = Q))) ∧
    (∀ {n p : ℕ} (U V : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ),
      Rᵀ * R = 1 → (U * R) * (U * R)ᵀ = U * Uᵀ) ∧
    (∀ {n p : ℕ} (U V : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U → IsStiefel V →
      (U * Uᵀ = V * Vᵀ ↔ ∃ R : Matrix (Fin p) (Fin p) ℝ, Rᵀ * R = 1 ∧ V = U * R)) ∧
    (∀ {n p : ℕ} (U V W : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U → IsStiefel V → IsStiefel W →
      grassDistSq U V = (p : ℝ) - frobNormSq (Uᵀ * V) ∧
      0 ≤ grassDistSq U V ∧ grassDistSq U V ≤ (p : ℝ) ∧
      (grassDistSq U V = 0 ↔ U * Uᵀ = V * Vᵀ) ∧
      (grassDistSq U V = (p : ℝ) ↔ Uᵀ * V = 0) ∧
      Real.sqrt (grassDistSq U W) ≤ Real.sqrt (grassDistSq U V) + Real.sqrt (grassDistSq V W)) ∧
    (∀ {n p : ℕ} (U Z : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U → IsStiefelTan U Z →
      let Vpart := U * (Uᵀ * Z)
      let Hpart := Z - Vpart
      Z = Vpart + Hpart ∧ (Uᵀ * Z)ᵀ = -(Uᵀ * Z) ∧ Uᵀ * Hpart = 0 ∧
      frobInner Vpart Hpart = 0)

theorem chebyshev_minimax_and_christoffel_darboux :
    (∀ (n : ℕ) (θ : ℝ), (chebT n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (chebT n).natDegree = n ∧ (chebT n).leadingCoeff = (2 : ℝ) ^ (n - 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(chebT n).eval x| ≤ 1) ∧
      (∀ k : ℕ, k ≤ n → (chebT n).eval (Real.cos ((k : ℝ) * Real.pi / n)) = (-1 : ℝ) ^ k)) ∧
    (∀ (n : ℕ) (p : Polynomial ℝ), 1 ≤ n → p.Monic → p.natDegree = n →
      (∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 / (2 : ℝ) ^ (n - 1) ≤ |p.eval x|) ∧
      ((∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1 / (2 : ℝ) ^ (n - 1)) →
        p = Polynomial.C (1 / (2 : ℝ) ^ (n - 1)) * chebT n)) ∧
    (∀ (n : ℕ) (p : Polynomial ℝ) (y : ℝ), 1 ≤ n → p.natDegree ≤ n →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) → 1 ≤ |y| →
      |p.eval y| ≤ |(chebT n).eval y|) ∧
    (∀ (α β : ℕ → ℝ) (h0 : ℝ), 0 < h0 → (∀ k : ℕ, 0 < β (k + 1)) →
      ∀ (n : ℕ) (x y : ℝ),
        (x - y) * ∑ k ∈ Finset.range (n + 1),
            (orthPoly α β k).eval x * (orthPoly α β k).eval y / orthNorm h0 β k =
          ((orthPoly α β (n + 1)).eval x * (orthPoly α β n).eval y -
            (orthPoly α β n).eval x * (orthPoly α β (n + 1)).eval y) / orthNorm h0 β n) ∧
    (∀ (α β : ℕ → ℝ) (h0 : ℝ), 0 < h0 → (∀ k : ℕ, 0 < β (k + 1)) →
      ∀ (n : ℕ) (x : ℝ),
        0 < ∑ k ∈ Finset.range (n + 1), ((orthPoly α β k).eval x) ^ 2 / orthNorm h0 β k ∧
        ∑ k ∈ Finset.range (n + 1), ((orthPoly α β k).eval x) ^ 2 / orthNorm h0 β k =
          ((orthPoly α β (n + 1)).derivative.eval x * (orthPoly α β n).eval x -
            (orthPoly α β n).derivative.eval x * (orthPoly α β (n + 1)).eval x) /
              orthNorm h0 β n ∧
        ((orthPoly α β (n + 1)).eval x = 0 → (orthPoly α β (n + 1)).derivative.eval x ≠ 0)) ∧
    (∀ (N i j : ℕ), 1 ≤ N → i < N → j < N →
      ∑ k : Fin N,
        (chebT i).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * N))) *
        (chebT j).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * N))) =
        if i = j then (if i = 0 then (N : ℝ) else (N : ℝ) / 2) else 0)

theorem hyperbolic_quat_stiefel_cheb_a56_witness :
    (let x : Fin 1 → ℝ := ![1 / 2]
     poincareToLorentz x = ![5 / 3, 4 / 3] ∧
     hypDist (Fin.cons 1 (fun _ => 0)) (poincareToLorentz x) = Real.log 3) ∧
    (let e2 : Fin 3 → ℝ := ![0, 0, 1]
     rodrigues e2 (Real.pi / 2) = ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] ∧
     quatToMat (Real.sqrt 2 / 2, 0, 0, Real.sqrt 2 / 2) = rodrigues e2 (Real.pi / 2) ∧
     (rodrigues e2 (Real.pi / 2)).trace = 1) ∧
    (let U : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![0], ![0]]
     let V : Matrix (Fin 3) (Fin 1) ℝ := ![![0], ![1], ![0]]
     grassDistSq U V = 1) ∧
    ((chebT 2).eval 1 = 1 ∧ (chebT 2).eval 0 = -1 ∧ (chebT 2).eval (-1) = 1 ∧
     (chebT 2).eval 2 = 7 ∧
     (∑ k : Fin 2,
       (chebT 1).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / 4)) *
       (chebT 0).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / 4)) = 0) ∧
     (∑ k : Fin 2,
       (chebT 1).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / 4)) ^ 2 = 1))

```

### `M55` — M55 (`M-20` | NEW Level-2 Frontier: Shearer–Han / Loomis–Whitney Entropy Bounds, Complete Rényi Divergence Theory & DPI, Kiefer–Wolfowitz D/G-Optimality Equivalence [Cross-Pillar `
*File*: `TheoryLab/NNSubRiemannian/M55ShearerRenyiKWAndKirchhoff.lean` (2668 lines | 5 theorems, 0 lemmas, 16 defs)

**Definitions**: `restrict`, `marg`, `marg1`, `shannonEnt`, `renyiSum`, `renyiDiv`, `klDivM55`, `IsSimplex`, `infoMat`, `levScore`, `IsSPD`, `GraphEdge`, `redInc`, `redLap`, `edgeRel`, `IsSpanningTree`

```lean
theorem shearer_han_and_loomis_whitney {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] :
    (∀ {m k : ℕ} (p : (Fin n → α) → ℝ) (S : Fin m → Finset (Fin n)),
      (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      (∀ i : Fin n, k ≤ (Finset.univ.filter (fun j : Fin m => i ∈ S j)).card) →
      (k : ℝ) * shannonEnt p ≤ ∑ j : Fin m, shannonEnt (marg p (S j))) ∧
    (∀ (p : (Fin n → α) → ℝ),
      (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      ((n - 1 : ℕ) : ℝ) * shannonEnt p ≤
        ∑ i : Fin n, shannonEnt (marg p (Finset.univ.erase i))) ∧
    (∀ (p : (Fin n → α) → ℝ),
      (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      shannonEnt p ≤ ∑ i : Fin n, shannonEnt (marg p {i}) ∧
      (shannonEnt p = ∑ i : Fin n, shannonEnt (marg p {i}) ↔
        ∀ x : Fin n → α, p x = ∏ i : Fin n, marg1 p i (x i))) ∧
    (∀ {m k : ℕ} (A : Finset (Fin n → α)) (S : Fin m → Finset (Fin n)),
      A.Nonempty →
      (∀ i : Fin n, k ≤ (Finset.univ.filter (fun j : Fin m => i ∈ S j)).card) →
      A.card ^ k ≤ ∏ j : Fin m, (A.image (restrict (S j))).card) ∧
    (∀ (A : Finset (Fin n → α)),
      A.Nonempty →
      A.card ^ (n - 1) ≤ ∏ i : Fin n, (A.image (restrict (Finset.univ.erase i))).card)

theorem renyi_divergence_complete_theory {n : ℕ}
    (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) (hsupp : ∀ i, 0 < p i → 0 < q i) :
    (∀ α : ℝ, 0 < α → α ≠ 1 → 0 ≤ renyiDiv α p q ∧ (renyiDiv α p q = 0 ↔ p = q)) ∧
    (∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ ≤ α₂ → α₁ ≠ 1 → α₂ ≠ 1 →
      renyiDiv α₁ p q ≤ renyiDiv α₂ p q) ∧
    (∀ α : ℝ, 0 < α → α < 1 → renyiDiv α p q ≤ klDivM55 p q) ∧
    (∀ α : ℝ, 1 < α → klDivM55 p q ≤ renyiDiv α p q) ∧
    Filter.Tendsto (fun α => renyiDiv α p q) (nhdsWithin 1 {1}ᶜ) (nhds (klDivM55 p q)) ∧
    (∃ (hS : (Finset.univ.filter (fun i : Fin n => 0 < p i)).Nonempty),
      let M := (Finset.univ.filter (fun i : Fin n => 0 < p i)).sup' hS (fun i => p i / q i)
      Filter.Tendsto (fun α => renyiDiv α p q) Filter.atTop (nhds (Real.log M))) ∧
    renyiDiv (1 / 2) p q = -2 * Real.log (∑ i : Fin n, Real.sqrt (p i * q i)) ∧
    ((∀ i, 0 < q i) → Real.exp (renyiDiv 2 p q) = 1 + ∑ i : Fin n, (p i - q i) ^ 2 / q i) ∧
    (∀ {k : ℕ} (α : ℝ) (p₂ q₂ : Fin k → ℝ), α ≠ 1 →
      (∀ j, 0 ≤ p₂ j) → (∀ j, 0 ≤ q₂ j) →
      0 < renyiSum α p q → 0 < renyiSum α p₂ q₂ →
      renyiDiv α (fun x : Fin n × Fin k => p x.1 * p₂ x.2)
                 (fun x : Fin n × Fin k => q x.1 * q₂ x.2) =
        renyiDiv α p q + renyiDiv α p₂ q₂) ∧
    (∀ {k : ℕ} (α : ℝ) (K : Fin n → Fin k → ℝ), 0 < α → α ≠ 1 →
      (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) →
      renyiDiv α (fun j => ∑ i, p i * K i j) (fun j => ∑ i, q i * K i j) ≤ renyiDiv α p q)

theorem kiefer_wolfowitz_equivalence {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (x : Fin m → Fin d → ℝ)
    (hspan : ∀ v : Fin d → ℝ, v ≠ 0 → ∃ i : Fin m, x i ⬝ᵥ v ≠ 0) :
    (∃ wStar : Fin m → ℝ, IsSimplex m wStar ∧ IsSPD (infoMat x wStar) ∧
      ∀ w : Fin m → ℝ, IsSimplex m w → (infoMat x w).det ≤ (infoMat x wStar).det) ∧
    (∀ wStar : Fin m → ℝ, IsSimplex m wStar → IsSPD (infoMat x wStar) →
      let isDOpt := ∀ w : Fin m → ℝ, IsSimplex m w → (infoMat x w).det ≤ (infoMat x wStar).det
      let isLevBound := ∀ i : Fin m, levScore x wStar i ≤ (d : ℝ)
      let isGOpt := ∀ w : Fin m → ℝ, IsSimplex m w → IsSPD (infoMat x w) →
        ∀ i : Fin m, ∃ j : Fin m, levScore x wStar i ≤ levScore x w j
      (isDOpt ↔ isLevBound) ∧ (isLevBound ↔ isGOpt) ∧
      (isLevBound → ∀ i : Fin m, 0 < wStar i → levScore x wStar i = (d : ℝ))) ∧
    (∀ w₁ w₂ : Fin m → ℝ, IsSimplex m w₁ → IsSimplex m w₂ →
      IsSPD (infoMat x w₁) → IsSPD (infoMat x w₂) →
      (∀ w, IsSimplex m w → (infoMat x w).det ≤ (infoMat x w₁).det) →
      (∀ w, IsSimplex m w → (infoMat x w).det ≤ (infoMat x w₂).det) →
      infoMat x w₁ = infoMat x w₂) ∧
    (∀ w : Fin m → ℝ, IsSimplex m w → IsSPD (infoMat x w) →
      ∑ i : Fin m, w i * levScore x w i = (d : ℝ) ∧
      ∃ j : Fin m, (d : ℝ) ≤ levScore x w j) ∧
    (∀ wStar : Fin m → ℝ, IsSimplex m wStar → IsSPD (infoMat x wStar) →
      (∀ i : Fin m, levScore x wStar i ≤ (d : ℝ)) →
      let Eopt := (d : ℝ)⁻¹ • (infoMat x wStar)⁻¹
      (∀ i : Fin m, x i ⬝ᵥ Eopt.mulVec (x i) ≤ 1) ∧
      (∀ E : Matrix (Fin d) (Fin d) ℝ, IsSPD E →
        (∀ i : Fin m, x i ⬝ᵥ E.mulVec (x i) ≤ 1) → E.det ≤ Eopt.det))

theorem kirchhoff_matrix_tree_and_cayley :
    (∀ (k : ℕ) (w : GraphEdge (k + 1) → ℝ),
      (redLap k w).det =
        ∑ T ∈ (Finset.univ : Finset (GraphEdge (k + 1))).powerset.filter (IsSpanningTree k),
          ∏ e ∈ T, w e) ∧
    (∀ (k : ℕ), 1 ≤ k →
      ((Finset.univ : Finset (GraphEdge (k + 1))).powerset.filter (IsSpanningTree k)).card =
        (k + 1) ^ (k - 1))

theorem shearer_renyi_kw_kirchhoff_m55_witness :
    (let cube : Finset (Fin 3 → Bool) := Finset.univ
     let diag : Finset (Fin 3 → Bool) := {fun _ => false, fun _ => true}
     cube.card ^ 2 = ∏ i : Fin 3, (cube.image (restrict (Finset.univ.erase i))).card ∧
     diag.card ^ 2 < ∏ i : Fin 3, (diag.image (restrict (Finset.univ.erase i))).card) ∧
    (let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     renyiDiv (1 / 2) p q ≤ klDivM55 p q ∧
     klDivM55 p q ≤ renyiDiv 2 p q ∧
     renyiDiv 2 p q = Real.log (5 / 4) ∧
     Real.log (5 / 4) < Real.log (3 / 2)) ∧
    (let x : Fin 3 → Fin 2 → ℝ :=
       ![![1, 0], ![-1 / 2, Real.sqrt 3 / 2], ![-1 / 2, -Real.sqrt 3 / 2]]
     let wStar : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
     infoMat x wStar = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
     (∀ i : Fin 3, levScore x wStar i = 2) ∧
     (∀ w : Fin 3 → ℝ, IsSimplex 3 w → (infoMat x w).det ≤ (infoMat x wStar).det)) ∧
    (((Finset.univ : Finset (GraphEdge 4)).powerset.filter (IsSpanningTree 3)).card = 16 ∧
     ∀ a b c : ℝ,
       Matrix.det ![![a + b, -b], ![-b, b + c]] = a * b + b * c + a * c)

```
