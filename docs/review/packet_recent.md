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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `acbc7ca`, committed `2026-12-28 05:34:17 +0000`)
- **Generated**: `2026-12-28 05:39 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 222 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `222` Lean files (`163,610` lines), **`1402`** public `theorem` declarations, **`550`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=47 (Architecture) | `O`=48 (Optimizers) | `D`=47 (Dynamics & Generalization) | `M`=47 (Macro Effective Theory) | Base=2

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O48` — O48 (`O-13` | NEW Level-2 Frontier: Constrained Optimization, KKT, Self-Concordant Barriers & Frank–Wolfe)
*File*: `TheoryLab/NNSubRiemannian/O48KKTSelfConcordanceAndFrankWolfe.lean` (1296 lines | 4 theorems, 7 lemmas, 6 defs)

**Definitions**: `lagrangian`, `IsKKTSaddle`, `exactL1Penalty`, `quadL2Penalty`, `IsSelfConcordant1D`, `scOmega`

```lean
theorem kkt_saddle_and_penalty_dichotomy :
    (∀ {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ) (xStar : X) (lamStar : Fin m → ℝ),
      IsKKTSaddle f g xStar lamStar ↔
        (∀ i, g i xStar ≤ 0) ∧ (∀ i, 0 ≤ lamStar i) ∧
        (∀ x lam, (∀ i, 0 ≤ lam i) →
          lagrangian f g xStar lam ≤ lagrangian f g xStar lamStar ∧
          lagrangian f g xStar lamStar ≤ lagrangian f g x lamStar)) ∧
    (∀ {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ) (xStar : X) (lamStar : Fin m → ℝ),
      IsKKTSaddle f g xStar lamStar →
      (∀ x, (∀ i, g i x ≤ 0) → f xStar ≤ f x) ∧
      (∀ x lam, (∀ i, g i x ≤ 0) → (∀ i, 0 ≤ lam i) →
        lagrangian f g xStar lam ≤ f xStar ∧ f xStar ≤ f x)) ∧
    (∀ {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ) (xStar : X) (lamStar : Fin m → ℝ)
      (rho : ℝ),
      IsKKTSaddle f g xStar lamStar →
      (∀ i, lamStar i ≤ rho) →
      (∀ x, exactL1Penalty f g rho xStar ≤ exactL1Penalty f g rho x) ∧
      ((∀ i, lamStar i < rho) →
        ∀ x, (∀ y, exactL1Penalty f g rho x ≤ exactL1Penalty f g rho y) →
          (∀ i, g i x ≤ 0) ∧ f x = f xStar)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
      (f : E → ℝ) (g : Fin m → E → ℝ) (xStar v : E) (df : ℝ) (dg : Fin m → ℝ),
      (∀ i, g i xStar ≤ 0) →
      HasDerivAt (fun t : ℝ => f (xStar + t • v)) df 0 →
      (∀ i, HasDerivAt (fun t : ℝ => g i (xStar + t • v)) (dg i) 0) →
      df < 0 →
      ∀ rho : ℝ, ¬ ∀ x : E, quadL2Penalty f g rho xStar ≤ quadL2Penalty f g rho x) ∧
    (∀ {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ) (xStar xRho : X)
      (lamStar : Fin m → ℝ) (rho : ℝ),
      0 < rho →
      IsKKTSaddle f g xStar lamStar →
      quadL2Penalty f g rho xRho ≤ quadL2Penalty f g rho xStar →
      ∑ i : Fin m, (max 0 (g i xRho)) ^ 2 ≤ 4 * (∑ i : Fin m, (lamStar i) ^ 2) / rho ^ 2) ∧
    (∀ a μ rho : ℝ, 0 < a → 0 ≤ μ → 0 < rho →
      (∀ r : ℝ, r < a → ∀ M : ℝ, ∃ x : ℝ, 0 ≤ x ∧
        exactL1Penalty (fun t => -a * t) (fun _ : Fin 1 => fun t => t) r x < M) ∧
      (let xRho := a / (μ + rho)
       0 < xRho ∧
       (∀ x : ℝ,
         quadL2Penalty (fun t => (μ / 2) * t ^ 2 - a * t) (fun _ : Fin 1 => fun t => t) rho xRho ≤
         quadL2Penalty (fun t => (μ / 2) * t ^ 2 - a * t) (fun _ : Fin 1 => fun t => t) rho x)))

theorem self_concordant_barriers_and_newton :
    IsSelfConcordant1D (fun x => -Real.log x) (fun x => -(x⁻¹)) (fun x => (x ^ 2)⁻¹)
      (fun x => -2 * (x ^ 3)⁻¹) (Set.Ioi 0) ∧
    (∀ {f f' f'' f''' g g' g'' g''' : ℝ → ℝ} {I : Set ℝ},
      IsSelfConcordant1D f f' f'' f''' I →
      IsSelfConcordant1D g g' g'' g''' I →
      IsSelfConcordant1D (fun x => f x + g x) (fun x => f' x + g' x)
        (fun x => f'' x + g'' x) (fun x => f''' x + g''' x) I) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
      (a : Fin m → E) (b : Fin m → ℝ) (x y : E),
      (∀ i, 0 < b i - inner ℝ (a i) x) →
      (∑ i : Fin m, (inner ℝ (a i) (y - x) / (b i - inner ℝ (a i) x)) ^ 2) < 1 →
      ∀ i, 0 < b i - inner ℝ (a i) y) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
      (a : Fin m → E) (b : Fin m → ℝ) (x v : E) (I : Set ℝ),
      (∀ t ∈ I, ∀ i, 0 < b i - inner ℝ (a i) (x + t • v)) →
      (∃ i, inner ℝ (a i) v ≠ 0) →
      IsSelfConcordant1D
        (fun t => -∑ i : Fin m, Real.log (b i - inner ℝ (a i) (x + t • v)))
        (fun t => ∑ i : Fin m, inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v)))
        (fun t => ∑ i : Fin m, (inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v))) ^ 2)
        (fun t => 2 * ∑ i : Fin m, (inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v))) ^ 3) I) ∧
    (∀ (f f' f'' f''' : ℝ → ℝ),
      0 < f'' 0 →
      let lam := |f' 0| / Real.sqrt (f'' 0)
      let xPlus := -(1 / (1 + lam)) * (f' 0 / f'' 0)
      IsSelfConcordant1D f f' f'' f''' (Set.uIcc 0 xPlus) →
      f xPlus ≤ f 0 - scOmega lam) ∧
    (∀ (f f' f'' f''' : ℝ → ℝ),
      0 < f'' 0 →
      let lam := |f' 0| / Real.sqrt (f'' 0)
      let d := -f' 0 / f'' 0
      lam < 1 →
      IsSelfConcordant1D f f' f'' f''' (Set.uIcc 0 d) →
      let lamPlus := |f' d| / Real.sqrt (f'' d)
      lamPlus ≤ lam ^ 2 * (1 + lam) / (1 - lam) ∧
      lam ^ 2 * (1 + lam) / (1 - lam) ≤ (lam / (1 - lam)) ^ 2 ∧
      (0 < lam → lam < (3 - Real.sqrt 5) / 2 → lamPlus < lam)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
      (f : E → ℝ) (gradF : E → E) (a : Fin m → E) (b : Fin m → ℝ)
      (xMu x : E) (μ : ℝ),
      0 < μ →
      (∀ i, 0 < b i - inner ℝ (a i) xMu) →
      (∀ i, inner ℝ (a i) x ≤ b i) →
      f xMu + inner ℝ (gradF xMu) (x - xMu) ≤ f x →
      gradF xMu + μ • ∑ i : Fin m, (1 / (b i - inner ℝ (a i) xMu)) • a i = 0 →
      f xMu - f x ≤ (m : ℝ) * μ)

theorem frank_wolfe_rate_sparsity_and_lower_bound :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (gradF : E → E) (C : Set E) (x s xStar : E),
      xStar ∈ C →
      f x + inner ℝ (gradF x) (xStar - x) ≤ f xStar →
      (∀ y ∈ C, inner ℝ (gradF x) (x - y) ≤ inner ℝ (gradF x) (x - s)) →
      f x - f xStar ≤ inner ℝ (gradF x) (x - s)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (gradF : E → E) (C : Set E) (x s : ℕ → E) (xStar : E) (L D : ℝ),
      0 ≤ L → 0 ≤ D → xStar ∈ C →
      (∀ t, x t ∈ C ∧ s t ∈ C) →
      (∀ u ∈ C, ∀ v ∈ C, ‖u - v‖ ≤ D) →
      (∀ u v, f v ≤ f u + inner ℝ (gradF u) (v - u) + (L / 2) * ‖v - u‖ ^ 2) →
      (∀ u, f u + inner ℝ (gradF u) (xStar - u) ≤ f xStar) →
      (∀ t, ∀ y ∈ C, inner ℝ (gradF (x t)) (x t - y) ≤ inner ℝ (gradF (x t)) (x t - s t)) →
      (∀ t, x (t + 1) = (1 - 2 / ((t : ℝ) + 2)) • x t + (2 / ((t : ℝ) + 2)) • s t) →
      ∀ T : ℕ, 1 ≤ T → f (x T) - f xStar ≤ 2 * L * D ^ 2 / ((T : ℝ) + 2)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (x s : ℕ → E) (γ : ℕ → ℝ),
      (∀ t, 0 ≤ γ t ∧ γ t ≤ 1) →
      (∀ t, x (t + 1) = (1 - γ t) • x t + γ t • s t) →
      ∀ T : ℕ, ∃ (supp : Finset E) (w : E → ℝ),
        supp.card ≤ T + 1 ∧
        (∀ v ∈ supp, 0 ≤ w v) ∧
        (∑ v ∈ supp, w v = 1) ∧
        (∑ v ∈ supp, w v • v = x T)) ∧
    (∀ (d k : ℕ) (S : Finset (Fin d)) (x : Fin d → ℝ),
      S.card = k → 1 ≤ k → k ≤ d →
      (∀ i, 0 ≤ x i) → (∑ i : Fin d, x i = 1) →
      (∀ i, i ∉ S → x i = 0) →
      ((d : ℝ) - (k : ℝ)) / (2 * (d : ℝ) * (k : ℝ)) ≤
        (1 / 2 : ℝ) * ∑ i : Fin d, (x i - 1 / (d : ℝ)) ^ 2 ∧
      (∀ T : ℕ, k ≤ T + 1 → 2 * (T + 1) ≤ d →
        1 / (4 * ((T : ℝ) + 1)) ≤ (1 / 2 : ℝ) * ∑ i : Fin d, (x i - 1 / (d : ℝ)) ^ 2))

theorem kkt_sc_fw_o48_witness :
    ((∀ x : ℝ, exactL1Penalty (fun t => -2 * t) (fun _ : Fin 1 => fun t => t) 3 0 ≤
        exactL1Penalty (fun t => -2 * t) (fun _ : Fin 1 => fun t => t) 3 x) ∧
     exactL1Penalty (fun t => -2 * t) (fun _ : Fin 1 => fun t => t) 1 10 = -10 ∧
     (∀ rho : ℝ, 0 < rho →
       quadL2Penalty (fun t => -2 * t) (fun _ : Fin 1 => fun t => t) rho (2 / rho) = -2 / rho ∧
       -2 / rho < 0)) ∧
    (|-2 * ((1 / 2 : ℝ) ^ 3)⁻¹| = 2 * ((1 / 2 : ℝ) ^ 2)⁻¹ * Real.sqrt ((1 / 2 : ℝ) ^ 2)⁻¹ ∧
     ((-Real.log 1 + 2 * 1) - (-Real.log (1 / 2) + 2 * (1 / 2)) = scOmega 1) ∧
     ((1 / 4 : ℝ) ^ 2 * (1 + 1 / 4) / (1 - 1 / 4) < 1 / 4)) ∧
    (∀ (S : Finset (Fin 8)) (x : Fin 8 → ℝ),
      S.card ≤ 4 → 1 ≤ S.card →
      (∀ i, 0 ≤ x i) → (∑ i : Fin 8, x i = 1) → (∀ i, i ∉ S → x i = 0) →
      (1 / 16 : ℝ) ≤ (1 / 2 : ℝ) * ∑ i : Fin 8, (x i - 1 / 8) ^ 2 ∧
      (2 * (1 : ℝ) * 2 / ((3 : ℝ) + 2) = 4 / 5))

```

### `D47` — D47 (`D-13` | NEW Level-2 Frontier: Contraction Theory, Planar Non-Oscillation & Kuramoto Synchronization)
*File*: `TheoryLab/NNSubRiemannian/D47ContractionKuramotoAndAdler.lean` (997 lines | 4 theorems, 2 lemmas, 5 defs)

**Definitions**: `kuramotoField`, `kuramotoPot`, `orderParamSq`, `phaseVar`, `adlerAntideriv`

```lean
theorem contraction_entrainment_and_bendixson :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (F : ℝ → E → E) (c : ℝ) (x y : ℝ → E),
      (∀ t : ℝ, 0 ≤ t → ∀ a b : E, inner ℝ (a - b) (F t a - F t b) ≤ -c * ‖a - b‖ ^ 2) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt x (F t (x t)) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt y (F t (y t)) t) →
      ∀ t : ℝ, 0 ≤ t → ‖x t - y t‖ ^ 2 ≤ Real.exp (-2 * c * t) * ‖x 0 - y 0‖ ^ 2) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (F : E → E) (c : ℝ) (xStar yStar : E),
      0 < c →
      (∀ a b : E, inner ℝ (a - b) (F a - F b) ≤ -c * ‖a - b‖ ^ 2) →
      F xStar = 0 → F yStar = 0 → xStar = yStar) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (F : ℝ → E → E) (d : ℝ → E) (c D : ℝ) (x y : ℝ → E),
      0 < c → 0 ≤ D →
      (∀ t : ℝ, 0 ≤ t → ∀ a b : E, inner ℝ (a - b) (F t a - F t b) ≤ -c * ‖a - b‖ ^ 2) →
      (∀ t : ℝ, 0 ≤ t → ‖d t‖ ≤ D) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt x (F t (x t) + d t) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt y (F t (y t)) t) →
      ∀ t : ℝ, 0 ≤ t →
        ‖x t - y t‖ ≤ Real.exp (-c * t) * ‖x 0 - y 0‖ + (D / c) * (1 - Real.exp (-c * t))) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (Φ : E → E) (c T : ℝ),
      0 < c → 0 < T →
      (∀ a b : E, ‖Φ a - Φ b‖ ≤ Real.exp (-c * T) * ‖a - b‖) →
      ∃! xStar : E, Φ xStar = xStar ∧
        ∀ x₀ : E, ∀ k : ℕ, ‖Φ^[k] x₀ - xStar‖ ≤ Real.exp (-c * (k : ℝ) * T) * ‖x₀ - xStar‖) ∧
    (∀ (f₁ f₂ ρ divRhoF : ℝ × ℝ → ℝ) (I : ℝ) (T : ℝ) (γ : ℝ → ℝ × ℝ),
      0 < T →
      (∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s => (γ s).1) (f₁ (γ t)) t ∧
        HasDerivAt (fun s => (γ s).2) (f₂ (γ t)) t) →
      I < 0 →
      (I = ∫ t in (0 : ℝ)..T,
        ρ (γ t) * (f₁ (γ t) * f₂ (γ t) - f₂ (γ t) * f₁ (γ t))) → False)

theorem kuramoto_gradient_order_and_hemisphere_locking {N : ℕ} (hN : 0 < N)
    (K : ℝ) (ω : Fin N → ℝ) (θ : ℝ → Fin N → ℝ)
    (hODE : ∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun s => θ s i) (kuramotoField N K ω (θ t) i) t) :
    (∀ t : ℝ,
      HasDerivAt (fun s => (1 / (N : ℝ)) * ∑ i : Fin N, θ s i)
        ((1 / (N : ℝ)) * ∑ i : Fin N, ω i) t) ∧
    (∀ t : ℝ,
      HasDerivAt (fun s => kuramotoPot N K ω (θ s))
        (-(∑ i : Fin N, (kuramotoField N K ω (θ t) i) ^ 2)) t) ∧
    (∀ ω₀ : ℝ, 0 < K → ω = (fun _ => ω₀) → ∀ t : ℝ,
      HasDerivAt (fun s => orderParamSq N (θ s))
        ((2 / ((N : ℝ) * K)) * ∑ i : Fin N, (kuramotoField N K ω (θ t) i - ω₀) ^ 2) t ∧
      0 ≤ (2 / ((N : ℝ) * K)) * ∑ i : Fin N, (kuramotoField N K ω (θ t) i - ω₀) ^ 2) ∧
    (∀ ω₀ δ : ℝ, 0 < K → 0 < δ → δ < Real.pi → ω = (fun _ => ω₀) →
      ∀ t : ℝ, 0 ≤ t →
      (∀ s ∈ Set.Icc 0 t, ∀ i j : Fin N, |θ s i - θ s j| ≤ Real.pi - δ) →
      phaseVar N (θ t) ≤
        Real.exp (-2 * K * (Real.sin δ / (Real.pi - δ)) * t) * phaseVar N (θ 0))

theorem adler_bifurcation_and_two_oscillator_period :
    (∀ (K : ℝ) (ω : Fin 2 → ℝ) (θ : ℝ → Fin 2 → ℝ),
      (∀ t i, HasDerivAt (fun s => θ s i) (kuramotoField 2 K ω (θ t) i) t) →
      ∀ t, HasDerivAt (fun s => θ s 0 - θ s 1)
        ((ω 0 - ω 1) - K * Real.sin (θ t 0 - θ t 1)) t) ∧
    (∀ dω K : ℝ, |dω| < K →
      let φStar := Real.arcsin (dω / K)
      let lam := Real.sqrt (K ^ 2 - dω ^ 2)
      0 < lam ∧
      (-Real.pi / 2 < φStar ∧ φStar < Real.pi / 2) ∧
      (dω - K * Real.sin φStar = 0 ∧
       HasDerivAt (fun φ => dω - K * Real.sin φ) (-lam) φStar) ∧
      (dω - K * Real.sin (Real.pi - φStar) = 0 ∧
       HasDerivAt (fun φ => dω - K * Real.sin φ) lam (Real.pi - φStar))) ∧
    (∀ dω K : ℝ, 0 < K → |dω| = K →
      let φc := if 0 ≤ dω then Real.pi / 2 else -Real.pi / 2
      dω - K * Real.sin φc = 0 ∧
      HasDerivAt (fun φ => dω - K * Real.sin φ) 0 φc) ∧
    (∀ dω K : ℝ, 0 ≤ K → K < dω →
      (∀ φ : ℝ, dω - K ≤ dω - K * Real.sin φ ∧ 0 < dω - K) ∧
      (∀ φ : ℝ, -Real.pi < φ → φ < Real.pi →
        HasDerivAt (adlerAntideriv dω K) (1 / (dω - K * Real.sin φ)) φ) ∧
      Tendsto (fun ε : ℝ => ∫ φ in (-Real.pi + ε)..(Real.pi - ε),
          1 / (dω - K * Real.sin φ))
        (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt (dω ^ 2 - K ^ 2))))

theorem contraction_kuramoto_d47_witness :
    (∀ x y : ℝ × ℝ,
      (x.1 - y.1) * ((-x.1 - x.2) - (-y.1 - y.2)) +
      (x.2 - y.2) * ((x.1 - x.2) - (y.1 - y.2)) =
      -((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) ∧
    (let θSplay : Fin 3 → ℝ := ![0, 2 * Real.pi / 3, 4 * Real.pi / 3]
     orderParamSq 3 θSplay = 0 ∧
     ∀ i : Fin 3, kuramotoField 3 1 (fun _ => 0) θSplay i = 0) ∧
    (Real.sin (Real.pi / 2) / (Real.pi - Real.pi / 2) = 2 / Real.pi) ∧
    (1 - 2 * Real.sin (Real.pi / 6) = 0 ∧
     HasDerivAt (fun φ => 1 - 2 * Real.sin φ) (-Real.sqrt 3) (Real.pi / 6) ∧
     1 - 2 * Real.sin (5 * Real.pi / 6) = 0 ∧
     HasDerivAt (fun φ => 1 - 2 * Real.sin φ) (Real.sqrt 3) (5 * Real.pi / 6) ∧
     2 * Real.pi / Real.sqrt ((2 : ℝ) ^ 2 - (1 : ℝ) ^ 2) = 2 * Real.pi / Real.sqrt 3)

```

### `A47` — A47 (`A-13` | NEW Level-2 Frontier: Spectral Graph Theory, Expanders & Electrical Flows)
*File*: `TheoryLab/NNSubRiemannian/A47ExpanderMixingAlonBoppanaAndResistance.lean` (2420 lines | 3 theorems, 46 lemmas, 24 defs)

**Definitions**: `quadBilin`, `normSq`, `edgeWeight`, `centeredInd`, `IsRegularAdj`, `IsSimpleRegular`, `IsWeightedGraph`, `stdBasis`, `graphLap`, `adjWalk`, `distLe`, `bfsLayer`, `bfsBall`, `radWeight`, `nilliVec`, `sameComp`, `compSet`, `numComps`, ... (+6 more)

```lean
theorem expander_mixing_and_alon_boppana :
    (∀ {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (d lam : ℝ),
      IsRegularAdj A d → 0 ≤ lam →
      (∀ z : Fin n → ℝ, ∑ u, z u = 0 → |quadBilin A z z| ≤ lam * normSq z) →
      ∀ S T : Finset (Fin n),
        |edgeWeight A S T - (d / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)| ≤
          lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
            (1 - (S.card : ℝ) / (n : ℝ)) * (1 - (T.card : ℝ) / (n : ℝ)))) ∧
    (∀ {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (d lam2 : ℝ),
      IsRegularAdj A d →
      (∀ z : Fin n → ℝ, ∑ u, z u = 0 → quadBilin A z z ≤ lam2 * normSq z) →
      ∀ S : Finset (Fin n),
        edgeWeight A S S - (d / (n : ℝ)) * (S.card : ℝ) ^ 2 ≤
          lam2 * (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ))) ∧
    (∀ {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (d lamMin : ℝ),
      IsRegularAdj A d → 0 < d → lamMin ≤ 0 →
      (∀ z : Fin n → ℝ, ∑ u, z u = 0 → lamMin * normSq z ≤ quadBilin A z z) →
      (2 ≤ n → (∀ u, A u u = 0) → lamMin ≤ -d / ((n : ℝ) - 1)) ∧
      ∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, A u v = 0) →
        (S.card : ℝ) ≤ (n : ℝ) * (-lamMin) / (d - lamMin)) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d r : ℕ),
      IsSimpleRegular A d → 2 ≤ d → 1 ≤ r →
      ∀ u₀ v₀ : Fin n, ¬ distLe A (2 * r + 1) u₀ v₀ →
        ∃ g : Fin n → ℝ, ∑ u, g u = 0 ∧ 0 < normSq g ∧
          (2 * Real.sqrt ((d : ℝ) - 1) - (2 * Real.sqrt ((d : ℝ) - 1) - 1) / (r : ℝ)) *
            normSq g ≤ quadBilin A g g)

theorem effective_resistance_and_foster_theorem {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsWeightedGraph W) :
    (∀ u v, effRes hW u v = effRes hW v u) ∧
    (∀ u v, 0 ≤ effRes hW u v) ∧
    (∀ u v, sameComp W u v → (effRes hW u v = 0 ↔ u = v)) ∧
    (∀ u v w, sameComp W u v → sameComp W v w →
      effRes hW u w ≤ effRes hW u v + effRes hW v w) ∧
    (∀ s t, sameComp W s t → ∀ f : Matrix (Fin n) (Fin n) ℝ,
      (∀ u v, f u v = -f v u) →
      (∀ u v, W u v = 0 → f u v = 0) →
      (∀ x, ∑ y : Fin n, f x y = stdBasis s x - stdBasis t x) →
      let φ := spectralPinverse (graphLap_isHermitian hW) *ᵥ
        (fun x => stdBasis s x - stdBasis t x)
      let fStar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun u v => W u v * (φ u - φ v)
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v) ^ 2 / W u v) =
        effRes hW s t + (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v - fStar u v) ^ 2 / W u v) ∧
      effRes hW s t ≤ (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v) ^ 2 / W u v)) ∧
    (∀ W₂ : Matrix (Fin n) (Fin n) ℝ, ∀ hW₂ : IsWeightedGraph W₂,
      (∀ u v, W u v ≤ W₂ u v) →
      ∀ s t, sameComp W s t → effRes hW₂ s t ≤ effRes hW s t) ∧
    ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, W u v * effRes hW u v =
      Matrix.trace (graphLap W * spectralPinverse (graphLap_isHermitian hW)) ∧
     (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, W u v * effRes hW u v =
      (n : ℝ) - (numComps W : ℝ))

theorem spectral_graph_a47_witness :
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let W := completeAdj n
      have hW : IsWeightedGraph W

```

### `M47` — M47 (`M-13` | NEW Level-2 Frontier: Statistical Estimation, Minimax Lower Bounds & Shrinkage Dominance)
*File*: `TheoryLab/NNSubRiemannian/M47MinimaxLowerBoundsCramerRaoAndJamesStein.lean` (1104 lines | 4 theorems, 0 lemmas, 13 defs)

**Definitions**: `m47TV`, `m47KL`, `m47HellSq`, `m47ChiSq`, `m47BinEnt`, `m47Mean`, `m47Var`, `m47IsSimplex`, `m47IsPosSimplex`, `m47Gauss1d`, `m47FlipAt`, `m47Hamming`, `jsRisk`

```lean
theorem le_cam_fano_and_assouad_lower_bounds {ι : Type*} [Fintype ι] :
    (∀ (p q : ι → ℝ),
      m47IsSimplex p → m47IsSimplex q →
        (∑ x, min (p x) (q x) = 1 - m47TV p q) ∧
        (∑ x, max (p x) (q x) = 1 + m47TV p q) ∧
        (0 ≤ m47TV p q ∧ m47TV p q ≤ 1)) ∧
    (∀ (p q test : ι → ℝ),
      m47IsSimplex p → m47IsSimplex q → (∀ x, 0 ≤ test x ∧ test x ≤ 1) →
        1 - m47TV p q ≤ ∑ x, p x * test x + ∑ x, q x * (1 - test x) ∧
        (1 / 2 : ℝ) * (1 - m47TV p q) ≤
          max (∑ x, p x * test x) (∑ x, q x * (1 - test x)) ∧
        (let npTest : ι → ℝ := fun x => if q x < p x then 0 else 1
         (∀ x, 0 ≤ npTest x ∧ npTest x ≤ 1) ∧
         ∑ x, p x * npTest x + ∑ x, q x * (1 - npTest x) = 1 - m47TV p q)) ∧
    (∀ (p q : ι → ℝ),
      m47IsPosSimplex p → m47IsPosSimplex q →
        Real.exp (-m47KL p q) ≤ 1 - (m47TV p q) ^ 2 ∧
        (1 / 2 : ℝ) * Real.exp (-m47KL p q) ≤ 1 - m47TV p q ∧
        (m47TV p q) ^ 2 ≤ m47HellSq p q * (2 - m47HellSq p q) ∧
        m47TV p q ≤ Real.sqrt (m47HellSq p q * (2 - m47HellSq p q))) ∧
    (∀ (M : ℕ) (P : Fin M → ι → ℝ) (Q : ι → ℝ) (q : ι → Fin M → ℝ),
      2 ≤ M → (∀ i, m47IsPosSimplex (P i)) → m47IsPosSimplex Q →
      (∀ x, m47IsSimplex (q x)) →
        let pErr := (M : ℝ)⁻¹ * ∑ i : Fin M, (1 - ∑ x, P i x * q x i)
        1 - ((M : ℝ)⁻¹ * ∑ i : Fin M, m47KL (P i) Q + Real.log 2) / Real.log (M : ℝ) ≤ pErr) ∧
    (∀ (d : ℕ) (P : (Fin d → Bool) → ι → ℝ)
      (T : ι → Fin d → Bool) (δ α : ℝ),
      (∀ v, m47IsPosSimplex (P v)) →
      (∀ v j, m47TV (P v) (P (m47FlipAt j v)) ≤ δ) →
      (∀ v j, m47KL (P v) (P (m47FlipAt j v)) ≤ α) →
        let avgHam := ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool,
          ∑ x, P v x * (m47Hamming (T x) v : ℝ)
        ((d : ℝ) / 2) * (1 - δ) ≤ avgHam ∧
        ((d : ℝ) / 4) * Real.exp (-α) ≤ avgHam)

theorem hammersley_chapman_robbins_and_cramer_rao {ι : Type*} [Fintype ι] :
    (∀ (p q T : ι → ℝ),
      m47IsPosSimplex p → m47IsSimplex q →
        (m47Mean q T - m47Mean p T) ^ 2 ≤ m47Var p T * m47ChiSq q p ∧
        (0 < m47ChiSq q p → (m47Mean q T - m47Mean p T) ^ 2 / m47ChiSq q p ≤ m47Var p T)) ∧
    (∀ (p : ℝ → ι → ℝ) (p' T : ι → ℝ) (θ : ℝ),
      m47IsPosSimplex (p θ) →
      (∀ t, ∑ x, p t x = 1) →
      (∀ x, HasDerivAt (fun t => p t x) (p' x) θ) →
        let score : ι → ℝ := fun x => p' x / p θ x
        let I : ℝ := ∑ x, p θ x * (score x) ^ 2
        let m' : ℝ := ∑ x, p' x * T x
        HasDerivAt (fun t => m47Mean (p t) T) m' θ ∧
        ∑ x, p' x = 0 ∧
        0 ≤ I ∧
        m' ^ 2 ≤ m47Var (p θ) T * I ∧
        (m' = 1 → 0 < I ∧ I⁻¹ ≤ m47Var (p θ) T) ∧
        (0 < I →
          (m' ^ 2 = m47Var (p θ) T * I ↔
            ∀ x, T x - m47Mean (p θ) T = (m' / I) * score x)))

theorem james_stein_inadmissibility_and_positive_part :
    (∀ (d : ℕ) (x : Fin d → ℝ),
      let r2 : ℝ := ∑ j : Fin d, (x j) ^ 2
      0 < r2 →
      ∃ divCoord : Fin d → ℝ,
        (∀ i : Fin d, HasDerivAt
          (fun t => t / ∑ j : Fin d, (Function.update x i t j) ^ 2) (divCoord i) (x i)) ∧
        ∑ i : Fin d, divCoord i = ((d : ℝ) - 2) / r2) ∧
    (∀ (μ σ a b : ℝ) (g g' : ℝ → ℝ),
      0 < σ →
      (∀ x, HasDerivAt g (g' x) x) →
      ContinuousOn g' (Set.Icc a b) →
      ContinuousOn g (Set.Icc a b) →
      a ≤ b →
        (∫ x in a..b, (x - μ) * g x * m47Gauss1d μ σ x) =
          σ ^ 2 * (∫ x in a..b, g' x * m47Gauss1d μ σ x) -
          σ ^ 2 * (g b * m47Gauss1d μ σ b - g a * m47Gauss1d μ σ a)) ∧
    (∀ (d : ℕ) (σ c E_invNormSq E_cross : ℝ),
      0 < σ → 0 < E_invNormSq →
      E_cross = ((d : ℝ) - 2) * σ ^ 2 * E_invNormSq →
        ((d : ℝ) * σ ^ 2 - 2 * c * σ ^ 2 * E_cross + c ^ 2 * σ ^ 4 * E_invNormSq =
          jsRisk d σ c E_invNormSq) ∧
        (jsRisk d σ ((d : ℝ) - 2) E_invNormSq ≤ jsRisk d σ c E_invNormSq) ∧
        (3 ≤ d → 0 < c → c < 2 * ((d : ℝ) - 2) →
          jsRisk d σ c E_invNormSq < (d : ℝ) * σ ^ 2) ∧
        (3 ≤ d →
          jsRisk d σ ((d : ℝ) - 2) E_invNormSq =
            (d : ℝ) * σ ^ 2 - ((d : ℝ) - 2) ^ 2 * σ ^ 4 * E_invNormSq ∧
          jsRisk d σ ((d : ℝ) - 2) E_invNormSq < (d : ℝ) * σ ^ 2) ∧
        (d = 2 → c ≠ 0 → 2 * σ ^ 2 < jsRisk d σ c E_invNormSq) ∧
        (d = 1 → 0 < c → σ ^ 2 < jsRisk d σ c E_invNormSq)) ∧
    (∀ (d : ℕ) (x θ : EuclideanSpace ℝ (Fin d)) (σ α : ℝ),
      0 < σ → 1 < α → x ≠ 0 →
        let w : EuclideanSpace ℝ (Fin d) → ℝ :=
          fun y => Real.exp (-(‖y - θ‖ ^ 2) / (2 * σ ^ 2))
        w x * ‖(0 : EuclideanSpace ℝ (Fin d)) - θ‖ ^ 2 +
          w (-x) * ‖(0 : EuclideanSpace ℝ (Fin d)) - θ‖ ^ 2 <
        w x * ‖(1 - α) • x - θ‖ ^ 2 +
          w (-x) * ‖(1 - α) • (-x) - θ‖ ^ 2)

theorem estimation_lower_bounds_m47_witness :
    (let p : Bool → ℝ := fun b => if b then 1 / 4 else 3 / 4
     let q : Bool → ℝ := fun b => if b then 3 / 4 else 1 / 4
     m47TV p q = 1 / 2 ∧
     m47HellSq p q = 1 - Real.sqrt 3 / 2 ∧
     (m47TV p q) ^ 2 = m47HellSq p q * (2 - m47HellSq p q) ∧
     (1 / 2 : ℝ) * Real.exp (-m47KL p q) ≤ 1 - m47TV p q ∧
     (1 / 2 : ℝ) ≤ (4 : ℝ)⁻¹ * ∑ i : Fin 4, (1 - ∑ b : Bool, p b * (if i = 0 then (1 : ℝ) else 0))) ∧
    (let pFam : ℝ → Bool → ℝ := fun θ b => if b then θ else 1 - θ
     let T : Bool → ℝ := fun b => if b then 1 else 0
     let I : ℝ := 16 / 3
     m47Var (pFam (1 / 4)) T = 3 / 16 ∧
     m47Var (pFam (1 / 4)) T * I = 1 ∧
     m47ChiSq (pFam (1 / 2)) (pFam (1 / 4)) = 1 / 3 ∧
     (m47Mean (pFam (1 / 2)) T - m47Mean (pFam (1 / 4)) T) ^ 2 /
       m47ChiSq (pFam (1 / 2)) (pFam (1 / 4)) = m47Var (pFam (1 / 4)) T) ∧
    (jsRisk 3 1 1 (1 / 2) = 5 / 2 ∧ jsRisk 3 1 1 (1 / 2) < 3 ∧
     jsRisk 3 1 2 (1 / 2) = 3 ∧
     jsRisk 2 1 1 (1 / 2) = 5 / 2 ∧ 2 < jsRisk 2 1 1 (1 / 2) ∧
     jsRisk 1 1 1 (1 / 2) = 5 / 2 ∧ 1 < jsRisk 1 1 1 (1 / 2) ∧
     (let x : Fin 3 → ℝ := ![1, 0, 0]
      let r2 : ℝ := ∑ j : Fin 3, (x j) ^ 2
      ((3 : ℝ) - 2) / r2 = 1)) ∧
    (let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
     let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => Real.exp (-(‖y - x‖ ^ 2) / 2)
     w x * ‖(0 : EuclideanSpace ℝ (Fin 3)) - x‖ ^ 2 +
       w (-x) * ‖(0 : EuclideanSpace ℝ (Fin 3)) - x‖ ^ 2 <
     w x * ‖(1 - (2 : ℝ)) • x - x‖ ^ 2 +
       w (-x) * ‖(1 - (2 : ℝ)) • (-x) - x‖ ^ 2)

```

### `O47` — O47 (`O-12` | NEW Level-2 Frontier: Monotone Operators, Splitting, ADMM & Primal–Dual Optimization)
*File*: `TheoryLab/NNSubRiemannian/O47MonotoneOperatorsSplittingAndADMM.lean` (1402 lines | 5 theorems, 1 lemmas, 20 defs)

**Definitions**: `IsConvexFun`, `IsNonexpansive`, `IsFirmlyNonexpansive`, `IsAveraged`, `IsMonotoneSet`, `IsStronglyMonotoneSet`, `IsLipschitzSet`, `IsScaledResolvent`, `IsResolvent`, `IsInverseOp`, `reflOp`, `IsSubgrad`, `IsProx`, `drOp`, `prOp`, `rot90`, `softThresh1`, `clip1`, ... (+2 more)

```lean
theorem firm_nonexpansive_and_minty_moreau :
    (∀ T : E → E,
      (IsFirmlyNonexpansive T ↔ IsNonexpansive (reflOp T)) ∧
      (IsFirmlyNonexpansive T ↔ IsAveraged (1 / 2 : ℝ) T) ∧
      (IsFirmlyNonexpansive T ↔
        ∀ x y : E, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) ∧
      (IsFirmlyNonexpansive T → IsNonexpansive T ∧ IsFirmlyNonexpansive (fun x => x - T x))) ∧
    (∀ (γ : ℝ) (A : E → E → Prop) (J : E → E),
      0 < γ → IsMonotoneSet A → IsScaledResolvent γ A J →
        IsFirmlyNonexpansive J ∧ IsNonexpansive (reflOp J) ∧
        (∀ J' : E → E, IsScaledResolvent γ A J' → J' = J)) ∧
    (∀ (A : E → E → Prop) (J Jinv : E → E),
      IsMonotoneSet A → IsResolvent A J → IsResolvent (IsInverseOp A) Jinv →
        ∀ x : E, J x + Jinv x = x) ∧
    (∀ f : E → ℝ, IsMonotoneSet (IsSubgrad f)) ∧
    (∀ (f : E → ℝ) (x p : E),
      IsConvexFun f →
        (IsSubgrad f p (x - p) ↔
          ∀ y : E, f p + (1 / 2 : ℝ) * ‖p - x‖ ^ 2 ≤ f y + (1 / 2 : ℝ) * ‖y - x‖ ^ 2)) ∧
    (∀ (f fstar : E → ℝ) (p pstar : E → E),
      (∀ g : E, IsLUB (Set.range fun y : E => inner ℝ y g - f y) (fstar g)) →
      IsProx f p → IsProx fstar pstar →
        ∀ x : E, x = p x + pstar x)

theorem krasnoselskii_mann_and_douglas_rachford :
    (∀ (T : E → E) (α : ℝ) (x : ℕ → E) (xstar : E),
      IsNonexpansive T → 0 < α → α < 1 → T xstar = xstar →
      (∀ t, x (t + 1) = (1 - α) • x t + α • T (x t)) →
        (∀ t, ‖x (t + 1) - xstar‖ ^ 2 ≤
          ‖x t - xstar‖ ^ 2 - α * (1 - α) * ‖T (x t) - x t‖ ^ 2) ∧
        (∀ t, ‖T (x (t + 1)) - x (t + 1)‖ ≤ ‖T (x t) - x t‖) ∧
        (∀ N, ∑ t ∈ Finset.range N, ‖T (x t) - x t‖ ^ 2 ≤
          ‖x 0 - xstar‖ ^ 2 / (α * (1 - α))) ∧
        (∀ N : ℕ, 1 ≤ N →
          ‖T (x (N - 1)) - x (N - 1)‖ ^ 2 ≤
            ‖x 0 - xstar‖ ^ 2 / (α * (1 - α) * (N : ℝ))) ∧
        Tendsto (fun t => ‖T (x t) - x t‖) atTop (nhds 0)) ∧
    (∀ (x0 : E), x0 ≠ 0 →
      let R : E → E := fun x => -x
      IsNonexpansive R ∧ R 0 = 0 ∧
      (∀ t, ‖R^[t + 1] x0 - R^[t] x0‖ = 2 * ‖x0‖) ∧
      ((1 - (1 / 2 : ℝ)) • x0 + (1 / 2 : ℝ) • R x0 = 0)) ∧
    (∀ (γ : ℝ) (A B : E → E → Prop) (JA JB : E → E) (z : ℕ → E) (zstar : E),
      0 < γ → IsMonotoneSet A → IsMonotoneSet B →
      IsScaledResolvent γ A JA → IsScaledResolvent γ B JB →
      drOp JA JB zstar = zstar →
      (∀ t, z (t + 1) = drOp JA JB (z t)) →
        (∀ w : E, drOp JA JB w = w ↔ B (JA w) (-(γ⁻¹ • (w - JA w)))) ∧
        (∃ u : E, A (JA zstar) u ∧ B (JA zstar) (-u)) ∧
        prOp JA JB zstar = zstar ∧
        (∀ x u : E, A x u → B x (-u) → drOp JA JB (x + γ • u) = x + γ • u) ∧
        (∀ N : ℕ, 1 ≤ N →
          let xN := JA (z (N - 1))
          let yN := JB ((2 : ℝ) • xN - z (N - 1))
          let uN := γ⁻¹ • (z (N - 1) - xN)
          let vN := γ⁻¹ • ((2 : ℝ) • xN - z (N - 1) - yN)
          A xN uN ∧ B yN vN ∧
          ‖yN - xN‖ ^ 2 ≤ 4 * ‖z 0 - zstar‖ ^ 2 / (N : ℝ) ∧
          uN + vN = γ⁻¹ • (xN - yN)) ∧
        Tendsto (fun t =>
          ‖JB ((2 : ℝ) • JA (z t) - z t) - JA (z t)‖) atTop (nhds 0)) ∧
    (∀ (γ μ L : ℝ) (A B : E → E → Prop) (JA JB : E → E) (zstar : E),
      0 < γ → 0 < μ → μ ≤ L →
      IsStronglyMonotoneSet μ A → IsLipschitzSet L A → IsMonotoneSet B →
      IsScaledResolvent γ A JA → IsScaledResolvent γ B JB →
      drOp JA JB zstar = zstar →
        let ρPR := Real.sqrt (1 - 4 * γ * μ / (1 + γ * L) ^ 2)
        let ρDR := (1 + ρPR) / 2
        0 ≤ ρPR ∧ ρPR < 1 ∧ ρDR < 1 ∧
        (∀ x y : E, ‖prOp JA JB x - prOp JA JB y‖ ≤ ρPR * ‖x - y‖) ∧
        (∀ x y : E, ‖drOp JA JB x - drOp JA JB y‖ ≤ ρDR * ‖x - y‖) ∧
        (∀ (z0 : E) (t : ℕ),
          ‖(prOp JA JB)^[t] z0 - zstar‖ ≤ ρPR ^ t * ‖z0 - zstar‖ ∧
          ‖(drOp JA JB)^[t] z0 - zstar‖ ≤ ρDR ^ t * ‖z0 - zstar‖))

theorem admm_optimality_of_argmin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (M : E →ₗ[ℝ] F) (y d : F) (ρ : ℝ) (u : E)
    (hconv : IsConvexFun f) (hρ : 0 ≤ ρ)
    (hmin : ∀ w : E,
      f u + inner ℝ y (M u) + (ρ / 2) * ‖M u - d‖ ^ 2 ≤
        f w + inner ℝ y (M w) + (ρ / 2) * ‖M w - d‖ ^ 2) :
    ∀ w : E, f u - f w ≤ -inner ℝ (y + ρ • (M u - d)) (M (u - w))

theorem admm_exact_descent_and_ergodic_rate
    (A : E₁ →ₗ[ℝ] F) (B : E₂ →ₗ[ℝ] F) (c : F)
    (f : E₁ → ℝ) (g : E₂ → ℝ) (ρ : ℝ)
    (xstar : E₁) (zstar : E₂) (ystar : F)
    (x : ℕ → E₁) (z : ℕ → E₂) (y : ℕ → F)
    (hρ : 0 < ρ)
    (hf : IsConvexFun f) (hg : IsConvexFun g)
    (hfeas_star : A xstar + B zstar = c)
    (hX_star : ∀ u : E₁, f xstar - f u ≤ -inner ℝ ystar (A (xstar - u)))
    (hZ_star : ∀ v : E₂, g zstar - g v ≤ -inner ℝ ystar (B (zstar - v)))
    (hXopt : ∀ k u, f (x (k + 1)) - f u ≤
      -inner ℝ (y k + ρ • (A (x (k + 1)) + B (z k) - c)) (A (x (k + 1) - u)))
    (hZopt : ∀ k v, g (z (k + 1)) - g v ≤
      -inner ℝ (y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)) (B (z (k + 1) - v)))
    (hYupd : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)) :
    let r : ℕ → F := fun k => A (x k) + B (z k) - c
    let s : ℕ → F := fun k => ρ • B (z (k + 1) - z k)
    let V : F → ℕ → ℝ := fun yref k => ρ⁻¹ * ‖y k - yref‖ ^ 2 + ρ * ‖B (z k - zstar)‖ ^ 2
    (∀ k : ℕ, V ystar (k + 2) ≤
      V ystar (k + 1) - ρ * ‖r (k + 2)‖ ^ 2 - ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2) ∧
    (∀ T : ℕ, ∑ k ∈ Finset.range T,
      (ρ * ‖r (k + 2)‖ ^ 2 + ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2) ≤ V ystar 1) ∧
    (∀ T : ℕ, 1 ≤ T → ∃ k < T,
      ‖r (k + 2)‖ ^ 2 + ‖B (z (k + 2) - z (k + 1))‖ ^ 2 ≤ V ystar 1 / (ρ * (T : ℝ))) ∧
    Tendsto (fun k => ‖r k‖) atTop (nhds 0) ∧
    Tendsto (fun k => ‖s k‖) atTop (nhds 0) ∧
    (∀ T : ℕ, 1 ≤ T →
      let xbar := (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, x (k + 2)
      let zbar := (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, z (k + 2)
      let rbar := A xbar + B zbar - c
      let gap := f xbar + g zbar - (f xstar + g zstar)
      let Cfeas := ρ⁻¹ * (‖y 1 - ystar‖ + 1) ^ 2 + ρ * ‖B (z 1 - zstar)‖ ^ 2
      (0 ≤ gap + inner ℝ ystar rbar ∧ gap + inner ℝ ystar rbar ≤ V ystar 1 / (2 * (T : ℝ))) ∧
      ‖rbar‖ ≤ Cfeas / (2 * (T : ℝ)) ∧
      gap ≤ (ρ⁻¹ * ‖y 1‖ ^ 2 + ρ * ‖B (z 1 - zstar)‖ ^ 2) / (2 * (T : ℝ)) ∧
      -(‖ystar‖ * (Cfeas / (2 * (T : ℝ)))) ≤ gap)

theorem monotone_splitting_o47_witness :
    (let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
     let Thalf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun x => (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • rot90 x
     IsNonexpansive rot90 ∧
     (∀ t : ℕ, ‖rot90^[t + 1] x0 - rot90^[t] x0‖ = Real.sqrt 2) ∧
     (∀ t : ℕ, ‖Thalf^[t] x0‖ ^ 2 = (1 / 2 : ℝ) ^ t)) ∧
    ((∀ u x : ℝ, IsInverseOp absSubgrad u x ↔ boxNormal u x) ∧
     IsMonotoneSet absSubgrad ∧
     IsResolvent absSubgrad softThresh1 ∧
     IsResolvent boxNormal clip1 ∧
     (∀ x : ℝ, softThresh1 x + clip1 x = x) ∧
     (softThresh1 (3 / 2) = 1 / 2 ∧ clip1 (3 / 2) = 1) ∧
     (softThresh1 (-1 / 2) = 0 ∧ clip1 (-1 / 2) = -1 / 2)) ∧
    (let A : ℝ → ℝ → Prop := fun x u => u = 2 * x
     let B : ℝ → ℝ → Prop := fun _ u => u = 0
     let JA : ℝ → ℝ := fun x => x / 2
     let JB : ℝ → ℝ := id
     IsStronglyMonotoneSet 2 A ∧ IsLipschitzSet 2 A ∧
     IsScaledResolvent (1 / 2 : ℝ) A JA ∧ IsScaledResolvent (1 / 2 : ℝ) B JB ∧
     (∀ x : ℝ, prOp JA JB x = 0) ∧
     (∀ x : ℝ, drOp JA JB x = x / 2)) ∧
    (let x : ℕ → ℝ := fun k => if k = 0 then 0 else 1 / 2
     let z : ℕ → ℝ := fun k => if k = 0 then 0 else -1 / 2 + (1 / 2 : ℝ) ^ (k + 1)
     let y : ℕ → ℝ := fun k => if k = 0 then 0 else -1 / 2 + (1 / 2 : ℝ) ^ (k + 1)
     let V : ℕ → ℝ := fun k => (y k - (-1 / 2)) ^ 2 + (-(z k - (-1 / 2))) ^ 2
     (∀ k : ℕ, 1 ≤ k → V k = 2 * (1 / 4 : ℝ) ^ (k + 1)) ∧
     V 1 = 1 / 8 ∧ V 2 = 1 / 32 ∧
     V 2 ≤ V 1 - (x 2 - z 2 - 1) ^ 2 - (-(z 2 - z 1)) ^ 2)

```

### `D46` — D46 (`D-12` | NEW Level-2 Frontier: Statistical-Physics Phase Transitions, Curie–Weiss Mean-Field Ising, Landau Critical Exponents & Glauber Critical Slowing Down)
*File*: `TheoryLab/NNSubRiemannian/D46CurieWeissIsingLandauAndCriticalSlowing.lean` (1359 lines | 4 theorems, 19 lemmas, 5 defs)

**Definitions**: `cwTanh`, `cwArtanh`, `binaryEntropyTerm`, `curieWeissFreeEnergy`, `curieWeissZ`

```lean
theorem curie_weiss_free_energy_and_self_consistency {β J h : ℝ} (hβ : 0 < β) :
    (∀ m ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (curieWeissFreeEnergy β J h) (-J * m - h + β⁻¹ * cwArtanh m) m ∧
      HasDerivAt (fun x => -J * x - h + β⁻¹ * cwArtanh x) (-J + β⁻¹ / (1 - m ^ 2)) m ∧
      (-J * m - h + β⁻¹ * cwArtanh m = 0 ↔ m = cwTanh (β * (J * m + h)))) ∧
    (∀ {N : ℕ}, 0 < N →
      ∀ fMin : ℝ,
      (∀ k ∈ Finset.range (N + 1),
        fMin ≤ curieWeissFreeEnergy β J h ((2 * (k : ℝ) - (N : ℝ)) / (N : ℝ))) →
      curieWeissZ N β J h ≤ ((N + 1 : ℕ) : ℝ) * Real.exp (-β * (N : ℝ) * fMin)) ∧
    (∀ {N : ℕ}, 0 < N →
      ∀ k ∈ Finset.range (N + 1),
        ((N + 1 : ℕ) : ℝ)⁻¹ *
          Real.exp (-β * (N : ℝ) * curieWeissFreeEnergy β J h ((2 * (k : ℝ) - (N : ℝ)) / (N : ℝ))) ≤
        curieWeissZ N β J h)

theorem curie_weiss_phase_transition_and_landau_exponents {β J : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) :
    (β * J ≤ 1 →
      (∀ m ∈ Set.Ioo (-1 : ℝ) 1, m ≠ 0 →
        curieWeissFreeEnergy β J 0 0 < curieWeissFreeEnergy β J 0 m) ∧
      (∀ m : ℝ, m = cwTanh (β * J * m) → m = 0)) ∧
    (1 < β * J →
      ∃ m_star ∈ Set.Ioo (0 : ℝ) 1,
        m_star = cwTanh (β * J * m_star) ∧
        (∀ m ∈ Set.Ioo (0 : ℝ) 1, m = cwTanh (β * J * m) → m = m_star) ∧
        (∀ m ∈ Set.Ioo (-1 : ℝ) 1, curieWeissFreeEnergy β J 0 m_star ≤ curieWeissFreeEnergy β J 0 m) ∧
        curieWeissFreeEnergy β J 0 (-m_star) = curieWeissFreeEnergy β J 0 m_star ∧
        curieWeissFreeEnergy β J 0 m_star < curieWeissFreeEnergy β J 0 0 ∧
        m_star ^ 2 ≤ 3 * (β * J - 1) ∧
        (β * J - 1 ≤ 1 / 4 →
          3 * (β * J - 1) / (1 + 36 * (β * J - 1) / 5) ≤ m_star ^ 2)) ∧
    (β * J = 1 →
      let f' : ℝ → ℝ := fun m => -J * m + β⁻¹ * cwArtanh m
      let f'' : ℝ → ℝ := fun m => -J + β⁻¹ / (1 - m ^ 2)
      let f''' : ℝ → ℝ := fun m => 2 * β⁻¹ * m / (1 - m ^ 2) ^ 2
      (f' 0 = 0 ∧ f'' 0 = 0 ∧ f''' 0 = 0 ∧
        HasDerivAt f''' (2 * β⁻¹) 0) ∧
      (∀ m ∈ Set.Ico (0 : ℝ) 1,
        (β⁻¹ / 3) * m ^ 3 ≤ β⁻¹ * cwArtanh m - J * m ∧
        β⁻¹ * cwArtanh m - J * m ≤ (β⁻¹ / 3) * m ^ 3 + β⁻¹ * m ^ 5 / (5 * (1 - m ^ 2)))) ∧
    (β * J < 1 →
      ∀ (mFn : ℝ → ℝ) (χ : ℝ),
        mFn 0 = 0 → HasDerivAt mFn χ 0 →
        (∀ᶠ h in nhds (0 : ℝ), mFn h = cwTanh (β * (J * mFn h + h))) →
        χ = β / (1 - β * J) ∧ χ = 1 / (β⁻¹ - J)) ∧
    (1 < β * J →
      let m_sp : ℝ := Real.sqrt (1 - (β * J)⁻¹)
      let h_sp : ℝ := J * m_sp - β⁻¹ * cwArtanh m_sp
      m_sp ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < h_sp ∧
      (∀ h : ℝ, |h| < h_sp →
        ∃ m_neg ∈ Set.Ioo (-1 : ℝ) (-m_sp), ∃ m_pos ∈ Set.Ioo m_sp 1,
          (-J * m_neg - h + β⁻¹ * cwArtanh m_neg = 0 ∧
            0 < -J + β⁻¹ / (1 - m_neg ^ 2)) ∧
          (-J * m_pos - h + β⁻¹ * cwArtanh m_pos = 0 ∧
            0 < -J + β⁻¹ / (1 - m_pos ^ 2))) ∧
      (∀ h : ℝ, h_sp < |h| →
        ∀ m₁ ∈ Set.Ioo (-1 : ℝ) 1, ∀ m₂ ∈ Set.Ioo (-1 : ℝ) 1,
          -J * m₁ - h + β⁻¹ * cwArtanh m₁ = 0 →
          -J * m₂ - h + β⁻¹ * cwArtanh m₂ = 0 → m₁ = m₂))

theorem glauber_critical_slowing_down_trichotomy :
    (∀ {κ : ℝ}, 0 ≤ κ → κ < 1 → ∀ (m : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt m (-m t + cwTanh (κ * m t)) t) →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ m t) →
      ∀ t : ℝ, 0 ≤ t → m t ≤ m 0 * Real.exp (-(1 - κ) * t)) ∧
    (∀ (m : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt m (-m t + cwTanh (m t)) t) →
      (∀ t : ℝ, 0 ≤ t → 0 < m t ∧ m t ≤ 1) →
      ∀ t : ℝ, 0 ≤ t →
        1 / Real.sqrt ((m 0)⁻¹ ^ 2 + (2 / 3) * t) ≤ m t ∧
        m t ≤ 1 / Real.sqrt ((m 0)⁻¹ ^ 2 + (2 / 7) * t)) ∧
    (∀ {κ m_star : ℝ}, 1 < κ → m_star ∈ Set.Ioo (0 : ℝ) 1 → m_star = cwTanh (κ * m_star) →
      (κ * (1 - m_star ^ 2) - 1 < 0) ∧
      (∀ (m : ℝ → ℝ) (t : ℝ), 0 ≤ t →
        (∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt m (-m s + cwTanh (κ * m s)) s) →
        (∀ s ∈ Set.Icc (0 : ℝ) t, 0 < m s ∧ m s ≤ m_star / 2) →
        let c : ℝ := cwTanh (κ * (m_star / 2)) / (m_star / 2) - 1
        0 < c ∧ m 0 * Real.exp (c * t) ≤ m t))

theorem curie_weiss_d46_witness :
    (HasDerivAt (fun m : ℝ => 2 * (1 : ℝ)⁻¹ * m / (1 - m ^ 2) ^ 2) 2 0 ∧
      (1 / 24 : ℝ) ≤ (1 : ℝ)⁻¹ * cwArtanh (1 / 2) - 1 * (1 / 2) ∧
      (1 : ℝ)⁻¹ * cwArtanh (1 / 2) - 1 * (1 / 2) ≤ 1 / 24 + 1 / 120) ∧
    (0 < (1 : ℝ) * Real.sqrt (1 - ((2 : ℝ) * 1)⁻¹) -
      (2 : ℝ)⁻¹ * cwArtanh (Real.sqrt (1 - ((2 : ℝ) * 1)⁻¹)) ∧
      ∃ m_star ∈ Set.Ioo (0 : ℝ) 1,
        m_star = cwTanh (2 * m_star) ∧
        curieWeissFreeEnergy 2 1 0 m_star < curieWeissFreeEnergy 2 1 0 0) ∧
    (Real.exp (-(1 / 2 : ℝ) * 20) < 1 / 1000 ∧
      (1 / 4 : ℝ) < 1 / Real.sqrt ((1 : ℝ)⁻¹ ^ 2 + (2 / 3) * 20)) ∧
    (curieWeissZ 2 1 1 0 = 2 + 2 * Real.exp 1 ∧
      (3 : ℝ)⁻¹ * Real.exp (-2 * curieWeissFreeEnergy 1 1 0 0) ≤ curieWeissZ 2 1 1 0)

```
