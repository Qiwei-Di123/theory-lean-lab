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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `main` @ `43f1ae4`, committed `2026-12-28 22:23:28 -0800`)
- **Generated**: `2026-12-29 07:17 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 253 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `253` Lean files (`222,296` lines), **`1565`** public `theorem` declarations, **`853`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=34 (Architecture) | `O`=36 (Optimizers) | `D`=34 (Dynamics & Generalization) | `M`=28 (Macro Effective Theory) | Base=90

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O36` — O48 (`O-13` | NEW Level-2 Frontier: Constrained Optimization, KKT, Self-Concordant Barriers & Frank–Wolfe)
*File*: `TheoryLab/NNSubRiemannian/O36KKTSelfConcordanceAndFrankWolfe.lean` (1296 lines | 4 theorems, 7 lemmas, 6 defs)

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

### `O35` — O47 (`O-12` | NEW Level-2 Frontier: Monotone Operators, Splitting, ADMM & Primal–Dual Optimization)
*File*: `TheoryLab/NNSubRiemannian/O35MonotoneOperatorsSplittingAndADMM.lean` (1402 lines | 5 theorems, 1 lemmas, 20 defs)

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

### `O34` — O46 (`O-11` | NEW Level-2 Frontier: Acceleration, Composite FISTA & Black-Box Complexity Lower Bounds)
*File*: `TheoryLab/NNSubRiemannian/O34NesterovAccelerationFISTAAndLowerBound.lean` (1486 lines | 4 theorems, 9 lemmas, 8 defs)

**Definitions**: `beckTeboulleT`, `simpleNesterovT`, `tridiagQ`, `nesterovChain`, `nesterovChainGrad`, `nesterovChainOpt`, `scNesterovChain`, `scNesterovChainGrad`

```lean
theorem nesterov_agd_o_inv_t2_and_fista {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {L : ℝ} (hL : 0 < L) {x_star : E} (hmin : ∀ x : E, F x_star ≤ F x)
    (hF_conv : ∀ (a b : E) (s : ℝ), 0 ≤ s → s ≤ 1 →
      F ((1 - s) • a + s • b) ≤ (1 - s) * F a + s * F b)
    (t : ℕ → ℝ) (ht0 : t 0 = 1) (ht_ge : ∀ k : ℕ, ((k : ℝ) + 2) / 2 ≤ t k)
    (ht_rec : ∀ k : ℕ, (t (k + 1)) ^ 2 - t (k + 1) ≤ (t k) ^ 2)
    (x y : ℕ → E) (hy0 : y 0 = x 0)
    (hy_rec : ∀ k : ℕ,
      y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    (h3pt : ∀ (k : ℕ) (z : E),
      F (x (k + 1)) - F z ≤ (L / 2) * (‖z - y k‖ ^ 2 - ‖z - x (k + 1)‖ ^ 2)) :
    let u : ℕ → E := fun k => t k • x (k + 1) - (t k - 1) • x k
    (∀ k : ℕ,
      (t (k + 1)) ^ 2 * (F (x (k + 2)) - F x_star) + (L / 2) * ‖u (k + 1) - x_star‖ ^ 2 ≤
      (t k) ^ 2 * (F (x (k + 1)) - F x_star) + (L / 2) * ‖u k - x_star‖ ^ 2) ∧
    (∀ T : ℕ,
      (t T) ^ 2 * (F (x (T + 1)) - F x_star) + (L / 2) * ‖u T - x_star‖ ^ 2 ≤
      (L / 2) * ‖x 0 - x_star‖ ^ 2) ∧
    (∀ T : ℕ,
      F (x (T + 1)) - F x_star ≤ 2 * L * ‖x 0 - x_star‖ ^ 2 / ((T : ℝ) + 2) ^ 2)

theorem nesterov_sc_agd_and_polyak_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ (f : E → ℝ) (grad : E → E) (μ L : ℝ) (x_star : E) (x y : ℕ → E),
      0 < μ → μ ≤ L →
      (∀ z : E, f x_star ≤ f z) →
      (∀ a b : E, f b + ⟪grad b, a - b⟫ + (μ / 2) * ‖a - b‖ ^ 2 ≤ f a) →
      (∀ a b : E, f a ≤ f b + ⟪grad b, a - b⟫ + (L / 2) * ‖a - b‖ ^ 2) →
      grad x_star = 0 →
      y 0 = x 0 →
      (∀ k : ℕ, x (k + 1) = y k - (1 / L) • grad (y k)) →
      (∀ k : ℕ,
        let s : ℝ := Real.sqrt (μ / L)
        y (k + 1) = x (k + 1) + ((1 - s) / (1 + s)) • (x (k + 1) - x k)) →
      let s : ℝ := Real.sqrt (μ / L)
      ∀ T : ℕ,
        f (x T) - f x_star ≤ (1 - s) ^ T * ((L + μ) / 2) * ‖x 0 - x_star‖ ^ 2) ∧
    (∀ (f : E → ℝ) (grad : E → E) (x_star : E) (x : ℕ → E),
      (∀ z : E, f x_star ≤ f z) →
      (∀ k : ℕ, f (x k) + ⟪grad (x k), x_star - x k⟫ ≤ f x_star) →
      (∀ k : ℕ,
        (grad (x k) = 0 → x (k + 1) = x k) ∧
        (grad (x k) ≠ 0 → x (k + 1) = x k - ((f (x k) - f x_star) / ‖grad (x k)‖ ^ 2) • grad (x k))) →
      (∀ k : ℕ, grad (x k) ≠ 0 →
        ‖x (k + 1) - x_star‖ ^ 2 ≤
        ‖x k - x_star‖ ^ 2 - (f (x k) - f x_star) ^ 2 / ‖grad (x k)‖ ^ 2) ∧
      (∀ (G : ℝ) (T : ℕ), 0 < G → 0 < T → (∀ k : ℕ, ‖grad (x k)‖ ≤ G) →
        ∃ k : ℕ, k < T ∧ f (x k) - f x_star ≤ G * ‖x 0 - x_star‖ / Real.sqrt T) ∧
      (∀ (μ L : ℝ), 0 < μ → μ ≤ L →
        (∀ k : ℕ, f (x k) + ⟪grad (x k), x_star - x k⟫ + (μ / 2) * ‖x_star - x k‖ ^ 2 ≤ f x_star) →
        (∀ k : ℕ, ‖grad (x k)‖ ^ 2 ≤ 2 * L * (f (x k) - f x_star)) →
        ∀ k : ℕ, ‖x (k + 1) - x_star‖ ^ 2 ≤ (1 - μ / (2 * L)) * ‖x k - x_star‖ ^ 2))

theorem nesterov_tridiagonal_lower_bounds :
    (∀ {d k : ℕ} {L : ℝ}, k < d → 0 < L →
      (∀ x y : Fin d → ℝ,
        nesterovChain L k y + dotProduct (nesterovChainGrad L k y) (x - y) ≤ nesterovChain L k x ∧
        nesterovChain L k x ≤ nesterovChain L k y +
          dotProduct (nesterovChainGrad L k y) (x - y) + (L / 2) * ∑ i : Fin d, (x i - y i) ^ 2) ∧
      nesterovChainGrad L k (nesterovChainOpt (d

theorem nesterov_fista_lower_o46_witness :
    (beckTeboulleT 1 = (1 + Real.sqrt 5) / 2 ∧
      (beckTeboulleT 1) ^ 2 - beckTeboulleT 1 = 1 ∧
      (3 / 2 : ℝ) ≤ beckTeboulleT 1) ∧
    (2 * (4 : ℝ) / ((3 : ℝ) + 1) ^ 2 = 1 / 2 ∧
      2 * (4 : ℝ) / ((3 : ℝ) + 2) ^ 2 = 8 / 25 ∧
      3 * (4 : ℝ) / (32 * ((3 : ℝ) + 1) ^ 2) = 3 / 128) ∧
    (1 - Real.sqrt ((1 : ℝ) / 100) = 9 / 10 ∧
      1 - (1 : ℝ) / 100 = 99 / 100 ∧
      (Real.sqrt ((100 : ℝ) / 1) - 1) / (Real.sqrt ((100 : ℝ) / 1) + 1) = 9 / 11) ∧
    (nesterovChain (d

```

### `D34` — D46 (`D-12` | NEW Level-2 Frontier: Statistical-Physics Phase Transitions, Curie–Weiss Mean-Field Ising, Landau Critical Exponents & Glauber Critical Slowing Down)
*File*: `TheoryLab/NNSubRiemannian/D34CurieWeissIsingLandauAndCriticalSlowing.lean` (1359 lines | 4 theorems, 19 lemmas, 5 defs)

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

### `A34` — A46 (`A-12` | NEW Level-2 Frontier: Modern Hopfield Networks, Dense Associative Memory & Attention Equivalence)
*File*: `TheoryLab/NNSubRiemannian/A34ModernHopfieldAndAssociativeMemory.lean` (1454 lines | 6 theorems, 11 lemmas, 11 defs)

**Definitions**: `hopfieldZ`, `hopfieldLSE`, `hopfieldAttnWeights`, `hopfieldUpdate`, `hopfieldEnergy`, `signBool`, `cubeUnitVec`, `isBinaryState`, `classicalHopfieldEnergy`, `localField`, `hebbianWeights`

```lean
theorem hasFDerivAt_hopfieldEnergy {M : ℕ} (hM : 0 < M) {β : ℝ} (hβ : 0 < β)
    (X : Fin M → E) (ξ : E) :
    HasFDerivAt (hopfieldEnergy β X) (innerSL ℝ (ξ - hopfieldUpdate β X ξ)) ξ

theorem modern_hopfield_attention_and_cccp {M : ℕ} (hM : 0 < M) {β R : ℝ}
    (hβ : 0 < β) (_hR : 0 ≤ R) (X : Fin M → E) (hX : ∀ i : Fin M, ‖X i‖ ≤ R) :
    (∀ ξ : E,
      HasFDerivAt (hopfieldEnergy β X) (innerSL ℝ (ξ - hopfieldUpdate β X ξ)) ξ) ∧
    (∀ ξ : E, innerSL ℝ (ξ - hopfieldUpdate β X ξ) = 0 ↔ ξ = hopfieldUpdate β X ξ) ∧
    ConvexOn ℝ Set.univ (hopfieldLSE β X) ∧
    (∀ ξ : E, ‖hopfieldUpdate β X ξ‖ ≤ R) ∧
    (∀ ξ : E,
      (1 / 2) * (‖ξ‖ - R) ^ 2 ≤
        hopfieldEnergy β X ξ + β⁻¹ * Real.log M + (1 / 2) * R ^ 2 ∧
      hopfieldEnergy β X ξ + β⁻¹ * Real.log M + (1 / 2) * R ^ 2 ≤
        (1 / 2) * (‖ξ‖ + R) ^ 2) ∧
    (∀ ξ : E,
      hopfieldEnergy β X (hopfieldUpdate β X ξ) ≤
        hopfieldEnergy β X ξ - (1 / 2) * ‖hopfieldUpdate β X ξ - ξ‖ ^ 2) ∧
    (∀ (ξ₀ : E) (K : ℕ),
      let seq : ℕ → E := fun t => (hopfieldUpdate β X)^[t] ξ₀
      ∑ t ∈ Finset.range K, ‖seq (t + 1) - seq t‖ ^ 2 ≤
        2 * (hopfieldEnergy β X ξ₀ + β⁻¹ * Real.log M + (1 / 2) * R ^ 2))

theorem hypercube_exponential_packing {d M : ℕ} (hd : 0 < d) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hcap : ((M - 1 : ℕ) : ℝ) < Real.exp ((d : ℝ) * ρ ^ 2 / 2)) :
    ∃ X : Fin M → EuclideanSpace ℝ (Fin d),
      (∀ i : Fin M, ‖X i‖ = 1) ∧
      (∀ i j : Fin M, i ≠ j → ⟪X i, X j⟫ ≤ ρ)

theorem hopfield_metastable_contraction_and_capacity [CompleteSpace E] {M : ℕ} (hM : 0 < M)
    {β R Δ r : ℝ} (hβ : 0 < β) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (X : Fin M → E) (hX : ∀ j : Fin M, ‖X j‖ ≤ R) (i : Fin M)
    (hsep0 : ∀ j : Fin M, j ≠ i → Δ ≤ ⟪X i, X i⟫ - ⟪X j, X i⟫)
    (hself : 2 * R * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * (Δ - 2 * R * r)) ≤ r)
    (hcontr : 4 * β * R ^ 2 * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * (Δ - 2 * R * r)) < 1) :
    let Δ' : ℝ := Δ - 2 * R * r
    let L : ℝ := 4 * β * R ^ 2 * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * Δ')
    (∃! ξ_star : E, ξ_star ∈ Metric.closedBall (X i) r ∧ hopfieldUpdate β X ξ_star = ξ_star) ∧
    (∀ ξ_star ∈ Metric.closedBall (X i) r, hopfieldUpdate β X ξ_star = ξ_star →
      ‖ξ_star - X i‖ ≤ 2 * R * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * Δ') ∧
      ∀ ξ₀ ∈ Metric.closedBall (X i) r, ∀ t : ℕ,
        ‖(hopfieldUpdate β X)^[t] ξ₀ - ξ_star‖ ≤ L ^ t * ‖ξ₀ - ξ_star‖) ∧
    (∀ {d K : ℕ}, 0 < d → ∀ {ρ : ℝ}, 0 < ρ →
      ((K - 1 : ℕ) : ℝ) < Real.exp ((d : ℝ) * ρ ^ 2 / 2) →
      ∃ Y : Fin K → EuclideanSpace ℝ (Fin d),
        (∀ a, ‖Y a‖ = 1) ∧ (∀ a b, a ≠ b → 1 - ρ ≤ ⟪Y a, Y a⟫ - ⟪Y b, Y a⟫)) ∧
    (∀ {d K : ℕ} (Y : Fin K → EuclideanSpace ℝ (Fin d)),
      (∀ a, Y a ≠ 0) → (∀ a b, a ≠ b → ⟪Y a, Y b⟫ = 0) → K ≤ d)

theorem classical_hopfield_lyapunov_and_spurious_states {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (hW_sym : ∀ i j : Fin n, W i j = W j i) (hW_diag : ∀ i : Fin n, W i i = 0) :
    (∀ (s : Fin n → ℝ) (k : Fin n),
      classicalHopfieldEnergy W (Function.update s k (-s k)) -
        classicalHopfieldEnergy W s = 2 * s k * localField W s k) ∧
    (∀ s : Fin n → ℝ, isBinaryState s →
      ∃ s_star : Fin n → ℝ, isBinaryState s_star ∧
        classicalHopfieldEnergy W s_star ≤ classicalHopfieldEnergy W s ∧
        ∀ i : Fin n, 0 ≤ s_star i * localField W s_star i) ∧
    (∀ s : Fin n → ℝ,
      classicalHopfieldEnergy W (-s) = classicalHopfieldEnergy W s ∧
      ((∀ i : Fin n, 0 ≤ s i * localField W s i) ↔
        (∀ i : Fin n, 0 ≤ (-s) i * localField W (-s) i))) ∧
    (∀ {p : ℕ} (ξ : Fin p → (Fin n → ℝ)), 0 < n →
      (∀ μ i, ξ μ i ^ 2 = 1) →
      (∀ μ ν, μ ≠ ν → ∑ j : Fin n, ξ μ j * ξ ν j = 0) →
      (∀ i j : Fin n, hebbianWeights ξ i j = hebbianWeights ξ j i) ∧
      (∀ i : Fin n, hebbianWeights ξ i i = 0) ∧
      (∀ (ν : Fin p) (i : Fin n),
        localField (hebbianWeights ξ) (ξ ν) i = (((n : ℝ) - (p : ℝ)) / (n : ℝ)) * ξ ν i))

theorem hopfield_memory_a46_witness :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let t0 : ℝ := (Real.exp (1 / 2) - Real.exp (-(1 / 2))) /
      (Real.exp (1 / 2) + Real.exp (-(1 / 2)))
    let ξ2 : Fin 2 → (Fin 4 → ℝ) := ![fun _ => 1, ![1, 1, -1, -1]]
    let W := hebbianWeights ξ2
    let sBad : Fin 4 → ℝ := ![1, 1, 1, -1]
    let ξ4 : Fin 4 → (Fin 4 → ℝ) :=
      ![fun _ => 1, ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]
    (hopfieldUpdate 1 X ξ = WithLp.toLp 2 ![t0, 0] ∧
      hopfieldEnergy 1 X (hopfieldUpdate 1 X ξ) ≤ hopfieldEnergy 1 X ξ - 1 / 8 ∧
      ‖hopfieldUpdate 1 X (X 0) - X 0‖ ≤ 2 * Real.exp (-2)) ∧
    ((64 : ℝ) < Real.exp ((64 : ℝ) * (1 / 2 : ℝ) ^ 2 / 2) ∧
      ∃ Y : Fin 65 → EuclideanSpace ℝ (Fin 64),
        (∀ i, ‖Y i‖ = 1) ∧ (∀ i j, i ≠ j → ⟪Y i, Y j⟫ ≤ 1 / 2)) ∧
    ((∀ (ν : Fin 2) (i : Fin 4), ξ2 ν i * localField W (ξ2 ν) i = 1 / 2) ∧
      classicalHopfieldEnergy W (-ξ2 0) = classicalHopfieldEnergy W (ξ2 0) ∧
      classicalHopfieldEnergy W (ξ2 0) = -1 ∧
      classicalHopfieldEnergy W (ξ2 0) - classicalHopfieldEnergy W sBad = -1 ∧
      (∀ i : Fin 4, localField (hebbianWeights ξ4) (ξ4 0) i = 0))

```

### `O33` — O45 (`O-10` | New Level-2 Frontier: Online Convex Optimization, FTRL & Universal Regret): — BTL/FTRL Master Lemma, `O(√T)` vs. `O(log T)` Dichotomy, — Data-Adaptive AdaGrad-Norm & 
*File*: `TheoryLab/NNSubRiemannian/O33OnlineConvexOptFTRLAndAdaGrad.lean` (1354 lines | 4 theorems, 1 lemmas, 5 defs)

**Definitions**: `ballProj`, `altGrad`, `altFTL`, `radSign`, `radSum`

```lean
theorem ftrl_be_the_leader_and_linear_regret.{u} :
    (∀ {X : Type u} {K : Set X} (f : ℕ → X → ℝ) (x : ℕ → X),
      (∀ t : ℕ, x (t + 1) ∈ K) →
      (∀ t : ℕ, ∀ u ∈ K,
        ∑ s ∈ Finset.range (t + 1), f s (x (t + 1)) ≤ ∑ s ∈ Finset.range (t + 1), f s u) →
      ∀ T : ℕ, ∀ u ∈ K,
        ∑ t ∈ Finset.range T, f t (x (t + 1)) ≤ ∑ t ∈ Finset.range T, f t u) ∧
    (∀ {X : Type u} {K : Set X} (R : X → ℝ) (f : ℕ → X → ℝ) (x : ℕ → X),
      (∀ t : ℕ, x t ∈ K) →
      (∀ u ∈ K, R (x 0) ≤ R u) →
      (∀ t : ℕ, ∀ u ∈ K,
        R (x (t + 1)) + ∑ s ∈ Finset.range (t + 1), f s (x (t + 1)) ≤
          R u + ∑ s ∈ Finset.range (t + 1), f s u) →
      ∀ T : ℕ, ∀ u ∈ K,
        ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
          (R u - R (x 0)) + ∑ t ∈ Finset.range T, (f t (x t) - f t (x (t + 1)))) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {K : Set E} (_hK : Convex ℝ K) (η : ℝ) (_hη : 0 < η) (g x : ℕ → E)
      (_hx_mem : ∀ t : ℕ, x t ∈ K)
      (_hx_min : ∀ t : ℕ, ∀ z ∈ K,
        (1 / (2 * η)) * ‖x t‖ ^ 2 + ∑ s ∈ Finset.range t, ⟪g s, x t⟫ ≤
          (1 / (2 * η)) * ‖z‖ ^ 2 + ∑ s ∈ Finset.range t, ⟪g s, z⟫)
      (T : ℕ) (u : E) (_hu : u ∈ K),
      ∑ t ∈ Finset.range T, ⟪g t, x t - u⟫ ≤
        ‖u‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ∧
      (∀ D G : ℝ, 0 < D → 0 < G → 1 ≤ T → ‖u‖ ≤ D → (∀ t < T, ‖g t‖ ≤ G) →
        η = D / (G * Real.sqrt (T : ℝ)) →
        ∑ t ∈ Finset.range T, ⟪g t, x t - u⟫ ≤ D * G * Real.sqrt (T : ℝ))) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (η : ℝ) (_hη : 0 < η) (g : ℕ → E) (T : ℕ) (u : E),
      let S : ℕ → E := fun t => ∑ s ∈ Finset.range t, g s
      let w : ℕ → E := fun t => (-η) • S t
      (∀ t : ℕ, w (t + 1) = w t - η • g t) ∧
      ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ =
        ‖u‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 -
          ‖u + η • S T‖ ^ 2 / (2 * η)) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {K : Set E} (α G : ℝ) (_hα : 0 < α) (_hG : 0 ≤ G)
      (f : ℕ → E → ℝ) (g x : ℕ → E)
      (_hbtl_min : ∀ t : ℕ, ∀ u ∈ K,
        ∑ s ∈ Finset.range t, f s (x t) ≤ ∑ s ∈ Finset.range t, f s u)
      (_hH_strong : ∀ t : ℕ,
        ((t : ℝ) * α / 2) * ‖x (t + 1) - x t‖ ^ 2 ≤
          ∑ s ∈ Finset.range t, f s (x (t + 1)) - ∑ s ∈ Finset.range t, f s (x t))
      (_hft_sc : ∀ t : ℕ,
        f t (x t) - f t (x (t + 1)) ≤ ⟪g t, x t - x (t + 1)⟫ - (α / 2) * ‖x (t + 1) - x t‖ ^ 2)
      (_hgrad_bdd : ∀ t : ℕ, ‖g t‖ ≤ G)
      (T : ℕ) (_hT : 1 ≤ T) (u : E) (_hu : u ∈ K),
      ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
        (G ^ 2 / (2 * α)) * (1 + Real.log (T : ℝ))) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (μ B : ℝ) (_hμ : 0 < μ) (_hB : 0 ≤ B) (y : ℕ → E) (T : ℕ) (_hT : 1 ≤ T) (u : E),
      (∀ t < T, ‖y t‖ ≤ B) →
      let x : ℕ → E := fun t => if t = 0 then 0 else ((t : ℝ)⁻¹) • ∑ s ∈ Finset.range t, y s
      ∑ t ∈ Finset.range T, ((μ / 2) * ‖x t - y t‖ ^ 2 - (μ / 2) * ‖u - y t‖ ^ 2) ≤
        2 * μ * B ^ 2 * (1 + Real.log (T : ℝ)))

theorem adagrad_norm_universal_regret_and_log_sum.{u} :
    (∀ (ε : ℝ) (_hε : 0 ≤ ε) (a : ℕ → ℝ) (_ha : ∀ t : ℕ, 0 ≤ a t) (T : ℕ),
      let S : ℕ → ℝ := fun t => ε + ∑ s ∈ Finset.range t, a s
      Real.sqrt (S T) - Real.sqrt ε ≤ ∑ t ∈ Finset.range T, a t / Real.sqrt (S (t + 1)) ∧
      ∑ t ∈ Finset.range T, a t / Real.sqrt (S (t + 1)) ≤ 2 * (Real.sqrt (S T) - Real.sqrt ε)) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (D c ε : ℝ) (_hD : 0 ≤ D) (_hc : 0 < c) (_hε : 0 ≤ ε)
      (g w : ℕ → E) (u : E)
      (_hdom : ∀ t : ℕ, ‖w t - u‖ ≤ D)
      (_hstep : ∀ t : ℕ,
        let S : ℕ → ℝ := fun k => ε + ∑ s ∈ Finset.range k, ‖g s‖ ^ 2
        let η : ℝ := if S (t + 1) = 0 then 0 else c / Real.sqrt (S (t + 1))
        ‖w (t + 1) - u‖ ≤ ‖(w t - η • g t) - u‖)
      (T : ℕ),
      ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ ≤
        (D ^ 2 / (2 * c) + c) * Real.sqrt (ε + ∑ t ∈ Finset.range T, ‖g t‖ ^ 2) -
          c * Real.sqrt ε ∧
      (0 < D → c = D / Real.sqrt 2 →
        ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ ≤
          Real.sqrt 2 * D * Real.sqrt (ε + ∑ t ∈ Finset.range T, ‖g t‖ ^ 2))) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (R ε : ℝ) (_hR : 0 < R) (_hε : 0 ≤ ε) (g : ℕ → E) (u : E) (_hu : ‖u‖ ≤ R) (T : ℕ),
      let S : ℕ → ℝ := fun k => ε + ∑ s ∈ Finset.range k, ‖g s‖ ^ 2
      let c : ℝ := (2 * R) / Real.sqrt 2
      let w : ℕ → E := fun k => Nat.rec 0 (fun t wt =>
        ballProj R (wt - (if S (t + 1) = 0 then 0 else c / Real.sqrt (S (t + 1))) • g t)) k
      ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ ≤
        2 * Real.sqrt 2 * R * Real.sqrt (ε + ∑ t ∈ Finset.range T, ‖g t‖ ^ 2)) ∧
    (∀ (ε : ℝ) (_hε : 0 < ε) (a : ℕ → ℝ) (_ha : ∀ t : ℕ, 0 ≤ a t) (T : ℕ),
      let S : ℕ → ℝ := fun t => ε + ∑ s ∈ Finset.range t, a s
      ∑ t ∈ Finset.range T, a t / S (t + 1) ≤ Real.log (S T / ε)) ∧
    (∀ (d : ℕ) (ε G : ℝ) (_hε : 0 < ε) (_hG : 0 ≤ G)
      (g : ℕ → Fin d → ℝ) (T : ℕ) (_hg : ∀ t < T, ∀ j : Fin d, |g t j| ≤ G),
      ∑ j : Fin d, ∑ t ∈ Finset.range T,
          (g t j) ^ 2 / (ε + ∑ s ∈ Finset.range (t + 1), (g s j) ^ 2) ≤
        (d : ℝ) * Real.log (1 + (T : ℝ) * G ^ 2 / ε) ∧
      ∑ j : Fin d, Real.sqrt (ε + ∑ t ∈ Finset.range T, (g t j) ^ 2) ≤
        Real.sqrt (d : ℝ) *
          Real.sqrt ((d : ℝ) * ε + ∑ j : Fin d, ∑ t ∈ Finset.range T, (g t j) ^ 2))

theorem ftl_linear_failure_and_minimax_sqrt_lower_bound :
    (∀ (T : ℕ) (_hT : 1 ≤ T),
      (∀ t : ℕ, |altGrad t| ≤ 1 ∧ |altFTL t| ≤ 1) ∧
      (∀ t : ℕ, ∀ z : ℝ, |z| ≤ 1 →
        ∑ s ∈ Finset.range (t + 1), altGrad s * altFTL (t + 1) ≤
          ∑ s ∈ Finset.range (t + 1), altGrad s * z) ∧
      ∑ t ∈ Finset.range T, altGrad t * (altFTL t - 0) = (T : ℝ) - 1 ∧
      ∑ t ∈ Finset.range T, altGrad t * (altFTL t - (-1 : ℝ) ^ T) = (T : ℝ) - 1 / 2) ∧
    (∀ (T : ℕ) (_hT : 1 ≤ T) (x : ℕ → ℝ),
      (∀ t : ℕ, |x t| ≤ 1) →
      (∀ t : ℕ, ∀ z : ℝ, |z| ≤ 1 →
        (Real.sqrt (T : ℝ) / 2) * (x t) ^ 2 + ∑ s ∈ Finset.range t, altGrad s * x t ≤
          (Real.sqrt (T : ℝ) / 2) * z ^ 2 + ∑ s ∈ Finset.range t, altGrad s * z) →
      ∀ u : ℝ, |u| ≤ 1 →
        ∑ t ∈ Finset.range T, altGrad t * (x t - u) ≤ Real.sqrt (T : ℝ)) ∧
    (∀ (T : ℕ) (_hT : 1 ≤ T) (D G : ℝ) (_hD : 0 ≤ D) (_hG : 0 ≤ G)
      (A : Fin T → (Fin T → Bool) → ℝ),
      (∀ t : Fin T, ∀ σ τ : Fin T → Bool,
        (∀ s : Fin T, s < t → σ s = τ s) → A t σ = A t τ) →
      ∃ σ : Fin T → Bool, ∃ u : ℝ, |u| ≤ D ∧
        D * G * Real.sqrt ((T : ℝ) / 3) ≤
          ∑ t : Fin T, (G * radSign (σ t)) * (A t σ - u))

theorem oco_ftrl_adagrad_o45_witness :
    (∑ t ∈ Finset.range 10, altGrad t * (altFTL t - 0) = 9 ∧
      (∀ x : ℕ → ℝ, (∀ t, |x t| ≤ 1) →
        (∀ t, ∀ z : ℝ, |z| ≤ 1 →
          (Real.sqrt 10 / 2) * (x t) ^ 2 + ∑ s ∈ Finset.range t, altGrad s * x t ≤
            (Real.sqrt 10 / 2) * z ^ 2 + ∑ s ∈ Finset.range t, altGrad s * z) →
        ∀ u : ℝ, |u| ≤ 1 → ∑ t ∈ Finset.range 10, altGrad t * (x t - u) ≤ Real.sqrt 10) ∧
      Real.sqrt 10 < 4) ∧
    (∀ (T : ℕ) (_hT : 1 ≤ T) (u : ℝ) (_hu : |u| ≤ 1),
      let g : ℕ → ℝ := fun t => if t = 0 then 1 else 0
      let S : ℕ → ℝ := fun k => ∑ s ∈ Finset.range k, (g s) ^ 2
      let c : ℝ := 2 / Real.sqrt 2
      let w : ℕ → ℝ := fun k => Nat.rec 0 (fun t wt =>
        ballProj 1 (wt - (if S (t + 1) = 0 then 0 else c / Real.sqrt (S (t + 1))) * g t)) k
      ∑ t ∈ Finset.range T, g t * (w t - u) ≤ 2 * Real.sqrt 2) ∧
    (∀ (y : ℕ → ℝ) (u : ℝ), (∀ t < 10, |y t| ≤ 1) →
      let x : ℕ → ℝ := fun t => if t = 0 then 0 else ((t : ℝ)⁻¹) * ∑ s ∈ Finset.range t, y s
      ∑ t ∈ Finset.range 10, ((x t - y t) ^ 2 - (u - y t) ^ 2) ≤ 4 * (1 + Real.log 10)) ∧
    (∀ (A : Fin 12 → (Fin 12 → Bool) → ℝ),
      (∀ t : Fin 12, ∀ σ τ : Fin 12 → Bool,
        (∀ s : Fin 12, s < t → σ s = τ s) → A t σ = A t τ) →
      ∃ σ : Fin 12 → Bool, ∃ u : ℝ, |u| ≤ 1 ∧
        2 ≤ ∑ t : Fin 12, radSign (σ t) * (A t σ - u))

```
