# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: Complete Library Theorem-Signature Audit (For File Upload to ChatGPT Pro / Thinking / Deep Research)
> **Primary Audit Criteria**:
> - Perform a comprehensive audit of all machine-extracted Lean `theorem` declarations across the entire repository (zero proof bodies);
> - Call out repetitive template segments, overly restrictive assumptions, and the strongest foundational breakthroughs;
> - Recommend the highest-leverage next research trajectory across Level 2+ frontiers.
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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `8a78d05`, committed `2026-12-30 13:52:31 +0000`)
- **Generated**: `2026-12-30 13:58 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 281 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `281` Lean files (`273,313` lines), **`1902`** public `theorem` declarations, **`1200`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=41 (Architecture) | `O`=42 (Optimizers) | `D`=40 (Dynamics & Generalization) | `M`=34 (Macro Effective Theory) | Base=93

---
## All 190 Modules — Exact Lean Theorem Signatures (Grouped by Pillar, Proof Bodies Stripped)

## === Pillar `C` (6 modules) ===

### `C01` — C01: Matrix Factorization `Φ(W₁, W₂) = W₂ W₁` — Balance Conservation & Imbalance Invariance
*File*: `TheoryLab/NNSubRiemannian/C01MatrixFactorization.lean` (201 lines | 8 theorems, 0 lemmas, 6 defs)

```lean
theorem imbalance_transpose
    {d_in r d_out R : Type*}
    [Fintype d_in] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) :
    (imbalance W₁ W₂)ᵀ = imbalance W₁ W₂

theorem realize_adjoint
    {d_in r d_out R : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R)
    (U : Matrix d_out d_in R)
    (δW₁ : Matrix r d_in R) (δW₂ : Matrix d_out r R) :
    frobInner U (dRealize W₁ W₂ δW₁ δW₂) =
      frobInner (horizStep1 W₂ U) δW₁ + frobInner (horizStep2 W₁ U) δW₂

theorem imbalance_tangent_deriv_eq_zero
    {d_in r d_out R : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R)
    (U : Matrix d_out d_in R) :
    (horizStep1 W₂ U * W₁ᵀ + W₁ * (horizStep1 W₂ U)ᵀ) -
      ((horizStep2 W₁ U)ᵀ * W₂ + W₂ᵀ * horizStep2 W₁ U) = 0

theorem hasDerivAt_realize_entry
    {d_in r d_out : Type*}
    [Fintype r]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (W₁' : Matrix r d_in ℝ) (W₂' : Matrix d_out r ℝ) (t : ℝ)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (W₁' i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (W₂' i j) t)
    (i : d_out) (j : d_in) :
    HasDerivAt (fun τ => realize (W₁ τ) (W₂ τ) i j)
      (dRealize (W₁ t) (W₂ t) W₁' W₂' i j) t

theorem hasDerivAt_imbalance_entry_eq_zero
    {d_in r d_out : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ) (t : ℝ)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) U i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) U i j) t)
    (i j : r) :
    HasDerivAt (fun τ => imbalance (W₁ τ) (W₂ τ) i j) 0 t

theorem imbalance_const_of_horizFlow_open
    {d_in r d_out : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ)
    (hW₁ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) (U t) i j) t)
    (hW₂ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) (U t) i j) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    imbalance (W₁ t₁) (W₂ t₁) = imbalance (W₁ t₂) (W₂ t₂)

theorem imbalance_const_of_horizFlow
    {d_in r d_out : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ)
    (hW₁ : ∀ t i j, HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) (U t) i j) t)
    (hW₂ : ∀ t i j, HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) (U t) i j) t)
    (t₁ t₂ : ℝ) :
    imbalance (W₁ t₁) (W₂ t₁) = imbalance (W₁ t₂) (W₂ t₂)

theorem balanced_preserved_of_horizFlow
    {d_in r d_out : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ) (c : ℝ)
    (hW₁ : ∀ t i j, HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) (U t) i j) t)
    (hW₂ : ∀ t i j, HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) (U t) i j) t)
    (h0 : imbalance (W₁ 0) (W₂ 0) = c • (1 : Matrix r r ℝ))
    (t : ℝ) :
    imbalance (W₁ t) (W₂ t) = c • (1 : Matrix r r ℝ)

```

### `C02` — C02: Matrix Factorization `Φ(W₁, W₂) = W₂ W₁` — Exact Lyapunov Holonomy Equation
*File*: `TheoryLab/NNSubRiemannian/C02LyapunovHolonomy.lean` (835 lines | 20 theorems, 12 lemmas, 13 defs)

```lean
theorem hasDerivAt_horizStep1_comp
    {d_in r d_out : Type*} [Fintype d_in] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U V : Matrix d_out d_in ℝ) (t : ℝ)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) U i j) t)
    (i : r) (j : d_in) :
    HasDerivAt (fun τ => horizStep1 (W₂ τ) V i j) ((W₁ t * (Uᵀ * V)) i j) t

theorem hasDerivAt_horizStep2_comp
    {d_in r d_out : Type*} [Fintype d_in] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U V : Matrix d_out d_in ℝ) (t : ℝ)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) U i j) t)
    (i : d_out) (j : r) :
    HasDerivAt (fun τ => horizStep2 (W₁ τ) V i j) (((V * Uᵀ) * W₂ t) i j) t

theorem horizLieBracket_eq_diff
    {d_in r d_out R : Type*} [Fintype d_in] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) (U V : Matrix d_out d_in R) :
    (W₁ * (Uᵀ * V) - W₁ * (Vᵀ * U) = horizLieBracket1 W₁ U V) ∧
    ((V * Uᵀ) * W₂ - (U * Vᵀ) * W₂ = horizLieBracket2 W₂ U V)

theorem gaugeVec_mem_ker_dRealize
    {d_in r d_out R : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) (M : Matrix r r R) :
    dRealize W₁ W₂ (gaugeVec1 W₁ M) (gaugeVec2 W₂ M) = 0

theorem gaugeVec_frobInner_horizLieBracket
    {d_in r d_out R : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R)
    (U V : Matrix d_out d_in R) (N : Matrix r r R) :
    frobInner (gaugeVec1 W₁ N) (horizLieBracket1 W₁ U V) +
      frobInner (gaugeVec2 W₂ N) (horizLieBracket2 W₂ U V) =
    Matrix.trace (Nᵀ * bracketMoment W₁ W₂ U V)

theorem gaugeVec_frobInner_gaugeVec
    {d_in r d_out R : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) (N M : Matrix r r R) :
    frobInner (gaugeVec1 W₁ N) (gaugeVec1 W₁ M) +
      frobInner (gaugeVec2 W₂ N) (gaugeVec2 W₂ M) =
    Matrix.trace (Nᵀ * (M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M))

theorem sylvester_of_orth_gauge
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (U V : Matrix d_out d_in ℝ) (M : Matrix r r ℝ)
    (horth : ∀ N : Matrix r r ℝ,
      frobInner (gaugeVec1 W₁ N) (horizLieBracket1 W₁ U V - gaugeVec1 W₁ M) +
      frobInner (gaugeVec2 W₂ N) (horizLieBracket2 W₂ U V - gaugeVec2 W₂ M) = 0) :
    M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M = bracketMoment W₁ W₂ U V

theorem lyapunov_of_sylvester_skew
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (M B : Matrix r r ℝ)
    (hB : Bᵀ = -B)
    (hS : M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M = B) :
    anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M)

theorem skew_eq_of_sylvester_skew
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (M B : Matrix r r ℝ)
    (hB : Bᵀ = -B)
    (hS : M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M = B) :
    anticomm (skewPart M) (gramSum W₁ W₂) + comm (symPart M) (imbalance W₁ W₂) = (2 : ℝ) • B

theorem imbalance_tangent_deriv_gauge
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ) (M : Matrix r r ℝ) :
    (gaugeVec1 W₁ M * W₁ᵀ + W₁ * (gaugeVec1 W₁ M)ᵀ) -
      ((gaugeVec2 W₂ M)ᵀ * W₂ + W₂ᵀ * gaugeVec2 W₂ M) =
    -anticomm (symPart M) (gramSum W₁ W₂) + comm (imbalance W₁ W₂) (skewPart M)

theorem balanced_symPart_gaugeVec_eq_zero
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (M : Matrix r r ℝ) (c : ℝ)
    (hbal : imbalance W₁ W₂ = c • (1 : Matrix r r ℝ))
    (hlyap : anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M)) :
    symPart M * W₁ = 0 ∧ W₂ * symPart M = 0

theorem balanced_gaugeVec_eq_skewPart
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (M : Matrix r r ℝ) (c : ℝ)
    (hbal : imbalance W₁ W₂ = c • (1 : Matrix r r ℝ))
    (hlyap : anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M)) :
    gaugeVec1 W₁ M = gaugeVec1 W₁ (skewPart M) ∧
    gaugeVec2 W₂ M = gaugeVec2 W₂ (skewPart M)

theorem balanced_symPart_eq_zero_of_ne_zero
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (M : Matrix r r ℝ) (c : ℝ) (hc : c ≠ 0)
    (hbal : imbalance W₁ W₂ = c • (1 : Matrix r r ℝ))
    (hlyap : anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M)) :
    symPart M = 0

theorem balanced_symPart_eq_zero_of_isUnit_gramSum
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (M : Matrix r r ℝ) (c : ℝ)
    (hbal : imbalance W₁ W₂ = c • (1 : Matrix r r ℝ))
    (hG : IsUnit (gramSum W₁ W₂))
    (hlyap : anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M)) :
    symPart M = 0

theorem sylvesterMap_injective_of_isUnit_gram1
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (hG₁ : IsUnit (W₁ * W₁ᵀ)) :
    Function.Injective (sylvesterMap (W₁ * W₁ᵀ) (W₂ᵀ * W₂))

theorem gauge_eq_ker_dRealize_of_fullRank
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (hG₁ : IsUnit (W₁ * W₁ᵀ)) (hG₂ : IsUnit (W₂ᵀ * W₂))
    (v₁ : Matrix r d_in ℝ) (v₂ : Matrix d_out r ℝ)
    (hv : dRealize W₁ W₂ v₁ v₂ = 0) :
    ∃! M : Matrix r r ℝ, v₁ = gaugeVec1 W₁ M ∧ v₂ = gaugeVec2 W₂ M

theorem exists_unique_vertical_gauge_of_fullRank
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (U V : Matrix d_out d_in ℝ)
    (hG₁ : IsUnit (W₁ * W₁ᵀ)) (hG₂ : IsUnit (W₂ᵀ * W₂)) :
    ∃! M : Matrix r r ℝ,
      ∃ Q : Matrix d_out d_in ℝ,
        horizLieBracket1 W₁ U V = gaugeVec1 W₁ M + horizStep1 W₂ Q ∧
        horizLieBracket2 W₂ U V = gaugeVec2 W₂ M + horizStep2 W₁ Q

theorem lyapunov_and_balanced_of_fullRank
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (U V : Matrix d_out d_in ℝ) (M : Matrix r r ℝ) (Q : Matrix d_out d_in ℝ)
    (h1 : horizLieBracket1 W₁ U V = gaugeVec1 W₁ M + horizStep1 W₂ Q)
    (h2 : horizLieBracket2 W₂ U V = gaugeVec2 W₂ M + horizStep2 W₁ Q) :
    anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M) ∧
    (∀ c : ℝ, imbalance W₁ W₂ = c • (1 : Matrix r r ℝ) →
      IsUnit (gramSum W₁ W₂) → symPart M = 0)

theorem unbalanced_holonomy_non_skew_witness :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![2 / 5, 0]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1 / 5, 0]]
    horizLieBracket1 W₁ U V = gaugeVec1 W₁ M + horizStep1 W₂ Q ∧
    horizLieBracket2 W₂ U V = gaugeVec2 W₂ M + horizStep2 W₁ Q ∧
    anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M) ∧
    symPart M ≠ 0

theorem rank_deficient_non_gauge_counterexample :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
    dRealize W₁ W₂ (horizLieBracket1 W₁ U V) (horizLieBracket2 W₂ U V) = 0 ∧
    (∀ Q : Matrix (Fin 2) (Fin 2) ℝ,
      frobInner (horizStep1 W₂ Q) (horizLieBracket1 W₁ U V) +
      frobInner (horizStep2 W₁ Q) (horizLieBracket2 W₂ U V) = 0) ∧
    (¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      horizLieBracket1 W₁ U V = gaugeVec1 W₁ M ∧
      horizLieBracket2 W₂ U V = gaugeVec2 W₂ M)

```

### `C03` — C03: RMSNorm / 0-Homogeneous Radial Vertical Fiber Identity
*File*: `TheoryLab/NNSubRiemannian/C03RadialFiber.lean` (420 lines | 10 theorems, 8 lemmas, 4 defs)

```lean
theorem euler_zero_homog
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ t : ℝ, 0 < t → Φ (scaleW t θ) = Φ θ) :
    projW θ ∈ vertSpace Φ θ

theorem inner_rad_horizField_eq_zero
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ t : ℝ, 0 < t → Φ (scaleW t θ) = Φ θ)
    (a : F) :
    inner ℝ (projW θ) (horizField Φ a θ) = 0

theorem hasDerivAt_norm_sq_W_eq_zero
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    (θ : ℝ → EuclideanSpace ℝ (dW ⊕ dR)) (u : F) (t : ℝ)
    (hΦ : DifferentiableAt ℝ Φ (θ t))
    (hhom : ∀ s : ℝ, 0 < s → Φ (scaleW s (θ t)) = Φ (θ t))
    (hθ : HasDerivAt θ (horizField Φ u (θ t)) t) :
    HasDerivAt (fun τ => inner ℝ (projW (θ τ)) (projW (θ τ))) 0 t

theorem norm_sq_W_const_of_horizFlow_open
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → EuclideanSpace ℝ (dW ⊕ dR)) (u : ℝ → F)
    (hΦ : ∀ t ∈ s, DifferentiableAt ℝ Φ (θ t))
    (hhom : ∀ t ∈ s, ∀ c : ℝ, 0 < c → Φ (scaleW c (θ t)) = Φ (θ t))
    (hθ : ∀ t ∈ s, HasDerivAt θ (horizField Φ (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ‖projW (θ t₁)‖ ^ 2 = ‖projW (θ t₂)‖ ^ 2

theorem horizField_scaleW
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)} {t : ℝ} (ht : 0 < t)
    (hΦ : DifferentiableAt ℝ Φ (scaleW t θ))
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (a : F) :
    horizField Φ a (scaleW t θ) = scaleW t⁻¹ (horizField Φ a θ)

theorem fderiv_horizField_rad
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (a : F) :
    fderiv ℝ (horizField Φ a) θ (projW θ) = -projW (horizField Φ a θ)

theorem inner_rad_vertCoupling
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (a b : F) :
    inner ℝ (projW θ) (vertCoupling Φ θ a b) = -ntk2W Φ θ a b

theorem inner_rad_vertCouplingPlus
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (a b : F) :
    inner ℝ (projW θ) (vertCouplingPlus Φ θ a b) = -ntk2W Φ θ a b

theorem inner_rad_vertCouplingMinus
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (u v : F) :
    inner ℝ (projW θ) (vertCouplingMinus Φ θ u v) = 0

theorem rmsnorm_radial_witness :
    let θ₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 fun i => match i with
        | Sum.inl 0 => 1
        | Sum.inl 1 => 0
        | Sum.inr 0 => 1
    let e₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i => match i with
        | 0 => 1
        | 1 => 0
    let e₂ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i => match i with
        | 0 => 0
        | 1 => 1
    (∀ t : ℝ, 0 < t → ∀ θ, rmsNormToy (scaleW t θ) = rmsNormToy θ) ∧
    (projW θ₀ ∈ vertSpace rmsNormToy θ₀) ∧
    (inner ℝ (projW θ₀) (vertCouplingPlus rmsNormToy θ₀ e₂ e₂) = -ntk2W rmsNormToy θ₀ e₂ e₂) ∧
    (inner ℝ (projW θ₀) (vertCouplingMinus rmsNormToy θ₀ e₁ e₂) = 0)

```

### `C04` — C04: Proposition 1 — Function-Space Closure / Riemannian Submersion
*File*: `TheoryLab/NNSubRiemannian/C04ClosureSubmersion.lean` (559 lines | 12 theorems, 2 lemmas, 2 defs)

```lean
theorem fderiv_ntk2_apply
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a b : F) (V : E) :
    fderiv ℝ (fun x => ntk2 Φ x a b) θ V =
      inner ℝ V (rawCoupling Φ θ a b + rawCoupling Φ θ b a)

theorem fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a b : F)
    {V : E} (hV : V ∈ vertSpace Φ θ) :
    fderiv ℝ (fun x => ntk2 Φ x a b) θ V = 2 * inner ℝ V (vertCouplingPlus Φ θ a b)

theorem vertCouplingPlus_eq_zero_iff_forall_fderiv_ntk2_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a b : F) :
    vertCouplingPlus Φ θ a b = 0 ↔
      ∀ V ∈ vertSpace Φ θ, fderiv ℝ (fun x => ntk2 Φ x a b) θ V = 0

theorem forall_vertCouplingPlus_eq_zero_iff_forall_fderiv_ntk2_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) :
    (∀ a b : F, vertCouplingPlus Φ θ a b = 0) ↔
      ∀ a b : F, ∀ V ∈ vertSpace Φ θ, fderiv ℝ (fun x => ntk2 Φ x a b) θ V = 0

theorem ntk2_const_along_vertical_curve
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (γ : ℝ → E) (y₀ a b : F)
    (hγ : ∀ t ∈ s, DifferentiableAt ℝ γ t)
    (hfiber : ∀ t ∈ s, Φ (γ t) = y₀)
    (hΦ : ∀ t ∈ s, ContDiffAt ℝ 2 Φ (γ t))
    (hS : ∀ t ∈ s, vertCouplingPlus Φ (γ t) a b = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ntk2 Φ (γ t₁) a b = ntk2 Φ (γ t₂) a b

theorem exists_fiber_curve_of_surjective_fderiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {θ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ))
    {V : E} (hV : V ∈ vertSpace Φ θ) :
    ∃ γ : ℝ → E, γ 0 = θ ∧ HasDerivAt γ V 0 ∧ ∀ᶠ t in nhds (0 : ℝ), Φ (γ t) = Φ θ

theorem vertCouplingPlus_eq_zero_of_const_on_fiber_of_submersion
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {θ : E} (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ))
    (hconst : ∀ᶠ x in nhds θ, Φ x = Φ θ → ntk2 Φ x a b = ntk2 Φ θ a b) :
    vertCouplingPlus Φ θ a b = 0

theorem vertCouplingPlus_eq_zero_iff_local_fiber_curves_of_submersion
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {θ : E} (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ)) :
    vertCouplingPlus Φ θ a b = 0 ↔
      ∀ (γ : ℝ → E), γ 0 = θ → DifferentiableAt ℝ γ 0 →
        (∀ᶠ t in nhds (0 : ℝ), Φ (γ t) = Φ θ) →
        HasDerivAt (fun t => ntk2 Φ (γ t) a b) 0 0

theorem hasDerivAt_scalarFun_horizFlow
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} (θ : ℝ → E) (a u : F) (t : ℝ)
    (hΦ : DifferentiableAt ℝ Φ (θ t))
    (hθ : HasDerivAt θ (horizField Φ u (θ t)) t) :
    HasDerivAt (fun τ => scalarFun Φ a (θ τ)) (ntk2 Φ (θ t) a u) t

theorem fderiv_ntk2_rad_eq_neg_two_ntk2W
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (a b : F) :
    fderiv ℝ (fun x => ntk2 Φ x a b) θ (projW θ) = -2 * ntk2W Φ θ a b

theorem radialSq_submersion_witness :
    let θ₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
    let v : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    (∀ x a b, ntk2 radialSq x a b = 4 * a * b * radialSq x) ∧
    (∀ x a b, vertCouplingPlus radialSq x a b = 0) ∧
    (Function.Surjective (fderiv ℝ radialSq θ₀)) ∧
    (v ∈ vertSpace radialSq θ₀ ∧ v ≠ 0) ∧
    (∀ a b, fderiv ℝ (fun x => ntk2 radialSq x a b) θ₀ v = 0)

theorem non_submersion_singleton_fiber_counterexample :
    let e₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
    let e₂ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    (ContDiff ℝ 2 singularFiberMap) ∧
    (∀ x, singularFiberMap x = singularFiberMap 0 → x = 0) ∧
    (∀ x, singularFiberMap x = singularFiberMap 0 →
      ntk2 singularFiberMap x e₁ e₂ = ntk2 singularFiberMap 0 e₁ e₂) ∧
    (e₂ ∈ vertSpace singularFiberMap 0) ∧
    (fderiv ℝ (fun x => ntk2 singularFiberMap x e₁ e₂) 0 e₂ = 1) ∧
    (vertCouplingPlus singularFiberMap 0 e₁ e₂ ≠ 0)

```

### `C05` — C05: Proposition 2 — Horizontal Curvature & Infinitesimal Holonomy Shift
*File*: `TheoryLab/NNSubRiemannian/C05HolonomyShift.lean` (668 lines | 13 theorems, 2 lemmas, 7 defs)

```lean
theorem lieBracket_scalar_action
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {X Y : E → E} {θ : E}
    (hf : ContDiffAt ℝ 2 f θ)
    (hX : DifferentiableAt ℝ X θ) (hY : DifferentiableAt ℝ Y θ) :
    fderiv ℝ (fun x => fderiv ℝ f x (Y x)) θ (X θ) -
      fderiv ℝ (fun x => fderiv ℝ f x (X x)) θ (Y θ) =
      fderiv ℝ f θ (lieBracket X Y θ)

theorem vertProj_lieBracket_horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) (u v : F) :
    vertProj Φ θ (lieBracket (horizField Φ u) (horizField Φ v) θ) =
      -(2 : ℝ) • vertCouplingMinus Φ θ u v

theorem inner_vert_lieBracket_horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) (u v : F) {w : E} (hw : w ∈ vertSpace Φ θ) :
    inner ℝ w (lieBracket (horizField Φ u) (horizField Φ v) θ) =
      -2 * inner ℝ w (vertCouplingMinus Φ θ u v)

theorem fderiv_ntk2_vertHolonomy
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (δA : ℝ) (a b u v : F) :
    fderiv ℝ (fun x => ntk2 Φ x a b) θ
      (δA • vertProj Φ θ (lieBracket (horizField Φ u) (horizField Φ v) θ)) =
      -4 * δA * inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingMinus Φ θ u v)

theorem fderiv_ntk2_lieBracket_decomp
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (δA : ℝ) (a b u v : F) :
    fderiv ℝ (fun x => ntk2 Φ x a b) θ
      (δA • lieBracket (horizField Φ u) (horizField Φ v) θ) =
      -4 * δA * inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingMinus Φ θ u v) +
        δA * fderiv ℝ (fun x => ntk2 Φ x a b) θ
          (horizProj Φ θ (lieBracket (horizField Φ u) (horizField Φ v) θ))

theorem inner_rad_lieBracket_eq_zero
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (u v : F) :
    inner ℝ (projW θ) (lieBracket (horizField Φ u) (horizField Φ v) θ) = 0

theorem HasTaylor2At.flowStep2_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {Z : E → E} {θ v w : E} (s : ℝ)
    (hF : HasTaylor2At F θ v w)
    (hZ : ContDiffAt ℝ 1 Z θ) :
    HasTaylor2At (fun t => flowStep2 Z (s * t) (F t))
      θ (v + s • Z θ) (w + (2 * s) • fderiv ℝ Z θ v + s ^ 2 • fderiv ℝ Z θ (Z θ))

theorem hasTaylor2At_commLoop2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : E → E} {θ : E}
    (hX : ContDiffAt ℝ 1 X θ) (hY : ContDiffAt ℝ 1 Y θ) :
    HasTaylor2At (fun t => commLoop2 X Y t θ) θ 0 ((2 : ℝ) • lieBracket X Y θ)

theorem HasTaylor2At.tendsto_comp_fderiv
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {γ : ℝ → E} {f : E → G} {θ w : E}
    (hγ : HasTaylor2At γ θ 0 w) (hf : DifferentiableAt ℝ f θ) :
    Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (f (γ t) - f θ))
      (nhdsWithin 0 {0}ᶜ) (nhds ((2⁻¹ : ℝ) • fderiv ℝ f θ w))

theorem hasTaylor2At_closedLoop2
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (u v : F) :
    HasTaylor2At (fun t => closedLoop2 Φ u v t θ) θ 0
      ((-4 : ℝ) • vertCouplingMinus Φ θ u v)

theorem tendsto_output_closedLoop2
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (u v : F) :
    Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (Φ (closedLoop2 Φ u v t θ) - Φ θ))
      (nhdsWithin 0 {0}ᶜ) (nhds 0)

theorem tendsto_ntk2_closedLoop2
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a b u v : F) :
    Filter.Tendsto
      (fun t : ℝ => (t ^ 2)⁻¹ * (ntk2 Φ (closedLoop2 Φ u v t θ) a b - ntk2 Φ θ a b))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (-4 * inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingMinus Φ θ u v)))

theorem holonomy_shift_witness :
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    let v₃ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1
    (ContDiff ℝ 2 holonomyToy) ∧
    (vertCouplingPlus holonomyToy 0 e₁ e₂ = (2⁻¹ : ℝ) • v₃) ∧
    (vertCouplingMinus holonomyToy 0 e₁ e₂ = (2⁻¹ : ℝ) • v₃) ∧
    (vertProj holonomyToy 0 (lieBracket (horizField holonomyToy e₁) (horizField holonomyToy e₂) 0) =
      -v₃) ∧
    (inner ℝ (vertCouplingPlus holonomyToy 0 e₁ e₂) (vertCouplingMinus holonomyToy 0 e₁ e₂) = 4⁻¹) ∧
    (∀ δA : ℝ,
      fderiv ℝ (fun x => ntk2 holonomyToy x e₁ e₂) 0
        (δA • vertProj holonomyToy 0
          (lieBracket (horizField holonomyToy e₁) (horizField holonomyToy e₂) 0)) = -δA) ∧
    (∀ δA : ℝ, ntk2 holonomyToy ((-δA) • v₃) e₁ e₂ - ntk2 holonomyToy 0 e₁ e₂ = -δA)

```

### `C06` — C06: Proposition 3 — Mirror Descent / Hessian Integrability Obstruction
*File*: `TheoryLab/NNSubRiemannian/C06MirrorHessian.lean` (607 lines | 8 theorems, 5 lemmas, 1 defs)

```lean
theorem inner_horizField_lieBracket_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a j k : F) :
    inner ℝ (horizField Φ a θ) (lieBracket (horizField Φ j) (horizField Φ k) θ) =
      fderiv ℝ (fun x => ntk2 Φ x a k) θ (horizField Φ j θ) -
      fderiv ℝ (fun x => ntk2 Φ x a j) θ (horizField Φ k θ)

theorem inner_horizField_horizProj_lieBracket_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a j k : F) :
    inner ℝ (horizField Φ a θ) (horizProj Φ θ (lieBracket (horizField Φ j) (horizField Φ k) θ)) =
      fderiv ℝ (fun x => ntk2 Φ x a k) θ (horizField Φ j θ) -
      fderiv ℝ (fun x => ntk2 Φ x a j) θ (horizField Φ k θ)

theorem mirror_obstruction_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {θ : E}
    {K g : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hK_diff : ∀ r s, DifferentiableAt ℝ (fun z => K z r s) (Φ θ))
    (hg_diff : ∀ r s, DifferentiableAt ℝ (fun z => g z r s) (Φ θ))
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin N,
      ntk2 Φ x (stdE r) (stdE s) = K (Φ x) r s)
    (hgK : ∀ᶠ z in nhds (Φ θ), g z * K z = 1)
    (hKg : K (Φ θ) * g (Φ θ) = 1)
    (a b c : Fin N) :
    ∑ r : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      g (Φ θ) a r * g (Φ θ) j b * g (Φ θ) k c *
        inner ℝ (horizField Φ (stdE r) θ)
          (horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ)) =
      fderiv ℝ (fun z => g z a b) (Φ θ) (stdE c) -
      fderiv ℝ (fun z => g z a c) (Φ θ) (stdE b)

theorem horizProj_lieBracket_eq_zero_iff_codazzi
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {θ : E}
    {K g : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hK_diff : ∀ r s, DifferentiableAt ℝ (fun z => K z r s) (Φ θ))
    (hg_diff : ∀ r s, DifferentiableAt ℝ (fun z => g z r s) (Φ θ))
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin N,
      ntk2 Φ x (stdE r) (stdE s) = K (Φ x) r s)
    (hgK : ∀ᶠ z in nhds (Φ θ), g z * K z = 1)
    (hKg : K (Φ θ) * g (Φ θ) = 1) :
    (∀ j k : Fin N,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0) ↔
    (∀ a b c : Fin N,
      fderiv ℝ (fun z => g z a b) (Φ θ) (stdE c) =
      fderiv ℝ (fun z => g z a c) (Φ θ) (stdE b))

theorem hessian_satisfies_codazzi
    {N : ℕ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {y : EuclideanSpace ℝ (Fin N)}
    (hψ : ContDiffAt ℝ 3 ψ y) (a b c : Fin N) :
    let hess : EuclideanSpace ℝ (Fin N) → Fin N → Fin N → ℝ :=
      fun z i j => inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))
    fderiv ℝ (fun z => hess z a b) y (stdE c) =
    fderiv ℝ (fun z => hess z a c) y (stdE b)

theorem non_hessian_obstruction_witness :
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z i j =>
      match i, j with
      | 0, 0 => 1 + z 1 ^ 2
      | 1, 1 => 1
      | _, _ => 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    fderiv ℝ (fun z => g z 0 0) y (stdE 1) - fderiv ℝ (fun z => g z 0 1) y (stdE 0) = 2

theorem horizProj_lieBracket_eq_zero_of_hessian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {θ : E}
    {K g : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hK_diff : ∀ r s, DifferentiableAt ℝ (fun z => K z r s) (Φ θ))
    (hg_diff : ∀ r s, DifferentiableAt ℝ (fun z => g z r s) (Φ θ))
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin N,
      ntk2 Φ x (stdE r) (stdE s) = K (Φ x) r s)
    (hgK : ∀ᶠ z in nhds (Φ θ), g z * K z = 1)
    (hKg : K (Φ θ) * g (Φ θ) = 1)
    (hψ : ContDiffAt ℝ 3 ψ (Φ θ))
    (hg_hess : ∀ᶠ z in nhds (Φ θ), ∀ i j : Fin N,
      g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))) :
    ∀ j k : Fin N,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0

theorem no_hessian_potential_for_non_hessian_witness :
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z i j =>
      match i, j with
      | 0, 0 => 1 + z 1 ^ 2
      | 1, 1 => 1
      | _, _ => 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 3 ψ y ∧
        ∀ᶠ z in nhds y, ∀ i j : Fin 2,
          g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))

```

## === Pillar `E` (25 modules) ===

### `E01` — E01: 2-Layer Nonlinear Network — Activation Curvature `σ''` & Holonomy
*File*: `TheoryLab/NNSubRiemannian/E01TwoLayerNonlinear.lean` (881 lines | 12 theorems, 9 lemmas, 10 defs)

```lean
theorem twoLayer_contDiffAt {m d N : ℕ} {n : WithTop ℕ∞} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ n σ (preActCLM X j α θ)) :
    ContDiffAt ℝ n (twoLayerNet σ X) θ

theorem twoLayer_horizField_eq {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, DifferentiableAt ℝ σ (preActCLM X j α θ))
    (u : EuclideanSpace ℝ (Fin N)) :
    horizField (twoLayerNet σ X) u θ =
      twoLayerVec (fun j => actS σ X θ u j)
        (fun j k => θ (Sum.inl j) * featG σ X θ u j k)

theorem twoLayer_rawCoupling_eq {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (u v : EuclideanSpace ℝ (Fin N)) :
    rawCoupling (twoLayerNet σ X) θ u v =
      twoLayerVec
        (fun j => θ (Sum.inl j) * ∑ k : Fin d, featG σ X θ u j k * featG σ X θ v j k)
        (fun j k => actS σ X θ v j * featG σ X θ u j k +
          θ (Sum.inl j) ^ 2 * ∑ k' : Fin d, curvH σ X θ u j k k' * featG σ X θ v j k')

theorem twoLayer_rawCouplingPlus_eq {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (u v : EuclideanSpace ℝ (Fin N)) :
    (2⁻¹ : ℝ) • (rawCoupling (twoLayerNet σ X) θ u v + rawCoupling (twoLayerNet σ X) θ v u) =
      twoLayerVec
        (fun j => θ (Sum.inl j) * ∑ k : Fin d, featG σ X θ u j k * featG σ X θ v j k)
        (fun j k =>
          (2⁻¹ : ℝ) * (actS σ X θ v j * featG σ X θ u j k + actS σ X θ u j * featG σ X θ v j k) +
          (2⁻¹ : ℝ) * θ (Sum.inl j) ^ 2 *
            (∑ k' : Fin d, curvH σ X θ u j k k' * featG σ X θ v j k' +
             ∑ k' : Fin d, curvH σ X θ v j k k' * featG σ X θ u j k'))

theorem twoLayer_rawCouplingMinus_eq {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (u v : EuclideanSpace ℝ (Fin N)) :
    (2⁻¹ : ℝ) • (rawCoupling (twoLayerNet σ X) θ u v - rawCoupling (twoLayerNet σ X) θ v u) =
      twoLayerVec
        (fun _ => 0)
        (fun j k =>
          (2⁻¹ : ℝ) * (actS σ X θ v j * featG σ X θ u j k - actS σ X θ u j * featG σ X θ v j k) +
          (2⁻¹ : ℝ) * θ (Sum.inl j) ^ 2 *
            (∑ k' : Fin d, curvH σ X θ u j k k' * featG σ X θ v j k' -
             ∑ k' : Fin d, curvH σ X θ v j k k' * featG σ X θ u j k'))

theorem twoLayer_rawCouplingMinus_a_eq_zero {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (u v : EuclideanSpace ℝ (Fin N)) (j : Fin m) :
    ((2⁻¹ : ℝ) • (rawCoupling (twoLayerNet σ X) θ u v -
      rawCoupling (twoLayerNet σ X) θ v u)) (Sum.inl j) = 0

theorem oneNeuron_inner_vertCouplingMinus_eq_curv {d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam 1 d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (ha : θ (Sum.inl 0) ≠ 0)
    (u v : EuclideanSpace ℝ (Fin N)) {w : TwoLayerParam 1 d}
    (hw : w ∈ vertSpace (twoLayerNet σ X) θ) :
    inner ℝ w (vertCouplingMinus (twoLayerNet σ X) θ u v) =
      (2⁻¹ : ℝ) * θ (Sum.inl 0) ^ 2 *
        ∑ k : Fin d, w (Sum.inr (0, k)) *
          (∑ k' : Fin d, curvH σ X θ u 0 k k' * featG σ X θ v 0 k' -
           ∑ k' : Fin d, curvH σ X θ v 0 k k' * featG σ X θ u 0 k')

theorem oneNeuron_vertCouplingMinus_eq_zero_of_zero_curv {d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam 1 d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (ha : θ (Sum.inl 0) ≠ 0)
    (hcurv0 : ∀ α : Fin N, deriv (deriv σ) (preActCLM X 0 α θ) = 0)
    (u v : EuclideanSpace ℝ (Fin N)) :
    vertCouplingMinus (twoLayerNet σ X) θ u v = 0

theorem oneNeuron_holonomy_shift_eq_zero_of_zero_curv {d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam 1 d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (ha : θ (Sum.inl 0) ≠ 0)
    (hcurv0 : ∀ α : Fin N, deriv (deriv σ) (preActCLM X 0 α θ) = 0)
    (p q u v : EuclideanSpace ℝ (Fin N)) :
    vertProj (twoLayerNet σ X) θ
      (lieBracket (horizField (twoLayerNet σ X) u) (horizField (twoLayerNet σ X) v) θ) = 0 ∧
    inner ℝ (vertCouplingPlus (twoLayerNet σ X) θ p q)
      (vertCouplingMinus (twoLayerNet σ X) θ u v) = 0

theorem zero_readout_linear_holonomy_counterexample :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun α =>
      match α with
      | 0 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
      | 1 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 1
    let θ₀ : TwoLayerParam 1 2 :=
      twoLayerVec (fun _ => 0) (fun _ k => match k with | 0 => 0 | 1 => 1)
    let Φ := twoLayerNet id X
    inner ℝ (vertCouplingPlus Φ θ₀ (stdE 0) (stdE 1))
      (vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1)) = 4⁻¹

theorem quadAct_holonomy_family (c : ℝ) :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun α =>
      match α with
      | 0 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
      | 1 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 1
    let θ₀ : TwoLayerParam 1 2 :=
      twoLayerVec (fun _ => 1) (fun _ k => match k with | 0 => 0 | 1 => 1)
    let Φ := twoLayerNet (quadAct c) X
    inner ℝ (vertCouplingPlus Φ θ₀ (stdE 0) (stdE 1))
      (vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1)) =
      ((c / 2) * (1 + c / 2) * ((1 + c) ^ 2 - (c / 2) * (1 + c / 2))) /
        ((1 + c) ^ 2 + (1 + c / 2) ^ 2)

theorem quadAct_holonomy_signs :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun α =>
      match α with
      | 0 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
      | 1 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 1
    let θ₀ : TwoLayerParam 1 2 :=
      twoLayerVec (fun _ => 1) (fun _ k => match k with | 0 => 0 | 1 => 1)
    let p := fun c : ℝ =>
      inner ℝ (vertCouplingPlus (twoLayerNet (quadAct c) X) θ₀ (stdE 0) (stdE 1))
        (vertCouplingMinus (twoLayerNet (quadAct c) X) θ₀ (stdE 0) (stdE 1))
    p 0 = 0 ∧ (∀ c : ℝ, 0 < c → 0 < p c) ∧ p 2 = 14 / 13

```

### `E02` — E02: Discrete SGD & Mini-Batch Baker–Campbell–Hausdorff (BCH) Vertical Drift
*File*: `TheoryLab/NNSubRiemannian/E02MiniBatchBCH.lean` (1099 lines | 20 theorems, 4 lemmas, 11 defs)

```lean
theorem bchStep2_hasTaylor2At
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : E → E} {θ : E}
    (hX : ContDiffAt ℝ 1 X θ) (hY : ContDiffAt ℝ 1 Y θ) :
    HasTaylor2At (fun t => flowStep2 Y t (flowStep2 X t θ)) θ
      (X θ + Y θ)
      (fderiv ℝ (fun x => X x + Y x) θ (X θ + Y θ) + lieBracket X Y θ)

theorem HasTaylor2At.eulerStep_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {Z : E → E} {θ v w : E}
    (hF : HasTaylor2At F θ v w)
    (hZ : DifferentiableAt ℝ Z θ) :
    HasTaylor2At (fun t => eulerStep Z t (F t)) θ
      (v + Z θ) (w + (2 : ℝ) • fderiv ℝ Z θ v)

theorem eulerEpoch_hasTaylor2At
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) {θ : E}
    (hYs : ∀ Y ∈ Ys, DifferentiableAt ℝ Y θ) :
    HasTaylor2At (fun t => eulerEpoch Ys t θ) θ
      (sumFields Ys θ) ((2 : ℝ) • eulerCross Ys θ)

theorem eulerDrift_eq_pairBrackets_sub_diagSecond
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) {θ : E}
    (hYs : ∀ Y ∈ Ys, DifferentiableAt ℝ Y θ) :
    eulerDrift Ys θ = pairBrackets Ys θ - diagSecond Ys θ

theorem pairBrackets_reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) {θ : E}
    (hYs : ∀ Y ∈ Ys, DifferentiableAt ℝ Y θ) :
    pairBrackets Ys.reverse θ = -pairBrackets Ys θ

theorem eulerDrift_avg_reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) {θ : E}
    (hYs : ∀ Y ∈ Ys, DifferentiableAt ℝ Y θ) :
    (2⁻¹ : ℝ) • (eulerDrift Ys θ + eulerDrift Ys.reverse θ) = -diagSecond Ys θ

theorem expected_bilinear_decomp
    {ι F G : Type*} [Fintype ι]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    (B : F →ₗ[ℝ] F →ₗ[ℝ] G)
    (p : ι → ℝ) (hp : ∑ i : ι, p i = 1)
    (u : ι → F) :
    let ubar : F := ∑ i : ι, p i • u i
    let ξ : ι → F := fun i => u i - ubar
    ∑ i : ι, p i • B (u i) (u i) = B ubar ubar + ∑ i : ι, p i • B (ξ i) (ξ i)

theorem sgdVertDrift_eq_mean_add_cov
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ)
    (η : ℝ) (p : ι → ℝ) (hp : ∑ i : ι, p i = 1) (u : ι → F) :
    let ubar : F := ∑ i : ι, p i • u i
    let ξ : ι → F := fun i => u i - ubar
    sgdVertDrift Φ θ η p u =
      -(η / 2) • (vertCouplingPlus Φ θ ubar ubar +
        ∑ i : ι, p i • vertCouplingPlus Φ θ (ξ i) (ξ i))

theorem vertProj_eulerDrift_horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (us : List F) :
    vertProj Φ θ (eulerDrift (us.map (horizField Φ)) θ) =
      -(2 : ℝ) • sumPairSMinus Φ θ us - sumDiagSPlus Φ θ us

theorem inner_rad_sgdVertDrift
    {ι dW dR : Type*} [Fintype ι] [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (η : ℝ) (p : ι → ℝ) (hp : ∑ i : ι, p i = 1) (u : ι → F) :
    let ubar : F := ∑ i : ι, p i • u i
    let ξ : ι → F := fun i => u i - ubar
    inner ℝ (projW θ) (sgdVertDrift Φ θ η p u) =
      (η / 2) * (ntk2W Φ θ ubar ubar + ∑ i : ι, p i * ntk2W Φ θ (ξ i) (ξ i))

theorem inner_rad_sgdVertDrift_nonneg
    {ι dW dR : Type*} [Fintype ι] [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    {η : ℝ} (hη : 0 ≤ η) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i : ι, p i = 1)
    (u : ι → F) :
    0 ≤ inner ℝ (projW θ) (sgdVertDrift Φ θ η p u)

theorem norm_sq_W_eulerStep_horizField
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → Φ (scaleW c θ) = Φ θ)
    (η : ℝ) (u : F) :
    ‖projW (eulerStep (horizField Φ u) η θ)‖ ^ 2 - ‖projW θ‖ ^ 2 =
      η ^ 2 * ntk2W Φ θ u u

theorem expected_norm_sq_W_eulerStep
    {ι dW dR : Type*} [Fintype ι] [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → Φ (scaleW c θ) = Φ θ)
    (η : ℝ) (p : ι → ℝ) (hp : ∑ i : ι, p i = 1) (u : ι → F) :
    let ubar : F := ∑ i : ι, p i • u i
    let ξ : ι → F := fun i => u i - ubar
    ∑ i : ι, p i * (‖projW (eulerStep (horizField Φ (u i)) η θ)‖ ^ 2 - ‖projW θ‖ ^ 2) =
      η ^ 2 * (ntk2W Φ θ ubar ubar + ∑ i : ι, p i * ntk2W Φ θ (ξ i) (ξ i))

theorem fderiv_ntk2_sgdVertDrift
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ)
    (η : ℝ) (p : ι → ℝ) (hp : ∑ i : ι, p i = 1) (u : ι → F) (a b : F) :
    let ubar : F := ∑ i : ι, p i • u i
    let ξ : ι → F := fun i => u i - ubar
    fderiv ℝ (fun x => ntk2 Φ x a b) θ (sgdVertDrift Φ θ η p u) =
      -η * (inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingPlus Φ θ ubar ubar) +
        ∑ i : ι, p i * inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingPlus Φ θ (ξ i) (ξ i)))

theorem noise_ntk2_self_drift_nonpos
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ)
    {η : ℝ} (hη : 0 ≤ η) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (ξ : ι → F) :
    (∑ i : ι, p i * fderiv ℝ (fun x => ntk2 Φ x (ξ i) (ξ i)) θ
      (-(η / 2) • vertCouplingPlus Φ θ (ξ i) (ξ i))) =
      -η * ∑ i : ι, p i * ‖vertCouplingPlus Φ θ (ξ i) (ξ i)‖ ^ 2 ∧
    (∑ i : ι, p i * fderiv ℝ (fun x => ntk2 Φ x (ξ i) (ξ i)) θ
      (-(η / 2) • vertCouplingPlus Φ θ (ξ i) (ξ i))) ≤ 0

theorem fderiv_ntk2_bch2_vertHolonomy
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a b u v : F) :
    fderiv ℝ (fun x => ntk2 Φ x a b) θ
      ((2⁻¹ : ℝ) • vertProj Φ θ (lieBracket (horizField Φ u) (horizField Φ v) θ)) =
      -2 * inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingMinus Φ θ u v)

theorem matrix_sgd_imbalance_step
    {d_in r d_out R : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R)
    (U : Matrix d_out d_in R) (η : R) :
    imbalance (W₁ + η • horizStep1 W₂ U) (W₂ + η • horizStep2 W₁ U) - imbalance W₁ W₂ =
      (η ^ 2) • (W₂ᵀ * (U * Uᵀ) * W₂ - W₁ * (Uᵀ * U) * W₁ᵀ)

theorem matrix_sgd_imbalance_expected
    {ι d_in r d_out : Type*}
    [Fintype ι] [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (η : ℝ) (p : ι → ℝ) (hp : ∑ i : ι, p i = 1)
    (U : ι → Matrix d_out d_in ℝ) :
    let Ubar : Matrix d_out d_in ℝ := ∑ i : ι, p i • U i
    let Ξ : ι → Matrix d_out d_in ℝ := fun i => U i - Ubar
    let covL : Matrix d_out d_out ℝ := ∑ i : ι, p i • (Ξ i * (Ξ i)ᵀ)
    let covR : Matrix d_in d_in ℝ := ∑ i : ι, p i • ((Ξ i)ᵀ * Ξ i)
    ∑ i : ι, p i • (imbalance (W₁ + η • horizStep1 W₂ (U i)) (W₂ + η • horizStep2 W₁ (U i)) -
        imbalance W₁ W₂) =
      (η ^ 2) • ((W₂ᵀ * (Ubar * Ubarᵀ) * W₂ - W₁ * (Ubarᵀ * Ubar) * W₁ᵀ) +
        (W₂ᵀ * covL * W₂ - W₁ * covR * W₁ᵀ))

theorem matrix_sgd_noise_breaks_balance_2x2 (η : ℝ) :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let p : Fin 2 → ℝ := fun _ => 2⁻¹
    let U : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i =>
      Matrix.of fun r c => if r = 0 ∧ c = 1 then (if i = 0 then (1 : ℝ) else -1) else 0
    let target : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun r c => if r = 0 ∧ c = 0 then 1 else if r = 1 ∧ c = 1 then -1 else 0
    imbalance W₁ W₂ = 0 ∧
    (∑ i : Fin 2, p i • U i) = 0 ∧
    (∑ i : Fin 2, p i • (imbalance (W₁ + η • horizStep1 W₂ (U i)) (W₂ + η • horizStep2 W₁ (U i)) -
        imbalance W₁ W₂)) = (η ^ 2) • target ∧
    (η ≠ 0 → (η ^ 2) • target ≠ 0)

theorem bch_two_batch_order_witness :
    let Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun θ =>
      (θ 0 + θ 1 * θ 2) • stdE 0 + θ 1 • stdE 1
    let θ₀ : EuclideanSpace ℝ (Fin 3) := 0
    let d01 := (2⁻¹ : ℝ) • vertProj Φ θ₀ (lieBracket (horizField Φ (stdE 0)) (horizField Φ (stdE 1)) θ₀)
    let d10 := (2⁻¹ : ℝ) • vertProj Φ θ₀ (lieBracket (horizField Φ (stdE 1)) (horizField Φ (stdE 0)) θ₀)
    d01 2 = -(2⁻¹ : ℝ) ∧ d10 2 = (2⁻¹ : ℝ) ∧ d01 + d10 = 0

```

### `E03` — E03: Full Pre-Norm Transformer Block (`RMSNorm + Attention + SwiGLU + Residual`)
*File*: `TheoryLab/NNSubRiemannian/E03TransformerBlock.lean` (2136 lines | 30 theorems, 23 lemmas, 43 defs)

```lean
theorem horizField_addConst {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x₀ : F) (Φ : E → F) (a : F) (θ : E) :
    horizField (fun x => x₀ + Φ x) a θ = horizField Φ a θ

theorem ntk2_addConst {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x₀ : F) (Φ : E → F) (θ : E) (a b : F) :
    ntk2 (fun x => x₀ + Φ x) θ a b = ntk2 Φ θ a b

theorem vertSpace_addConst {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : F) (Φ : E → F) (θ : E) :
    vertSpace (fun x => x₀ + Φ x) θ = vertSpace Φ θ

theorem vertProj_addConst {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : F) (Φ : E → F) (θ : E) (v : E) :
    vertProj (fun x => x₀ + Φ x) θ v = vertProj Φ θ v

theorem vertCouplingPlus_addConst {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x₀ : F) (Φ : E → F) (θ : E) (a b : F) :
    vertCouplingPlus (fun x => x₀ + Φ x) θ a b = vertCouplingPlus Φ θ a b

theorem vertCouplingMinus_addConst {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x₀ : F) (Φ : E → F) (θ : E) (a b : F) :
    vertCouplingMinus (fun x => x₀ + Φ x) θ a b = vertCouplingMinus Φ θ a b

theorem reindexed_radial_subriemannian
    {dW dR ι : Type*} [Fintype dW] [Fintype dR] [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : EuclideanSpace ℝ (dW ⊕ dR) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    {Φ : EuclideanSpace ℝ ι → F}
    {θ : EuclideanSpace ℝ ι}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (e (scaleW c (e.symm x))) = Φ x)
    (a b u v : F) :
    let vrad := e (projW (e.symm θ))
    (vrad ∈ vertSpace Φ θ) ∧
    (inner ℝ vrad (vertCouplingPlus Φ θ a b) =
      -ntk2W (fun y => Φ (e y)) (e.symm θ) a b) ∧
    (inner ℝ vrad (vertCouplingMinus Φ θ u v) = 0) ∧
    (fderiv ℝ (fun x => ntk2 Φ x a b) θ vrad =
      -2 * ntk2W (fun y => Φ (e y)) (e.symm θ) a b) ∧
    (inner ℝ vrad (lieBracket (horizField Φ u) (horizField Φ v) θ) = 0)

theorem rmsNormVec_scale {d : ℕ} {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin d)) :
    rmsNormVec (c • v) = rmsNormVec v

theorem contDiffAt_rmsNormVec {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ContDiffAt ℝ 2 rmsNormVec v

theorem residual_breaks_rmsnorm_radial_homog :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
    rmsNormVec (x + (2 : ℝ) • w) ≠ rmsNormVec (x + w)

theorem softmaxVec_add_const {T : ℕ} (z : Fin T → ℝ) (c : ℝ) :
    softmaxVec (fun s => z s + c) = softmaxVec z

theorem deriv_deriv_sigmoid (z : ℝ) :
    deriv (deriv sigmoid) z = sigmoid z * (1 - sigmoid z) * (1 - 2 * sigmoid z)

theorem softmax2_eq_sigmoid (z : Fin 2 → ℝ) :
    softmaxVec z 0 = sigmoid (z 0 - z 1)

theorem sigmoid_curv_uniform_and_sharp :
    deriv (deriv sigmoid) 0 = 0 ∧ (∀ z : ℝ, 0 < z → deriv (deriv sigmoid) z < 0)

theorem deriv_deriv_silu_eq (z : ℝ) :
    deriv (deriv silu) z =
      sigmoid z * (1 - sigmoid z) * (2 + z * (1 - 2 * sigmoid z))

theorem deriv_deriv_silu_zero : deriv (deriv silu) 0 = 1 / 2

theorem deriv_deriv_silu_one_pos : 0 < deriv (deriv silu) 1

theorem silu_not_zero_homog : silu (2 * 1) ≠ silu 1

theorem horizField_bilinBlock
    {ι : Type*} [Fintype ι] {r d₁ d₂ : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (iA : Fin r × Fin d₁ → ι) (iB : Fin d₂ × Fin r → ι)
    (hiA : Function.Injective iA) (hiB : Function.Injective iB)
    (hdisj : ∀ p q, iA p ≠ iB q)
    (Φ : EuclideanSpace ℝ ι → F)
    (Ψ : EuclideanSpace ℝ (Fin d₂ × Fin d₁) × EuclideanSpace ℝ ι → F)
    (hfact : ∀ x, Φ x = Ψ (bilinProdMap iA iB x, zeroAB iA iB x))
    (θ : EuclideanSpace ℝ ι) (u : F)
    (hΨ : DifferentiableAt ℝ Ψ (bilinProdMap iA iB θ, zeroAB iA iB θ)) :
    ∃ U_eff : Matrix (Fin d₂) (Fin d₁) ℝ,
      (∀ i j, horizField Φ u θ (iA (i, j)) =
        horizStep1 (toMat (extractMat iB θ)) U_eff i j) ∧
      (∀ i j, horizField Φ u θ (iB (i, j)) =
        horizStep2 (toMat (extractMat iA θ)) U_eff i j)

theorem bilinBlock_imbalance_const_open
    {ι : Type*} [Fintype ι] {r d₁ d₂ : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (iA : Fin r × Fin d₁ → ι) (iB : Fin d₂ × Fin r → ι)
    (hiA : Function.Injective iA) (hiB : Function.Injective iB)
    (hdisj : ∀ p q, iA p ≠ iB q)
    (Φ : EuclideanSpace ℝ ι → F)
    (Ψ : EuclideanSpace ℝ (Fin d₂ × Fin d₁) × EuclideanSpace ℝ ι → F)
    (hfact : ∀ x, Φ x = Ψ (bilinProdMap iA iB x, zeroAB iA iB x))
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → EuclideanSpace ℝ ι) (u : ℝ → F)
    (hΨ : ∀ t ∈ s, DifferentiableAt ℝ Ψ (bilinProdMap iA iB (θ t), zeroAB iA iB (θ t)))
    (hθ : ∀ t ∈ s, HasDerivAt θ (horizField Φ (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    imbalance (toMat (extractMat iA (θ t₁))) (toMat (extractMat iB (θ t₁))) =
      imbalance (toMat (extractMat iA (θ t₂))) (toMat (extractMat iB (θ t₂)))

theorem fullTransformerBlock_OV_imbalance_const {T d d_k d_v m : ℕ}
    (useQKNorm : Bool) (τ : ℝ) (X : TokenSeq T d)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → BlockParam d d_k d_v m) (u : ℝ → TokenSeq T d)
    (hΨ : ∀ t ∈ s, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d × Fin d) × BlockParam d d_k d_v m =>
        let xHat : Fin T → EuclideanSpace ℝ (Fin d) :=
          fun τ' => rmsNormScaled (getGamma1 p.2) (tokenVec X τ')
        let qVec : Fin T → EuclideanSpace ℝ (Fin d_k) := fun τ' =>
          if useQKNorm then rmsNormVec (matVec (getQ p.2) (xHat τ'))
          else matVec (getQ p.2) (xHat τ')
        let kVec : Fin T → EuclideanSpace ℝ (Fin d_k) := fun σ' =>
          if useQKNorm then rmsNormVec (matVec (getK p.2) (xHat σ'))
          else matVec (getK p.2) (xHat σ')
        let Z : TokenSeq T d := WithLp.toLp 2 fun (τ', a) =>
          X (τ', a) + ∑ σ' : Fin T,
            softmaxVec (fun k => τ * inner ℝ (qVec τ') (kVec k)) σ' *
            (∑ b : Fin d, toMat p.1 a b * xHat σ' b)
        swigluResidual Z p.2)
      (bilinProdMap idxV idxO (θ t), zeroAB idxV idxO (θ t)))
    (hθ : ∀ t ∈ s, HasDerivAt θ (horizField (fullTransformerBlock useQKNorm τ X) (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    imbalance (getV (θ t₁)) (getO (θ t₁)) = imbalance (getV (θ t₂)) (getO (θ t₂))

theorem fullTransformerBlock_QK_imbalance_const {T d d_k d_v m : ℕ}
    (τ : ℝ) (X : TokenSeq T d)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → BlockParam d d_k d_v m) (u : ℝ → TokenSeq T d)
    (hΨ : ∀ t ∈ s, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d × Fin d) × BlockParam d d_k d_v m =>
        let xHat : Fin T → EuclideanSpace ℝ (Fin d) :=
          fun τ' => rmsNormScaled (getGamma1 p.2) (tokenVec X τ')
        let logits : Fin T → Fin T → ℝ := fun τ' σ' =>
          τ * ∑ a : Fin d, ∑ b : Fin d, xHat τ' a * toMat p.1 a b * xHat σ' b
        let ov : Matrix (Fin d) (Fin d) ℝ := getO p.2 * getV p.2
        let Z : TokenSeq T d := WithLp.toLp 2 fun (τ', a) =>
          X (τ', a) + ∑ σ' : Fin T,
            softmaxVec (logits τ') σ' * (∑ b : Fin d, ov a b * xHat σ' b)
        swigluResidual Z p.2)
      (bilinProdMap idxK (fun p => idxQ (p.2, p.1)) (θ t),
        zeroAB idxK (fun p => idxQ (p.2, p.1)) (θ t)))
    (hθ : ∀ t ∈ s, HasDerivAt θ (horizField (fullTransformerBlock false τ X) (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    getK (θ t₁) * (getK (θ t₁))ᵀ - getQ (θ t₁) * (getQ (θ t₁))ᵀ =
      getK (θ t₂) * (getK (θ t₂))ᵀ - getQ (θ t₂) * (getQ (θ t₂))ᵀ

theorem fullTransformerBlock_swiglu_balance_const {T d d_k d_v m : ℕ}
    (useQKNorm : Bool) (τ : ℝ) (X : TokenSeq T d) (j₀ : Fin m)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → BlockParam d d_k d_v m) (u : ℝ → TokenSeq T d)
    (hΨ : ∀ t ∈ s, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d × Fin d) × BlockParam d d_k d_v m =>
        let Z := attnResidual useQKNorm τ X p.2
        let hVec : Fin T → EuclideanSpace ℝ (Fin d) :=
          fun τ' => rmsNormScaled (getGamma2 p.2) (tokenVec Z τ')
        (WithLp.toLp 2 (fun q : Fin T × Fin d =>
          Z q +
          silu (∑ b : Fin d, getWg p.2 j₀ b * hVec q.1 b) *
            (∑ b : Fin d, toMat p.1 q.2 b * hVec q.1 b) +
          ∑ j ∈ Finset.univ.erase j₀,
            silu (∑ b : Fin d, getWg p.2 j b * hVec q.1 b) *
            (∑ b : Fin d, getWu p.2 j b * hVec q.1 b) * getWd p.2 q.2 j) : TokenSeq T d))
      (bilinProdMap (fun p : Fin 1 × Fin d => idxWu (j₀, p.2))
        (fun p : Fin d × Fin 1 => idxWd (p.1, j₀)) (θ t),
        zeroAB (fun p : Fin 1 × Fin d => idxWu (j₀, p.2))
          (fun p : Fin d × Fin 1 => idxWd (p.1, j₀)) (θ t)))
    (hθ : ∀ t ∈ s, HasDerivAt θ (horizField (fullTransformerBlock useQKNorm τ X) (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    (∑ b : Fin d, (getWu (θ t₁) j₀ b) ^ 2) - (∑ a : Fin d, (getWd (θ t₁) a j₀) ^ 2) =
      (∑ b : Fin d, (getWu (θ t₂) j₀ b) ^ 2) - (∑ a : Fin d, (getWd (θ t₂) a j₀) ^ 2)

theorem fullTransformerBlock_QKNorm_scaleQ {T d d_k d_v m : ℕ} (τ : ℝ) (X : TokenSeq T d)
    {c : ℝ} (hc : 0 < c) (θ : BlockParam d d_k d_v m) :
    fullTransformerBlock true τ X (scaleQ c θ) = fullTransformerBlock true τ X θ

theorem fullTransformerBlock_Q_radial_subriemannian {T d d_k d_v m : ℕ}
    (τ : ℝ) (X : TokenSeq T d) {θ : BlockParam d d_k d_v m}
    (hΦ : ContDiffAt ℝ 2 (fullTransformerBlock true τ X) θ)
    (a b u v : TokenSeq T d) :
    (vradQ θ ∈ vertSpace (fullTransformerBlock true τ X) θ) ∧
    (inner ℝ (vradQ θ) (vertCouplingPlus (fullTransformerBlock true τ X) θ a b) =
      -ntk2W (fun y => fullTransformerBlock true τ X (reindexEucl (splitQEquiv d d_k d_v m) y))
        ((reindexEucl (splitQEquiv d d_k d_v m)).symm θ) a b) ∧
    (inner ℝ (vradQ θ) (vertCouplingMinus (fullTransformerBlock true τ X) θ u v) = 0) ∧
    (fderiv ℝ (fun x => ntk2 (fullTransformerBlock true τ X) x a b) θ (vradQ θ) =
      -2 * ntk2W (fun y => fullTransformerBlock true τ X (reindexEucl (splitQEquiv d d_k d_v m) y))
        ((reindexEucl (splitQEquiv d d_k d_v m)).symm θ) a b) ∧
    (inner ℝ (vradQ θ)
      (lieBracket (horizField (fullTransformerBlock true τ X) u)
        (horizField (fullTransformerBlock true τ X) v) θ) = 0)

theorem fullTransformerBlock_Q_norm_const_open {T d d_k d_v m : ℕ}
    (τ : ℝ) (X : TokenSeq T d)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → BlockParam d d_k d_v m) (u : ℝ → TokenSeq T d)
    (hΦ : ∀ t ∈ s, DifferentiableAt ℝ (fullTransformerBlock true τ X) (θ t))
    (hθ : ∀ t ∈ s, HasDerivAt θ (horizField (fullTransformerBlock true τ X) (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ‖projW ((reindexEucl (splitQEquiv d d_k d_v m)).symm (θ t₁))‖ ^ 2 =
      ‖projW ((reindexEucl (splitQEquiv d d_k d_v m)).symm (θ t₂))‖ ^ 2

theorem fullTransformerBlock_QKNorm_scaleK {T d d_k d_v m : ℕ} (τ : ℝ) (X : TokenSeq T d)
    {c : ℝ} (hc : 0 < c) (θ : BlockParam d d_k d_v m) :
    fullTransformerBlock true τ X (scaleK c θ) = fullTransformerBlock true τ X θ

theorem fullTransformerBlock_K_radial_subriemannian {T d d_k d_v m : ℕ}
    (τ : ℝ) (X : TokenSeq T d) {θ : BlockParam d d_k d_v m}
    (hΦ : ContDiffAt ℝ 2 (fullTransformerBlock true τ X) θ)
    (a b u v : TokenSeq T d) :
    (vradK θ ∈ vertSpace (fullTransformerBlock true τ X) θ) ∧
    (inner ℝ (vradK θ) (vertCouplingPlus (fullTransformerBlock true τ X) θ a b) =
      -ntk2W (fun y => fullTransformerBlock true τ X (reindexEucl (splitKEquiv d d_k d_v m) y))
        ((reindexEucl (splitKEquiv d d_k d_v m)).symm θ) a b) ∧
    (inner ℝ (vradK θ) (vertCouplingMinus (fullTransformerBlock true τ X) θ u v) = 0) ∧
    (fderiv ℝ (fun x => ntk2 (fullTransformerBlock true τ X) x a b) θ (vradK θ) =
      -2 * ntk2W (fun y => fullTransformerBlock true τ X (reindexEucl (splitKEquiv d d_k d_v m) y))
        ((reindexEucl (splitKEquiv d d_k d_v m)).symm θ) a b) ∧
    (inner ℝ (vradK θ)
      (lieBracket (horizField (fullTransformerBlock true τ X) u)
        (horizField (fullTransformerBlock true τ X) v) θ) = 0)

theorem fullTransformerBlock_Q_radial_witness :
    let X : TokenSeq 2 2 := WithLp.toLp 2 fun (t, a) => if t = a then 1 else 0
    let θ₀ : BlockParam 2 2 2 1 := WithLp.toLp 2 fun idx =>
      match idx with
      | Sum.inl (Sum.inl _) => 1
      | Sum.inl (Sum.inr _) => 1
      | Sum.inr (Sum.inl (Sum.inl (i, j))) => if i = j then 1 else 0
      | Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, j)))) => if i = j then 1 else 0
      | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (i, j))))) => if i = j then 1 else 0
      | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (i, j))))) => if i = j then 1 else 0
      | Sum.inr (Sum.inr (Sum.inl (_, j))) => if j = 0 then 1 else 0
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, j)))) => if j = 0 then 1 else 0
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, _)))) => if i = 0 then 1 else 0
    let Φ := fullTransformerBlock true 1 X
    let e01 : TokenSeq 2 2 := basisVec (0, 1)
    let e := reindexEucl (splitQEquiv 2 2 2 1)
    (vradQ θ₀ ∈ vertSpace Φ θ₀) ∧
    (0 < ntk2W (fun y => Φ (e y)) (e.symm θ₀) e01 e01) ∧
    (inner ℝ (vradQ θ₀) (vertCouplingPlus Φ θ₀ e01 e01) < 0) ∧
    (inner ℝ (vradQ θ₀) (vertCouplingMinus Φ θ₀ e01 e01) = 0) ∧
    (fderiv ℝ (fun x => ntk2 Φ x e01 e01) θ₀ (vradQ θ₀) < 0)

theorem swiglu_gate_silu_holonomy_witness :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun α =>
      match α with
      | 0 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
      | 1 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 1
    let θ₀ : TwoLayerParam 1 2 :=
      twoLayerVec (fun _ => 1) (fun _ k => match k with | 0 => 0 | 1 => 1)
    let Φ := twoLayerNet silu X
    let p := sigmoid 1
    let g₁ := p * (2 - p)
    inner ℝ (vertCouplingPlus Φ θ₀ (stdE 0) (stdE 1))
      (vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1)) =
      (p ^ 4 * (5 - 3 * p) * (1 - p) * (3 - 2 * p)) / (16 * (g₁ ^ 2 + p ^ 2)) ∧
    0 < inner ℝ (vertCouplingPlus Φ θ₀ (stdE 0) (stdE 1))
      (vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1)) ∧
    vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1) ≠ 0

```

### `E04` — E04: Real-Training Symmetry Breaking — Weight Decay, Differential LR, Rotational Equilibrium & `ε > 0` RMSNorm
*File*: `TheoryLab/NNSubRiemannian/E04WeightDecayAndEps.lean` (1101 lines | 24 theorems, 0 lemmas, 5 defs)

```lean
theorem hasDerivAt_imbalance_weightDecay
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ) (lam t : ℝ)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) U i j - lam * W₁ t i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) U i j - lam * W₂ t i j) t)
    (i j : r) :
    HasDerivAt (fun τ => imbalance (W₁ τ) (W₂ τ) i j) (-2 * lam * imbalance (W₁ t) (W₂ t) i j) t

theorem imbalance_exp_decay_weightDecay_open
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ) (lam : ℝ)
    (hW₁ : ∀ t ∈ s, ∀ i j,
      HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) (U t) i j - lam * W₁ t i j) t)
    (hW₂ : ∀ t ∈ s, ∀ i j,
      HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) (U t) i j - lam * W₂ t i j) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    imbalance (W₁ t) (W₂ t) = Real.exp (-2 * lam * (t - t₀)) • imbalance (W₁ t₀) (W₂ t₀)

theorem imbalance_frob_sq_decay_weightDecay
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ) {lam : ℝ}
    (hW₁ : ∀ t ∈ s, ∀ i j,
      HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) (U t) i j - lam * W₁ t i j) t)
    (hW₂ : ∀ t ∈ s, ∀ i j,
      HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) (U t) i j - lam * W₂ t i j) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    frobInner (imbalance (W₁ t) (W₂ t)) (imbalance (W₁ t) (W₂ t)) =
      Real.exp (-4 * lam * (t - t₀)) *
        frobInner (imbalance (W₁ t₀) (W₂ t₀)) (imbalance (W₁ t₀) (W₂ t₀))

theorem matrix_wd_step_imbalance
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ) (U : Matrix d_out d_in ℝ) (η lam : ℝ) :
    let W₁' := (1 - η * lam) • W₁ + η • horizStep1 W₂ U
    let W₂' := (1 - η * lam) • W₂ + η • horizStep2 W₁ U
    imbalance W₁' W₂' =
      (1 - η * lam) ^ 2 • imbalance W₁ W₂ +
        η ^ 2 • (W₂ᵀ * (U * Uᵀ) * W₂ - W₁ * (Uᵀ * U) * W₁ᵀ)

theorem hasDerivAt_rescaledImbalance_eq_zero
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ) (η₁ η₂ t : ℝ)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (η₁ * horizStep1 (W₂ t) U i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (η₂ * horizStep2 (W₁ t) U i j) t)
    (i j : r) :
    HasDerivAt (fun τ => rescaledImbalance η₁ η₂ (W₁ τ) (W₂ τ) i j) 0 t

theorem rescaledImbalance_const_diffLR_open
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ) (η₁ η₂ : ℝ)
    (hW₁ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (η₁ * horizStep1 (W₂ t) (U t) i j) t)
    (hW₂ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (η₂ * horizStep2 (W₁ t) (U t) i j) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    rescaledImbalance η₁ η₂ (W₁ t₁) (W₂ t₁) = rescaledImbalance η₁ η₂ (W₁ t₂) (W₂ t₂)

theorem hasDerivAt_imbalance_diffLR
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ) (η₁ η₂ t : ℝ)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (η₁ * horizStep1 (W₂ t) U i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (η₂ * horizStep2 (W₁ t) U i j) t)
    (i j : r) :
    HasDerivAt (fun τ => imbalance (W₁ τ) (W₂ τ) i j)
      ((η₁ - η₂) * (((W₂ t)ᵀ * U * (W₁ t)ᵀ + W₁ t * Uᵀ * W₂ t) i j)) t

theorem diffLR_breaks_imbalance_2x2 :
    let W₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (1 + 2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let W₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (1 + t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    imbalance (W₁ 0) (W₂ 0) = 0 ∧
    (∀ i j, HasDerivAt (fun τ => imbalance (W₁ τ) (W₂ τ) i j)
      ((2 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) 0) ∧
    (∀ i j, HasDerivAt (fun τ => rescaledImbalance 2 1 (W₁ τ) (W₂ τ) i j) 0 0) ∧
    deriv (fun τ => imbalance (W₁ τ) (W₂ τ) 0 0) 0 = 2

theorem hasDerivAt_norm_sq_W_weightDecay
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    (θ : ℝ → EuclideanSpace ℝ (dW ⊕ dR)) (u : F) (lamW lamR t : ℝ)
    (hΦ : DifferentiableAt ℝ Φ (θ t))
    (hhom : ∀ c : ℝ, 0 < c → Φ (scaleW c (θ t)) = Φ (θ t))
    (hθ : HasDerivAt θ
      (horizField Φ u (θ t) - lamW • projW (θ t) - lamR • (θ t - projW (θ t))) t) :
    HasDerivAt (fun τ => inner ℝ (projW (θ τ)) (projW (θ τ)))
      (-2 * lamW * inner ℝ (projW (θ t)) (projW (θ t))) t

theorem norm_sq_W_exp_decay_open
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → EuclideanSpace ℝ (dW ⊕ dR)) (u : ℝ → F) (lamW lamR : ℝ)
    (hΦ : ∀ t ∈ s, DifferentiableAt ℝ Φ (θ t))
    (hhom : ∀ t ∈ s, ∀ c : ℝ, 0 < c → Φ (scaleW c (θ t)) = Φ (θ t))
    (hθ : ∀ t ∈ s, HasDerivAt θ
      (horizField Φ (u t) (θ t) - lamW • projW (θ t) - lamR • (θ t - projW (θ t))) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    ‖projW (θ t)‖ ^ 2 = Real.exp (-2 * lamW * (t - t₀)) * ‖projW (θ t₀)‖ ^ 2

theorem norm_sq_W_sgd_wd_step
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)} (u : F) (η lam : ℝ)
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ c : ℝ, 0 < c → Φ (scaleW c θ) = Φ θ) :
    ‖projW (θ + η • horizField Φ u θ - (η * lam) • projW θ)‖ ^ 2 =
      (1 - η * lam) ^ 2 * ‖projW θ‖ ^ 2 + η ^ 2 * ntk2W Φ θ u u

theorem ntk2W_scaleW
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)} {r : ℝ} (hr : 0 < r)
    (hΦ : DifferentiableAt ℝ Φ (scaleW r θ))
    (hhom : ∀ c : ℝ, 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (a b : F) :
    ntk2W Φ (scaleW r θ) a b = r⁻¹ ^ 2 * ntk2W Φ θ a b

theorem rotEqRadius_eq_rpow {η lam c : ℝ} (h : 0 ≤ η * c / (lam * (2 - η * lam))) :
    rotEqRadius η lam c = (η * c / (lam * (2 - η * lam))) ^ ((1 : ℝ) / 4)

theorem rotational_equilibrium_exact
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ₀ : EuclideanSpace ℝ (dW ⊕ dR)} (u : F) {η lam r : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hr : 0 < r)
    (hW₀ : ‖projW θ₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (scaleW r θ₀))
    (hhom : ∀ c : ℝ, 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (hc : 0 < ntk2W Φ θ₀ u u) :
    let θr := scaleW r θ₀
    let W' := projW (θr + η • horizField Φ u θr - (η * lam) • projW θr)
    let rstar := rotEqRadius η lam (ntk2W Φ θ₀ u u)
    (‖W'‖ ^ 2 = ‖projW θr‖ ^ 2 ↔ r = rstar) ∧
    (r < rstar → ‖projW θr‖ ^ 2 < ‖W'‖ ^ 2) ∧
    (rstar < r → ‖W'‖ ^ 2 < ‖projW θr‖ ^ 2)

theorem rotational_equilibrium_scaling_bounds {η lam c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1) (hc : 0 < c) :
    η * c / (2 * lam) ≤ (rotEqRadius η lam c) ^ 4 ∧
      (rotEqRadius η lam c) ^ 4 ≤ η * c / lam

theorem expected_rotational_equilibrium_exact
    {dW dR ι : Type*} [Fintype dW] [Fintype dR] [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ₀ : EuclideanSpace ℝ (dW ⊕ dR)} (p : ι → ℝ) (u : ι → F) {η lam r : ℝ}
    (hp_sum : ∑ i : ι, p i = 1)
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hr : 0 < r)
    (hW₀ : ‖projW θ₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (scaleW r θ₀))
    (hhom : ∀ c : ℝ, 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (hc : 0 < ∑ i : ι, p i * ntk2W Φ θ₀ (u i) (u i)) :
    let θr := scaleW r θ₀
    let expNormSq := ∑ i : ι, p i *
      ‖projW (θr + η • horizField Φ (u i) θr - (η * lam) • projW θr)‖ ^ 2
    let rstar := rotEqRadius η lam (∑ i : ι, p i * ntk2W Φ θ₀ (u i) (u i))
    (expNormSq = ‖projW θr‖ ^ 2 ↔ r = rstar) ∧
    (r < rstar → ‖projW θr‖ ^ 2 < expNormSq) ∧
    (rstar < r → expNormSq < ‖projW θr‖ ^ 2)

theorem rmsnormToy_rotational_equilibrium_witness {η lam r : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hr : 0 < r) :
    let θ₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 fun x => match x with
        | Sum.inl 0 => 1 | Sum.inl 1 => 0 | Sum.inr 0 => 1
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    let θr := scaleW r θ₀
    let W' := projW (θr + η • horizField rmsNormToy e₂ θr - (η * lam) • projW θr)
    let rstar := rotEqRadius η lam 1
    ntk2W rmsNormToy θ₀ e₂ e₂ = 1 ∧
    (‖W'‖ ^ 2 = ‖projW θr‖ ^ 2 ↔ r = rstar) ∧
    (r < rstar → ‖projW θr‖ ^ 2 < ‖W'‖ ^ 2) ∧
    (rstar < r → ‖W'‖ ^ 2 < ‖projW θr‖ ^ 2)

theorem contDiff_rmsNormEps {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ContDiff ℝ 2 (rmsNormEps (d := d) ε)

theorem fderiv_rmsNormEps_rad {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (rmsNormEps (d := d) ε) v v = rmsNormEpsLeakage ε v • rmsNormEps ε v

theorem rmsNormEps_leakage_bounds {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 < rmsNormEpsLeakage ε v ∧
    rmsNormEpsLeakage ε v ≤ 1 ∧
    rmsNormEpsLeakage ε (0 : EuclideanSpace ℝ (Fin d)) = 1 ∧
    (v ≠ 0 → rmsNormEpsLeakage ε v ≤ (d : ℝ) * ε / ‖v‖ ^ 2)

theorem tendsto_rmsNormEps_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    Tendsto (fun ε : ℝ => rmsNormEpsLeakage (d

theorem inner_rad_horizField_rmsNormEps
    {d : ℕ} {dR : Type*} [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Ψ : EuclideanSpace ℝ (Fin d ⊕ dR) → F}
    {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {θ : EuclideanSpace ℝ (Fin d ⊕ dR)}
    (hΨ : DifferentiableAt ℝ Ψ (rmsNormEpsBlock ε θ))
    (u : F) :
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => θ (Sum.inl i)
    inner ℝ (projW θ) (horizField (fun x => Ψ (rmsNormEpsBlock ε x)) u θ) =
      rmsNormEpsLeakage ε w *
        inner ℝ (projW (rmsNormEpsBlock ε θ)) (horizField Ψ u (rmsNormEpsBlock ε θ))

theorem hasDerivAt_norm_sq_W_rmsNormEps
    {d : ℕ} {dR : Type*} [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Ψ : EuclideanSpace ℝ (Fin d ⊕ dR) → F}
    {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (θ : ℝ → EuclideanSpace ℝ (Fin d ⊕ dR)) (u : F) (t : ℝ)
    (hΨ : DifferentiableAt ℝ Ψ (rmsNormEpsBlock ε (θ t)))
    (hθ : HasDerivAt θ (horizField (fun x => Ψ (rmsNormEpsBlock ε x)) u (θ t)) t) :
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => θ t (Sum.inl i)
    HasDerivAt (fun τ => ‖projW (θ τ)‖ ^ 2)
      (2 * rmsNormEpsLeakage ε w *
        inner ℝ (projW (rmsNormEpsBlock ε (θ t))) (horizField Ψ u (rmsNormEpsBlock ε (θ t)))) t

theorem rmsNormEps_radial_leakage_witness :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
    (∀ ε : ℝ, 0 < ε →
      inner ℝ w (horizField (rmsNormEps ε) w w) =
        (2 * ε / (1 + 2 * ε)) * (Real.sqrt 2 / Real.sqrt (1 + 2 * ε)) ∧
      0 < inner ℝ w (horizField (rmsNormEps ε) w w)) ∧
    Tendsto (fun ε : ℝ => inner ℝ w (horizField (rmsNormEps ε) w w))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

```

### `E05` — E05: Arbitrary-Depth `L`-Layer Linear Networks — Balance Conservation, Weight Decay, Differential LR & Balanced Gram-Power Closure
*File*: `TheoryLab/NNSubRiemannian/E05DeepLinear.lean` (1113 lines | 24 theorems, 6 lemmas, 9 defs)

```lean
theorem deepRealize_adjoint
    {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W δW : DeepWeights L dims R)
    (U : Matrix (Fin (dims L)) (Fin (dims 0)) R) :
    frobInner U (deepDRealize W δW) =
      ∑ k : Fin L, frobInner (deepHorizStep W U k) (δW k)

theorem hasDerivAt_deepRealize_entry
    {L : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights L dims ℝ) (W' : DeepWeights L dims ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (W' k a b) t)
    (a : Fin (dims L)) (b : Fin (dims 0)) :
    HasDerivAt (fun τ => deepRealize (W τ) a b) (deepDRealize (W t) W' a b) t

theorem deepImbalance_transpose
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (j : Fin m) :
    (deepImbalance W j)ᵀ = deepImbalance W j

theorem deepImbalance_tangent_deriv_eq_zero
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) R)
    (j : Fin m) :
    (deepHorizStep W U ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
          (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ +
        W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
          (deepHorizStep W U ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ) -
      ((deepHorizStep W U ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
          W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ +
        (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
          deepHorizStep W U ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = 0

theorem hasDerivAt_deepImbalance_entry_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (deepHorizStep (W t) U k a b) t)
    (j : Fin m) (a b : Fin (dims (j.val + 1))) :
    HasDerivAt (fun τ => deepImbalance (W τ) j a b) 0 t

theorem deepImbalance_const_of_horizFlow_open
    {m : ℕ} {dims : ℕ → ℕ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : ℝ → Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (hW : ∀ t ∈ s, ∀ k a b, HasDerivAt (fun τ => W τ k a b) (deepHorizStep (W t) (U t) k a b) t)
    (j : Fin m) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    deepImbalance (W t₁) j = deepImbalance (W t₂) j

theorem hasDerivAt_deepImbalance_weightDecay
    {m : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (lam t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b)
      (deepHorizStep (W t) U k a b - lam * W t k a b) t)
    (j : Fin m) (a b : Fin (dims (j.val + 1))) :
    HasDerivAt (fun τ => deepImbalance (W τ) j a b) (-2 * lam * deepImbalance (W t) j a b) t

theorem deepImbalance_exp_decay_weightDecay_open
    {m : ℕ} {dims : ℕ → ℕ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : ℝ → Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (lam : ℝ)
    (hW : ∀ t ∈ s, ∀ k a b, HasDerivAt (fun τ => W τ k a b)
      (deepHorizStep (W t) (U t) k a b - lam * W t k a b) t)
    (j : Fin m) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    deepImbalance (W t) j = Real.exp (-2 * lam * (t - t₀)) • deepImbalance (W t₀) j

theorem hasDerivAt_deepRescaledImbalance_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (η : Fin (m + 1) → ℝ) (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (η k * deepHorizStep (W t) U k a b) t)
    (j : Fin m) (a b : Fin (dims (j.val + 1))) :
    HasDerivAt (fun τ => deepRescaledImbalance η (W τ) j a b) 0 t

theorem deepRescaledImbalance_const_diffLR_open
    {m : ℕ} {dims : ℕ → ℕ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (η : Fin (m + 1) → ℝ) (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : ℝ → Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (hW : ∀ t ∈ s, ∀ k a b, HasDerivAt (fun τ => W τ k a b)
      (η k * deepHorizStep (W t) (U t) k a b) t)
    (j : Fin m) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    deepRescaledImbalance η (W t₁) j = deepRescaledImbalance η (W t₂) j

theorem hasDerivAt_deepImbalance_diffLR
    {m : ℕ} {dims : ℕ → ℕ}
    (η : Fin (m + 1) → ℝ) (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (η k * deepHorizStep (W t) U k a b) t)
    (j : Fin m) (a b : Fin (dims (j.val + 1))) :
    let j0 : Fin (m + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let j1 : Fin (m + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    let M := deepHorizStep (W t) U j0 * (W t j0)ᵀ
    HasDerivAt (fun τ => deepImbalance (W τ) j a b)
      ((η j0 - η j1) * (M + Mᵀ) a b) t

theorem orthogonal_gauge_pair_invariance
    {d₀ d₁ d₂ : ℕ} {R : Type*} [CommRing R]
    (W₀ : Matrix (Fin d₁) (Fin d₀) R) (W₁ : Matrix (Fin d₂) (Fin d₁) R)
    (Q : Matrix (Fin d₁) (Fin d₁) R) (hQtQ : Qᵀ * Q = 1) :
    (W₁ * Qᵀ) * (Q * W₀) = W₁ * W₀ ∧
      (Q * W₀) * (Q * W₀)ᵀ - (W₁ * Qᵀ)ᵀ * (W₁ * Qᵀ) =
        Q * (W₀ * W₀ᵀ - W₁ᵀ * W₁) * Qᵀ ∧
      ((Q * W₀) * (Q * W₀)ᵀ - (W₁ * Qᵀ)ᵀ * (W₁ * Qᵀ) = 0 ↔
        W₀ * W₀ᵀ - W₁ᵀ * W₁ = 0)

theorem prefixProd_gram_left_balanced
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : ℕ) (hk : k < m + 1) :
    prefixProd W (k + 1) hk * (prefixProd W (k + 1) hk)ᵀ = (W ⟨k, hk⟩ * (W ⟨k, hk⟩)ᵀ) ^ (k + 1)

theorem prefixProd_gram_right_balanced
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : ℕ) (hk : k < m + 1) :
    (prefixProd W (k + 1) hk)ᵀ * prefixProd W (k + 1) hk =
      ((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) ^ (k + 1)

theorem suffixProd_gram_left_balanced
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : ℕ) (hk : k < m + 1) :
    suffixProd W k (Nat.le_of_lt hk) * (suffixProd W k (Nat.le_of_lt hk))ᵀ =
      (W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ) ^ (m + 1 - k)

theorem suffixProd_gram_right_balanced
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k : ℕ) (hk : k < m + 1) :
    (suffixProd W k (Nat.le_of_lt hk))ᵀ * suffixProd W k (Nat.le_of_lt hk) =
      ((W ⟨k, hk⟩)ᵀ * W ⟨k, hk⟩) ^ (m + 1 - k)

theorem deepRealize_gram_powers_balanced
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0) :
    let G_L := W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ
    let G_R := (W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩
    deepRealize W * (deepRealize W)ᵀ = G_L ^ (m + 1) ∧
    (deepRealize W)ᵀ * deepRealize W = G_R ^ (m + 1)

theorem deepE2E_tangent_balanced
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) R) :
    let G_L := W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ
    let G_R := (W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩
    deepDRealize W (deepHorizStep W U) =
      ∑ k : Fin (m + 1), G_L ^ (m - k.val) * U * G_R ^ k.val

theorem hasDerivAt_deepRealize_balanced_entry
    {m : ℕ} {dims : ℕ → ℕ}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → DeepWeights (m + 1) dims ℝ)
    (U : ℝ → Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (hW : ∀ t ∈ s, ∀ k a b, HasDerivAt (fun τ => W τ k a b) (deepHorizStep (W t) (U t) k a b) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hbal₀ : ∀ j : Fin m, deepImbalance (W t₀) j = 0)
    (a : Fin (dims (m + 1))) (b : Fin (dims 0)) :
    let G_L := W t ⟨m, Nat.lt_succ_self m⟩ * (W t ⟨m, Nat.lt_succ_self m⟩)ᵀ
    let G_R := (W t ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W t ⟨0, Nat.zero_lt_succ m⟩
    HasDerivAt (fun τ => deepRealize (W τ) a b)
      ((∑ k : Fin (m + 1), G_L ^ (m - k.val) * U t * G_R ^ k.val) a b) t ∧
    deepRealize (W t) * (deepRealize (W t))ᵀ = G_L ^ (m + 1) ∧
    (deepRealize (W t))ᵀ * deepRealize (W t) = G_R ^ (m + 1)

theorem deepNTK2_balanced_eq
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (U V : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) R) :
    let G_L := W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ
    let G_R := (W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩
    deepNTK2 W U V =
      ∑ k : Fin (m + 1), frobInner U (G_L ^ (m - k.val) * V * G_R ^ k.val)

theorem deep_scalar_balanced_ntk (m : ℕ) (r : ℝ) (hr : 0 < r) :
    let dims : ℕ → ℕ := fun _ => 1
    let W : DeepWeights (m + 1) dims ℝ := fun _ => ![![r]]
    let U : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
    let p : ℝ := r ^ (m + 1)
    deepRealize W = ![![p]] ∧
    deepNTK2 W U U = (m + 1 : ℝ) * r ^ (2 * m) ∧
    deepNTK2 W U U = (m + 1 : ℝ) * p ^ (2 - 2 / (m + 1 : ℝ))

theorem deep3_balanced_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 1]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![(3 : ℝ) / 5, -4 / 5], ![4 / 5, 3 / 5]]
    let W : DeepWeights 3 dims ℝ := fun k =>
      match k with
      | ⟨0, _⟩ => D
      | ⟨1, _⟩ => Q * D
      | ⟨2, _⟩ => D * Qᵀ
    let U : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 0]]
    let G_L := W ⟨2, by omega⟩ * (W ⟨2, by omega⟩)ᵀ
    (∀ j : Fin 2, deepImbalance W j = 0) ∧
    deepRealize W = ![![8, 0], ![0, 1]] ∧
    deepRealize W * (deepRealize W)ᵀ = G_L ^ 3 ∧
    deepDRealize W (deepHorizStep W U) 0 1 = 21 ∧
    deepNTK2 W U U = 69

theorem deep3_unbalanced_breaks_gram_law :
    let dims : ℕ → ℕ := fun _ => 2
    let W : DeepWeights 3 dims ℝ := fun k =>
      match k with
      | ⟨0, _⟩ => ![![2, 0], ![0, 1]]
      | ⟨1, _⟩ => ![![4, 0], ![0, 2]]
      | ⟨2, _⟩ => ![![2, 0], ![0, 1]]
    let G_L := W ⟨2, by omega⟩ * (W ⟨2, by omega⟩)ᵀ
    deepImbalance W 0 ≠ 0 ∧ deepRealize W * (deepRealize W)ᵀ ≠ G_L ^ 3

theorem deep3_diffLR_breaks_imbalance :
    let dims : ℕ → ℕ := fun _ => 2
    let η : Fin 3 → ℝ := ![1, 2, 1]
    let W : ℝ → DeepWeights 3 dims ℝ := fun t k =>
      (1 + η k * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    HasDerivAt (fun τ => deepImbalance (W τ) 0 0 0) (-2) 0

```

### `E06` — E06: Converse Poincaré Lemma on Star-Shaped Open Sets — Closing Claim 3 (C06) into a Full `iff`
*File*: `TheoryLab/NNSubRiemannian/E06PoincareHessian.lean` (1006 lines | 7 theorems, 0 lemmas, 1 defs)

```lean
theorem poincare_one_form {N n : ℕ} (hn : 1 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin N))} {y₀ : EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hstar : StarConvex ℝ y₀ U)
    {ω : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hω : ∀ j : Fin N, ContDiffOn ℝ (n : WithTop ℕ∞) (ω j) U)
    (hclosed : ∀ z ∈ U, ∀ i j : Fin N,
      fderiv ℝ (ω j) z (stdE i) = fderiv ℝ (ω i) z (stdE j)) :
    let φ := radialPotential y₀ ω
    ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ U ∧
    (∀ z ∈ U, fderiv ℝ φ z = ∑ i : Fin N, ω i z • eCoord i) ∧
    (∀ z ∈ U, ∀ i : Fin N, fderiv ℝ φ z (stdE i) = ω i z) ∧
    (∀ z ∈ U, HasGradientAt φ (WithLp.toLp 2 fun i => ω i z) z)

theorem poincare_hessian_of_codazzi {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))} {y₀ : EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hstar : StarConvex ℝ y₀ U)
    {g : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hg_c1 : ∀ a b : Fin N, ContDiffOn ℝ 1 (fun z => g z a b) U)
    (hg_symm : ∀ z ∈ U, ∀ a b : Fin N, g z a b = g z b a)
    (hg_cod : ∀ z ∈ U, ∀ a b c : Fin N,
      fderiv ℝ (fun x => g x a b) z (stdE c) = fderiv ℝ (fun x => g x a c) z (stdE b)) :
    ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 3 ψ U ∧
      ∀ z ∈ U, ∀ i j : Fin N,
        g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))

theorem mirror_descent_iff_hessian_on_starConvex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)}
    {W : Set E} {U : Set (EuclideanSpace ℝ (Fin N))} {y₀ : EuclideanSpace ℝ (Fin N)}
    {K g : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hW : IsOpen W) (hU : IsOpen U) (hstar : StarConvex ℝ y₀ U)
    (hmaps : ∀ x ∈ W, Φ x ∈ U)
    (hsurj : ∀ z ∈ U, ∃ x ∈ W, Φ x = z)
    (hΦ : ∀ x ∈ W, ContDiffAt ℝ 2 Φ x)
    (hK_diff : ∀ z ∈ U, ∀ r s : Fin N, DifferentiableAt ℝ (fun y => K y r s) z)
    (hg_c1 : ∀ a b : Fin N, ContDiffOn ℝ 1 (fun z => g z a b) U)
    (hclosed : ∀ x ∈ W, ∀ r s : Fin N, ntk2 Φ x (stdE r) (stdE s) = K (Φ x) r s)
    (hgK : ∀ z ∈ U, g z * K z = 1)
    (hKg : ∀ z ∈ U, K z * g z = 1) :
    (∀ x ∈ W, ∀ j k : Fin N,
      horizProj Φ x (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) x) = 0) ↔
    (∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 3 ψ U ∧
      ∀ z ∈ U, ∀ i j : Fin N,
        g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i)))

theorem mirror_descent_local_iff_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)}
    {W : Set E} {y₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    {K g : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hW : IsOpen W)
    (hmaps : ∀ x ∈ W, Φ x ∈ Metric.ball y₀ r)
    (hsurj : ∀ z ∈ Metric.ball y₀ r, ∃ x ∈ W, Φ x = z)
    (hΦ : ∀ x ∈ W, ContDiffAt ℝ 2 Φ x)
    (hK_diff : ∀ z ∈ Metric.ball y₀ r, ∀ a b : Fin N, DifferentiableAt ℝ (fun y => K y a b) z)
    (hg_c1 : ∀ a b : Fin N, ContDiffOn ℝ 1 (fun z => g z a b) (Metric.ball y₀ r))
    (hclosed : ∀ x ∈ W, ∀ a b : Fin N, ntk2 Φ x (stdE a) (stdE b) = K (Φ x) a b)
    (hgK : ∀ z ∈ Metric.ball y₀ r, g z * K z = 1)
    (hKg : ∀ z ∈ Metric.ball y₀ r, K z * g z = 1) :
    (∀ x ∈ W, ∀ j k : Fin N,
      horizProj Φ x (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) x) = 0) ↔
    (∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 3 ψ (Metric.ball y₀ r) ∧
      ∀ z ∈ Metric.ball y₀ r, ∀ i j : Fin N,
        g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i)))

theorem non_symmetric_codazzi_no_hessian :
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ => ![![0, 1], ![0, 0]]
    (∀ z a b c,
      fderiv ℝ (fun x => g x a b) z (stdE c) = fderiv ℝ (fun x => g x a c) z (stdE b)) ∧
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 2 ψ 0 ∧
        ∀ᶠ z in nhds (0 : EuclideanSpace ℝ (Fin 2)), ∀ i j : Fin 2,
          g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))

theorem annulus_codazzi_pd_no_global_hessian :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {z | 1 < ‖z‖}
    let r2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => z 0 ^ 2 + z 1 ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
      ![![2 + 2 * z 0 * z 1 / r2 z ^ 2, (z 1 ^ 2 - z 0 ^ 2) / r2 z ^ 2],
        ![(z 1 ^ 2 - z 0 ^ 2) / r2 z ^ 2, 2 - 2 * z 0 * z 1 / r2 z ^ 2]]
    (∀ z ∈ U, ∀ a b : Fin 2, g z a b = g z b a) ∧
    (∀ z ∈ U, ∀ v : EuclideanSpace ℝ (Fin 2),
      ‖v‖ ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * g z i j * v j) ∧
    (∀ z ∈ U, ∀ a b c : Fin 2,
      fderiv ℝ (fun x => g x a b) z (stdE c) = fderiv ℝ (fun x => g x a c) z (stdE b)) ∧
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffOn ℝ 3 ψ U ∧
        ∀ z ∈ U, ∀ i j : Fin 2,
          g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))

theorem quad_mirror_potential_witness :
    let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
      ![![1 + 3 * z 0 ^ 2, 0], ![0, 1 + 3 * z 1 ^ 2]]
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z =>
      (z 0 ^ 2 + z 1 ^ 2) / 2 + (z 0 ^ 4 + z 1 ^ 4) / 4
    ContDiff ℝ 3 ψ ∧
    (∀ z : EuclideanSpace ℝ (Fin 2), ∀ a b c : Fin 2,
      fderiv ℝ (fun x => g x a b) z (stdE c) = fderiv ℝ (fun x => g x a c) z (stdE b)) ∧
    (∀ z : EuclideanSpace ℝ (Fin 2), ∀ i j : Fin 2,
      g z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i)))

```

### `E07` — E07: Optimizer-Dependent Rotational Equilibrium, Global Multi-Step Convergence & Radial/Balance Leakage
*File*: `TheoryLab/NNSubRiemannian/E07OptimizerEquilibrium.lean` (1603 lines | 27 theorems, 16 lemmas, 14 defs)

```lean
theorem sgwdLyap_strict_decrease {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx : 0 < x) (hne : x ≠ 1) :
    sgwdLyap (sgwdNormMap a x) < sgwdLyap x

theorem sgwdLyap_sub_one_contraction {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 < x) :
    sgwdLyap (sgwdNormMap a x) - 1 ≤ max a (1 - a) * (sgwdLyap x - 1)

theorem sgwd_global_convergence {η lam c u₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hne1 : η * lam ≠ 1)
    (hc : 0 < c) (hu₀ : 0 < u₀) :
    let a := (1 - η * lam) ^ 2
    let b := η ^ 2 * c
    let uStar := sgwdFixedSq η lam c
    let ρ := max a (1 - a)
    let u := sgwdIter a b u₀
    uStar ^ 2 = b / (1 - a) ∧
    sgwdMap a b uStar = uStar ∧
    (0 < ρ ∧ ρ < 1) ∧
    (∀ n, u n ≠ uStar → sgwdLyap (u (n + 1) / uStar) < sgwdLyap (u n / uStar)) ∧
    (∀ n, |u n - uStar| ≤ ρ ^ n * uStar * (sgwdLyap (u₀ / uStar) - 1)) ∧
    Tendsto u atTop (nhds uStar) ∧
    Tendsto (fun n => Real.sqrt (u n)) atTop (nhds (rotEqRadius η lam c))

theorem sgwd_jacobian_at_fixed {η lam c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hc : 0 < c) :
    let a := (1 - η * lam) ^ 2
    let b := η ^ 2 * c
    let uStar := sgwdFixedSq η lam c
    HasDerivAt (sgwdMap a b) (2 * a - 1) uStar ∧
    (0 < 2 * a - 1 ↔ 1 / 2 < a) ∧
    (η * lam ≤ 1 → (0 < 2 * a - 1 ↔ η * lam < 1 - 1 / Real.sqrt 2)) ∧
    (2 * a - 1 = 0 ↔ |1 - η * lam| = 1 / Real.sqrt 2)

theorem sgwd_monotone_above_fixed {a b uStar u₀ : ℝ}
    (ha_half : 1 / 2 ≤ a) (ha1 : a < 1) (hb : 0 < b)
    (huStar : 0 < uStar) (hsq : uStar ^ 2 = b / (1 - a)) (hu₀ : uStar ≤ u₀) :
    let u := sgwdIter a b u₀
    (∀ n, uStar ≤ u n ∧ u (n + 1) ≤ u n) ∧
    (∀ n, u n - uStar ≤ a ^ n * (u₀ - uStar)) ∧
    (∀ n, (2 * a - 1) * (u n - uStar) ≤ u (n + 1) - uStar)

theorem sgwd_eta_lam_one_period2_counterexample :
    let u := sgwdIter ((1 - (1 : ℝ) * 1) ^ 2) ((1 : ℝ) ^ 2 * 1) 2
    sgwdFixedSq 1 1 1 = 1 ∧
    (∀ k : ℕ, u (2 * k) = 2 ∧ u (2 * k + 1) = 1 / 2) ∧
    ¬ Tendsto u atTop (nhds (sgwdFixedSq 1 1 1))

theorem sgwd_step_connects_zero_homog
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ₀ : EuclideanSpace ℝ (dW ⊕ dR)} (u : F) {η lam r : ℝ} (hr : 0 < r)
    (hW₀ : ‖projW θ₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (scaleW r θ₀))
    (hhom : ∀ c : ℝ, 0 < c → ∀ x, Φ (scaleW c x) = Φ x) :
    let θr := scaleW r θ₀
    let W' := projW (θr + η • horizField Φ u θr - (η * lam) • projW θr)
    ‖W'‖ ^ 2 = sgwdMap ((1 - η * lam) ^ 2) (η ^ 2 * ntk2W Φ θ₀ u u) (‖projW θr‖ ^ 2)

theorem sgwd_multistep_zero_homog_convergence
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    (θ : ℕ → EuclideanSpace ℝ (dW ⊕ dR)) (u : ℕ → F) {η lam c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hne1 : η * lam ≠ 1) (hc : 0 < c)
    (hW₀_pos : 0 < ‖projW (θ 0)‖)
    (hΦ : ∀ n, DifferentiableAt ℝ Φ (θ n))
    (hhom : ∀ c : ℝ, 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (hstep : ∀ n, θ (n + 1) = θ n + η • horizField Φ (u n) (θ n) - (η * lam) • projW (θ n))
    (hconst_ntk : ∀ n, ‖projW (θ n)‖ ^ 2 * ntk2W Φ (θ n) (u n) (u n) = c) :
    (∀ n, ‖projW (θ n)‖ ^ 2 = sgwdIter ((1 - η * lam) ^ 2) (η ^ 2 * c) (‖projW (θ 0)‖ ^ 2) n) ∧
    Tendsto (fun n => ‖projW (θ n)‖ ^ 2) atTop (nhds (sgwdFixedSq η lam c)) ∧
    Tendsto (fun n => ‖projW (θ n)‖) atTop (nhds (rotEqRadius η lam c))

theorem rmsNormToy_sgwd_multistep_witness {η lam r₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hne1 : η * lam ≠ 1) (hr₀ : 0 < r₀) :
    ∃ (θ : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (u : ℕ → EuclideanSpace ℝ (Fin 2)),
      ‖projW (θ 0)‖ = r₀ ∧
      (∀ n, θ (n + 1) = θ n + η • horizField rmsNormToy (u n) (θ n) - (η * lam) • projW (θ n)) ∧
      (∀ n, ‖projW (θ n)‖ ^ 2 = sgwdIter ((1 - η * lam) ^ 2) (η ^ 2) (r₀ ^ 2) n) ∧
      Tendsto (fun n => ‖projW (θ n)‖) atTop (nhds (rotEqRadius η lam 1))

theorem inner_rad_frobNormStep_eq_zero
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)} (u : F) (α : ℝ)
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ c : ℝ, 0 < c → Φ (scaleW c θ) = Φ θ) :
    inner ℝ (projW θ) (frobNormStep α (projW (horizField Φ u θ))) = 0

theorem norm_sq_W_frobNorm_sgd_wd_step
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)} (u : F) (η lam α : ℝ)
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ c : ℝ, 0 < c → Φ (scaleW c θ) = Φ θ)
    (hg : projW (horizField Φ u θ) ≠ 0) :
    ‖projW (θ + η • frobNormStep α (projW (horizField Φ u θ)) - (η * lam) • projW θ)‖ ^ 2 =
      (1 - η * lam) ^ 2 * ‖projW θ‖ ^ 2 + η ^ 2 * α ^ 2

theorem normSgdw_exact_formula (a stepSq u₀ uStar : ℝ) (hfix : a * uStar + stepSq = uStar) :
    ∀ n : ℕ, normSgdwIter a stepSq u₀ n - uStar = a ^ n * (u₀ - uStar)
  | 0 => by simp [normSgdwIter]
  | n + 1 => by
    have ih

theorem normSgdw_global_convergence {η lam α u₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hα : 0 < α) (hu₀ : 0 ≤ u₀) :
    let a := (1 - η * lam) ^ 2
    let stepSq := η ^ 2 * α ^ 2
    let uStar := (normEqRadius η lam α) ^ 2
    let u := normSgdwIter a stepSq u₀
    uStar = η * α ^ 2 / (lam * (2 - η * lam)) ∧
    (∀ n, u n - uStar = (1 - η * lam) ^ (2 * n) * (u₀ - uStar)) ∧
    Tendsto u atTop (nhds uStar) ∧
    Tendsto (fun n => Real.sqrt (u n)) atTop (nhds (normEqRadius η lam α))

theorem normSgdw_eta_lam_one_exact_onestep {η lam α u₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (h1 : η * lam = 1) :
    normSgdwIter ((1 - η * lam) ^ 2) (η ^ 2 * α ^ 2) u₀ 1 = (normEqRadius η lam α) ^ 2

theorem normSgdw_unit_rms_specialization {η lam : ℝ} {d : ℕ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) :
    normEqRadius η lam (Real.sqrt (d : ℝ)) = Real.sqrt (η * (d : ℝ) / (lam * (2 - η * lam)))

theorem norm_sq_W_general_step {dW dR : Type*} [Fintype dW] [Fintype dR]
    (θ s : EuclideanSpace ℝ (dW ⊕ dR)) (η lam : ℝ) :
    ‖projW (θ + η • s - (η * lam) • projW θ)‖ ^ 2 =
      (1 - η * lam) ^ 2 * ‖projW θ‖ ^ 2 +
        2 * η * (1 - η * lam) * inner ℝ (projW θ) (projW s) +
        η ^ 2 * ‖projW s‖ ^ 2

theorem norm_sq_signVec_eq_card {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖signVec v‖ ^ 2 = ((Finset.univ.filter fun i : Fin d => v i ≠ 0).card : ℝ)

theorem norm_sq_signVec_eq_dim {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (hv : ∀ i, v i ≠ 0) :
    ‖signVec v‖ ^ 2 = (d : ℝ)

theorem rmsNormToy_signsgd_radial_leakage_witness {η lam : ℝ}
    (hη : 0 < η) (hηlam : η * lam < 1) :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 2 | 1 => 1
    let θ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 fun x => match x with | Sum.inl i => w i | Sum.inr 0 => 1
    let uPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => -2
    let uNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => -1 | 1 => 2
    let gPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => horizField rmsNormToy uPos θ (Sum.inl i)
    let gNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => horizField rmsNormToy uNeg θ (Sum.inl i)
    let sPos : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 fun x => match x with | Sum.inl i => signVec gPos i | Sum.inr 0 => 0
    let sNeg : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 fun x => match x with | Sum.inl i => signVec gNeg i | Sum.inr 0 => 0
    inner ℝ w gPos = 0 ∧ inner ℝ w gNeg = 0 ∧
    inner ℝ w (signVec gPos) = 1 ∧ inner ℝ w (signVec gNeg) = -1 ∧
    ‖projW (θ + η • sPos - (η * lam) • projW θ)‖ ^ 2 =
      (1 - η * lam) ^ 2 * 5 + 2 * η * (1 - η * lam) + 2 * η ^ 2 ∧
    ‖projW (θ + η • sNeg - (η * lam) • projW θ)‖ ^ 2 =
      (1 - η * lam) ^ 2 * 5 - 2 * η * (1 - η * lam) + 2 * η ^ 2 ∧
    (1 - η * lam) ^ 2 * 5 + 2 * η ^ 2 < ‖projW (θ + η • sPos - (η * lam) • projW θ)‖ ^ 2 ∧
    ‖projW (θ + η • sNeg - (η * lam) • projW θ)‖ ^ 2 < (1 - η * lam) ^ 2 * 5 + 2 * η ^ 2

theorem entrywise_precond_breaks_balance_2x2 :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := W₁
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 1 ∧ j = 0 then 0 else 1
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 2 else 1
    let dW₁ : Matrix (Fin 2) (Fin 2) ℝ := hadamard P₁ (horizStep1 W₂ U)
    let dW₂ : Matrix (Fin 2) (Fin 2) ℝ := horizStep2 W₁ U
    let Cdot := (dW₁ * W₁ᵀ + W₁ * dW₁ᵀ) - (dW₂ᵀ * W₂ + W₂ᵀ * dW₂)
    imbalance W₁ W₂ = 0 ∧ Cdot 0 0 = 8 ∧ Cdot ≠ 0 ∧
    (∀ η : ℝ, imbalance (W₁ + η • dW₁) (W₂ + η • dW₂) 0 0 = 8 * η + 16 * η ^ 2)

theorem signsgd_breaks_balance_2x2 :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := W₁
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 1 ∧ j = 0 then 0 else 1
    let dW₁ : Matrix (Fin 2) (Fin 2) ℝ := signMat (horizStep1 W₂ U)
    let dW₂ : Matrix (Fin 2) (Fin 2) ℝ := signMat (horizStep2 W₁ U)
    let Cdot := (dW₁ * W₁ᵀ + W₁ * dW₁ᵀ) - (dW₂ᵀ * W₂ + W₂ᵀ * dW₂)
    imbalance W₁ W₂ = 0 ∧
    dW₁ = dW₂ ∧
    Cdot 0 0 = 0 ∧ Cdot 0 1 = -1 ∧ Cdot 1 0 = -1 ∧ Cdot 1 1 = 0 ∧ Cdot ≠ 0 ∧
    (∀ η : ℝ, imbalance (W₁ + η • dW₁) (W₂ + η • dW₂) 0 1 = -η)

theorem isSPD_sq_unique {r : Type*} [Fintype r] [DecidableEq r] {S₁ S₂ : Matrix r r ℝ}
    (hS₁ : IsSPD S₁) (hS₂ : IsSPD S₂) (hsq : S₁ * S₁ = S₂ * S₂) : S₁ = S₂

theorem isPolarDecomp_unique {r : Type*} [Fintype r] [DecidableEq r] {A P₁ S₁ P₂ S₂ : Matrix r r ℝ}
    (h1 : IsPolarDecomp A P₁ S₁) (h2 : IsPolarDecomp A P₂ S₂) : P₁ = P₂ ∧ S₁ = S₂

theorem exists_isPolarDecomp {r : Type*} [Fintype r] [DecidableEq r] {A : Matrix r r ℝ}
    (hA : IsUnit A) : ∃ P S : Matrix r r ℝ, IsPolarDecomp A P S

theorem muon_polar_preserves_balance {r : Type*} [Fintype r] [DecidableEq r]
    {Q₁ Q₂ U P₁ S₁ P₂ S₂ : Matrix r r ℝ} {r₀ η lam : ℝ} (hr₀ : 0 < r₀)
    (hQ₁ : Q₁ * Q₁ᵀ = 1) (hQ₁' : Q₁ᵀ * Q₁ = 1)
    (hQ₂ : Q₂ * Q₂ᵀ = 1) (hQ₂' : Q₂ᵀ * Q₂ = 1)
    (hU : IsUnit U)
    (hpol₁ : IsPolarDecomp (horizStep1 (r₀ • Q₂) U) P₁ S₁)
    (hpol₂ : IsPolarDecomp (horizStep2 (r₀ • Q₁) U) P₂ S₂) :
    let W₁ := r₀ • Q₁
    let W₂ := r₀ • Q₂
    let W₁' := (1 - η * lam) • W₁ + η • P₁
    let W₂' := (1 - η * lam) • W₂ + η • P₂
    imbalance W₁ W₂ = 0 ∧ imbalance W₁' W₂' = 0

theorem muon_polar_exists_and_preserves_balance {r : Type*} [Fintype r] [DecidableEq r]
    {Q₁ Q₂ U : Matrix r r ℝ} {r₀ η lam : ℝ} (hr₀ : 0 < r₀)
    (hQ₁ : Q₁ * Q₁ᵀ = 1) (hQ₁' : Q₁ᵀ * Q₁ = 1)
    (hQ₂ : Q₂ * Q₂ᵀ = 1) (hQ₂' : Q₂ᵀ * Q₂ = 1)
    (hU : IsUnit U) :
    let W₁ := r₀ • Q₁
    let W₂ := r₀ • Q₂
    ∃ P₁ S₁ P₂ S₂ : Matrix r r ℝ,
      IsPolarDecomp (horizStep1 W₂ U) P₁ S₁ ∧
      IsPolarDecomp (horizStep2 W₁ U) P₂ S₂ ∧
      imbalance W₁ W₂ = 0 ∧
      imbalance ((1 - η * lam) • W₁ + η • P₁) ((1 - η * lam) • W₂ + η • P₂) = 0

theorem muon_polar_2x2_nondiag_witness (η lam : ℝ) :
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 3 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 2 else 0
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • Q₁
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • Q₂
    ∃ P₁ S₁ P₂ S₂ : Matrix (Fin 2) (Fin 2) ℝ,
      IsPolarDecomp (horizStep1 W₂ U) P₁ S₁ ∧
      IsPolarDecomp (horizStep2 W₁ U) P₂ S₂ ∧
      imbalance W₁ W₂ = 0 ∧
      imbalance ((1 - η * lam) • W₁ + η • P₁) ((1 - η * lam) • W₂ + η • P₂) = 0

```

### `E08` — E08: Exact Discrete Muon Geometry — Spectral-Norm `1/λ` Envelope, Anisotropic & 2-Step Balance Breaking, and 3-Way Optimizer Scaling Law
*File*: `TheoryLab/NNSubRiemannian/E08MuonGeometry.lean` (922 lines | 18 theorems, 17 lemmas, 3 defs)

```lean
theorem specLe_iff_sqrt {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (c : ℝ) :
    SpecLe M c ↔ 0 ≤ c ∧ ∀ v : n → ℝ,
      Real.sqrt (dotProduct (M.mulVec v) (M.mulVec v)) ≤ c * Real.sqrt (dotProduct v v)

theorem specLe_muon_step {m n : Type*} [Fintype m] [Fintype n]
    {W P : Matrix m n ℝ} {s η lam : ℝ}
    (hη : 0 ≤ η) (hηlam : η * lam ≤ 1)
    (hW : SpecLe W s) (hP : SpecLe P 1) :
    SpecLe ((1 - η * lam) • W + η • P) ((1 - η * lam) * s + η)

theorem specLe_muon_envelope {m n : Type*} [Fintype m] [Fintype n]
    (W P : ℕ → Matrix m n ℝ) {s₀ η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW₀ : SpecLe (W 0) s₀)
    (hP : ∀ k, SpecLe (P k) 1)
    (hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • P k) :
    ∀ k : ℕ, SpecLe (W k) (1 / lam + (1 - η * lam) ^ k * (s₀ - 1 / lam))

theorem specLe_muon_invariant_ball {m n : Type*} [Fintype m] [Fintype n]
    (W P : ℕ → Matrix m n ℝ) {η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW₀ : SpecLe (W 0) (1 / lam))
    (hP : ∀ k, SpecLe (P k) 1)
    (hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • P k) :
    ∀ k : ℕ, SpecLe (W k) (1 / lam)

theorem specLe_muon_asymptotic {m n : Type*} [Fintype m] [Fintype n]
    (W P : ℕ → Matrix m n ℝ) {s₀ η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW₀ : SpecLe (W 0) s₀)
    (hP : ∀ k, SpecLe (P k) 1)
    (hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • P k) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → SpecLe (W k) (1 / lam + ε)

theorem frobNorm_muon_envelope {m n : Type*} [Fintype m] [Fintype n]
    (W P : ℕ → Matrix m n ℝ) {α η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hP : ∀ k, frobNorm (P k) ≤ α)
    (hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • P k) :
    ∀ k : ℕ, frobNorm (W k) ≤ α / lam + (1 - η * lam) ^ k * (frobNorm (W 0) - α / lam)

theorem muon_factorized_imbalance_asymptotic_cap
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ P₁ : ℕ → Matrix r d_in ℝ) (W₂ P₂ : ℕ → Matrix d_out r ℝ)
    {s₁ s₂ η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW₁₀ : SpecLe (W₁ 0) s₁) (hW₂₀ : SpecLe (W₂ 0) s₂)
    (hP₁ : ∀ k, SpecLe (P₁ k) 1) (hP₂ : ∀ k, SpecLe (P₂ k) 1)
    (hstep₁ : ∀ k, W₁ (k + 1) = (1 - η * lam) • W₁ k + η • P₁ k)
    (hstep₂ : ∀ k, W₂ (k + 1) = (1 - η * lam) • W₂ k + η • P₂ k) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ v : r → ℝ,
      |dotProduct v ((imbalance (W₁ k) (W₂ k)).mulVec v)| ≤ (1 / lam ^ 2 + ε) * dotProduct v v

theorem muon_aligned_exact {m n : Type*} (Q : Matrix m n ℝ) {r₀ η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) :
    let s := alignedMuonScalar η lam r₀
    let W : ℕ → Matrix m n ℝ := fun k => s k • Q
    (∀ k, W (k + 1) = (1 - η * lam) • W k + η • Q) ∧
    (∀ k, s k - 1 / lam = (1 - η * lam) ^ k * (r₀ - 1 / lam)) ∧
    Tendsto s atTop (nhds (1 / lam))

theorem muon_aligned_spec_exact {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Q : Matrix m n ℝ} (hQ : Qᵀ * Q = 1) {r₀ η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) :
    let s := alignedMuonScalar η lam r₀
    let W : ℕ → Matrix m n ℝ := fun k => s k • Q
    (∀ k, ∀ v : n → ℝ, dotProduct ((W k).mulVec v) ((W k).mulVec v) = (s k) ^ 2 * dotProduct v v) ∧
    Tendsto (fun k => |s k|) atTop (nhds (1 / lam))

theorem muon_tangent_frob_step {r : Type*} [Fintype r] [DecidableEq r]
    (W P : Matrix r r ℝ) (η lam : ℝ)
    (hP : Pᵀ * P = 1) (horth : frobInner W P = 0) :
    frobInner ((1 - η * lam) • W + η • P) ((1 - η * lam) • W + η • P) =
      (1 - η * lam) ^ 2 * frobInner W W + η ^ 2 * (Fintype.card r : ℝ)

theorem muon_tangent_frob_convergence {r : Type*} [Fintype r] [DecidableEq r]
    (W P : ℕ → Matrix r r ℝ) {η lam : ℝ}
    (hr : 0 < Fintype.card r)
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hP : ∀ k, (P k)ᵀ * P k = 1)
    (horth : ∀ k, frobInner (W k) (P k) = 0)
    (hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • P k) :
    let uStar := (normEqRadius η lam (Real.sqrt (Fintype.card r : ℝ))) ^ 2
    (∀ k, frobInner (W k) (W k) - uStar =
      (1 - η * lam) ^ (2 * k) * (frobInner (W 0) (W 0) - uStar)) ∧
    Tendsto (fun k => frobNorm (W k)) atTop
      (nhds (Real.sqrt (η * (Fintype.card r : ℝ) / (lam * (2 - η * lam)))))

theorem three_way_optimizer_scaling_comparison {η lam c r κ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hc : 0 < c) (hr : 0 < r) (hκ : 0 < κ) :
    rotEqRadius η lam c = (η * c / (lam * (2 - η * lam))) ^ ((1 : ℝ) / 4) ∧
    normEqRadius η lam (Real.sqrt r) = (η * r / (lam * (2 - η * lam))) ^ ((1 : ℝ) / 2) ∧
    (κ * η * c / lam) ^ ((1 : ℝ) / 4) = κ ^ ((1 : ℝ) / 4) * (η * c / lam) ^ ((1 : ℝ) / 4) ∧
    (κ * η * r / lam) ^ ((1 : ℝ) / 2) = κ ^ ((1 : ℝ) / 2) * (η * r / lam) ^ ((1 : ℝ) / 2) ∧
    (1 / lam : ℝ) = κ ^ (0 : ℝ) * (1 / lam)

theorem muon_imbalance_exact_decomp {r : Type*} [Fintype r] [DecidableEq r]
    (W₁ W₂ P₁ P₂ : Matrix r r ℝ) (η lam : ℝ)
    (hP₁ : P₁ * P₁ᵀ = 1) (hP₂ : P₂ᵀ * P₂ = 1) :
    let W₁' := (1 - η * lam) • W₁ + η • P₁
    let W₂' := (1 - η * lam) • W₂ + η • P₂
    imbalance W₁' W₂' =
      (1 - η * lam) ^ 2 • imbalance W₁ W₂ +
        (η * (1 - η * lam)) • ((P₁ * W₁ᵀ + W₁ * P₁ᵀ) - (P₂ᵀ * W₂ + W₂ᵀ * P₂))

theorem muon_eta_lam_one_preserves_balance {r : Type*} [Fintype r] [DecidableEq r]
    (W₁ W₂ P₁ P₂ : Matrix r r ℝ) {η lam : ℝ}
    (h1 : η * lam = 1) (hP₁ : P₁ * P₁ᵀ = 1) (hP₂ : P₂ᵀ * P₂ = 1) :
    imbalance ((1 - η * lam) • W₁ + η • P₁) ((1 - η * lam) • W₂ + η • P₂) = 0

theorem muon_polar_symm_preserves_balance {r : Type*} [Fintype r] [DecidableEq r]
    {S U : Matrix r r ℝ} (hS : IsSPD S) (hU_sym : Uᵀ = U) (hU : IsUnit U) (η lam : ℝ) :
    ∃ P₁ S₁ P₂ S₂ : Matrix r r ℝ,
      IsPolarDecomp (horizStep1 S U) P₁ S₁ ∧
      IsPolarDecomp (horizStep2 S U) P₂ S₂ ∧
      P₂ = P₁ᵀ ∧
      imbalance S S = 0 ∧
      imbalance ((1 - η * lam) • S + η • P₁) ((1 - η * lam) • S + η • P₂) = 0

theorem muon_symm_anisotropic_2x2_witness (η lam : ℝ) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 3 else if i = 1 ∧ j = 1 then 1 else 0
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = j then 2 else 1
    ∃ P₁ S₁ P₂ S₂ : Matrix (Fin 2) (Fin 2) ℝ,
      IsPolarDecomp (horizStep1 S U) P₁ S₁ ∧
      IsPolarDecomp (horizStep2 S U) P₂ S₂ ∧
      P₂ = P₁ᵀ ∧
      imbalance S S = 0 ∧
      imbalance ((1 - η * lam) • S + η • P₁) ((1 - η * lam) • S + η • P₂) = 0

theorem muon_anisotropic_breaks_balance_2x2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then b else 0
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let Eoff : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = j then 0 else 1
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then b else if i = 1 ∧ j = 1 then a else 0
    let Cdot := (J * Dᵀ + D * Jᵀ) - (Jᵀ * D + Dᵀ * J)
    imbalance D D = 0 ∧
    IsPolarDecomp (horizStep1 D J) J S₁ ∧
    IsPolarDecomp (horizStep2 D J) J D ∧
    Cdot = (2 * (a - b)) • Eoff ∧
    (∀ η lam : ℝ,
      imbalance ((1 - η * lam) • D + η • J) ((1 - η * lam) • D + η • J) =
        (2 * η * (1 - η * lam) * (a - b)) • Eoff) ∧
    (a ≠ b → ∀ η lam : ℝ, η ≠ 0 → η * lam ≠ 1 →
      imbalance ((1 - η * lam) • D + η • J) ((1 - η * lam) • D + η • J) ≠ 0)

theorem muon_2step_breaks_balance_from_isotropic_2x2 :
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    let W₁₀ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • Q₁
    let W₂₀ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • Q₂
    let U₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let P₁₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = j then 0 else -1
    let P₂₀ : Matrix (Fin 2) (Fin 2) ℝ := U₁
    let W₁₁ : Matrix (Fin 2) (Fin 2) ℝ := W₁₀ + P₁₀
    let W₂₁ : Matrix (Fin 2) (Fin 2) ℝ := W₂₀ + P₂₀
    let U₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = j then 0 else 1
    let P₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let P₂₁ : Matrix (Fin 2) (Fin 2) ℝ := U₂
    let S₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = j then 2 else 1
    let S₂₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = j then 2 else -1
    let Ebal : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then 1 else 0
    (W₁₀ * W₁₀ᵀ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      W₂₀ᵀ * W₂₀ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      imbalance W₁₀ W₂₀ = 0) ∧
    (IsPolarDecomp (horizStep1 W₂₀ U₁) P₁₀ ((2 : ℝ) • 1) ∧
      IsPolarDecomp (horizStep2 W₁₀ U₁) P₂₀ ((2 : ℝ) • 1) ∧
      imbalance W₁₁ W₂₁ = 0 ∧
      (W₁₁ * W₁₁ᵀ) 0 1 = -4) ∧
    (IsPolarDecomp (horizStep1 W₂₁ U₂) P₁₁ S₁₁ ∧
      IsPolarDecomp (horizStep2 W₁₁ U₂) P₂₁ S₂₁ ∧
      (∀ η₂ lam₂ : ℝ,
        imbalance ((1 - η₂ * lam₂) • W₁₁ + η₂ • P₁₁) ((1 - η₂ * lam₂) • W₂₁ + η₂ • P₂₁) =
          (4 * η₂ * (1 - η₂ * lam₂)) • Ebal) ∧
      (∀ η₂ lam₂ : ℝ, η₂ ≠ 0 → η₂ * lam₂ ≠ 1 →
        imbalance ((1 - η₂ * lam₂) • W₁₁ + η₂ • P₁₁) ((1 - η₂ * lam₂) • W₂₁ + η₂ • P₂₁) ≠ 0))

```

### `E09` — E09: Arbitrary-Depth `L`-Layer Linear Holonomy — Moment-Map Adjoint, Tridiagonal Lyapunov System & Pure `∏ O(d_j)` Balanced Gauge Theorem
*File*: `TheoryLab/NNSubRiemannian/E09DeepHolonomy.lean` (1857 lines | 25 theorems, 13 lemmas, 15 defs)

```lean
theorem deepGaugeVec_eq_C02 {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights 2 dims R) (M : GaugeTuple 1 dims R) :
    deepGaugeVec W M ⟨0, by decide⟩ = gaugeVec1 (W ⟨0, by decide⟩) (M ⟨0, by decide⟩) ∧
    deepGaugeVec W M ⟨1, by decide⟩ = gaugeVec2 (W ⟨1, by decide⟩) (M ⟨0, by decide⟩)

theorem deepGaugeVec_mem_ker_dRealize
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (M : GaugeTuple m dims R) :
    deepDRealize W (deepGaugeVec W M) = 0

theorem deepGaugeVec_frobInner_horizStep
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (M : GaugeTuple m dims R)
    (Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) R) :
    deepFrobInner (deepGaugeVec W M) (deepHorizStep W Q) = 0

theorem moment_map_adjoint_identity
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W Z : DeepWeights (m + 1) dims R) (M : GaugeTuple m dims R)
    (hMsym : ∀ j : Fin m, (M j)ᵀ = M j) :
    ∑ j : Fin m, frobInner (M j) (deepDImbalance W Z j) =
      -(2 : R) * deepFrobInner (deepGaugeVec W M) Z

theorem deepDImbalance_skew_gauge
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (M : GaugeTuple m dims R)
    (hskew : ∀ j : Fin m, (M j)ᵀ = -M j) (j : Fin m) :
    deepDImbalance W (deepGaugeVec W M) j = comm (deepImbalance W j) (M j)

theorem deepDImbalance_gauge_lyapunov
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ) (j : Fin m) :
    deepDImbalance W (deepGaugeVec W M) j =
      -anticomm (gaugeSymPart M j) (deepGramSum W j) +
      comm (deepImbalance W j) (gaugeSkewPart M j) +
      (2 : ℝ) • (deepSymPrev W M j + deepSymNext W M j)

theorem deepDImbalance_gauge_lyapunov_eq_C02
    {dims : ℕ → ℕ} (W : DeepWeights 2 dims ℝ) (M : GaugeTuple 1 dims ℝ) :
    deepSymPrev W M ⟨0, by decide⟩ = 0 ∧
    deepSymNext W M ⟨0, by decide⟩ = 0 ∧
    deepDImbalance W (deepGaugeVec W M) ⟨0, by decide⟩ =
      -anticomm (symPart (M ⟨0, by decide⟩)) (gramSum (W ⟨0, by decide⟩) (W ⟨1, by decide⟩)) +
      comm (imbalance (W ⟨0, by decide⟩) (W ⟨1, by decide⟩)) (skewPart (M ⟨0, by decide⟩))

theorem deep_lyapunov_energy_identity
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ) :
    ∑ j : Fin m, frobInner (gaugeSymPart M j) (deepDImbalance W (deepGaugeVec W M) j) =
      -(2 : ℝ) * deepFrobInner (deepGaugeVec W (gaugeSymPart M))
          (deepGaugeVec W (gaugeSymPart M)) +
      ∑ j : Fin m, frobInner (gaugeSymPart M j) (comm (deepImbalance W j) (gaugeSkewPart M j))

theorem hasDerivAt_deepHorizStep_entry
    {L : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights L dims ℝ) (dW : DeepWeights L dims ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (dW k a b) t)
    (U : Matrix (Fin (dims L)) (Fin (dims 0)) ℝ)
    (k : Fin L) (a : Fin (dims (k.val + 1))) (b : Fin (dims k.val)) :
    HasDerivAt (fun τ => deepHorizStep (W τ) U k a b)
      (deepHorizStepDeriv (W t) dW U k a b) t

theorem deepDImbalance_horizLieBracket_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (U V : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (j : Fin m) :
    deepDImbalance W (deepHorizLieBracket W U V) j = 0

theorem deepDImbalance_vertPart_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (U V Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (v : DeepWeights (m + 1) dims ℝ)
    (hdecomp : deepHorizLieBracket W U V = v + deepHorizStep W Q) (j : Fin m) :
    deepDImbalance W v j = 0

theorem balanced_deep_gaugeVec_symPart_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ)
    (c : Fin m → ℝ)
    (hbal : ∀ j : Fin m, deepImbalance W j = c j • (1 : Matrix (Fin (dims (j.val + 1))) _ ℝ))
    (hDC : ∀ j : Fin m, deepDImbalance W (deepGaugeVec W M) j = 0) :
    deepGaugeVec W (gaugeSymPart M) = 0 ∧
    deepGaugeVec W M = deepGaugeVec W (gaugeSkewPart M)

theorem deepGaugeVec_injective_of_leftFullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (hL : ∀ k : Fin (m + 1), k.val < m → IsUnit (W k * (W k)ᵀ))
    (M : GaugeTuple m dims ℝ) (hZ : deepGaugeVec W M = 0) : M = 0

theorem deepGaugeVec_injective_of_rightFullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (hR : ∀ k : Fin (m + 1), 0 < k.val → IsUnit ((W k)ᵀ * W k))
    (M : GaugeTuple m dims ℝ) (hZ : deepGaugeVec W M = 0) : M = 0

theorem balanced_deep_symPart_eq_zero_of_leftFullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ)
    (c : Fin m → ℝ)
    (hbal : ∀ j : Fin m, deepImbalance W j = c j • (1 : Matrix (Fin (dims (j.val + 1))) _ ℝ))
    (hL : ∀ k : Fin (m + 1), k.val < m → IsUnit (W k * (W k)ᵀ))
    (hDC : ∀ j : Fin m, deepDImbalance W (deepGaugeVec W M) j = 0) :
    gaugeSymPart M = 0

theorem balanced_deep_symPart_eq_zero_of_rightFullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ)
    (c : Fin m → ℝ)
    (hbal : ∀ j : Fin m, deepImbalance W j = c j • (1 : Matrix (Fin (dims (j.val + 1))) _ ℝ))
    (hR : ∀ k : Fin (m + 1), 0 < k.val → IsUnit ((W k)ᵀ * W k))
    (hDC : ∀ j : Fin m, deepDImbalance W (deepGaugeVec W M) j = 0) :
    gaugeSymPart M = 0

theorem l4_nonzero_balanced_sym_kernel_counterexample :
    let dims : ℕ → ℕ := fun _ => 1
    let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : DeepWeights 4 dims ℝ := ![0, I1, 0, I1]
    let c : Fin 3 → ℝ := ![-1, 1, -1]
    let M : GaugeTuple 3 dims ℝ := ![I1, I1, 0]
    (∀ j : Fin 3, c j ≠ 0) ∧
    (∀ j : Fin 3, deepImbalance W j = c j • I1) ∧
    deepGaugeVec W M = 0 ∧
    (∀ j : Fin 3, deepDImbalance W (deepGaugeVec W M) j = 0) ∧
    gaugeSymPart M ≠ 0

theorem deepGauge_eq_ker_dRealize_of_fullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (hL : ∀ k : Fin (m + 1), k.val < m → IsUnit (W k * (W k)ᵀ))
    (hR : ∀ k : Fin (m + 1), 0 < k.val → IsUnit ((W k)ᵀ * W k))
    (v : DeepWeights (m + 1) dims ℝ) (hv : deepDRealize W v = 0) :
    ∃! M : GaugeTuple m dims ℝ, v = deepGaugeVec W M

theorem exists_unique_orth_decomp_deep
    {m : ℕ} {dims : ℕ → ℕ}
    (W Z : DeepWeights (m + 1) dims ℝ) :
    ∃! v : DeepWeights (m + 1) dims ℝ,
      deepDRealize W v = 0 ∧
      ∃ Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ, Z = v + deepHorizStep W Q

theorem exists_unique_vertical_gauge_deep_of_fullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W Z : DeepWeights (m + 1) dims ℝ)
    (hL : ∀ k : Fin (m + 1), k.val < m → IsUnit (W k * (W k)ᵀ))
    (hR : ∀ k : Fin (m + 1), 0 < k.val → IsUnit ((W k)ᵀ * W k)) :
    ∃! M : GaugeTuple m dims ℝ,
      ∃ Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ,
        Z = deepGaugeVec W M + deepHorizStep W Q

theorem deep_lyapunov_and_balanced_of_fullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (U V Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (M : GaugeTuple m dims ℝ)
    (hdecomp : deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q) :
    (∀ j : Fin m, deepDImbalance W (deepGaugeVec W M) j = 0) ∧
    (∀ j : Fin m,
      anticomm (gaugeSymPart M j) (deepGramSum W j) =
        comm (deepImbalance W j) (gaugeSkewPart M j) +
        (2 : ℝ) • (deepSymPrev W M j + deepSymNext W M j)) ∧
    (∀ c : Fin m → ℝ,
      (∀ j : Fin m, deepImbalance W j = c j • (1 : Matrix (Fin (dims (j.val + 1))) _ ℝ)) →
      deepGaugeVec W (gaugeSymPart M) = 0 ∧
      deepGaugeVec W M = deepGaugeVec W (gaugeSkewPart M) ∧
      ((∀ k : Fin (m + 1), k.val < m → IsUnit (W k * (W k)ᵀ)) → gaugeSymPart M = 0) ∧
      ((∀ k : Fin (m + 1), 0 < k.val → IsUnit ((W k)ᵀ * W k)) → gaugeSymPart M = 0))

theorem deep3_balanced_nonscalar_holonomy_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W : DeepWeights 3 dims ℝ := ![D, D, D]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let M : GaugeTuple 2 dims ℝ :=
      ![Matrix.of ![![0, -4], ![4, 0]], Matrix.of ![![0, -4], ![4, 0]]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3], ![3, 0]]
    (∀ j : Fin 2, deepImbalance W j = 0) ∧
    (deepHorizLieBracket W U V ⟨0, by decide⟩ ≠ 0 ∧
      deepHorizLieBracket W U V ⟨1, by decide⟩ ≠ 0 ∧
      deepHorizLieBracket W U V ⟨2, by decide⟩ ≠ 0) ∧
    deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q ∧
    gaugeSymPart M = 0 ∧
    (gaugeSkewPart M 0 ≠ 0 ∧ gaugeSkewPart M 1 ≠ 0)

theorem deep3_balanced_distinct_O2_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W : DeepWeights 3 dims ℝ := ![D, D, D]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let M : GaugeTuple 2 dims ℝ :=
      ![Matrix.of ![![0, -16 / 7], ![16 / 7, 0]], Matrix.of ![![0, -12 / 7], ![12 / 7, 0]]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 24 / 7], ![-3 / 7, 0]]
    (∀ j : Fin 2, deepImbalance W j = 0) ∧
    deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q ∧
    gaugeSymPart M = 0 ∧
    M 0 ≠ M 1

theorem deep3_balanced_nonzero_scalar_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : DeepWeights 3 dims ℝ := ![(2 : ℝ) • I2, I2, I2]
    let c : Fin 2 → ℝ := ![3, 0]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let M : GaugeTuple 2 dims ℝ :=
      ![Matrix.of ![![0, -4 / 3], ![4 / 3, 0]], Matrix.of ![![0, -8 / 3], ![8 / 3, 0]]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 4 / 3], ![-4 / 3, 0]]
    (∀ j : Fin 2, deepImbalance W j = c j • I2) ∧
    deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q ∧
    gaugeSymPart M = 0 ∧
    M 0 ≠ M 1

theorem deep3_unbalanced_propagates_holonomy_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : DeepWeights 3 dims ℝ := ![D, I2, I2]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let M : GaugeTuple 2 dims ℝ :=
      ![Matrix.of ![![0, -4], ![4 / 3, 0]], Matrix.of ![![0, -5], ![11 / 3, 0]]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![2 / 3, 0]]
    deepImbalance W 0 = Matrix.of ![![3, 0], ![0, 0]] ∧
    deepImbalance W 1 = 0 ∧
    deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q ∧
    (∀ j : Fin 2,
      anticomm (gaugeSymPart M j) (deepGramSum W j) =
        comm (deepImbalance W j) (gaugeSkewPart M j) +
        (2 : ℝ) • (deepSymPrev W M j + deepSymNext W M j)) ∧
    gaugeSymPart M 0 ≠ 0 ∧
    gaugeSymPart M 1 ≠ 0

```

### `E10` — E10: Arbitrary-Depth `L`-Layer Linear `S⁺ / S⁻` Orthogonal Duality, Zero-Holonomy Balanced Law & Isotropic SGD Depth Separation
*File*: `TheoryLab/NNSubRiemannian/E10DeepNtkHolonomy.lean` (1389 lines | 20 theorems, 6 lemmas, 3 defs)

```lean
theorem deepNTK2_eq_sum_trace
    {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R)
    (A B : Matrix (Fin (dims L)) (Fin (dims 0)) R) :
    deepNTK2 W A B =
      ∑ k : Fin L,
        Matrix.trace
          (Aᵀ * (suffixProd W (k.val + 1) k.isLt * (suffixProd W (k.val + 1) k.isLt)ᵀ) *
            B * ((prefixProd W k.val (Nat.le_of_lt k.isLt))ᵀ *
              prefixProd W k.val (Nat.le_of_lt k.isLt)))

theorem deepNTK2_symm
    {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R)
    (A B : Matrix (Fin (dims L)) (Fin (dims 0)) R) :
    deepNTK2 W A B = deepNTK2 W B A

theorem deepImbalance_horizStep_exact
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (η : ℝ) (j : Fin m) :
    deepImbalance (W + η • deepHorizStep W U) j - deepImbalance W j =
      (η ^ 2) • deepDelta W U U j

theorem deepHorizStepDeriv_gaugeVec
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (M : GaugeTuple m dims R)
    (A : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) R) (k : Fin (m + 1)) :
    deepHorizStepDeriv W (deepGaugeVec W M) A k =
      (deepGaugeRight M k)ᵀ * deepHorizStep W A k -
        deepHorizStep W A k * (deepGaugeLeft M k)ᵀ

theorem hasDerivAt_deepNTK2
    {L : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights L dims ℝ) (dW : DeepWeights L dims ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (dW k a b) t)
    (A B : Matrix (Fin (dims L)) (Fin (dims 0)) ℝ) :
    HasDerivAt (fun τ => deepNTK2 (W τ) A B) (deepNTK2Deriv (W t) dW A B) t

theorem deepNTK2Deriv_gaugeVec_eq_moment
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) :
    deepNTK2Deriv W (deepGaugeVec W M) A B =
      2 * ∑ j : Fin m, frobInner (gaugeSymPart M j) (deepDelta W A B j)

theorem deepNTK2Deriv_skew_gauge_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ)
    (hskew : ∀ j : Fin m, (M j)ᵀ = -M j)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) :
    deepNTK2Deriv W (deepGaugeVec W M) A B = 0

theorem deepNTK2Deriv_gaugeVec_eq_symPart
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) :
    deepNTK2Deriv W (deepGaugeVec W M) A B =
      deepNTK2Deriv W (deepGaugeVec W (gaugeSymPart M)) A B

theorem vertCouplingPlus_orth_skew_gauge
    {m : ℕ} {dims : ℕ → ℕ}
    (W Splus : DeepWeights (m + 1) dims ℝ)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (hC04 : ∀ M : GaugeTuple m dims ℝ,
      deepNTK2Deriv W (deepGaugeVec W M) A B = 2 * deepFrobInner (deepGaugeVec W M) Splus)
    (M : GaugeTuple m dims ℝ) (hskew : ∀ j : Fin m, (M j)ᵀ = -M j) :
    deepFrobInner (deepGaugeVec W M) Splus = 0

theorem vertCouplingPlus_dImbalance_eq_neg_two_delta
    {m : ℕ} {dims : ℕ → ℕ}
    (W Splus : DeepWeights (m + 1) dims ℝ)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (hC04 : ∀ M : GaugeTuple m dims ℝ,
      deepNTK2Deriv W (deepGaugeVec W M) A B = 2 * deepFrobInner (deepGaugeVec W M) Splus)
    (j : Fin m) :
    deepDImbalance W Splus j = -(2 : ℝ) • deepDelta W A B j

theorem balanced_deep_holonomy_ntk_drift_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (U V Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (M : GaugeTuple m dims ℝ)
    (c : Fin m → ℝ)
    (hbal : ∀ j : Fin m, deepImbalance W j = c j • (1 : Matrix (Fin (dims (j.val + 1))) _ ℝ))
    (hdecomp : deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) :
    deepNTK2Deriv W (deepGaugeVec W M) A B = 0

theorem balanced_deep_Splus_inner_Sminus_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W Splus : DeepWeights (m + 1) dims ℝ)
    (U V Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (M : GaugeTuple m dims ℝ)
    (c : Fin m → ℝ)
    (hbal : ∀ j : Fin m, deepImbalance W j = c j • (1 : Matrix (Fin (dims (j.val + 1))) _ ℝ))
    (hdecomp : deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (hC04 : ∀ N : GaugeTuple m dims ℝ,
      deepNTK2Deriv W (deepGaugeVec W N) A B = 2 * deepFrobInner (deepGaugeVec W N) Splus) :
    deepFrobInner Splus (-(1 / 2 : ℝ) • deepGaugeVec W M) = 0

theorem deepDelta_isotropic_sum_eq
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (j : Fin m) :
    (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        deepDelta W (stdMatUnit a b) (stdMatUnit a b) j) =
      frobInner (prefixProd W j.val (Nat.le_of_lt (Nat.lt_succ_of_lt j.isLt)))
          (prefixProd W j.val (Nat.le_of_lt (Nat.lt_succ_of_lt j.isLt))) •
        ((suffixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt))ᵀ *
          suffixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt)) -
      frobInner (suffixProd W (j.val + 1 + 1) (Nat.succ_lt_succ j.isLt))
          (suffixProd W (j.val + 1 + 1) (Nat.succ_lt_succ j.isLt)) •
        (prefixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt) *
          (prefixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt))ᵀ)

theorem l2_isotropic_sgd_exact_self_balancing
    {dims : ℕ → ℕ} {d : ℕ} (h0 : dims 0 = d) (h2 : dims 2 = d)
    (W : DeepWeights 2 dims ℝ) (η : ℝ) :
    (∑ a : Fin (dims 2), ∑ b : Fin (dims 0),
        (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) 0 - deepImbalance W 0)) =
      (-(η ^ 2 * (d : ℝ))) • deepImbalance W 0

theorem l3_balanced_isotropic_sgd_exact_formula
    {dims : ℕ → ℕ} {d : ℕ} (h0 : dims 0 = d)
    (W : DeepWeights 3 dims ℝ) (η : ℝ)
    (hC0 : deepImbalance W 0 = 0) (hC1 : deepImbalance W 1 = 0) :
    let G0 := W 0 * (W 0)ᵀ
    (∑ a : Fin (dims 3), ∑ b : Fin (dims 0),
        (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) 0 - deepImbalance W 0)) =
      (η ^ 2) • ((d : ℝ) • (G0 * G0) - Matrix.trace G0 • G0)

theorem l3_balanced_isotropic_sgd_zero_iff_scalar
    {dims : ℕ → ℕ} {d : ℕ} (hd : 0 < d) (h0 : dims 0 = d)
    (W : DeepWeights 3 dims ℝ) (η : ℝ) (hη : η ≠ 0)
    (hC0 : deepImbalance W 0 = 0) (hC1 : deepImbalance W 1 = 0)
    (hG : IsUnit (W 0 * (W 0)ᵀ)) :
    (∑ a : Fin (dims 3), ∑ b : Fin (dims 0),
        (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) 0 - deepImbalance W 0)) = 0 ↔
      W 0 * (W 0)ᵀ = (Matrix.trace (W 0 * (W 0)ᵀ) / (d : ℝ)) • 1

theorem l2_balanced_closure_paradox_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W : DeepWeights 2 dims ℝ := ![D, D]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    let Ms : GaugeTuple 1 dims ℝ := ![Matrix.of ![![0, 1], ![1, 0]]]
    deepImbalance W 0 = 0 ∧
    deepDelta W A A 0 = Matrix.of ![![4, -2], ![-2, -1]] ∧
    deepNTK2Deriv W (deepGaugeVec W Ms) A A = -8 ∧
    (∀ M : GaugeTuple 1 dims ℝ,
      deepDImbalance W (deepGaugeVec W M) 0 = 0 →
      deepNTK2Deriv W (deepGaugeVec W M) A A = 0)

theorem l2_unbalanced_holonomy_ntk_shift_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : DeepWeights 2 dims ℝ := ![D, I2]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]
    let M : GaugeTuple 1 dims ℝ := ![Matrix.of ![![0, -3 / 2], ![3 / 5, 0]]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 2], ![1 / 5, 0]]
    deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q ∧
    deepNTK2Deriv W (deepGaugeVec W M) U V = 9 / 10 ∧
    deepNTK2Deriv W (deepGaugeVec W M) A A = 18 / 5 ∧
    deepNTK2Deriv W (deepGaugeVec W M) B B = -9 / 5

theorem l3_unbalanced_self_ntk_holonomy_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : DeepWeights 3 dims ℝ := ![D, I2, I2]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]
    let M : GaugeTuple 2 dims ℝ :=
      ![Matrix.of ![![0, -4], ![4 / 3, 0]], Matrix.of ![![0, -5], ![11 / 3, 0]]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![2 / 3, 0]]
    deepImbalance W 0 = Matrix.of ![![3, 0], ![0, 0]] ∧
    deepImbalance W 1 = 0 ∧
    deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q ∧
    deepNTK2Deriv W (deepGaugeVec W M) A A = 16 ∧
    deepNTK2Deriv W (deepGaugeVec W M) B B = -16

theorem l3_balanced_iso_sgd_breaks_balance_witness (η : ℝ) :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W : DeepWeights 3 dims ℝ := ![D, D, D]
    deepImbalance W 0 = 0 ∧
    deepImbalance W 1 = 0 ∧
    (∑ a : Fin 2, ∑ b : Fin 2,
      (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) 0 - deepImbalance W 0)) =
      (η ^ 2) • Matrix.of ![![12, 0], ![0, -3]] ∧
    (∑ a : Fin 2, ∑ b : Fin 2,
      (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) 1 - deepImbalance W 1)) =
      (η ^ 2) • Matrix.of ![![-12, 0], ![0, 3]]

```

### `E11` — E11: Universal `L`-Layer Balanced Isotropic SGD U-Shaped Norm Profile & `L = 2` Geometric Self-Balancing
*File*: `TheoryLab/NNSubRiemannian/E11DeepIsotropicProfile.lean` (879 lines | 18 theorems, 2 lemmas, 0 defs)

```lean
theorem trace_mul_pow_eq_trace_comm {p q : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin p) (Fin q) R) (B : Matrix (Fin q) (Fin p) R)
    (r : ℕ) (hr : 1 ≤ r) :
    Matrix.trace ((A * B) ^ r) = Matrix.trace ((B * A) ^ r)

theorem balanced_gram_trace_pow_eq_right
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R)
    (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ (k : ℕ) (hk : k < m + 1),
      Matrix.trace ((W ⟨k, hk⟩ * (W ⟨k, hk⟩)ᵀ) ^ r) =
        Matrix.trace (((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) ^ r)
  | 0, hk => by
      exact trace_mul_pow_eq_trace_comm (W ⟨0, hk⟩) (W ⟨0, hk⟩)ᵀ r hr
  | k + 1, hk => by
      have hkm : k < m

theorem balanced_gram_trace_pow_eq
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R)
    (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k₁ k₂ : Fin (m + 1)) (r : ℕ) (hr : 1 ≤ r) :
    Matrix.trace ((W k₁ * (W k₁)ᵀ) ^ r) = Matrix.trace ((W k₂ * (W k₂)ᵀ) ^ r)

theorem deepDelta_isotropic_balanced_exact
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (hbal : ∀ i : Fin m, deepImbalance W i = 0)
    (j : Fin m) :
    let Gj := W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ
    let α := if j.val = 0 then (dims 0 : ℝ) else Matrix.trace (Gj ^ j.val)
    let β := if j.val + 1 = m then (dims (m + 1) : ℝ) else Matrix.trace (Gj ^ (m - 1 - j.val))
    (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        deepDelta W (stdMatUnit a b) (stdMatUnit a b) j) =
      α • (Gj ^ (m - j.val)) - β • (Gj ^ (j.val + 1))

theorem even_depth_middle_iso_sgd_eq_zero
    {k : ℕ} (hk : 1 ≤ k) {dims : ℕ → ℕ}
    (W : DeepWeights (2 * k + 2) dims ℝ)
    (hbal : ∀ i : Fin (2 * k + 1), deepImbalance W i = 0)
    (η : ℝ) :
    let jmid : Fin (2 * k + 1) := ⟨k, by omega⟩
    (∑ a : Fin (dims (2 * k + 2)), ∑ b : Fin (dims 0),
        (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) jmid -
          deepImbalance W jmid)) = 0

theorem power_sum_gap_nonneg {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (p q : ℕ) (hpq : p < q) :
    0 ≤ (∑ i : Fin d, x i ^ p) * (∑ k : Fin d, x k ^ (q + 1)) -
        (∑ i : Fin d, x i ^ (p + 1)) * (∑ k : Fin d, x k ^ q)

theorem power_sum_gap_pos {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (p q : ℕ) (hpq : p < q)
    (hdist : ∃ i k : Fin d, x i ≠ x k ∧ (p = 0 ∨ (0 < x i ∧ 0 < x k))) :
    0 < (∑ i : Fin d, x i ^ p) * (∑ k : Fin d, x k ^ (q + 1)) -
        (∑ i : Fin d, x i ^ (p + 1)) * (∑ k : Fin d, x k ^ q)

theorem deep_iso_sgd_trace_formula
    {m d : ℕ} {dims : ℕ → ℕ} (h0 : dims 0 = d) (hL : dims (m + 1) = d)
    (W : DeepWeights (m + 1) dims ℝ)
    (hbal : ∀ i : Fin m, deepImbalance W i = 0)
    (lam : Fin d → ℝ)
    (hspec : ∀ r : ℕ,
      Matrix.trace (((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) ^ r) =
        ∑ i : Fin d, (lam i) ^ r)
    (j : Fin m) :
    Matrix.trace
      (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        deepDelta W (stdMatUnit a b) (stdMatUnit a b) j) =
      (∑ i : Fin d, (lam i) ^ j.val) * (∑ i : Fin d, (lam i) ^ (m - j.val)) -
        (∑ i : Fin d, (lam i) ^ (j.val + 1)) * (∑ i : Fin d, (lam i) ^ (m - 1 - j.val))

theorem deep_iso_sgd_trace_antisymm
    {m d : ℕ} {dims : ℕ → ℕ} (h0 : dims 0 = d) (hL : dims (m + 1) = d)
    (W : DeepWeights (m + 1) dims ℝ)
    (hbal : ∀ i : Fin m, deepImbalance W i = 0)
    (j : Fin m) :
    let j' : Fin m := ⟨m - 1 - j.val, by omega⟩
    Matrix.trace
      (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        deepDelta W (stdMatUnit a b) (stdMatUnit a b) j') =
    - Matrix.trace
      (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        deepDelta W (stdMatUnit a b) (stdMatUnit a b) j)

theorem deep_iso_sgd_u_shaped_trace_signs
    {m d : ℕ} {dims : ℕ → ℕ} (h0 : dims 0 = d) (hL : dims (m + 1) = d)
    (W : DeepWeights (m + 1) dims ℝ)
    (hbal : ∀ i : Fin m, deepImbalance W i = 0)
    (j : Fin m) :
    let trΔ := Matrix.trace
      (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        deepDelta W (stdMatUnit a b) (stdMatUnit a b) j)
    (2 * j.val < m - 1 → 0 ≤ trΔ) ∧
    (2 * j.val = m - 1 → trΔ = 0) ∧
    (m - 1 < 2 * j.val → trΔ ≤ 0)

theorem deep_iso_sgd_frob_sq_diff_eq_trace
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (η : ℝ) (j : Fin m) :
    (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        let W' := W + η • deepHorizStep W (stdMatUnit a b)
        ((frobInner (W' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
              (W' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) -
            frobInner (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
              (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) -
          (frobInner (W' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
              (W' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) -
            frobInner (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
              (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)))) =
      η ^ 2 * Matrix.trace
        (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
          deepDelta W (stdMatUnit a b) (stdMatUnit a b) j)

theorem deepImbalance_wd_horizStep_exact
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (η lam : ℝ) (j : Fin m) :
    deepImbalance ((1 - η * lam) • W + η • deepHorizStep W U) j =
      ((1 - η * lam) ^ 2) • deepImbalance W j + (η ^ 2) • deepDelta W U U j

theorem l2_isotropic_sgd_wd_step_sum
    {dims : ℕ → ℕ} {d : ℕ} (h0 : dims 0 = d) (h2 : dims 2 = d)
    (W : DeepWeights 2 dims ℝ) (η lam : ℝ) :
    (∑ a : Fin (dims 2), ∑ b : Fin (dims 0),
        deepImbalance ((1 - η * lam) • W + η • deepHorizStep W (stdMatUnit a b)) 0) =
      ((d : ℝ) ^ 2 * (1 - η * lam) ^ 2 - η ^ 2 * (d : ℝ)) • deepImbalance W 0

theorem l2_isotropic_sgd_wd_step_avg
    {dims : ℕ → ℕ} {d : ℕ} (hd : 0 < d) (h0 : dims 0 = d) (h2 : dims 2 = d)
    (W : DeepWeights 2 dims ℝ) (η lam : ℝ) :
    ((d : ℝ) ^ 2)⁻¹ •
      (∑ a : Fin (dims 2), ∑ b : Fin (dims 0),
        deepImbalance ((1 - η * lam) • W + η • deepHorizStep W (stdMatUnit a b)) 0) =
      ((1 - η * lam) ^ 2 - η ^ 2 / (d : ℝ)) • deepImbalance W 0

theorem geometric_imbalance_tendsto_zero {p : ℕ}
    (C : ℕ → Matrix (Fin p) (Fin p) ℝ) (ρ : ℝ) (hρ : |ρ| < 1)
    (hrec : ∀ n : ℕ, C (n + 1) = ρ • C n) :
    (∀ n : ℕ, C n = (ρ ^ n) • C 0) ∧
    (∀ i j : Fin p, Filter.Tendsto (fun n => C n i j) Filter.atTop (nhds 0))

theorem l2_unbalanced_iso_sgd_period2_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let W : DeepWeights 2 dims ℝ := ![Matrix.of ![![2, 0], ![0, 1]], 1]
    let C0 := deepImbalance W 0
    let avgNext := fun (M : Matrix (Fin 2) (Fin 2) ℝ) => ((1 - (2 : ℝ) * 0) ^ 2 - (2 : ℝ) ^ 2 / 2) • M
    C0 = Matrix.of ![![3, 0], ![0, 0]] ∧
    ((2 : ℝ) ^ 2)⁻¹ •
      (∑ a : Fin 2, ∑ b : Fin 2,
        deepImbalance ((1 - (2 : ℝ) * 0) • W + (2 : ℝ) • deepHorizStep W (stdMatUnit a b)) 0) =
      -C0 ∧
    (∀ k : ℕ, avgNext^[2 * k] C0 = C0 ∧ avgNext^[2 * k + 1] C0 = -C0)

theorem l4_balanced_u_shaped_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W : DeepWeights 4 dims ℝ := ![D, D, D, D]
    (∀ i : Fin 3, deepImbalance W i = 0) ∧
    (∑ a : Fin 2, ∑ b : Fin 2, deepDelta W (stdMatUnit a b) (stdMatUnit a b) 0) =
      Matrix.of ![![60, 0], ![0, -15]] ∧
    (∑ a : Fin 2, ∑ b : Fin 2, deepDelta W (stdMatUnit a b) (stdMatUnit a b) 1) = 0 ∧
    (∑ a : Fin 2, ∑ b : Fin 2, deepDelta W (stdMatUnit a b) (stdMatUnit a b) 2) =
      Matrix.of ![![-60, 0], ![0, 15]]

theorem l5_balanced_u_shaped_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W : DeepWeights 5 dims ℝ := ![D, D, D, D, D]
    let tr (j : Fin 4) := Matrix.trace
      (∑ a : Fin 2, ∑ b : Fin 2, deepDelta W (stdMatUnit a b) (stdMatUnit a b) j)
    (∀ i : Fin 4, deepImbalance W i = 0) ∧
    tr 0 = 189 ∧ tr 1 = 36 ∧ tr 2 = -36 ∧ tr 3 = -189

```

### `E12` — E12: Factorization Mirror-Descent Trichotomy — Diagonal KL / Arcsinh / Tsallis vs. `SPD(2)` Bures-Wasserstein Obstruction
*File*: `TheoryLab/NNSubRiemannian/E12FactorizationMirrorTrichotomy.lean` (1042 lines | 18 theorems, 14 lemmas, 15 defs)

```lean
theorem separable_potential_hessian_eq {d : ℕ}
    (φ φ' φ'' : Fin d → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (hφ : ∀ i : Fin d, ∀ᶠ x in nhds (z i), HasDerivAt (φ i) (φ' i x) x)
    (hφ' : ∀ i : Fin d, HasDerivAt (φ' i) (φ'' i (z i)) (z i))
    (i j : Fin d) :
    inner ℝ (stdE j)
        (fderiv ℝ (gradient (fun y : EuclideanSpace ℝ (Fin d) => ∑ k : Fin d, φ k (y k))) z
          (stdE i)) =
      if i = j then φ'' i (z i) else 0

theorem klPotential_hessian_and_codazzi {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (hz : ∀ i : Fin d, 0 < z i) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ k : Fin d, klScalar (y k)
    let g : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ :=
      fun y i j => inner ℝ (stdE j) (fderiv ℝ (gradient ψ) y (stdE i))
    ContDiffAt ℝ 3 ψ z ∧
    (∀ i j : Fin d, g z i j = if i = j then (2 * z i)⁻¹ else 0) ∧
    (∀ a b c : Fin d,
      fderiv ℝ (fun y => g y a b) z (stdE c) = fderiv ℝ (fun y => g y a c) z (stdE b))

theorem arcsinhPotential_hessian_and_codazzi {d : ℕ}
    (c : Fin d → ℝ) (hc : ∀ i : Fin d, 0 < c i) (z : EuclideanSpace ℝ (Fin d)) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ k : Fin d, arcsinhScalar (c k) (y k)
    let g : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ :=
      fun y i j => inner ℝ (stdE j) (fderiv ℝ (gradient ψ) y (stdE i))
    ContDiffAt ℝ 3 ψ z ∧
    (∀ i j : Fin d, g z i j = if i = j then (Real.sqrt (4 * z i ^ 2 + c i ^ 2))⁻¹ else 0) ∧
    (∀ a b c' : Fin d,
      fderiv ℝ (fun y => g y a b) z (stdE c') = fderiv ℝ (fun y => g y a c') z (stdE b))

theorem tsallisPotential_hessian_and_codazzi {d L : ℕ} (hL : 3 ≤ L)
    (z : EuclideanSpace ℝ (Fin d)) (hz : ∀ i : Fin d, 0 < z i) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ k : Fin d, tsallisScalar L (y k)
    let g : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ :=
      fun y i j => inner ℝ (stdE j) (fderiv ℝ (gradient ψ) y (stdE i))
    ContDiffAt ℝ 3 ψ z ∧
    (∀ i j : Fin d, g z i j = if i = j then ((L : ℝ) * z i ^ (2 - 2 / (L : ℝ)))⁻¹ else 0) ∧
    (∀ a b c : Fin d,
      fderiv ℝ (fun y => g y a b) z (stdE c) = fderiv ℝ (fun y => g y a c) z (stdE b))

theorem diag2Field_eq_horizField {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin (d + d))) :
    horizField (diag2Net (d := d)) a θ = diag2Field a θ

theorem diag2_ntk2_eq {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + d)))
    (a b : EuclideanSpace ℝ (Fin d)) :
    ntk2 (diag2Net (d

theorem diag2_lieBracket_eq_zero {d : ℕ}
    (a b : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin (d + d))) :
    lieBracket (horizField (diag2Net (d := d)) a) (horizField (diag2Net (d := d)) b) θ = 0

theorem diag_mirror_descent_odes
    {u v a p r : ℝ → ℝ} {t : ℝ} :
    (HasDerivAt u (v t * a t) t → HasDerivAt v (u t * a t) t →
      HasDerivAt (fun s => u s ^ 2 - v s ^ 2) 0 t) ∧
    (HasDerivAt u (v t * a t) t → HasDerivAt v (u t * a t) t →
      0 < u t * v t → u t ^ 2 = v t ^ 2 →
      HasDerivAt (fun s => klScalar' (u s * v s)) (a t) t) ∧
    (∀ c : ℝ, 0 < c → HasDerivAt u (v t * a t) t → HasDerivAt v (u t * a t) t →
      (u t ^ 2 - v t ^ 2) ^ 2 = c ^ 2 →
      HasDerivAt (fun s => arcsinhScalar' c (u s * v s)) (a t) t) ∧
    (∀ L : ℕ, 3 ≤ L → 0 < r t → HasDerivAt p ((L : ℝ) * r t ^ (2 * L - 2) * a t) t →
      p t = r t ^ L →
      HasDerivAt (fun s => tsallisScalar' L (p s)) (a t) t)

theorem sym2Mat_frobInner (u v : EuclideanSpace ℝ (Fin 3)) :
    frobInner (sym2Mat u) (sym2Mat v) = inner ℝ u v

theorem bwK_eq_bures_wasserstein (z u v : EuclideanSpace ℝ (Fin 3)) :
    dotProduct u ((bwK z).mulVec v) =
      frobInner (sym2Mat u) (sym2Mat z * sym2Mat v + sym2Mat v * sym2Mat z)

theorem bwK_eq_deepNTK2_balanced
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : Sᵀ = S)
    (z u v : EuclideanSpace ℝ (Fin 3)) (hP : S * S = sym2Mat z) :
    let dims : ℕ → ℕ := fun _ => 2
    let W : DeepWeights 2 dims ℝ := ![S, S]
    (∀ j : Fin 1, deepImbalance W j = 0) ∧
    deepNTK2 W (sym2Mat u) (sym2Mat v) = dotProduct u ((bwK z).mulVec v)

theorem bwG_mul_bwK_eq_one {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    bwG z * bwK z = 1

theorem bwK_mul_bwG_eq_one {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    bwK z * bwG z = 1

theorem bwG_codazzi_diag_exact {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    fderiv ℝ (fun z => bwG z 2 0) y (stdE 2) - fderiv ℝ (fun z => bwG z 2 2) y (stdE 0) =
      (a - b) / (2 * a * (a + b) ^ 2)

theorem bwG_codazzi_scalar_all_zero {a : ℝ} (ha : 0 < a) (i j k : Fin 3) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, a, 0]
    fderiv ℝ (fun z => bwG z i j) y (stdE k) = fderiv ℝ (fun z => bwG z i k) y (stdE j)

theorem bures_wasserstein_no_local_hessian_potential {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffAt ℝ 3 ψ y ∧
        ∀ᶠ z in nhds y, ∀ i j : Fin 3,
          bwG z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))

theorem bures_wasserstein_horizProj_lieBracket_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Φ : E → EuclideanSpace ℝ (Fin 3)} {θ : E}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hθ : Φ θ = WithLp.toLp 2 ![a, b, 0])
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin 3,
      ntk2 Φ x (stdE r) (stdE s) = bwK (Φ x) r s) :
    ¬ ∀ j k : Fin 3,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0

theorem factorization_mirror_trichotomy_witness :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 0]
    let yI : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    (fderiv ℝ (fun z => bwG z 2 0) y (stdE 2) -
      fderiv ℝ (fun z => bwG z 2 2) y (stdE 0) = (1 : ℝ) / 36) ∧
    (∀ i j k : Fin 3,
      fderiv ℝ (fun z => bwG z i j) yI (stdE k) =
        fderiv ℝ (fun z => bwG z i k) yI (stdE j)) ∧
    klScalar'' 2 = (1 : ℝ) / 4 ∧
    klScalar'' 1 = (1 : ℝ) / 2 ∧
    arcsinhScalar'' 1 2 = (Real.sqrt 17)⁻¹ ∧
    tsallisScalar'' 3 2 = ((3 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ))⁻¹

```

### `E13` — E13: All-Depth `L ≥ 2` `SPD(2)` No-Mirror-Descent Theorem (Exact Codazzi Obstruction Formula)
*File*: `TheoryLab/NNSubRiemannian/E13DeepBuresCodazzi.lean` (1018 lines | 14 theorems, 2 lemmas, 3 defs)

```lean
theorem deepSymNTK_eq_deepNTK2 (m : ℕ) (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : Sᵀ = S)
    (U V : Matrix (Fin 2) (Fin 2) ℝ) :
    let dims : ℕ → ℕ := fun _ => 2
    let W : DeepWeights (m + 1) dims ℝ := fun _ => S
    (∀ j : Fin m, deepImbalance W j = 0) ∧
    deepNTK2 W U V = deepSymNTK m S U V

theorem deepSymNTK_conj_orth (m : ℕ) {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hRtR : Rᵀ * R = 1) (S U V : Matrix (Fin 2) (Fin 2) ℝ) :
    deepSymNTK m (R * S * Rᵀ) (R * U * Rᵀ) (R * V * Rᵀ) = deepSymNTK m S U V

theorem deepSymNTK_diag_eq (m : ℕ) (g h : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![g, 0], ![0, h]]
    deepSymNTK m S (sym2Mat u) (sym2Mat v) =
      ((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * u 0 * v 0 +
      ((m + 1 : ℕ) : ℝ) * h ^ (2 * m) * u 1 * v 1 +
      deepK22 m g h * u 2 * v 2

theorem deep_k22_geom_mul (m : ℕ) (g h : ℝ) :
    (g ^ 2 - h ^ 2) * deepK22 m g h = g ^ (2 * (m + 1)) - h ^ (2 * (m + 1))

theorem deep_diag_diff_factor (m : ℕ) (g h : ℝ) :
    ((m + 1 : ℕ) : ℝ) * g ^ (2 * m) - deepK22 m g h = (g ^ 2 - h ^ 2) * deepT m g h

theorem hasDerivAt_deepK22_g (m : ℕ) (g h : ℝ) :
    HasDerivAt (fun x : ℝ => deepK22 m x h) (2 * g * deepT m g h) g

theorem deep_dK02_e2 (m : ℕ) {g h : ℝ} (hne : g ^ (m + 1) ≠ h ^ (m + 1))
    {K : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hK_diff : DifferentiableAt ℝ (fun z => K z 0 2) (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]))
    (hK_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ z : EuclideanSpace ℝ (Fin 3),
      Sᵀ = S → S ^ (m + 1) = sym2Mat z →
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        dotProduct u ((K z).mulVec v) = deepSymNTK m S (sym2Mat u) (sym2Mat v)) :
    fderiv ℝ (fun z => K z 0 2) (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) (stdE 2) =
      (((m + 1 : ℕ) : ℝ) * g ^ (2 * m) - deepK22 m g h) / (g ^ (m + 1) - h ^ (m + 1))

theorem deep_dK22_e0 (m : ℕ) {g h : ℝ} (hg : 0 < g)
    {K : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hK_diff : DifferentiableAt ℝ (fun z => K z 2 2) (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]))
    (hK_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ z : EuclideanSpace ℝ (Fin 3),
      Sᵀ = S → S ^ (m + 1) = sym2Mat z →
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        dotProduct u ((K z).mulVec v) = deepSymNTK m S (sym2Mat u) (sym2Mat v)) :
    fderiv ℝ (fun z => K z 2 2) (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) (stdE 0) =
      2 * deepT m g h / (((m + 1 : ℕ) : ℝ) * g ^ (m - 1))

theorem deep_codazzi_diag_exact (m : ℕ) {g h : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hne : g ^ (m + 1) ≠ h ^ (m + 1))
    {K gMet : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hK_diff : ∀ r s, DifferentiableAt ℝ (fun z => K z r s)
      (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]))
    (hg_diff : ∀ r s, DifferentiableAt ℝ (fun z => gMet z r s)
      (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]))
    (hgK : ∀ᶠ z in nhds (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]), gMet z * K z = 1)
    (hKg : K (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) *
      gMet (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) = 1)
    (hK_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ z : EuclideanSpace ℝ (Fin 3),
      Sᵀ = S → S ^ (m + 1) = sym2Mat z →
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        dotProduct u ((K z).mulVec v) = deepSymNTK m S (sym2Mat u) (sym2Mat v)) :
    let a := g ^ (m + 1)
    let b := h ^ (m + 1)
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    fderiv ℝ (fun z => gMet z 2 0) y (stdE 2) - fderiv ℝ (fun z => gMet z 2 2) y (stdE 0) =
      (a - b) * deepT m g h / (((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * (deepK22 m g h) ^ 2)

theorem deep_codazzi_diag_sign_and_nonzero {m : ℕ} (hm : 1 ≤ m) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h) :
    let a := g ^ (m + 1)
    let b := h ^ (m + 1)
    let obs := (a - b) * deepT m g h / (((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * (deepK22 m g h) ^ 2)
    obs ≠ 0 ∧ (h < g → 0 < obs) ∧ (g < h → obs < 0)

theorem deep_no_local_hessian_potential {m : ℕ} (hm : 1 ≤ m) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h)
    {K gMet : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hK_diff : ∀ r s, DifferentiableAt ℝ (fun z => K z r s)
      (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]))
    (hg_diff : ∀ r s, DifferentiableAt ℝ (fun z => gMet z r s)
      (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]))
    (hgK : ∀ᶠ z in nhds (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]), gMet z * K z = 1)
    (hKg : K (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) *
      gMet (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) = 1)
    (hK_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ z : EuclideanSpace ℝ (Fin 3),
      Sᵀ = S → S ^ (m + 1) = sym2Mat z →
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        dotProduct u ((K z).mulVec v) = deepSymNTK m S (sym2Mat u) (sym2Mat v)) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffAt ℝ 3 ψ y ∧
        ∀ᶠ z in nhds y, ∀ i j : Fin 3,
          gMet z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))

theorem deep_horizProj_lieBracket_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h)
    {Φ : E → EuclideanSpace ℝ (Fin 3)} {θ : E}
    {K gMet : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hθ : Φ θ = WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0])
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin 3, ntk2 Φ x (stdE r) (stdE s) = K (Φ x) r s)
    (hK_diff : ∀ r s, DifferentiableAt ℝ (fun z => K z r s) (Φ θ))
    (hg_diff : ∀ r s, DifferentiableAt ℝ (fun z => gMet z r s) (Φ θ))
    (hgK : ∀ᶠ z in nhds (Φ θ), gMet z * K z = 1)
    (hKg : K (Φ θ) * gMet (Φ θ) = 1)
    (hK_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ z : EuclideanSpace ℝ (Fin 3),
      Sᵀ = S → S ^ (m + 1) = sym2Mat z →
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        dotProduct u ((K z).mulVec v) = deepSymNTK m S (sym2Mat u) (sym2Mat v)) :
    ¬ ∀ j k : Fin 3,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0

theorem deep_codazzi_l1_l2_l3_witness :
    let obs (m : ℕ) :=
      ((2 : ℝ) ^ (m + 1) - (1 : ℝ) ^ (m + 1)) * deepT m 2 1 /
        (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m) * (deepK22 m 2 1) ^ 2)
    obs 0 = 0 ∧ obs 1 = (3 : ℝ) / 200 ∧ obs 2 = (1 : ℝ) / 336

theorem e13_l2_matches_bw_nonvacuity {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ 2, h ^ 2, 0]
    fderiv ℝ (fun z => bwG z 2 0) y (stdE 2) - fderiv ℝ (fun z => bwG z 2 2) y (stdE 0) =
      (g ^ 2 - h ^ 2) / (2 * g ^ 2 * (g ^ 2 + h ^ 2) ^ 2)

```

### `E14` — E14: Canonical All-Depth `SPD(2)` `L`-th Root, Scalar-Point Codazzi Flatness & Unconditional No-Mirror-Descent
*File*: `TheoryLab/NNSubRiemannian/E14DeepSymRootAndScalar.lean` (1401 lines | 14 theorems, 11 lemmas, 12 defs)

```lean
theorem sym_psd_pow_inj {r : Type*} [Fintype r] [DecidableEq r]
    {A B : Matrix r r ℝ} {L : ℕ} (hL : 1 ≤ L)
    (hA : IsSymPSD A) (hB : IsSymPSD B) (hpow : A ^ L = B ^ L) :
    A = B

theorem sym_sq_eq_of_pow_eq {r : Type*} [Fintype r] [DecidableEq r]
    {A B : Matrix r r ℝ} {L : ℕ} (hL : 1 ≤ L)
    (hA : Aᵀ = A) (hB : Bᵀ = B) (hpow : A ^ L = B ^ L) :
    A * A = B * B

theorem deepSymNTK_eq_of_sym_pow_eq (m : ℕ) {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hS₁ : S₁ᵀ = S₁) (hS₂ : S₂ᵀ = S₂) (hpow : S₁ ^ (m + 1) = S₂ ^ (m + 1))
    (U V : Matrix (Fin 2) (Fin 2) ℝ) :
    deepSymNTK m S₁ U V = deepSymNTK m S₂ U V

theorem exists_unique_spd_sym2PowMap (m : ℕ) {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    ∃! w : EuclideanSpace ℝ (Fin 3), isSPD2 w ∧ sym2PowMap m w = z

theorem deepBalancedK_eq_deepSymNTK (m : ℕ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) (hS : Sᵀ = S) (hP : S ^ (m + 1) = sym2Mat z)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    dotProduct u ((deepBalancedK m z).mulVec v) = deepSymNTK m S (sym2Mat u) (sym2Mat v)

theorem hasStrictFDerivAt_sym2PowMap_diag (m : ℕ) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    let w₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g, h, 0]
    let d₀ : ℝ := ((m + 1 : ℕ) : ℝ) * g ^ m
    let d₁ : ℝ := ((m + 1 : ℕ) : ℝ) * h ^ m
    let d₂ : ℝ := deepDiagDeriv2 m g h
    HasStrictFDerivAt (sym2PowMap m)
      (diagCLE d₀ d₁ d₂
        (ne_of_gt (mul_pos (by positivity) (pow_pos hg m)))
        (ne_of_gt (mul_pos (by positivity) (pow_pos hh m)))
        (ne_of_gt (deepDiagDeriv2_pos m hg hh))).toContinuousLinearMap w₀

theorem deep_spd2_dK_scalar (m : ℕ) {g : ℝ} (hg : 0 < g) (a b c : Fin 3) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), g ^ (m + 1), 0]
    fderiv ℝ (fun z => deepBalancedK m z a b) y (stdE c) =
      (m : ℝ) * g ^ (m - 1) *
        frobInner (sym2Mat (stdE a))
          (sym2Mat (stdE c) * sym2Mat (stdE b) + sym2Mat (stdE b) * sym2Mat (stdE c))

theorem deep_spd2_dg_scalar (m : ℕ) {g : ℝ} (hg : 0 < g) (a b c : Fin 3) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), g ^ (m + 1), 0]
    let c0 : ℝ := ((m + 1 : ℕ) : ℝ) * g ^ (2 * m)
    fderiv ℝ (fun z => deepBalancedG m z a b) y (stdE c) =
      -(c0⁻¹ ^ 2 * ((m : ℝ) * g ^ (m - 1) *
        frobInner (sym2Mat (stdE a))
          (sym2Mat (stdE c) * sym2Mat (stdE b) + sym2Mat (stdE b) * sym2Mat (stdE c))))

theorem deep_spd2_scalar_codazzi_all_zero (m : ℕ) {g : ℝ} (hg : 0 < g) (a b c : Fin 3) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), g ^ (m + 1), 0]
    fderiv ℝ (fun z => deepBalancedG m z a b) y (stdE c) =
      fderiv ℝ (fun z => deepBalancedG m z a c) y (stdE b)

theorem deep_spd2_codazzi_diag_exact (m : ℕ) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h) :
    let a := g ^ (m + 1)
    let b := h ^ (m + 1)
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    fderiv ℝ (fun z => deepBalancedG m z 2 0) y (stdE 2) -
      fderiv ℝ (fun z => deepBalancedG m z 2 2) y (stdE 0) =
      (a - b) * deepT m g h / (((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * (deepK22 m g h) ^ 2)

theorem deep_spd2_codazzi_diag_nonzero_and_sign {m : ℕ} (hm : 1 ≤ m) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
    let obs := fderiv ℝ (fun z => deepBalancedG m z 2 0) y (stdE 2) -
      fderiv ℝ (fun z => deepBalancedG m z 2 2) y (stdE 0)
    obs ≠ 0 ∧ (h < g → 0 < obs) ∧ (g < h → obs < 0)

theorem deep_spd2_no_local_hessian_potential {m : ℕ} (hm : 1 ≤ m) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffAt ℝ 3 ψ y ∧
        ∀ᶠ z in nhds y, ∀ i j : Fin 3,
          deepBalancedG m z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))

theorem deep_spd2_horizProj_lieBracket_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h)
    {Φ : E → EuclideanSpace ℝ (Fin 3)} {θ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hθ : Φ θ = WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0])
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin 3,
      ntk2 Φ x (stdE r) (stdE s) = deepBalancedK m (Φ x) r s) :
    ¬ ∀ j k : Fin 3,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0

theorem deep_spd2_codazzi_witness :
    let y1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 0]
    let y2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 1, 0]
    let y3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![8, 1, 0]
    let yI3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![8, 8, 0]
    (fderiv ℝ (fun z => deepBalancedG 0 z 2 0) y1 (stdE 2) -
      fderiv ℝ (fun z => deepBalancedG 0 z 2 2) y1 (stdE 0) = 0) ∧
    (fderiv ℝ (fun z => deepBalancedG 1 z 2 0) y2 (stdE 2) -
      fderiv ℝ (fun z => deepBalancedG 1 z 2 2) y2 (stdE 0) = (3 : ℝ) / 200) ∧
    (fderiv ℝ (fun z => deepBalancedG 2 z 2 0) y3 (stdE 2) -
      fderiv ℝ (fun z => deepBalancedG 2 z 2 2) y3 (stdE 0) = (1 : ℝ) / 336) ∧
    (∀ a b c : Fin 3,
      fderiv ℝ (fun z => deepBalancedG 2 z a b) yI3 (stdE c) =
        fderiv ℝ (fun z => deepBalancedG 2 z a c) yI3 (stdE b))

```

### `E15` — E15: Universal All-Depth `L ≥ 2`, All-Dimension `SPD(n)` (`n ≥ 2`) No-Mirror-Descent Theorem
*File*: `TheoryLab/NNSubRiemannian/E15UniversalSpdNoMirror.lean` (1861 lines | 11 theorems, 17 lemmas, 14 defs)

```lean
theorem deepBalancedK_conj_orth (m : ℕ) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    deepBalancedK m (conjSym2CLM Q z) =
      orthRep2 Q * deepBalancedK m z * (orthRep2 Q)ᵀ

theorem deepBalancedG_conj_orth (m : ℕ) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z)
    (hKg : deepBalancedK m z * deepBalancedG m z = 1)
    (hgK' : deepBalancedG m (conjSym2CLM Q z) * deepBalancedK m (conjSym2CLM Q z) = 1) :
    deepBalancedG m (conjSym2CLM Q z) =
      orthRep2 Q * deepBalancedG m z * (orthRep2 Q)ᵀ

theorem deepBalancedK_regular_on_spd2 (m : ℕ) {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    (∀ r s : Fin 3, DifferentiableAt ℝ (fun u => deepBalancedK m u r s) z) ∧
    (∀ r s : Fin 3, DifferentiableAt ℝ (fun u => deepBalancedG m u r s) z) ∧
    (∀ᶠ u in nhds z, deepBalancedG m u * deepBalancedK m u = 1) ∧
    (deepBalancedK m z * deepBalancedG m z = 1)

theorem deep_spd2_codazzi_flat_iff_scalar {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    (∀ a b c : Fin 3,
      fderiv ℝ (fun x => deepBalancedG m x a b) z (stdE c) =
        fderiv ℝ (fun x => deepBalancedG m x a c) z (stdE b)) ↔
    ∃ c : ℝ, 0 < c ∧ sym2Mat z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem deep_spd2_all_nonscalar_no_local_hessian {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z)
    (hns : ¬ ∃ c : ℝ, 0 < c ∧ sym2Mat z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffAt ℝ 3 ψ z ∧
        ∀ᶠ x in nhds z, ∀ i j : Fin 3,
          deepBalancedG m x i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) x (stdE i))

theorem deep_spd2_nowhere_hessian_potential {m : ℕ} (hm : 1 ≤ m)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_spd : U ⊆ {z | isSPD2 z}) :
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffOn ℝ 3 ψ U ∧
        ∀ z ∈ U, ∀ i j : Fin 3,
          deepBalancedG m z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))

theorem deep_spd2_all_nonscalar_horizProj_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z)
    (hns : ¬ ∃ c : ℝ, 0 < c ∧ sym2Mat z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {Φ : E → EuclideanSpace ℝ (Fin 3)} {θ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ) (hθ : Φ θ = z)
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin 3,
      ntk2 Φ x (stdE r) (stdE s) = deepBalancedK m (Φ x) r s) :
    ¬ ∀ j k : Fin 3,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0

theorem symMatOfCoord_frobInnerN {n : ℕ} (u v : SymCoord n) :
    frobInnerN (symMatOfCoord u) (symMatOfCoord v) = inner ℝ u v

theorem deepSymNTKN_eq_deepNTK2 {n : ℕ} (m : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S)
    (U V : Matrix (Fin n) (Fin n) ℝ) :
    let dims : ℕ → ℕ := fun _ => n
    let W : DeepWeights (m + 1) dims ℝ := fun _ => S
    (∀ j : Fin m, deepImbalance W j = 0) ∧
    deepNTK2 W U V = deepSymNTKN m S U V

theorem deep_spdn_no_hessian_potential_on_open {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {U : Set (SymCoord n)} (hU_open : IsOpen U)
    {p₀ : SymCoord n} (hp₀_mem : p₀ ∈ U) (hp₀_spd : IsSymPDN (symMatOfCoord p₀)) :
    ¬ ∃ ψ : SymCoord n → ℝ,
        ContDiffOn ℝ 3 ψ U ∧
        ∀ p ∈ U, ∀ S : Matrix (Fin n) (Fin n) ℝ,
          Sᵀ = S → IsSymPDN S → S ^ (m + 1) = symMatOfCoord p →
          ∀ u v : SymCoord n,
            deepSymNTKN m S (symMatOfCoord (fderiv ℝ (gradient ψ) p u)) (symMatOfCoord v) =
              inner ℝ u v

theorem deep_spdn_l1_hessian_nonvacuity (n : ℕ) :
    let ψ : SymCoord n → ℝ := fun p => (2⁻¹ : ℝ) * inner ℝ p p
    ContDiffOn ℝ 3 ψ Set.univ ∧
    ∀ p ∈ Set.univ, ∀ S : Matrix (Fin n) (Fin n) ℝ,
      Sᵀ = S → IsSymPDN S → S ^ 1 = symMatOfCoord p →
      ∀ u v : SymCoord n,
        deepSymNTKN 0 S (symMatOfCoord (fderiv ℝ (gradient ψ) p u)) (symMatOfCoord v) =
          inner ℝ u v

```

### `E16` — E16: Scalar-Imbalance `L = 2` Matrix Arcsinh Phase Transition & Global `Sym(n)` Nowhere-Mirror-Descent
*File*: `TheoryLab/NNSubRiemannian/E16MatrixArcsinh.lean` (2364 lines | 17 theorems, 20 lemmas, 7 defs)

```lean
theorem l2_scalar_imbalance_sq_identities {n : ℕ} (c : ℝ)
    (W : DeepWeights 2 (fun _ => n) ℝ)
    (hC : deepImbalance W 0 = c • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hP : (W 1 * W 0)ᵀ = W 1 * W 0) :
    let G_L := W 1 * (W 1)ᵀ
    let G_R := (W 0)ᵀ * W 0
    let P := W 1 * W 0
    ((2 : ℝ) • G_L + c • 1) * ((2 : ℝ) • G_L + c • 1) = (4 : ℝ) • (P * P) + c ^ 2 • 1 ∧
    ((2 : ℝ) • G_R - c • 1) * ((2 : ℝ) • G_R - c • 1) = (4 : ℝ) • (P * P) + c ^ 2 • 1 ∧
    IsSymPSD ((2 : ℝ) • G_L + c • 1) ∧
    IsSymPSD ((2 : ℝ) • G_R - c • 1)

theorem unbal_l2_ntk_eq_arcsinhFormN {n : ℕ} (c : ℝ)
    (W : DeepWeights 2 (fun _ => n) ℝ)
    (hC : deepImbalance W 0 = c • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hP : (W 1 * W 0)ᵀ = W 1 * W 0)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM_psd : IsSymPSD M)
    (hM_sq : M * M = (4 : ℝ) • ((W 1 * W 0) * (W 1 * W 0)) + c ^ 2 • 1) :
    let G_L := W 1 * (W 1)ᵀ
    let G_R := (W 0)ᵀ * W 0
    (2 : ℝ) • G_L + c • 1 = M ∧
    (2 : ℝ) • G_R - c • 1 = M ∧
    ∀ U V : Matrix (Fin n) (Fin n) ℝ, deepNTK2 W U V = arcsinhFormN M U V

theorem unbal_l2_exists_factorization {n : ℕ} (c : ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ = P) :
    ∃ (W : DeepWeights 2 (fun _ => n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      W 1 * W 0 = P ∧
      deepImbalance W 0 = c • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      IsSymPSD M ∧
      M * M = (4 : ℝ) • (P * P) + c ^ 2 • 1 ∧
      ∀ U V : Matrix (Fin n) (Fin n) ℝ, deepNTK2 W U V = arcsinhFormN M U V

theorem deepSymRoot_differentiableAt_spd2 (m : ℕ) {y : EuclideanSpace ℝ (Fin 3)} (hy : isSPD2 y) :
    DifferentiableAt ℝ (deepSymRoot m) y

theorem arcsinhK_global_regular {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    (∀ r s : Fin 3, DifferentiableAt ℝ (fun u => arcsinhK c u r s) z) ∧
    (∀ r s : Fin 3, DifferentiableAt ℝ (fun u => arcsinhG c u r s) z) ∧
    (arcsinhG c z * arcsinhK c z = 1) ∧
    (arcsinhK c z * arcsinhG c z = 1) ∧
    (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < dotProduct v ((arcsinhK c z).mulVec v))

theorem arcsinhK_scalar_dg_and_dK {c : ℝ} (hc : 0 < c) (a : ℝ) (p q r : Fin 3) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, a, 0]
    let s : ℝ := arcsinhScale c a
    fderiv ℝ (fun z => arcsinhK c z p q) y (stdE r) =
      (2 * a / s) * frobInnerN (sym2Mat (stdE p))
        (sym2Mat (stdE r) * sym2Mat (stdE q) + sym2Mat (stdE q) * sym2Mat (stdE r)) ∧
    fderiv ℝ (fun z => arcsinhG c z p q) y (stdE r) =
      -(s⁻¹ ^ 2 * ((2 * a / s) * frobInnerN (sym2Mat (stdE p))
        (sym2Mat (stdE r) * sym2Mat (stdE q) + sym2Mat (stdE q) * sym2Mat (stdE r))))

theorem arcsinhG_scalar_codazzi_all_zero {c : ℝ} (hc : 0 < c) (a : ℝ) (p q r : Fin 3) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, a, 0]
    fderiv ℝ (fun z => arcsinhG c z p q) y (stdE r) =
      fderiv ℝ (fun z => arcsinhG c z p r) y (stdE q)

theorem arcsinhG_codazzi_diag_exact {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    fderiv ℝ (fun z => arcsinhG c z 2 0) y (stdE 2) -
      fderiv ℝ (fun z => arcsinhG c z 2 2) y (stdE 0) =
      4 * (a - b) / (arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2)

theorem arcsinhG_codazzi_flat_iff_scalar {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    (∀ p q r : Fin 3,
      fderiv ℝ (fun x => arcsinhG c x p q) z (stdE r) =
        fderiv ℝ (fun x => arcsinhG c x p r) z (stdE q)) ↔
    ∃ a : ℝ, sym2Mat z = a • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem arcsinh_codazzi_lazy_decay (a b : ℝ) :
    (∀ {c : ℝ}, 0 < c →
      |4 * (a - b) / (arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2)| ≤
        |a - b| / c ^ 3) ∧
    Filter.Tendsto
      (fun c : ℝ => 4 * (a - b) / (arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2))
      Filter.atTop (nhds 0)

theorem arcsinh_codazzi_rich_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto
      (fun c : ℝ => 4 * (a - b) / (arcsinhScale c a * (arcsinhScale c a + arcsinhScale c b) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((a - b) / (2 * a * (a + b) ^ 2)))

theorem arcsinh_codazzi_c3_witnesses :
    let y20 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    let y2m2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -2, 0]
    let y22 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 0]
    let y00 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    (fderiv ℝ (fun z => arcsinhG 3 z 2 0) y20 (stdE 2) -
      fderiv ℝ (fun z => arcsinhG 3 z 2 2) y20 (stdE 0) = (1 : ℝ) / 40) ∧
    (arcsinhK 3 y2m2 = (5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (fderiv ℝ (fun z => arcsinhG 3 z 2 0) y2m2 (stdE 2) -
      fderiv ℝ (fun z => arcsinhG 3 z 2 2) y2m2 (stdE 0) = (4 : ℝ) / 125) ∧
    (∀ p q r : Fin 3,
      fderiv ℝ (fun z => arcsinhG 3 z p q) y22 (stdE r) =
        fderiv ℝ (fun z => arcsinhG 3 z p r) y22 (stdE q)) ∧
    (∀ p q r : Fin 3,
      fderiv ℝ (fun z => arcsinhG 3 z p q) y00 (stdE r) =
        fderiv ℝ (fun z => arcsinhG 3 z p r) y00 (stdE q))

theorem arcsinh_all_nonscalar_no_local_hessian {c : ℝ} (hc : 0 < c)
    {z : EuclideanSpace ℝ (Fin 3)}
    (hns : ¬ ∃ a : ℝ, sym2Mat z = a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffAt ℝ 3 ψ z ∧
        ∀ᶠ x in nhds z, ∀ i j : Fin 3,
          arcsinhG c x i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) x (stdE i))

theorem arcsinh_sym2_nowhere_hessian_potential {c : ℝ} (hc : 0 < c)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffOn ℝ 3 ψ U ∧
        ∀ z ∈ U, ∀ i j : Fin 3,
          arcsinhG c z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i))

theorem arcsinh_all_nonscalar_horizProj_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {c : ℝ} (hc : 0 < c) {z : EuclideanSpace ℝ (Fin 3)}
    (hns : ¬ ∃ a : ℝ, sym2Mat z = a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {Φ : E → EuclideanSpace ℝ (Fin 3)} {θ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ) (hθ : Φ θ = z)
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin 3,
      ntk2 Φ x (stdE r) (stdE s) = arcsinhK c (Φ x) r s) :
    ¬ ∀ j k : Fin 3,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0

theorem arcsinh_symn_no_hessian_potential_on_open {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {U : Set (SymCoord n)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ ∃ ψ : SymCoord n → ℝ,
        ContDiffOn ℝ 3 ψ U ∧
        ∀ p ∈ U, ∀ M : Matrix (Fin n) (Fin n) ℝ,
          IsSymPSD M →
          M * M = (4 : ℝ) • (symMatOfCoord p * symMatOfCoord p) + c ^ 2 • 1 →
          ∀ u v : SymCoord n,
            arcsinhFormN M (symMatOfCoord (fderiv ℝ (gradient ψ) p u)) (symMatOfCoord v) =
              inner ℝ u v

theorem unbal_l2_symn_nowhere_mirror_descent {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ≠ 0)
    {U : Set (SymCoord n)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ ∃ ψ : SymCoord n → ℝ,
        ContDiffOn ℝ 3 ψ U ∧
        ∀ p ∈ U, ∀ W : DeepWeights 2 (fun _ => n) ℝ,
          W 1 * W 0 = symMatOfCoord p →
          deepImbalance W 0 = c • (1 : Matrix (Fin n) (Fin n) ℝ) →
          ∀ u v : SymCoord n,
            deepNTK2 W (symMatOfCoord (fderiv ℝ (gradient ψ) p u)) (symMatOfCoord v) =
              inner ℝ u v

```

### `E17` — E17: Diagonal `L = 2` Arcsinh Q-Potential Implicit Bias (`ℓ₂ ↔ ℓ₁` Phase Transition) & Exact Matrix-vs-Spectral Daleckii-Krein `tanh δ / δ` Gap
*File*: `TheoryLab/NNSubRiemannian/E17DiagonalQPotential.lean` (1384 lines | 16 theorems, 18 lemmas, 7 defs)

```lean
theorem qPot_bregman_nonneg_and_eq_zero_iff {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    0 ≤ qPot c y - qPot c x - qPot' c x * (y - x) ∧
    (qPot c y - qPot c x - qPot' c x * (y - x) = 0 ↔ y = x)

theorem qPot_strictConvex {c : ℝ} (hc : 0 < c) {x y t : ℝ}
    (hxy : x ≠ y) (ht0 : 0 < t) (ht1 : t < 1) :
    qPot c ((1 - t) * x + t * y) < (1 - t) * qPot c x + t * qPot c y

theorem bregman_kkt_unique_minimizer {m d : ℕ} {c : ℝ} (hc : 0 < c)
    (X : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)
    (p₀ pstar : Fin d → ℝ) (ν : Fin m → ℝ)
    (hfeas_star : X.mulVec pstar = y)
    (hkkt : ∀ i : Fin d, qPot' c (pstar i) - qPot' c (p₀ i) = (Xᵀ.mulVec ν) i)
    (p : Fin d → ℝ) (hfeas : X.mulVec p = y) :
    qBregman c p p₀ = qBregman c p pstar + qBregman c pstar p₀ ∧
    qBregman c pstar p₀ ≤ qBregman c p p₀ ∧
    (qBregman c p p₀ = qBregman c pstar p₀ ↔ p = pstar)

theorem diag2_flow_kkt_unique_minimizer {m d : ℕ} {c : ℝ}
    (X : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)
    (p : ℝ → Fin d → ℝ) (ν r : ℝ → Fin m → ℝ) (T : ℝ)
    (hc : 0 < c)
    (hν_deriv : ∀ t : ℝ, ∀ j : Fin m, HasDerivAt (fun s => ν s j) (r t j) t)
    (hflow : ∀ t : ℝ, ∀ i : Fin d,
      HasDerivAt (fun s => arcsinhScalar' c (p s i)) ((Xᵀ.mulVec (r t)) i) t)
    (hfeas_T : X.mulVec (p T) = y) :
    ∀ q : Fin d → ℝ, X.mulVec q = y →
      qBregman c (p T) (p 0) ≤ qBregman c q (p 0) ∧
      (qBregman c q (p 0) = qBregman c (p T) (p 0) ↔ q = p T)

theorem qPot_lazy_sandwich {c R x : ℝ} (hc : 0 < c) (hx : |x| ≤ R) :
    (c / arcsinhScale c R) * (x ^ 2 / 2) ≤ c * qPot c x ∧ c * qPot c x ≤ x ^ 2 / 2

theorem qPot_rich_bounds {c R x : ℝ} (hc : 0 < c) :
    (1 / 2 : ℝ) * |x| * Real.log c⁻¹ - 1 / 8 ≤ qPot c x ∧
    (c ≤ 1 → |x| ≤ R →
      qPot c x ≤ (1 / 2 : ℝ) * |x| * Real.log c⁻¹ + (1 / 2 : ℝ) * R * Real.log (4 * R + 1))

theorem qPotVec_min_lazy_tendsto {m d : ℕ}
    (X : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)
    (p2 : Fin d → ℝ) (hfeas2 : X.mulVec p2 = y)
    (hmin2 : ∀ p : Fin d → ℝ, X.mulVec p = y →
      (∑ i : Fin d, (p2 i) ^ 2) / 2 ≤ (∑ i : Fin d, (p i) ^ 2) / 2)
    (pstar : ℝ → Fin d → ℝ)
    (hfeas_s : ∀ {c : ℝ}, 0 < c → X.mulVec (pstar c) = y)
    (hmin_s : ∀ {c : ℝ}, 0 < c → ∀ p : Fin d → ℝ, X.mulVec p = y →
      qPotVec c (pstar c) ≤ qPotVec c p) :
    let M2 := (∑ i : Fin d, (p2 i) ^ 2) / 2
    Filter.Tendsto (fun c : ℝ => c * qPotVec c (pstar c)) Filter.atTop (nhds M2) ∧
    Filter.Tendsto (fun c : ℝ => (∑ i : Fin d, (pstar c i) ^ 2) / 2) Filter.atTop (nhds M2)

theorem qPotVec_uniform_lazy_and_rich {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (∀ {c : ℝ}, 0 < c → ∀ p : Fin d → ℝ, (∀ i : Fin d, |p i| ≤ R) →
      |c * qPotVec c p - (∑ i : Fin d, (p i) ^ 2) / 2| ≤
        (1 - c / arcsinhScale c R) * ((d : ℝ) * R ^ 2 / 2)) ∧
    (∀ {c : ℝ}, 0 < c → c < 1 → ∀ p : Fin d → ℝ, (∀ i : Fin d, |p i| ≤ R) →
      |(2 / Real.log c⁻¹) * qPotVec c p - (∑ i : Fin d, |p i|)| ≤
        (d : ℝ) * max (1 / 4 : ℝ) (R * Real.log (4 * R + 1)) / Real.log c⁻¹)

theorem qPotVec_min_rich_tendsto {m d : ℕ}
    (X : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)
    (p1 : Fin d → ℝ) (hfeas1 : X.mulVec p1 = y)
    (hmin1 : ∀ p : Fin d → ℝ, X.mulVec p = y →
      ∑ i : Fin d, |p1 i| ≤ ∑ i : Fin d, |p i|)
    (pstar : ℝ → Fin d → ℝ)
    (hfeas_s : ∀ {c : ℝ}, 0 < c → X.mulVec (pstar c) = y)
    (hmin_s : ∀ {c : ℝ}, 0 < c → ∀ p : Fin d → ℝ, X.mulVec p = y →
      qPotVec c (pstar c) ≤ qPotVec c p) :
    let M1 := ∑ i : Fin d, |p1 i|
    Filter.Tendsto (fun c : ℝ => (2 / Real.log c⁻¹) * qPotVec c (pstar c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds M1) ∧
    Filter.Tendsto (fun c : ℝ => ∑ i : Fin d, |pstar c i|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds M1)

theorem sparse_vs_dense_2d_phase_transition :
    ∃ pstar : ℝ → Fin 2 → ℝ,
      (∀ {c : ℝ}, 0 < c →
        pstar c 0 + 2 * pstar c 1 = 2 ∧
        0 < pstar c 0 ∧ 0 < pstar c 1 ∧
        2 * pstar c 1 / c = 2 * (2 * pstar c 0 / c) * Real.sqrt ((2 * pstar c 0 / c) ^ 2 + 1) ∧
        (∀ q : Fin 2 → ℝ, q 0 + 2 * q 1 = 2 →
          qPotVec c (pstar c) ≤ qPotVec c q ∧
          (qPotVec c q = qPotVec c (pstar c) ↔ q = pstar c)) ∧
        pstar c 0 ≤ Real.sqrt (c / 4)) ∧
      Filter.Tendsto (fun c : ℝ => pstar c 0) Filter.atTop (nhds ((2 : ℝ) / 5)) ∧
      Filter.Tendsto (fun c : ℝ => pstar c 1) Filter.atTop (nhds ((4 : ℝ) / 5)) ∧
      Filter.Tendsto (fun c : ℝ => pstar c 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun c : ℝ => pstar c 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)

theorem tanh_div_bounds {δ : ℝ} (hδ : δ ≠ 0) :
    (Real.cosh δ)⁻¹ ≤ Real.tanh δ / δ ∧ Real.tanh δ / δ < 1 ∧ 0 < Real.tanh δ / δ

theorem arcsinhG_rot_eq_tanh_div_mul_dk {c a b : ℝ} (hc : 0 < c) (hab : a ≠ b) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    let δ : ℝ := (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    δ ≠ 0 ∧ arcsinhG c y 2 2 = (Real.tanh δ / δ) * dkRatio c a b

theorem arcsinhG_rot_strictly_softer_than_dk {c a b : ℝ} (hc : 0 < c) (hab : a ≠ b) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    0 < arcsinhG c y 2 2 ∧ arcsinhG c y 2 2 < dkRatio c a b

theorem arcsinhG_rot_ratio_lazy_tendsto_one {a b : ℝ} (hab : a ≠ b) :
    let δ : ℝ → ℝ := fun c => (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    Filter.Tendsto (fun c : ℝ => Real.tanh (δ c) / δ c) Filter.atTop (nhds 1)

theorem arcsinhG_rot_ratio_rich_tendsto_zero {a b : ℝ} (hab : a ≠ b) (hsign : a * b ≤ 0) :
    let δ : ℝ → ℝ := fun c => (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    Filter.Tendsto (fun c : ℝ => Real.tanh (δ c) / δ c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

theorem arcsinhG_dk_c3_witnesses :
    let y20 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    let y2m2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -2, 0]
    arcsinhG 3 y20 2 2 = (1 : ℝ) / 4 ∧
    dkRatio 3 2 0 = Real.log 3 / 4 ∧
    arcsinhG 3 y20 2 2 / dkRatio 3 2 0 = (Real.log 3)⁻¹ ∧
    arcsinhG 3 y20 2 2 < dkRatio 3 2 0 ∧
    arcsinhG 3 y2m2 2 2 = (1 : ℝ) / 5 ∧
    dkRatio 3 2 (-2) = Real.log 3 / 4 ∧
    arcsinhG 3 y2m2 2 2 / dkRatio 3 2 (-2) = 4 / (5 * Real.log 3) ∧
    arcsinhG 3 y2m2 2 2 < dkRatio 3 2 (-2)

```

### `E18` — E18: Universal All-Depth `L ≥ 2` Daleckii-Krein Softening Ratio, Conjugate-Depth Duality & Complete `L = 2` Arcsinh Classification
*File*: `TheoryLab/NNSubRiemannian/E18AllDepthDaleckiiKrein.lean` (1127 lines | 17 theorems, 18 lemmas, 6 defs)

```lean
theorem sinhc_strictMonoOn_Ici : StrictMonoOn sinhc (Set.Ici 0)

theorem rhoDepth_two {u : ℝ} (hu : u ≠ 0) : rhoDepth 2 u = Real.tanh u / u

theorem rhoDepth_three (u : ℝ) : rhoDepth 3 u = (2 * Real.cosh (2 * u / 3) - 1)⁻¹

theorem rhoDepth_four (u : ℝ) : rhoDepth 4 u = (Real.cosh u)⁻¹

theorem rhoDepth_conjugate_duality {L : ℝ} (hL : 2 < L) (u : ℝ) :
    rhoDepth L u * rhoDepth (2 * L / (L - 2)) u = (rhoDepth 4 u) ^ 2

theorem rhoDepth_two_mul_rhoInf (u : ℝ) :
    rhoDepth 2 u * rhoInf u = (rhoDepth 4 u) ^ 2

theorem rhoDepth_three_mul_rhoDepth_six (u : ℝ) :
    rhoDepth 3 u * rhoDepth 6 u = (rhoDepth 4 u) ^ 2

theorem rhoDepth_strictAntiOn_depth {u : ℝ} (hu : u ≠ 0) {L₁ L₂ : ℝ}
    (hL₁ : 2 ≤ L₁) (hlt : L₁ < L₂) :
    rhoDepth L₂ u < rhoDepth L₁ u

theorem rhoDepth_bounds_and_hierarchy {u : ℝ} (hu : u ≠ 0) {L : ℝ} (hL : 2 < L) :
    0 < rhoInf u ∧ rhoInf u < rhoDepth L u ∧ rhoDepth L u < rhoDepth 2 u ∧ rhoDepth 2 u < 1

theorem rhoDepth_tendsto_rhoInf (u : ℝ) :
    Filter.Tendsto (fun L : ℕ => rhoDepth (L : ℝ) u) Filter.atTop (nhds (rhoInf u))

theorem deepBalancedG_diag_matches_tsallis_hessian (m : ℕ) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
    deepBalancedG m y 0 0 = tsallisPsi'' m (g ^ (m + 1)) ∧
    deepBalancedG m y 1 1 = tsallisPsi'' m (h ^ (m + 1))

theorem deepBalancedG_rot_eq_rhoDepth_mul_tsallisDK {m : ℕ} (hm : 1 ≤ m) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h) :
    let L := m + 1
    let a := g ^ L
    let b := h ^ L
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    let u : ℝ := Real.log (a / b) / 2
    u ≠ 0 ∧ deepBalancedG m y 2 2 = rhoDepth (L : ℝ) u * tsallisDK m a b

theorem deepBalancedG_rot_strict_depth_hierarchy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂) :
    let u : ℝ := Real.log (a / b) / 2
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    0 < rhoInf u ∧
    rhoInf u < deepBalancedG m₂ y 2 2 / tsallisDK m₂ a b ∧
    deepBalancedG m₂ y 2 2 / tsallisDK m₂ a b < deepBalancedG m₁ y 2 2 / tsallisDK m₁ a b ∧
    deepBalancedG m₁ y 2 2 / tsallisDK m₁ a b < 1

theorem arcsinhG_rot_ratio_rich_same_sign {a b : ℝ} (hab : a ≠ b) (hpos : 0 < a * b) :
    let δ : ℝ → ℝ := fun c => (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    let u : ℝ := Real.log (|a| / |b|) / 2
    u ≠ 0 ∧ 0 < rhoDepth 2 u ∧ rhoDepth 2 u < 1 ∧
    Filter.Tendsto (fun c : ℝ => Real.tanh (δ c) / δ c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhoDepth 2 u))

theorem arcsinhG_rot_ratio_complete_classification {a b : ℝ} (hab : a ≠ b) :
    let δ : ℝ → ℝ := fun c => (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    Filter.Tendsto (fun c : ℝ => Real.tanh (δ c) / δ c) Filter.atTop (nhds 1) ∧
    (a * b ≤ 0 → Filter.Tendsto (fun c : ℝ => Real.tanh (δ c) / δ c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (0 < a * b → Filter.Tendsto (fun c : ℝ => Real.tanh (δ c) / δ c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhoDepth 2 (Real.log (|a| / |b|) / 2))))

theorem daleckii_krein_fixed_root_table :
    deepBalancedG 0 (WithLp.toLp 2 ![2, 1, 0]) 2 2 = 1 ∧
    deepBalancedG 1 (WithLp.toLp 2 ![4, 1, 0]) 2 2 = 1 / 5 ∧
    tsallisDK 1 4 1 = Real.log 2 / 3 ∧
    deepBalancedG 1 (WithLp.toLp 2 ![4, 1, 0]) 2 2 / tsallisDK 1 4 1 = 3 / (5 * Real.log 2) ∧
    deepBalancedG 2 (WithLp.toLp 2 ![8, 1, 0]) 2 2 = 1 / 21 ∧
    tsallisDK 2 8 1 = 1 / 14 ∧
    deepBalancedG 2 (WithLp.toLp 2 ![8, 1, 0]) 2 2 / tsallisDK 2 8 1 = 2 / 3 ∧
    deepBalancedG 3 (WithLp.toLp 2 ![16, 1, 0]) 2 2 = 1 / 85 ∧
    tsallisDK 3 16 1 = 1 / 40 ∧
    deepBalancedG 3 (WithLp.toLp 2 ![16, 1, 0]) 2 2 / tsallisDK 3 16 1 = 8 / 17 ∧
    deepBalancedG 5 (WithLp.toLp 2 ![64, 1, 0]) 2 2 = 1 / 1365 ∧
    tsallisDK 5 64 1 = 5 / 1344 ∧
    deepBalancedG 5 (WithLp.toLp 2 ![64, 1, 0]) 2 2 / tsallisDK 5 64 1 = 64 / 325

theorem conjugate_depth_3_6_witness_64_1 :
    let u := 3 * Real.log 2
    rhoDepth 2 u = 21 / (65 * Real.log 2) ∧
    deepBalancedG 2 (WithLp.toLp 2 ![64, 1, 0]) 2 2 / tsallisDK 2 64 1 = 4 / 13 ∧
    rhoDepth 3 u = 4 / 13 ∧
    rhoDepth 4 u = 16 / 65 ∧
    deepBalancedG 5 (WithLp.toLp 2 ![64, 1, 0]) 2 2 / tsallisDK 5 64 1 = 64 / 325 ∧
    rhoDepth 6 u = 64 / 325 ∧
    rhoInf u = 256 * Real.log 2 / 1365 ∧
    rhoDepth 3 u * rhoDepth 6 u = (rhoDepth 4 u) ^ 2 ∧
    0 < rhoInf u ∧ rhoInf u < rhoDepth 6 u ∧ rhoDepth 6 u < rhoDepth 4 u ∧
    rhoDepth 4 u < rhoDepth 3 u ∧ rhoDepth 3 u < rhoDepth 2 u ∧ rhoDepth 2 u < 1

```

### `E19` — E19: Universal `SPD(n)` / `Sym(n)` Loewner Softening, Anisotropy Monotonicity of `ρ_L`, Exact Condition-Number Speedup & Eigenvector-Alignment ODE
*File*: `TheoryLab/NNSubRiemannian/E19LoewnerDepthSpeedup.lean` (1396 lines | 13 theorems, 14 lemmas, 10 defs)

```lean
theorem rhoInf_strictAntiOn_Ici : StrictAntiOn rhoInf (Set.Ici 0)

theorem rhoDepth_strictAntiOn_Ici {L : ℝ} (hL : 2 ≤ L) :
    StrictAntiOn (rhoDepth L) (Set.Ici 0)

theorem rhoDepth_two_speedup_exact_and_asym :
    (∀ {κ : ℝ}, 1 < κ →
      (rhoDepth 2 (Real.log κ / 2))⁻¹ / (Real.log κ / 2) = (1 + κ⁻¹) / (1 - κ⁻¹)) ∧
    Filter.Tendsto (fun κ : ℝ => (rhoDepth 2 (Real.log κ / 2))⁻¹ / (Real.log κ / 2))
      Filter.atTop (nhds 1)

theorem rhoDepth_speedup_exact_and_asym {L : ℝ} (hL : 2 < L) :
    (∀ {κ : ℝ}, 1 < κ →
      (rhoDepth L (Real.log κ / 2))⁻¹ / (κ ^ (1 - 2 / L) / (L - 2)) =
        (1 + κ⁻¹) * (1 - κ ^ (-(1 - 2 / L))) / (1 - κ ^ (-(2 / L)))) ∧
    Filter.Tendsto (fun κ : ℝ => (rhoDepth L (Real.log κ / 2))⁻¹ / (κ ^ (1 - 2 / L) / (L - 2)))
      Filter.atTop (nhds 1)

theorem rhoInf_speedup_exact_and_asym :
    (∀ {κ : ℝ}, 1 < κ →
      (rhoInf (Real.log κ / 2))⁻¹ / (κ / (2 * Real.log κ)) = 1 - κ⁻¹ ^ 2) ∧
    Filter.Tendsto (fun κ : ℝ => (rhoInf (Real.log κ / 2))⁻¹ / (κ / (2 * Real.log κ)))
      Filter.atTop (nhds 1)

theorem deepK22_inv_eq_rhoDepth_mul_tsallisDKEntry {m : ℕ} (hm : 1 ≤ m) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) :
    (deepK22 m g h)⁻¹ =
      rhoDepth ((m + 1 : ℕ) : ℝ) (Real.log (g ^ (m + 1) / h ^ (m + 1)) / 2) *
        tsallisDKEntry m (g ^ (m + 1)) (h ^ (m + 1))

theorem balancedNtkOp_eigen_diag {n : ℕ} (m : ℕ) {S Q : Matrix (Fin n) (Fin n) ℝ} {g : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hspec : S = Q * Matrix.diagonal g * Qᵀ)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    Qᵀ * balancedNtkOp m S V * Q =
      Matrix.of (fun i j => deepK22 m (g i) (g j) * (Qᵀ * V * Q) i j)

theorem balancedMetricOp_two_sided_inverse {n : ℕ} (m : ℕ) {S Q : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → ℝ} (hg : ∀ i, 0 < g i)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hspec : S = Q * Matrix.diagonal g * Qᵀ)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    balancedNtkOp m S (balancedMetricOp m Q g V) = V ∧
    balancedMetricOp m Q g (balancedNtkOp m S V) = V

theorem deep_spdn_loewner_sandwich_and_sharpness {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    {S Q : Matrix (Fin n) (Fin n) ℝ} {g : Fin n → ℝ}
    (hg : ∀ i, 0 < g i) (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hspec : S = Q * Matrix.diagonal g * Qᵀ) :
    let L := m + 1
    let P := S ^ L
    let g_max := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ g
    let g_min := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ g
    let u_max := Real.log (g_max ^ L / g_min ^ L) / 2
    (∀ V : Matrix (Fin n) (Fin n) ℝ,
      rhoDepth (L : ℝ) u_max * frobInnerN V (tsallisHessOp m Q g V) ≤
        frobInnerN V (balancedMetricOp m Q g V) ∧
      frobInnerN V (balancedMetricOp m Q g V) ≤ frobInnerN V (tsallisHessOp m Q g V) ∧
      frobInnerN V (tsallisNtkOp m Q g V) ≤ frobInnerN V (balancedNtkOp m S V) ∧
      frobInnerN V (balancedNtkOp m S V) ≤
        (rhoDepth (L : ℝ) u_max)⁻¹ * frobInnerN V (tsallisNtkOp m Q g V)) ∧
    (∃ Vstar : Matrix (Fin n) (Fin n) ℝ, Vstarᵀ = Vstar ∧ Vstar ≠ 0 ∧
      frobInnerN Vstar (balancedMetricOp m Q g Vstar) =
        rhoDepth (L : ℝ) u_max * frobInnerN Vstar (tsallisHessOp m Q g Vstar)) ∧
    ((∀ V : Matrix (Fin n) (Fin n) ℝ, Vᵀ = V →
        frobInnerN V (balancedMetricOp m Q g V) = frobInnerN V (tsallisHessOp m Q g V)) ↔
      ∃ c : ℝ, 0 < c ∧ P = c • 1)

theorem arcsinh_symn_loewner_and_scalar_iff {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    {P M Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hPspec : P = Q * Matrix.diagonal d * Qᵀ)
    (hMspec : M = Q * Matrix.diagonal (fun i => arcsinhScale c (d i)) * Qᵀ) :
    (∀ V : Matrix (Fin n) (Fin n) ℝ,
      frobInnerN V (arcsinhMetricOp c Q d V) ≤ frobInnerN V (qPotHessOp c Q d V) ∧
      (2⁻¹ : ℝ) • (M * arcsinhMetricOp c Q d V + arcsinhMetricOp c Q d V * M) = V) ∧
    ((∀ V : Matrix (Fin n) (Fin n) ℝ, Vᵀ = V →
        frobInnerN V (arcsinhMetricOp c Q d V) = frobInnerN V (qPotHessOp c Q d V)) ↔
      ∃ a : ℝ, P = a • 1)

theorem hasDerivAt_rot_diag_zero (a b : ℝ) :
    let E2 : Matrix (Fin 2) (Fin 2) ℝ := sym2Mat (WithLp.toLp 2 ![0, 0, 1])
    ∀ i j : Fin 2,
      HasDerivAt (fun θ : ℝ => (rot2Mat θ * Matrix.of ![![a, 0], ![0, b]] * (rot2Mat θ)ᵀ) i j)
        ((Real.sqrt 2 * (a - b)) * E2 i j) 0

theorem eigenvector_alignment_speedup_exact {m : ℕ} (hm : 1 ≤ m) {a b α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hba : b < a) (hα : α ≠ 0) :
    let L := m + 1
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    let u : ℝ := Real.log (a / b) / 2
    let θdot_mat : ℝ := (α / (Real.sqrt 2 * (a - b))) * (deepBalancedG m y 2 2)⁻¹
    let θdot_spec : ℝ := (α / (Real.sqrt 2 * (a - b))) * (tsallisDK m a b)⁻¹
    θdot_mat / θdot_spec = (rhoDepth (L : ℝ) u)⁻¹ ∧ 1 < (rhoDepth (L : ℝ) u)⁻¹

theorem speedup_witness_kappa_64 :
    let u := 3 * Real.log 2
    (rhoDepth 2 u)⁻¹ = 65 * Real.log 2 / 21 ∧
    (rhoDepth 3 u)⁻¹ = 13 / 4 ∧
    (rhoDepth 4 u)⁻¹ = 65 / 16 ∧
    (rhoDepth 6 u)⁻¹ = 325 / 64 ∧
    (rhoInf u)⁻¹ = 1365 / (256 * Real.log 2) ∧
    1 < (rhoDepth 2 u)⁻¹ ∧ (rhoDepth 2 u)⁻¹ < (rhoDepth 3 u)⁻¹ ∧
    (rhoDepth 3 u)⁻¹ < (rhoDepth 4 u)⁻¹ ∧ (rhoDepth 4 u)⁻¹ < (rhoDepth 6 u)⁻¹ ∧
    (rhoDepth 6 u)⁻¹ < (rhoInf u)⁻¹

```

### `E20` — E20: Complete `Sym(n)` Arcsinh Loewner Sandwich, Global Isospectral Alignment-Time Speedup & Exact `L ≥ 1` Spectral-Cone Curvature
*File*: `TheoryLab/NNSubRiemannian/E20ArcsinhAlignCurvature.lean` (2148 lines | 22 theorems, 9 lemmas, 7 defs)

```lean
theorem cothScaled_strictConvexOn_Ici : StrictConvexOn ℝ (Set.Ici 0) cothScaled

theorem arcsinhNtkOp_eigen_diag {n : ℕ} {c : ℝ} {M Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ2 : Qᵀ * Q = 1)
    (hMspec : M = Q * Matrix.diagonal (fun i => arcsinhScale c (d i)) * Qᵀ)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    Qᵀ * arcsinhNtkOp M V * Q =
      Matrix.of (fun i j =>
        ((arcsinhScale c (d i) + arcsinhScale c (d j)) / 2) * (Qᵀ * V * Q) i j)

theorem arcsinhMetricOp_two_sided_inverse {n : ℕ} {c : ℝ} (hc : 0 < c)
    {M Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hMspec : M = Q * Matrix.diagonal (fun i => arcsinhScale c (d i)) * Qᵀ)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    arcsinhNtkOp M (arcsinhMetricOp c Q d V) = V ∧
    arcsinhMetricOp c Q d (arcsinhNtkOp M V) = V

theorem arcsinh_mode_eq_rhoDepth_two_mul_qPotDKEntry {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    let δ : ℝ := (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    2 / (arcsinhScale c a + arcsinhScale c b) = rhoDepth 2 δ * qPotDKEntry c a b

theorem arcsinh_symn_loewner_sandwich_and_sharpness {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    {P M Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hPspec : P = Q * Matrix.diagonal d * Qᵀ)
    (hMspec : M = Q * Matrix.diagonal (fun i => arcsinhScale c (d i)) * Qᵀ) :
    let d_max := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ d
    let d_min := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ d
    let δ_max := (arsinhFun (2 * d_max / c) - arsinhFun (2 * d_min / c)) / 2
    (∀ V : Matrix (Fin n) (Fin n) ℝ,
      arcsinhNtkOp M (arcsinhMetricOp c Q d V) = V ∧
      arcsinhMetricOp c Q d (arcsinhNtkOp M V) = V ∧
      rhoDepth 2 δ_max * frobInnerN V (qPotHessOp c Q d V) ≤
        frobInnerN V (arcsinhMetricOp c Q d V) ∧
      frobInnerN V (arcsinhMetricOp c Q d V) ≤ frobInnerN V (qPotHessOp c Q d V) ∧
      frobInnerN V (qPotNtkOp c Q d V) ≤ arcsinhFormN M V V ∧
      arcsinhFormN M V V ≤ (rhoDepth 2 δ_max)⁻¹ * frobInnerN V (qPotNtkOp c Q d V)) ∧
    (∃ Vstar : Matrix (Fin n) (Fin n) ℝ, Vstarᵀ = Vstar ∧ Vstar ≠ 0 ∧
      frobInnerN Vstar (arcsinhMetricOp c Q d Vstar) =
        rhoDepth 2 δ_max * frobInnerN Vstar (qPotHessOp c Q d Vstar) ∧
      arcsinhFormN M Vstar Vstar =
        (rhoDepth 2 δ_max)⁻¹ * frobInnerN Vstar (qPotNtkOp c Q d Vstar)) ∧
    ((∀ V : Matrix (Fin n) (Fin n) ℝ, Vᵀ = V →
        frobInnerN V (arcsinhMetricOp c Q d V) = frobInnerN V (qPotHessOp c Q d V)) ↔
      ∃ a : ℝ, P = a • 1)

theorem arcsinh_symn_sandwich_phase_transition {d_max d_min : ℝ} (hlt : d_min < d_max) :
    let δ : ℝ → ℝ := fun c => (arsinhFun (2 * d_max / c) - arsinhFun (2 * d_min / c)) / 2
    Filter.Tendsto (fun c : ℝ => rhoDepth 2 (δ c)) Filter.atTop (nhds 1) ∧
    (d_max * d_min ≤ 0 → Filter.Tendsto (fun c : ℝ => rhoDepth 2 (δ c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (0 < d_max * d_min → Filter.Tendsto (fun c : ℝ => rhoDepth 2 (δ c))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhoDepth 2 (Real.log (|d_max| / |d_min|) / 2))))

theorem arcsinh_sym2_c3_sandwich_witness :
    let δ2m2 : ℝ := (arsinhFun (4 / 3) - arsinhFun (-(4 / 3))) / 2
    let δ20 : ℝ := (arsinhFun (4 / 3) - arsinhFun 0) / 2
    rhoDepth 2 δ2m2 = 4 / (5 * Real.log 3) ∧
    rhoDepth 2 δ20 = (Real.log 3)⁻¹ ∧
    0 < rhoDepth 2 δ2m2 ∧ rhoDepth 2 δ2m2 < rhoDepth 2 δ20 ∧ rhoDepth 2 δ20 < 1

theorem hasDerivAt_alignAngle (φ₀ γ t : ℝ) :
    HasDerivAt (alignAngle φ₀ γ) (-(γ / 2) * Real.sin (2 * alignAngle φ₀ γ t)) t

theorem alignAngle_eq_iff_hitTime {φ₀ ε γ t : ℝ}
    (hε0 : 0 < ε) (hεφ : ε < φ₀) (hφpi : φ₀ < Real.pi / 2) (hγ : 0 < γ) :
    let T := Real.log (Real.tan φ₀ / Real.tan ε) / γ
    0 < T ∧ (alignAngle φ₀ γ t = ε ↔ t = T)

theorem hasDerivAt_rot_diag_and_flow_match (a b φ₀ K22 t : ℝ) :
    let E2 : Matrix (Fin 2) (Fin 2) ℝ := sym2Mat (WithLp.toLp 2 ![0, 0, 1])
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun θ => rot2Mat θ * Matrix.of ![![a, 0], ![0, b]] * (rot2Mat θ)ᵀ
    let E2rot : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun θ => rot2Mat θ * E2 * (rot2Mat θ)ᵀ
    let θ := alignAngle φ₀ K22
    (∀ θ₀ : ℝ, ∀ i j : Fin 2,
      HasDerivAt (fun x => P x i j) ((Real.sqrt 2 * (a - b)) * E2rot θ₀ i j) θ₀) ∧
    frobInnerN ((deriv θ t * (Real.sqrt 2 * (a - b))) • E2rot (θ t)) (E2rot (θ t)) =
      -K22 * frobInnerN (P (θ t) - Matrix.of ![![a, 0], ![0, b]]) (E2rot (θ t))

theorem balanced_alignment_time_speedup {m : ℕ} (hm : 1 ≤ m) {a b φ₀ ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    (hε0 : 0 < ε) (hεφ : ε < φ₀) (hφpi : φ₀ < Real.pi / 2) :
    let L := m + 1
    let g := a ^ ((1 : ℝ) / (L : ℝ))
    let h := b ^ ((1 : ℝ) / (L : ℝ))
    let γ_mat := deepK22 m g h
    let γ_spec := (tsallisDK m a b)⁻¹
    let T_mat := Real.log (Real.tan φ₀ / Real.tan ε) / γ_mat
    let T_spec := Real.log (Real.tan φ₀ / Real.tan ε) / γ_spec
    let u := Real.log (a / b) / 2
    0 < T_mat ∧ 0 < T_spec ∧ alignAngle φ₀ γ_mat T_mat = ε ∧ alignAngle φ₀ γ_spec T_spec = ε ∧
    T_mat / T_spec = rhoDepth (L : ℝ) u ∧ T_mat < T_spec ∧ rhoInf u < T_mat / T_spec

theorem unbalanced_l2_alignment_time_speedup {c a b φ₀ ε : ℝ}
    (hc : 0 < c) (hba : b < a)
    (hε0 : 0 < ε) (hεφ : ε < φ₀) (hφpi : φ₀ < Real.pi / 2) :
    let γ_mat := (arcsinhScale c a + arcsinhScale c b) / 2
    let γ_spec := (dkRatio c a b)⁻¹
    let T_mat := Real.log (Real.tan φ₀ / Real.tan ε) / γ_mat
    let T_spec := Real.log (Real.tan φ₀ / Real.tan ε) / γ_spec
    let δ := (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    0 < T_mat ∧ 0 < T_spec ∧ T_mat / T_spec = rhoDepth 2 δ ∧ T_mat < T_spec

theorem alignment_time_witness_kappa_64 {φ₀ ε : ℝ}
    (hε0 : 0 < ε) (hεφ : ε < φ₀) (hφpi : φ₀ < Real.pi / 2) :
    let hitRatio := fun m : ℕ =>
      (Real.log (Real.tan φ₀ / Real.tan ε) /
        deepK22 m ((64 : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) 1) /
      (Real.log (Real.tan φ₀ / Real.tan ε) / (tsallisDK m 64 1)⁻¹)
    hitRatio 1 = 21 / (65 * Real.log 2) ∧
    hitRatio 2 = 4 / 13 ∧
    hitRatio 3 = 16 / 65 ∧
    hitRatio 5 = 64 / 325 ∧
    hitRatio 5 < hitRatio 3 ∧ hitRatio 3 < hitRatio 2 ∧ hitRatio 2 < hitRatio 1 ∧ hitRatio 1 < 1

theorem coneWarpSq_eq_cos_two_mul (m : ℕ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    coneWarpSq m φ =
      (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * φ) *
        (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1)) /
        (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1))

theorem balanced_metric_cone_pullback (m : ℕ) {r φ : ℝ} (θ : ℝ)
    (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let L := m + 1
    let g := fun i : Fin 2 => if i = 0 then r * Real.cos φ else r * Real.sin φ
    let dR := rot2Mat θ * Matrix.of ![![(L : ℝ) * r ^ m * Real.cos φ ^ L, 0],
                                       ![0, (L : ℝ) * r ^ m * Real.sin φ ^ L]] * (rot2Mat θ)ᵀ
    let dΦ := rot2Mat θ * Matrix.of ![![-(L : ℝ) * r ^ L * Real.cos φ ^ m * Real.sin φ, 0],
                                       ![0, (L : ℝ) * r ^ L * Real.sin φ ^ m * Real.cos φ]] * (rot2Mat θ)ᵀ
    let dΘ := rot2Mat θ * Matrix.of ![![0, r ^ L * (Real.cos φ ^ L - Real.sin φ ^ L)],
                                       ![r ^ L * (Real.cos φ ^ L - Real.sin φ ^ L), 0]] * (rot2Mat θ)ᵀ
    let P := fun (r' φ' θ' : ℝ) =>
      rot2Mat θ' * Matrix.of ![![(r' * Real.cos φ') ^ L, 0], ![0, (r' * Real.sin φ') ^ L]] * (rot2Mat θ')ᵀ
    (∀ i j, HasDerivAt (fun x => P x φ θ i j) (dR i j) r) ∧
    (∀ i j, HasDerivAt (fun x => P r x θ i j) (dΦ i j) φ) ∧
    (∀ i j, HasDerivAt (fun x => P r φ x i j) (dΘ i j) θ) ∧
    frobInnerN dR (balancedMetricOp m (rot2Mat θ) g dR) = (L : ℝ) ∧
    frobInnerN dR (balancedMetricOp m (rot2Mat θ) g dΦ) = 0 ∧
    frobInnerN dΦ (balancedMetricOp m (rot2Mat θ) g dΦ) = (L : ℝ) * r ^ 2 ∧
    frobInnerN dR (balancedMetricOp m (rot2Mat θ) g dΘ) = 0 ∧
    frobInnerN dΦ (balancedMetricOp m (rot2Mat θ) g dΘ) = 0 ∧
    frobInnerN dΘ (balancedMetricOp m (rot2Mat θ) g dΘ) = (L : ℝ) * r ^ 2 * coneWarpSq m φ

theorem cone_curv_l1 {r φ : ℝ} (_hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    coneWarp 0 φ = 2 * Real.sin (Real.pi / 4 - φ) ∧
    linkCurv (coneWarp 0) φ = 1 ∧
    coneSecCurv 0 r φ = 0

theorem cone_curv_l2 {r φ : ℝ} (_hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    coneWarp 1 φ = Real.cos (2 * φ) ∧
    linkCurv (coneWarp 1) φ = 4 ∧
    coneSecCurv 1 r φ = 3 / (2 * r ^ 2) ∧
    coneSecCurv 1 r φ = 3 / (2 * ((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2))

theorem cone_curv_l3 {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let t := Real.sin (2 * φ)
    let k3 := fun s : ℝ => (32 + 48 * s + s ^ 4) / (4 - s ^ 2) ^ 2
    coneWarpSq 2 φ = (2 / 3 : ℝ) * (1 - t) * (2 + t) / (2 - t) ∧
    linkCurv (coneWarp 2) φ = k3 t ∧
    StrictMonoOn k3 (Set.Ico 0 1) ∧
    k3 0 = 2 ∧ k3 1 = 9

theorem cone_curv_l4 {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let t := Real.sin (2 * φ)
    let k4 := fun s : ℝ => 8 * (1 + s ^ 2) / (2 - s ^ 2) ^ 2
    coneWarpSq 3 φ = (1 - t ^ 2) / (2 - t ^ 2) ∧
    linkCurv (coneWarp 3) φ = k4 t ∧
    StrictMonoOn k4 (Set.Ico 0 1) ∧
    k4 0 = 2 ∧ k4 1 = 16

theorem coneWarp_scalar_limit (m : ℕ) :
    Filter.Tendsto (fun ε : ℝ => 6 * (1 - coneWarp m (Real.pi / 4 - ε) / (2 * ε)) / ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((m + 1 : ℕ) : ℝ) ^ 2))

theorem scalar_cone_curv_formula_and_table {m : ℕ} {c : ℝ} (hc : 0 < c) :
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    let r : ℝ := Real.sqrt 2 * c ^ ((1 : ℝ) / L)
    (r / Real.sqrt 2) ^ (m + 1) = c ∧
    (L ^ 2 - 1) / (L * r ^ 2) = (L ^ 2 - 1) / (2 * L * c ^ ((2 : ℝ) / L)) ∧
    Filter.Tendsto
      (fun ε : ℝ => (6 * (1 - coneWarp m (Real.pi / 4 - ε) / (2 * ε)) / ε ^ 2 - 1) / (L * r ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((L ^ 2 - 1) / (2 * L * c ^ ((2 : ℝ) / L))))

theorem scalar_cone_curv_c1_table :
    let K := fun L : ℝ => (L ^ 2 - 1) / (2 * L)
    K 1 = 0 ∧ K 2 = 3 / 4 ∧ K 3 = 4 / 3 ∧ K 4 = 15 / 8 ∧ K 6 = 35 / 12 ∧
    K 1 < K 2 ∧ K 2 < K 3 ∧ K 3 < K 4 ∧ K 4 < K 6

```

### `E21` — E21: First-Principles 3D Cone Riemann Tensor, All-Depth Rank-1 Boundary Saturation (`K_link(L, 0⁺) ≡ 2`, `L² - 1` Concentration & `L = ∞` Spike) & `Sym(2)` Arcsinh Origin Curvature
*File*: `TheoryLab/NNSubRiemannian/E21ConeCurvatureAndArcsinh.lean` (2135 lines | 9 theorems, 0 lemmas, 11 defs)

```lean
theorem coneMetricInv_mul_eq_one {L : ℝ} {f : ℝ → ℝ} {x : Fin 3 → ℝ}
    (hL : L ≠ 0) (hr : x 0 ≠ 0) (hf : f (x 1) ≠ 0) :
    coneMetric L f x * coneMetricInv L f x = 1 ∧
    coneMetricInv L f x * coneMetric L f x = 1

theorem cone_christoffel_exact {L : ℝ} {f : ℝ → ℝ} {x : Fin 3 → ℝ}
    (hL : L ≠ 0) (hr : x 0 ≠ 0) (hf_diff : DifferentiableAt ℝ f (x 1)) (hf : f (x 1) ≠ 0)
    (k i j : Fin 3) :
    christoffel (coneMetric L f) (coneMetricInv L f) k i j x = coneGammaFormula L f x k i j

theorem cone_riemann_and_sectional_exact {L : ℝ} {f : ℝ → ℝ} {x : Fin 3 → ℝ}
    (hL : L ≠ 0) (hr : x 0 ≠ 0)
    (hf_ev : ∀ᶠ φ in nhds (x 1), DifferentiableAt ℝ f φ ∧ f φ ≠ 0)
    (hd2 : DifferentiableAt ℝ (deriv f) (x 1)) :
    let Kval := L * x 0 ^ 2 * f (x 1) ^ 2 * (linkCurv f (x 1) - 1)
    (∀ i j k l : Fin 3,
      riemannDown (coneMetric L f) (coneMetricInv L f) i j k l x =
        match i.val, j.val, k.val, l.val with
        | 1, 2, 2, 1 => Kval
        | 2, 1, 1, 2 => Kval
        | 1, 2, 1, 2 => -Kval
        | 2, 1, 2, 1 => -Kval
        | _, _, _, _ => 0) ∧
    secCurvCoord (coneMetric L f) (coneMetricInv L f) 0 1 x = 0 ∧
    secCurvCoord (coneMetric L f) (coneMetricInv L f) 0 2 x = 0 ∧
    secCurvCoord (coneMetric L f) (coneMetricInv L f) 1 2 x =
      (linkCurv f (x 1) - 1) / (L * x 0 ^ 2)

theorem cone_secCurv_matches_E20 (m : ℕ) {r φ : ℝ} (θ : ℝ)
    (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    let x : Fin 3 → ℝ := ![r, φ, θ]
    secCurvCoord (coneMetric L (coneWarp m)) (coneMetricInv L (coneWarp m)) 0 1 x = 0 ∧
    secCurvCoord (coneMetric L (coneWarp m)) (coneMetricInv L (coneWarp m)) 0 2 x = 0 ∧
    secCurvCoord (coneMetric L (coneWarp m)) (coneMetricInv L (coneWarp m)) 1 2 x =
      coneSecCurv m r φ

theorem cone_linkCurv_rank1_limit_eq_two {m : ℕ} (hm : 2 ≤ m) :
    Filter.Tendsto (linkCurv (coneWarp m)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) ∧
    Filter.Tendsto
      (fun ε : ℝ => (6 * (1 - coneWarp m (Real.pi / 4 - ε) / (2 * ε)) / ε ^ 2 - 1) / (2 - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((m + 1 : ℕ) : ℝ) ^ 2 - 1))

theorem cone_inf_depth_limit_and_spike {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let kInf := fun x : ℝ => 1 + (Real.cos (2 * x))⁻¹ ^ 2
    Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) / 2) * coneWarpSq m φ)
      Filter.atTop (nhds (Real.cos (2 * φ))) ∧
    Filter.Tendsto (fun m : ℕ => linkCurv (coneWarp m) φ) Filter.atTop (nhds (kInf φ)) ∧
    linkCurv (fun x : ℝ => Real.sqrt (Real.cos (2 * x))) φ = kInf φ ∧
    kInf φ = (2 - Real.sin (2 * φ) ^ 2) / (1 - Real.sin (2 * φ) ^ 2) ∧
    kInf 0 = 2 ∧
    Filter.Tendsto (fun ε : ℝ => ε ^ 2 * kInf (Real.pi / 4 - ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4 : ℝ))

theorem riemannDown_of_zero_first_deriv {n : ℕ}
    {g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin n → ℝ}
    (hg_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x₀)
    (hgInv_diff : ∀ a b, DifferentiableAt ℝ (fun y => gInv y a b) x₀)
    (hinv_ev : ∀ᶠ y in nhds x₀, g y * gInv y = 1 ∧ gInv y * g y = 1)
    (hd1_zero : ∀ i a b, partDeriv i (fun y => g y a b) x₀ = 0) :
    (∀ k i j, christoffel g gInv k i j x₀ = 0) ∧
    (∀ i j k l,
      riemannDown g gInv i j k l x₀ = (1 / 2 : ℝ) *
        (partDeriv i (partDeriv k (fun y => g y j l)) x₀ +
         partDeriv j (partDeriv l (fun y => g y i k)) x₀ -
         partDeriv i (partDeriv l (fun y => g y j k)) x₀ -
         partDeriv j (partDeriv k (fun y => g y i l)) x₀))

theorem arcsinhM_cayley_hamilton {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    let A := sym2Mat (sqShift2 c z)
    let detA := A 0 0 * A 1 1 - A 0 1 ^ 2
    let D := Real.sqrt detA
    let trPlus := A 0 0 + A 1 1 + 2 * D
    let S := Real.sqrt trPlus
    0 < detA ∧ 0 < trPlus ∧ arcsinhM c z = S⁻¹ • (A + D • (1 : Matrix (Fin 2) (Fin 2) ℝ))

theorem arcsinhG_origin_curvature {c : ℝ} (hc : 0 < c) :
    let g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x => arcsinhG c (WithLp.toLp 2 x)
    let gInv : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x => arcsinhK c (WithLp.toLp 2 x)
    let uPlus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    let uMinus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    (∀ k i j : Fin 3, christoffel g gInv k i j 0 = 0) ∧
    riemannDown g gInv 0 1 1 0 0 = 0 ∧
    secCurvCoord g gInv 0 1 0 = 0 ∧
    riemannDown g gInv 0 2 2 0 0 = c⁻¹ ^ 3 ∧
    secCurvCoord g gInv 0 2 0 = c⁻¹ ∧
    riemannDown g gInv 1 2 2 1 0 = c⁻¹ ^ 3 ∧
    secCurvCoord g gInv 1 2 0 = c⁻¹ ∧
    riemannDown g gInv 0 2 2 1 0 = -(c⁻¹ ^ 3) ∧
    secCurvPlane g gInv uPlus uMinus 0 = 0 ∧
    secCurvPlane g gInv uPlus e2 0 = 0 ∧
    secCurvPlane g gInv uMinus e2 0 = 2 * c⁻¹ ∧
    Filter.Tendsto (fun t : ℝ => 2 * t⁻¹) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t : ℝ => 2 * t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop

```

### `E22` — E22: Negative Sectional Curvature & Scalar Sign-Flip Phase Transition on Unbalanced `L = 2` `Sym(2)` Arcsinh & Direct `K_link(L, π/4⁻) = L²` Closure
*File*: `TheoryLab/NNSubRiemannian/E22ArcsinhCurvatureAndScalarLimit.lean` (2799 lines | 7 theorems, 2 lemmas, 7 defs)

```lean
theorem cone_linkCurv_scalar_limit (m : ℕ) :
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    Filter.Tendsto (linkCurv (coneWarp m)) (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4)))
      (nhds (L ^ 2)) ∧
    (2 ≤ m →
      Filter.Tendsto (fun φ : ℝ => (linkCurv (coneWarp m) φ - 1) / (2 - 1))
        (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4))) (nhds (L ^ 2 - 1)))

theorem riemannDown_of_scalar_inv {n : ℕ}
    {g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin n → ℝ} {s : ℝ}
    (hs : s ≠ 0)
    (hg_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x₀)
    (hK_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => gInv y a b) x₀)
    (hinv_ev : ∀ᶠ y in nhds x₀, g y * gInv y = 1 ∧ gInv y * g y = 1)
    (hg0 : g x₀ = s⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hK0 : gInv x₀ = s • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let d1g : Fin n → Fin n → Fin n → ℝ := fun i r q =>
      -(s⁻¹ ^ 2) * partDeriv i (fun y => gInv y r q) x₀
    let d2g : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j r q =>
      -(s⁻¹ ^ 2) * partDeriv i (partDeriv j (fun y => gInv y r q)) x₀ +
      s⁻¹ ^ 3 * ∑ p : Fin n,
        (partDeriv i (fun y => gInv y r p) x₀ * partDeriv j (fun y => gInv y p q) x₀ +
         partDeriv j (fun y => gInv y r p) x₀ * partDeriv i (fun y => gInv y p q) x₀)
    let Gam : Fin n → Fin n → Fin n → ℝ := fun k i j =>
      (1 / 2 : ℝ) * s * (d1g i j k + d1g j i k - d1g k i j)
    (∀ i r q, partDeriv i (fun y => g y r q) x₀ = d1g i r q) ∧
    (∀ i j r q, partDeriv i (partDeriv j (fun y => g y r q)) x₀ = d2g i j r q) ∧
    (∀ k i j, christoffel g gInv k i j x₀ = Gam k i j) ∧
    (∀ i j k l,
      riemannDown g gInv i j k l x₀ =
        (1 / 2 : ℝ) * (d2g i j k l + d2g i k j l - d2g i l j k -
          d2g j i k l - d2g j k i l + d2g j l i k) +
        (1 / 2 : ℝ) * s⁻¹ * ∑ q : Fin n,
          (partDeriv i (fun y => gInv y l q) x₀ * (d1g j k q + d1g k j q - d1g q j k) -
           partDeriv j (fun y => gInv y l q) x₀ * (d1g i k q + d1g k i q - d1g q i k)) +
        s⁻¹ * ∑ p : Fin n, (Gam p j k * Gam l i p - Gam p i k * Gam l j p))

theorem arcsinhG_diag_plane_flat {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    let x : Fin 3 → ℝ := ![a, b, 0]
    let uPlus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    let uMinus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]
    secCurvCoord g K 0 1 x = 0 ∧ secCurvPlane g K uPlus uMinus x = 0

theorem arcsinhG_scalar_line_curvature {c : ℝ} (hc : 0 < c) (a : ℝ) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    let x : Fin 3 → ℝ := ![a, a, 0]
    let uPlus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    let uMinus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    let s := arcsinhScale c a
    let K01 := secCurvPlane g K uPlus uMinus x
    let K02 := secCurvPlane g K uPlus e2 x
    let K12 := secCurvPlane g K uMinus e2 x
    K01 = 0 ∧ K02 = 0 ∧
    K12 = (6 * a ^ 2 + 2 * c ^ 2) / s ^ 3 ∧
    K12 = 3 / (2 * s) + c ^ 2 / (2 * s ^ 3) ∧
    0 < K12 ∧
    2 * (K01 + K02 + K12) = (12 * a ^ 2 + 4 * c ^ 2) / s ^ 3 ∧
    (0 < a → Filter.Tendsto (fun t : ℝ => (6 * a ^ 2 + 2 * t ^ 2) / arcsinhScale t a ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / (4 * a)))) ∧
    Filter.Tendsto (fun t : ℝ => (6 * a ^ 2 + 2 * t ^ 2) / arcsinhScale t a ^ 3)
      Filter.atTop (nhds 0)

theorem arcsinhG_antiscalar_line_curvature {c : ℝ} (hc : 0 < c) (a : ℝ) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    let x : Fin 3 → ℝ := ![a, -a, 0]
    let uPlus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    let uMinus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    let s := arcsinhScale c a
    let K01 := secCurvPlane g K uPlus uMinus x
    let K02 := secCurvPlane g K uPlus e2 x
    let K12 := secCurvPlane g K uMinus e2 x
    let Rscal := 2 * (K01 + K02 + K12)
    K01 = 0 ∧
    K02 = -(2 * a ^ 2) / s ^ 3 ∧
    (a ≠ 0 → K02 < 0) ∧
    K12 = 2 * c ^ 2 / s ^ 3 ∧
    0 < K12 ∧
    Rscal = 4 * (c ^ 2 - a ^ 2) / s ^ 3 ∧
    (0 < Rscal ↔ |a| < c) ∧
    (Rscal = 0 ↔ |a| = c) ∧
    (Rscal < 0 ↔ c < |a|) ∧
    (a ≠ 0 →
      Filter.Tendsto (fun t : ℝ => -(2 * a ^ 2) / arcsinhScale t a ^ 3)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (4 * |a|)))) ∧
      Filter.Tendsto (fun t : ℝ => 2 * t ^ 2 / arcsinhScale t a ^ 3)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun t : ℝ => 4 * (t ^ 2 - a ^ 2) / arcsinhScale t a ^ 3)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (2 * |a|)))))

theorem arcsinhG_antiscalar_witnesses :
    let uPlus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    let uMinus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    (let g := fun y : Fin 3 → ℝ => arcsinhG 3 (WithLp.toLp 2 y)
     let K := fun y : Fin 3 → ℝ => arcsinhK 3 (WithLp.toLp 2 y)
     let x : Fin 3 → ℝ := ![2, -2, 0]
     secCurvPlane g K uPlus e2 x = -(8 / 125 : ℝ) ∧
     secCurvPlane g K uMinus e2 x = (18 / 125 : ℝ) ∧
     2 * (secCurvPlane g K uPlus uMinus x + secCurvPlane g K uPlus e2 x +
       secCurvPlane g K uMinus e2 x) = (4 / 25 : ℝ)) ∧
    (let g := fun y : Fin 3 → ℝ => arcsinhG 1 (WithLp.toLp 2 y)
     let K := fun y : Fin 3 → ℝ => arcsinhK 1 (WithLp.toLp 2 y)
     let x : Fin 3 → ℝ := ![3, -3, 0]
     secCurvPlane g K uPlus e2 x = -(18 / (37 * Real.sqrt 37)) ∧
     secCurvPlane g K uMinus e2 x = 2 / (37 * Real.sqrt 37) ∧
     2 * (secCurvPlane g K uPlus uMinus x + secCurvPlane g K uPlus e2 x +
       secCurvPlane g K uMinus e2 x) = -(32 / (37 * Real.sqrt 37)) ∧
     2 * (secCurvPlane g K uPlus uMinus x + secCurvPlane g K uPlus e2 x +
       secCurvPlane g K uMinus e2 x) < 0)

theorem arcsinh_traceless_slice_curvature_and_gauss_bonnet {c : ℝ} (hc : 0 < c) :
    (∀ u v : ℝ, arcsinhOrthoG c ![0, u, v] =
      (Real.sqrt (2 * (u ^ 2 + v ^ 2) + c ^ 2))⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (∀ y : Fin 2 → ℝ,
      let u := 2 * (y 0 ^ 2 + y 1 ^ 2) + c ^ 2
      secCurvCoord (tracelessSliceG c) (tracelessSliceK c) 0 1 y =
        2 * c ^ 2 / Real.sqrt u ^ 3 ∧
      0 < secCurvCoord (tracelessSliceG c) (tracelessSliceK c) 0 1 y) ∧
    (∀ R : ℝ,
      ∫ r in (0 : ℝ)..R,
        (2 * c ^ 2 / Real.sqrt (2 * r ^ 2 + c ^ 2) ^ 3) *
        (Real.sqrt (2 * r ^ 2 + c ^ 2))⁻¹ * (2 * Real.pi * r) =
      Real.pi * (1 - c ^ 2 / (2 * R ^ 2 + c ^ 2))) ∧
    Filter.Tendsto (fun R : ℝ => Real.pi * (1 - c ^ 2 / (2 * R ^ 2 + c ^ 2)))
      Filter.atTop (nhds Real.pi)

```

### `E23` — E23: Complete All-`Sym(2)` Unbalanced `L = 2` Arcsinh Riemann Tensor, Global Non-Scalar Negative Curvature Theorem (`K ≥ 0 ⇔ P = λ I₂`) & 3-Regime Rich-Limit Cone Trichotomy
*File*: `TheoryLab/NNSubRiemannian/E23GeneralSym2ArcsinhCurvature.lean` (2356 lines | 7 theorems, 0 lemmas, 0 defs)

```lean
theorem riemannDown_of_diag_inv {n : ℕ}
    {g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin n → ℝ} {d : Fin n → ℝ}
    (hd : ∀ i, d i ≠ 0)
    (hg_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x₀)
    (hK_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => gInv y a b) x₀)
    (hinv_ev : ∀ᶠ y in nhds x₀, g y * gInv y = 1 ∧ gInv y * g y = 1)
    (hg0 : g x₀ = Matrix.diagonal (fun i => (d i)⁻¹))
    (hK0 : gInv x₀ = Matrix.diagonal d) :
    let d1g : Fin n → Fin n → Fin n → ℝ := fun i r q =>
      -((d r)⁻¹ * partDeriv i (fun y => gInv y r q) x₀ * (d q)⁻¹)
    let d2g : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j r q =>
      -((d r)⁻¹ * partDeriv i (partDeriv j (fun y => gInv y r q)) x₀ * (d q)⁻¹) +
      (d r)⁻¹ * (d q)⁻¹ * ∑ p : Fin n, (d p)⁻¹ *
        (partDeriv i (fun y => gInv y r p) x₀ * partDeriv j (fun y => gInv y p q) x₀ +
         partDeriv j (fun y => gInv y r p) x₀ * partDeriv i (fun y => gInv y p q) x₀)
    let Gam : Fin n → Fin n → Fin n → ℝ := fun k i j =>
      (1 / 2 : ℝ) * d k * (d1g i j k + d1g j i k - d1g k i j)
    (∀ i r q, partDeriv i (fun y => g y r q) x₀ = d1g i r q) ∧
    (∀ i j r q, partDeriv i (partDeriv j (fun y => g y r q)) x₀ = d2g i j r q) ∧
    (∀ k i j, christoffel g gInv k i j x₀ = Gam k i j) ∧
    (∀ i j k l,
      riemannDown g gInv i j k l x₀ =
        (1 / 2 : ℝ) * (d2g i j k l + d2g i k j l - d2g i l j k -
          d2g j i k l - d2g j k i l + d2g j l i k) +
        (1 / 2 : ℝ) * (d l)⁻¹ * ∑ q : Fin n,
          (partDeriv i (fun y => gInv y l q) x₀ * (d1g j k q + d1g k j q - d1g q j k) -
           partDeriv j (fun y => gInv y l q) x₀ * (d1g i k q + d1g k i q - d1g q i k)) +
        (d l)⁻¹ * ∑ p : Fin n, (Gam p j k * Gam l i p - Gam p i k * Gam l j p))

theorem arcsinhG_general_diag_curvature {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    let x : Fin 3 → ℝ := ![a, b, 0]
    let sa := arcsinhScale c a
    let sb := arcsinhScale c b
    let S := sa + sb
    riemannDown g K 0 1 1 0 x = 0 ∧
    secCurvCoord g K 0 1 x = 0 ∧
    secCurvCoord g K 0 2 x = ((c ^ 2 + sa * sb) * S + 4 * sa * b * (2 * a - b)) / (sa ^ 2 * S ^ 2) ∧
    secCurvCoord g K 1 2 x = ((c ^ 2 + sa * sb) * S + 4 * sb * a * (2 * b - a)) / (sb ^ 2 * S ^ 2) ∧
    riemannDown g K 0 2 2 1 x = -4 * (c ^ 2 + sa * sb + 2 * a * b) / (sa * sb * S ^ 3) ∧
    riemannDown g K 1 2 2 0 x = -4 * (c ^ 2 + sa * sb + 2 * a * b) / (sa * sb * S ^ 3)

theorem arcsinhG_scalar_nonneg_all_planes {c : ℝ} (hc : 0 < c) (a : ℝ) (u v : Fin 3 → ℝ) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    let s := arcsinhScale c a
    (∀ i j k l : Fin 3,
      riemannDown g K i j k l ![a, a, 0] =
        -((3 * a ^ 2 + c ^ 2) / s ^ 5) * ((e23Omega i j * e23Omega k l : ℤ) : ℝ)) ∧
    0 ≤ secCurvPlane g K u v ![a, a, 0]

theorem arcsinhG_det_identity_and_neg_curv_iff_diag {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    let x : Fin 3 → ℝ := ![a, b, 0]
    let sa := arcsinhScale c a
    let sb := arcsinhScale c b
    let S := sa + sb
    let K02 := secCurvCoord g K 0 2 x
    let K12 := secCurvCoord g K 1 2 x
    let Koff := -2 * (c ^ 2 + sa * sb + 2 * a * b) / (Real.sqrt (sa * sb) * S ^ 2)
    K02 * K12 - Koff ^ 2 =
      -8 * c ^ 2 * (a - b) ^ 2 * (c ^ 2 + sa * sb - 4 * a * b) / (sa ^ 2 * sb ^ 2 * S ^ 4) ∧
    (sa * sb) ^ 2 - (4 * a * b + c ^ 2) ^ 2 = 4 * c ^ 2 * (a - b) ^ 2 ∧
    2 * c ^ 2 ≤ c ^ 2 + sa * sb - 4 * a * b ∧
    (a ≠ b → K02 * K12 - Koff ^ 2 < 0 ∧
      ∃ w : Fin 3 → ℝ, secCurvPlane g K w ![0, 0, 1] x < 0) ∧
    ((∀ u v : Fin 3 → ℝ, 0 ≤ secCurvPlane g K u v x) ↔ a = b)

theorem arcsinhG_nonneg_curv_iff_scalar_sym2 {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    (∀ u v : Fin 3 → ℝ, 0 ≤ secCurvPlane g K u v z.ofLp) ↔
      ∃ lam : ℝ, sym2Mat z = lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem arcsinhG_rank1_and_rich_lazy_limits (a b : ℝ) :
    let K02 := e23K02 a b
    let K12 := e23K12 a b
    let Koff := e23Koff a b
    let detC := e23DetC a b
    let Rscal : ℝ → ℝ := fun c => 2 * (K02 c + K12 c)
    (∀ c : ℝ, 0 < c → b = 0 →
      K02 c = c / arcsinhScale c a ^ 2 ∧
      K12 c = 2 / (arcsinhScale c a + c) ∧
      detC c = -2 * c * (arcsinhScale c a - c) / (arcsinhScale c a ^ 2 * (arcsinhScale c a + c) ^ 2)) ∧
    (a ≠ 0 → b = 0 →
      Filter.Tendsto K02 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto K12 (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / |a|)) ∧
      Filter.Tendsto Rscal (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / |a|))) ∧
    (0 < a * b →
      Filter.Tendsto K02 (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 * |b| / (2 * (|a| + |b|) ^ 2))) ∧
      Filter.Tendsto K12 (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 * |a| / (2 * (|a| + |b|) ^ 2))) ∧
      Filter.Tendsto Koff (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(3 * Real.sqrt (a * b)) / (2 * (|a| + |b|) ^ 2))) ∧
      Filter.Tendsto Rscal (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / (|a| + |b|))) ∧
      Filter.Tendsto detC (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (a * b < 0 →
      Filter.Tendsto K02 (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(|b| / (2 * (|a| + |b|) ^ 2)))) ∧
      Filter.Tendsto K12 (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(|a| / (2 * (|a| + |b|) ^ 2)))) ∧
      Filter.Tendsto Koff (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(Real.sqrt (-(a * b)) / (2 * (|a| + |b|) ^ 2)))) ∧
      Filter.Tendsto Rscal (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (|a| + |b|)))) ∧
      Filter.Tendsto detC (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (Filter.Tendsto (fun c => c ^ 4 * detC c) Filter.atTop (nhds (-((a - b) ^ 2))) ∧
     Filter.Tendsto (fun c => c * Rscal c) Filter.atTop (nhds 4))

theorem arcsinhG_e23_witnesses :
    (let g := fun y : Fin 3 → ℝ => arcsinhG 1 (WithLp.toLp 2 y)
     let K := fun y : Fin 3 → ℝ => arcsinhK 1 (WithLp.toLp 2 y)
     let x : Fin 3 → ℝ := ![2, 1, 0]
     (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧
     ∃ w : Fin 3 → ℝ, secCurvPlane g K w ![0, 0, 1] x < 0) ∧
    (let g := fun y : Fin 3 → ℝ => arcsinhG 3 (WithLp.toLp 2 y)
     let K := fun y : Fin 3 → ℝ => arcsinhK 3 (WithLp.toLp 2 y)
     let x : Fin 3 → ℝ := ![2, 0, 0]
     let sa := arcsinhScale 3 2
     let sb := arcsinhScale 3 0
     let S := sa + sb
     let Koff := -2 * ((3 : ℝ) ^ 2 + sa * sb + 2 * 2 * 0) / (Real.sqrt (sa * sb) * S ^ 2)
     secCurvCoord g K 0 2 x = (3 / 25 : ℝ) ∧
     secCurvCoord g K 1 2 x = (1 / 4 : ℝ) ∧
     2 * (secCurvCoord g K 0 1 x + secCurvCoord g K 0 2 x + secCurvCoord g K 1 2 x) = (37 / 50 : ℝ) ∧
     secCurvCoord g K 0 2 x * secCurvCoord g K 1 2 x - Koff ^ 2 = -(3 / 400 : ℝ))

```

### `E24` — E24: Twin Indefinite `Sym(2)` Warped Cone, Universal `-1/3` Anti-Scalar Duality, — `L = 3` Real Matrix Pullback & Infinite-Depth `cothScaled` Boundary-Layer Soliton
*File*: `TheoryLab/NNSubRiemannian/E24IndefTwinCone.lean` (2084 lines | 13 theorems, 2 lemmas, 5 defs)

```lean
theorem indefConeWarpSq_eq_cos_two_mul (m : ℕ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    indefConeWarpSq m φ =
      (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * φ) *
        (Real.cos φ ^ (m + 1) + Real.sin φ ^ (m + 1)) /
        (Real.cos φ ^ (m + 1) - Real.sin φ ^ (m + 1))

theorem indefCone_twin_product_identity (m : ℕ) {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    coneWarp m φ * indefConeWarp m φ = (2 / ((m + 1 : ℕ) : ℝ)) * Real.cos (2 * φ)

theorem indefCone_odd_reflection_duality {m : ℕ} (hm : Even m) (φ : ℝ) :
    indefConeWarpSq m φ = coneWarpSq m (-φ)

theorem indefCone_real_matrix_pullback {m : ℕ} (hm : Even m) {r φ : ℝ} (θ : ℝ)
    (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let L := m + 1
    let g := fun i : Fin 2 => if i = 0 then r * Real.cos φ else -(r * Real.sin φ)
    let dR := rot2Mat θ * Matrix.of ![![(L : ℝ) * r ^ m * Real.cos φ ^ L, 0],
                                       ![0, -((L : ℝ) * r ^ m * Real.sin φ ^ L)]] * (rot2Mat θ)ᵀ
    let dΦ := rot2Mat θ * Matrix.of ![![-(L : ℝ) * r ^ L * Real.cos φ ^ m * Real.sin φ, 0],
                                       ![0, -((L : ℝ) * r ^ L * Real.sin φ ^ m * Real.cos φ)]] * (rot2Mat θ)ᵀ
    let dΘ := rot2Mat θ * Matrix.of ![![0, r ^ L * (Real.cos φ ^ L + Real.sin φ ^ L)],
                                       ![r ^ L * (Real.cos φ ^ L + Real.sin φ ^ L), 0]] * (rot2Mat θ)ᵀ
    let P := fun (r' φ' θ' : ℝ) =>
      rot2Mat θ' * Matrix.of ![![(r' * Real.cos φ') ^ L, 0], ![0, (-(r' * Real.sin φ')) ^ L]] * (rot2Mat θ')ᵀ
    (∀ i j, HasDerivAt (fun x => P x φ θ i j) (dR i j) r) ∧
    (∀ i j, HasDerivAt (fun x => P r x θ i j) (dΦ i j) φ) ∧
    (∀ i j, HasDerivAt (fun x => P r φ x i j) (dΘ i j) θ) ∧
    frobInnerN dR (balancedMetricOp m (rot2Mat θ) g dR) = (L : ℝ) ∧
    frobInnerN dR (balancedMetricOp m (rot2Mat θ) g dΦ) = 0 ∧
    frobInnerN dΦ (balancedMetricOp m (rot2Mat θ) g dΦ) = (L : ℝ) * r ^ 2 ∧
    frobInnerN dR (balancedMetricOp m (rot2Mat θ) g dΘ) = 0 ∧
    frobInnerN dΦ (balancedMetricOp m (rot2Mat θ) g dΘ) = 0 ∧
    frobInnerN dΘ (balancedMetricOp m (rot2Mat θ) g dΘ) = (L : ℝ) * r ^ 2 * indefConeWarpSq m φ

theorem indefCone_curv_l1_and_l2 {r φ : ℝ} (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    indefConeWarp 0 φ = 2 * Real.sin (Real.pi / 4 + φ) ∧
    linkCurv (indefConeWarp 0) φ = 1 ∧
    (linkCurv (indefConeWarp 0) φ - 1) / (1 * r ^ 2) = 0 ∧
    indefConeWarp 1 φ = 1 ∧
    linkCurv (indefConeWarp 1) φ = 0 ∧
    (linkCurv (indefConeWarp 1) φ - 1) / (2 * r ^ 2) = -(1 / (2 * r ^ 2)) ∧
    (linkCurv (indefConeWarp 1) φ - 1) / (2 * r ^ 2) =
      -(1 / 3 : ℝ) * coneSecCurv 1 r φ

theorem indefCone_curv_l3 {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let t := Real.sin (2 * φ)
    let k3m := fun s : ℝ => (32 - 48 * s + s ^ 4) / (4 - s ^ 2) ^ 2
    indefConeWarpSq 2 φ = (2 / 3 : ℝ) * (1 + t) * (2 - t) / (2 + t) ∧
    linkCurv (indefConeWarp 2) φ = k3m t ∧
    StrictAntiOn k3m (Set.Ico 0 1) ∧
    k3m 0 = 2 ∧ k3m 1 = -(5 / 3 : ℝ) ∧
    (∃ t₁ ∈ Set.Ioo (1 / 3 : ℝ) (2 / 5 : ℝ), k3m t₁ = 1) ∧
    (∃ t₀ ∈ Set.Ioo (3 / 5 : ℝ) (7 / 10 : ℝ), k3m t₀ = 0)

theorem indefCone_curv_l4 {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let t := Real.sin (2 * φ)
    let k4m := fun s : ℝ => 4 * (2 - 4 * s ^ 2 + s ^ 4) / (2 - s ^ 2) ^ 2
    indefConeWarpSq 3 φ = (2 - t ^ 2) / 4 ∧
    linkCurv (indefConeWarp 3) φ = k4m t ∧
    StrictAntiOn k4m (Set.Icc 0 1) ∧
    k4m 0 = 2 ∧ k4m 1 = -4 ∧
    k4m (Real.sqrt (2 - 2 * Real.sqrt 6 / 3)) = 1 ∧
    k4m (Real.sqrt (2 - Real.sqrt 2)) = 0

theorem indefCone_riemann_exact (m : ℕ) {r φ : ℝ} (θ : ℝ)
    (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    let x : Fin 3 → ℝ := ![r, φ, θ]
    secCurvCoord (coneMetric L (indefConeWarp m)) (coneMetricInv L (indefConeWarp m)) 0 1 x = 0 ∧
    secCurvCoord (coneMetric L (indefConeWarp m)) (coneMetricInv L (indefConeWarp m)) 0 2 x = 0 ∧
    secCurvCoord (coneMetric L (indefConeWarp m)) (coneMetricInv L (indefConeWarp m)) 1 2 x =
      (linkCurv (indefConeWarp m) φ - 1) / (L * r ^ 2)

theorem indefCone_universal_anti_scalar_duality (m : ℕ) :
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    Filter.Tendsto (linkCurv (indefConeWarp m)) (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4)))
      (nhds ((4 - L ^ 2) / 3)) ∧
    (1 ≤ m → ((4 - L ^ 2) / 3 - 1) / (L ^ 2 - 1) = -(1 / 3 : ℝ))

theorem indefCone_rank1_limit_and_sign_flip {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r) :
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    Filter.Tendsto (linkCurv (indefConeWarp m)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) ∧
    ∃ φstar ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      (linkCurv (indefConeWarp m) φstar - 1) / (L * r ^ 2) = 0

theorem boundary_layer_soliton_laws :
    (∀ s : ℝ, 0 < s →
      linkCurv (fun t => Real.sqrt (t * Real.tanh t)) s = solitonKPlus s ∧
      linkCurv (fun t => Real.sqrt (cothScaled t)) s = solitonKMinus s ∧
      solitonKPlus s + solitonKMinus s = 1 / (2 * s ^ 2) - 2 / Real.sinh (2 * s) ^ 2 ∧
      0 < solitonKPlus s + solitonKMinus s) ∧
    Filter.Tendsto solitonKPlus (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    Filter.Tendsto solitonKMinus (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 3 : ℝ))) ∧
    Filter.Tendsto (fun s => s ^ 2 * solitonKPlus s) Filter.atTop (nhds (1 / 4 : ℝ)) ∧
    Filter.Tendsto (fun s => s ^ 2 * solitonKMinus s) Filter.atTop (nhds (1 / 4 : ℝ)) ∧
    (∃ sstar ∈ Set.Ioo (9 / 5 : ℝ) (2 : ℝ), solitonKMinus sstar = 0)

theorem indefCone_inf_depth_profiles {φ s : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) (hs : 0 < s) :
    Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) / 2) * indefConeWarpSq m φ)
      Filter.atTop (nhds (Real.cos (2 * φ))) ∧
    Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2 / 4) *
      coneWarpSq m (Real.pi / 4 - s / ((m + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (s * Real.tanh s)) ∧
    Filter.Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2 / 4) *
      indefConeWarpSq m (Real.pi / 4 - s / ((m + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (cothScaled s))

theorem indefCone_anti_scalar_witness_table :
    let Km := fun L : ℝ => (4 - L ^ 2) / 3
    let Kp := fun L : ℝ => L ^ 2
    Km 1 = 1 ∧ Km 2 = 0 ∧ Km 3 = -(5 / 3 : ℝ) ∧ Km 4 = -4 ∧ Km 5 = -7 ∧ Km 6 = -(32 / 3 : ℝ) ∧
    (Km 2 - 1) / (Kp 2 - 1) = -(1 / 3 : ℝ) ∧
    (Km 3 - 1) / (Kp 3 - 1) = -(1 / 3 : ℝ) ∧
    (Km 4 - 1) / (Kp 4 - 1) = -(1 / 3 : ℝ) ∧
    (Km 5 - 1) / (Kp 5 - 1) = -(1 / 3 : ℝ) ∧
    (Km 6 - 1) / (Kp 6 - 1) = -(1 / 3 : ℝ) ∧
    Filter.Tendsto (linkCurv (indefConeWarp 2)) (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4)))
      (nhds (-(5 / 3 : ℝ)))

```

### `E25` — E25: All-Depth Balanced Indefinite Matrix Pullback, Infinite-Depth Curvature Convergence — (Outer `1 + sec²(2φ)` Collapse & Boundary-Layer Solitons), Unique Sign-Flip Threshold `s*
*File*: `TheoryLab/NNSubRiemannian/E25AllDepthIndefAndSoliton.lean` (1691 lines | 5 theorems, 0 lemmas, 1 defs)

```lean
theorem indefCone_all_depth_real_matrix_pullback (m : ℕ) {r φ : ℝ} (θ : ℝ)
    (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let L := m + 1
    let g : Fin 2 → ℝ := fun i => if i = 0 then r * Real.cos φ else r * Real.sin φ
    let Q := rot2Mat θ
    let S := Q * Matrix.of ![![r * Real.cos φ, 0], ![0, r * Real.sin φ]] * Qᵀ
    let W := indefBalancedChain m r φ θ
    let P := fun (r' φ' θ' : ℝ) =>
      rot2Mat θ' * Matrix.of ![![(r' * Real.cos φ') ^ L, 0], ![0, -((r' * Real.sin φ') ^ L)]] * (rot2Mat θ')ᵀ
    let dR := Q * Matrix.of ![![(L : ℝ) * r ^ m * Real.cos φ ^ L, 0],
                              ![0, -((L : ℝ) * r ^ m * Real.sin φ ^ L)]] * Qᵀ
    let dΦ := Q * Matrix.of ![![-(L : ℝ) * r ^ L * Real.cos φ ^ m * Real.sin φ, 0],
                              ![0, -((L : ℝ) * r ^ L * Real.sin φ ^ m * Real.cos φ)]] * Qᵀ
    let dΘ := Q * Matrix.of ![![0, r ^ L * (Real.cos φ ^ L + Real.sin φ ^ L)],
                              ![r ^ L * (Real.cos φ ^ L + Real.sin φ ^ L), 0]] * Qᵀ
    deepRealize W = P r φ θ ∧
    Matrix.det (P r φ θ) < 0 ∧
    (∀ j : Fin m, deepImbalance W j = 0) ∧
    (∀ U V : Matrix (Fin 2) (Fin 2) ℝ, deepNTK2 W U V = frobInnerN U (balancedNtkOp m S V)) ∧
    (∀ i j, HasDerivAt (fun x => P x φ θ i j) (dR i j) r) ∧
    (∀ i j, HasDerivAt (fun x => P r x θ i j) (dΦ i j) φ) ∧
    (∀ i j, HasDerivAt (fun x => P r φ x i j) (dΘ i j) θ) ∧
    frobInnerN dR (balancedMetricOp m Q g dR) = (L : ℝ) ∧
    frobInnerN dR (balancedMetricOp m Q g dΦ) = 0 ∧
    frobInnerN dΦ (balancedMetricOp m Q g dΦ) = (L : ℝ) * r ^ 2 ∧
    frobInnerN dR (balancedMetricOp m Q g dΘ) = 0 ∧
    frobInnerN dΦ (balancedMetricOp m Q g dΘ) = 0 ∧
    frobInnerN dΘ (balancedMetricOp m Q g dΘ) = (L : ℝ) * r ^ 2 * indefConeWarpSq m φ

theorem indefCone_outer_curv_limit {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    Filter.Tendsto (fun m : ℕ => linkCurv (indefConeWarp m) φ)
      Filter.atTop (nhds (1 + 1 / Real.cos (2 * φ) ^ 2))

theorem boundary_layer_curv_convergence {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun m : ℕ =>
      linkCurv (coneWarp m) (Real.pi / 4 - s / ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (solitonKPlus s)) ∧
    Filter.Tendsto (fun m : ℕ =>
      linkCurv (indefConeWarp m) (Real.pi / 4 - s / ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (solitonKMinus s))

theorem soliton_exact_sos_and_unique_zero :
    (∀ s : ℝ, 0 < s →
      solitonKPlus s = (1 / (2 * s) - 1 / Real.sinh (2 * s)) ^ 2 + 1 / Real.cosh s ^ 2 ∧
      0 < solitonKPlus s ∧
      solitonKMinus s = (1 / (2 * s) + 1 / Real.sinh (2 * s)) ^ 2 - 1 / Real.sinh s ^ 2 ∧
      solitonKMinus s < solitonKPlus s) ∧
    (∃! sstar : ℝ, 0 < sstar ∧ solitonKMinus sstar = 0) ∧
    (∃ sstar ∈ Set.Ioo (15 / 8 : ℝ) (19 / 10 : ℝ),
      solitonKMinus sstar = 0 ∧
      (∀ s : ℝ, 0 < s → s < sstar → solitonKMinus s < 0) ∧
      (∀ s : ℝ, sstar < s → 0 < solitonKMinus s))

theorem e25_l2_arcsinh_bridge_and_witnesses (a : ℝ) (ha : a ≠ 0) :
    let r := Real.sqrt (2 * |a|)
    let uPlus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    let uMinus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    let K02 := fun c : ℝ =>
      secCurvPlane (fun y => arcsinhG c (WithLp.toLp 2 y))
        (fun y => arcsinhK c (WithLp.toLp 2 y)) uPlus e2 ![a, -a, 0]
    let Rscal := fun c : ℝ =>
      2 * (secCurvPlane (fun y => arcsinhG c (WithLp.toLp 2 y))
              (fun y => arcsinhK c (WithLp.toLp 2 y)) uPlus uMinus ![a, -a, 0] +
           K02 c +
           secCurvPlane (fun y => arcsinhG c (WithLp.toLp 2 y))
              (fun y => arcsinhK c (WithLp.toLp 2 y)) uMinus e2 ![a, -a, 0])
    ((linkCurv (indefConeWarp 1) (Real.pi / 8) - 1) / (2 * r ^ 2) = -(1 / (4 * |a|)) ∧
      Filter.Tendsto K02 (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (4 * |a|)))) ∧
      Filter.Tendsto Rscal (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (2 * |a|))))) ∧
    (deepRealize (indefBalancedChain 1 (Real.sqrt 2) (Real.pi / 4) 0) =
      Matrix.of ![![1, 0], ![0, -1]] ∧
      ∀ j : Fin 1, deepImbalance (indefBalancedChain 1 (Real.sqrt 2) (Real.pi / 4) 0) j = 0) ∧
    solitonKMinus 1 < 0 ∧ 0 < solitonKMinus 2 ∧ solitonKMinus 2 < solitonKMinus 3

```

## === Pillar `A` (41 modules) ===

### `A01` — A01 (Pillar 4.1): Softmax Information Geometry & Attention Coupling
*File*: `TheoryLab/NNSubRiemannian/A01SoftmaxGeometry.lean` (951 lines | 15 theorems, 9 lemmas, 10 defs)

```lean
theorem softmaxEucl_add_smul_ones {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) (c : ℝ) :
    softmaxEucl (z + c • onesVec_a01) = softmaxEucl z

theorem hasFDerivAt_softmaxEucl {T : ℕ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt softmaxEucl (softmaxJac (fun k => softmaxEucl z k)) z

theorem contDiff_softmaxEucl {T : ℕ} (hT : 0 < T) {n : WithTop ℕ∞} :
    ContDiff ℝ n (softmaxEucl (T := T))

theorem inner_softmaxJac_eq_pCov {T : ℕ} {p : Fin T → ℝ} (hsum : ∑ k : Fin T, p k = 1)
    (u v : EuclideanSpace ℝ (Fin T)) :
    inner ℝ u (softmaxJac p v) = pCov p (fun i => u i) (fun i => v i)

theorem softmaxJac_symm_and_psd {T : ℕ} {p : Fin T → ℝ}
    (hnonneg : ∀ i, 0 ≤ p i) (hsum : ∑ k : Fin T, p k = 1)
    (u v : EuclideanSpace ℝ (Fin T)) :
    inner ℝ u (softmaxJac p v) = inner ℝ (softmaxJac p u) v ∧
    0 ≤ inner ℝ u (softmaxJac p u)

theorem softmax_vertSpace_eq_span_ones {T : ℕ} (hT : 0 < T)
    (z v : EuclideanSpace ℝ (Fin T)) :
    v ∈ vertSpace softmaxEucl z ↔ ∃ c : ℝ, v = c • onesVec_a01

theorem softmax_horizField_and_ntk2 {T : ℕ} (hT : 0 < T)
    (z a b : EuclideanSpace ℝ (Fin T)) :
    horizField softmaxEucl a z = softmaxJac (fun k => softmaxEucl z k) a ∧
    ntk2 softmaxEucl z a b =
      inner ℝ (softmaxJac (fun k => softmaxEucl z k) a)
        (softmaxJac (fun k => softmaxEucl z k) b)

theorem softmaxJac_trace_and_frob_bounds {T : ℕ} (hT : 0 < T) {p : Fin T → ℝ}
    (hnonneg : ∀ i, 0 ≤ p i) (hsum : ∑ k : Fin T, p k = 1) :
    (∑ i : Fin T, softmaxJac p (stdE i) i = 1 - ∑ i : Fin T, p i ^ 2) ∧
    (0 ≤ 1 - ∑ i : Fin T, p i ^ 2) ∧
    (1 - ∑ i : Fin T, p i ^ 2 ≤ 1 - 1 / (T : ℝ)) ∧
    ((1 - ∑ i : Fin T, p i ^ 2) -
        ∑ i : Fin T, ∑ j : Fin T, (softmaxJac p (stdE j) i) ^ 2 =
      ∑ i : Fin T, p i * (1 - p i) ^ 2 +
        ∑ i : Fin T, p i * (p i - ∑ k : Fin T, p k ^ 2) ^ 2) ∧
    (∑ i : Fin T, ∑ j : Fin T, (softmaxJac p (stdE j) i) ^ 2 ≤
      1 - ∑ i : Fin T, p i ^ 2)

theorem logSumExp_gradient_and_hessian {T : ℕ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin T)) :
    gradient logSumExp z = softmaxEucl z ∧
    fderiv ℝ (gradient logSumExp) z = softmaxJac (fun k => softmaxEucl z k)

theorem negEntropy_hessian_and_fisherRao_duality {T : ℕ}
    {p : EuclideanSpace ℝ (Fin T)}
    (hpos : ∀ i, 0 < p i) :
    (gradient negEntropy p = WithLp.toLp 2 (fun i => Real.log (p i) + 1)) ∧
    (fderiv ℝ (gradient negEntropy) p = fisherRaoOp (fun i => p i)) ∧
    (∀ v : EuclideanSpace ℝ (Fin T), ∑ i : Fin T, v i = 0 →
      softmaxJac (fun i => p i) (fisherRaoOp (fun i => p i) v) = v) ∧
    (∀ w : EuclideanSpace ℝ (Fin T),
      fisherRaoOp (fun i => p i) (softmaxJac (fun i => p i) w) =
        w - pMean (fun i => p i) (fun i => w i) • onesVec_a01)

theorem softmax_horizField_deriv_eq_pCum3 {T : ℕ} (hT : 0 < T)
    (z a b w : EuclideanSpace ℝ (Fin T)) :
    inner ℝ b (fderiv ℝ (horizField softmaxEucl a) z w) =
      pCum3 (fun k => softmaxEucl z k) (fun k => a k) (fun k => b k) (fun k => w k)

theorem softmax_vertCoupling_eq_zero {T : ℕ} (hT : 0 < T)
    (z a b : EuclideanSpace ℝ (Fin T)) :
    vertCoupling softmaxEucl z a b = 0 ∧
    vertCouplingPlus softmaxEucl z a b = 0 ∧
    vertCouplingMinus softmaxEucl z a b = 0

theorem softmax_collapse_exponential_bound {T : ℕ} (hT : 0 < T)
    (z : Fin T → ℝ) (i₀ : Fin T) (Δ : ℝ)
    (hgap : ∀ j : Fin T, j ≠ i₀ → Δ ≤ z i₀ - z j) :
    (∀ j : Fin T, j ≠ i₀ → softmaxVec z j ≤ Real.exp (-Δ)) ∧
    (1 - softmaxVec z i₀ ≤ ((T : ℝ) - 1) * Real.exp (-Δ)) ∧
    (1 - ∑ k : Fin T, softmaxVec z k ^ 2 ≤ 2 * ((T : ℝ) - 1) * Real.exp (-Δ))

theorem qknorm_temperature_lock_theorem {T d : ℕ} (hT : 2 ≤ T)
    (q : EuclideanSpace ℝ (Fin d)) (K : Fin T → EuclideanSpace ℝ (Fin d))
    {τ R_q R_k : ℝ} (hτ : 0 < τ) (hRq : 0 ≤ R_q)
    (hq : ‖q‖ ≤ R_q) (hK : ∀ j, ‖K j‖ ≤ R_k) :
    let z : Fin T → ℝ := fun j => inner ℝ q (K j) / τ
    let p : Fin T → ℝ := softmaxVec z
    let m : ℝ := (1 + ((T : ℝ) - 1) * Real.exp (2 * R_q * R_k / τ))⁻¹
    0 < m ∧
    (∀ j : Fin T, m ≤ p j) ∧
    (((T : ℝ) - 1) * m ≤ 1 - ∑ k : Fin T, p k ^ 2) ∧
    (((T : ℝ) - 1) * m ≤ shannonEntropy p)

theorem softmax_a01_witnesses :
    let z0 : EuclideanSpace ℝ (Fin 2) := 0
    let z1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 3, 0]
    let p0 : Fin 2 → ℝ := fun k => softmaxEucl z0 k
    let p1 : Fin 2 → ℝ := fun k => softmaxEucl z1 k
    (p0 0 = 1 / 2 ∧ p0 1 = 1 / 2 ∧
      ∑ i : Fin 2, softmaxJac p0 (stdE i) i = 1 / 2 ∧
      pCum3 p0 (fun k => stdE 0 k) (fun k => stdE 0 k) (fun k => stdE 0 k) = 0 ∧
      shannonEntropy p0 = Real.log 2) ∧
    (p1 0 = 3 / 4 ∧ p1 1 = 1 / 4 ∧
      ∑ i : Fin 2, softmaxJac p1 (stdE i) i = 3 / 8 ∧
      pCum3 p1 (fun k => stdE 0 k) (fun k => stdE 0 k) (fun k => stdE 0 k) = -3 / 32) ∧
    (let q : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
     let K : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
       ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
     let pK := softmaxVec (fun j : Fin 2 => inner ℝ q (K j) / 1)
     (1 + Real.exp 2)⁻¹ ≤ pK 0 ∧ (1 + Real.exp 2)⁻¹ ≤ pK 1 ∧
     (1 + Real.exp 2)⁻¹ ≤ 1 - ∑ k : Fin 2, pK k ^ 2 ∧
     (1 + Real.exp 2)⁻¹ ≤ shannonEntropy pK)

```

### `A02` — A02 (Pillar 4.2): Multi-Neuron Nonlinear Competition & Feature Specialization (`m ≥ 2`)
*File*: `TheoryLab/NNSubRiemannian/A02MultiNeuronCompetition.lean` (740 lines | 8 theorems, 0 lemmas, 3 defs)

```lean
theorem twoLayer_mem_vertSpace_iff {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, DifferentiableAt ℝ σ (preActCLM X j α θ))
    (v : TwoLayerParam m d) :
    v ∈ vertSpace (twoLayerNet σ X) θ ↔
      ∀ α : Fin N,
        ∑ j : Fin m, (v (Sum.inl j) * σ (preActCLM X j α θ) +
          θ (Sum.inl j) * deriv σ (preActCLM X j α θ) * preActCLM X j α v) = 0

theorem multiNeuron_inner_vertCouplingMinus_decomp {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (u w : EuclideanSpace ℝ (Fin N))
    {v : TwoLayerParam m d} (hv : v ∈ vertSpace (twoLayerNet σ X) θ) :
    inner ℝ v (vertCouplingMinus (twoLayerNet σ X) θ u w) =
      (2⁻¹ : ℝ) * ∑ j : Fin m, ∑ k : Fin d,
        v (Sum.inr (j, k)) *
          (actS σ X θ w j * featG σ X θ u j k - actS σ X θ u j * featG σ X θ w j k) +
      (2⁻¹ : ℝ) * ∑ j : Fin m, θ (Sum.inl j) ^ 2 * ∑ k : Fin d,
        v (Sum.inr (j, k)) *
          ∑ k' : Fin d,
            (curvH σ X θ u j k k' * featG σ X θ w j k' -
              curvH σ X θ w j k k' * featG σ X θ u j k')

theorem twin_neuron_splitting_mode_holonomy {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (hw_eq : ∀ k : Fin d, θ (Sum.inr (j₁, k)) = θ (Sum.inr (j₂, k)))
    (ha₁ : θ (Sum.inl j₁) ≠ 0) (ha₂ : θ (Sum.inl j₂) ≠ 0)
    (h : Fin d → ℝ) (u w : EuclideanSpace ℝ (Fin N)) :
    let v := splitModeVec j₁ j₂ (θ (Sum.inl j₁)) (θ (Sum.inl j₂)) h
    v ∈ vertSpace (twoLayerNet σ X) θ ∧
    inner ℝ v (vertCouplingMinus (twoLayerNet σ X) θ u w) =
      (2⁻¹ : ℝ) * ((θ (Sum.inl j₁))⁻¹ - (θ (Sum.inl j₂))⁻¹) *
        ∑ k : Fin d, h k *
          (actS σ X θ w j₁ * featG σ X θ u j₁ k - actS σ X θ u j₁ * featG σ X θ w j₁ k) +
      (2⁻¹ : ℝ) * (θ (Sum.inl j₁) - θ (Sum.inl j₂)) *
        ∑ k : Fin d, h k *
          ∑ k' : Fin d,
            (curvH σ X θ u j₁ k k' * featG σ X θ w j₁ k' -
              curvH σ X θ w j₁ k k' * featG σ X θ u j₁ k')

theorem twin_neuron_horizField_eq {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, DifferentiableAt ℝ σ (preActCLM X j α θ))
    {j₁ j₂ : Fin m}
    (ha_eq : θ (Sum.inl j₁) = θ (Sum.inl j₂))
    (hw_eq : ∀ k : Fin d, θ (Sum.inr (j₁, k)) = θ (Sum.inr (j₂, k)))
    (u : EuclideanSpace ℝ (Fin N)) :
    horizField (twoLayerNet σ X) u θ (Sum.inl j₁) =
      horizField (twoLayerNet σ X) u θ (Sum.inl j₂) ∧
    ∀ k : Fin d,
      horizField (twoLayerNet σ X) u θ (Sum.inr (j₁, k)) =
        horizField (twoLayerNet σ X) u θ (Sum.inr (j₂, k))

theorem twin_neuron_competition_bifurcation {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (ha_eq : θ (Sum.inl j₁) = θ (Sum.inl j₂))
    (hw_eq : ∀ k : Fin d, θ (Sum.inr (j₁, k)) = θ (Sum.inr (j₂, k)))
    (u : EuclideanSpace ℝ (Fin N)) (δa : ℝ) (δw : Fin d → ℝ) :
    let δ := twinPerturb j₁ j₂ δa δw
    let Da : ℝ := ∑ k : Fin d, featG σ X θ u j₁ k * δw k
    let Dw : Fin d → ℝ := fun k =>
      δa * featG σ X θ u j₁ k +
        θ (Sum.inl j₁) * ∑ k' : Fin d, curvH σ X θ u j₁ k k' * δw k'
    HasDerivAt (fun t : ℝ =>
        (horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inl j₁) -
         horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inl j₂)) / 2) Da 0 ∧
    (∀ k : Fin d, HasDerivAt (fun t : ℝ =>
        (horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inr (j₁, k)) -
         horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inr (j₂, k))) / 2) (Dw k) 0) ∧
    (δa * Da + ∑ k : Fin d, δw k * Dw k =
      2 * δa * ∑ k : Fin d, featG σ X θ u j₁ k * δw k +
      θ (Sum.inl j₁) * ∑ α : Fin N,
        u α * deriv (deriv σ) (preActCLM X j₁ α θ) * (∑ k : Fin d, δw k * X α k) ^ 2)

theorem homogeneous_neuron_balance_hasDerivAt_zero {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (p : ℝ) (j : Fin m)
    (θ : ℝ → TwoLayerParam m d) (u : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (hσ : ∀ j' α, DifferentiableAt ℝ σ (preActCLM X j' α (θ t)))
    (hhom : ∀ α : Fin N,
      preActCLM X j α (θ t) * deriv σ (preActCLM X j α (θ t)) = p * σ (preActCLM X j α (θ t)))
    (hflow : HasDerivAt θ (horizField (twoLayerNet σ X) (u t) (θ t)) t) :
    HasDerivAt (fun s => neuronBalance p (θ s) j) 0 t

theorem homogeneous_neuron_balance_const_open {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (p : ℝ) (j : Fin m)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → TwoLayerParam m d) (u : ℝ → EuclideanSpace ℝ (Fin N))
    (hσ : ∀ t ∈ s, ∀ j' α, DifferentiableAt ℝ σ (preActCLM X j' α (θ t)))
    (hhom : ∀ t ∈ s, ∀ α : Fin N,
      preActCLM X j α (θ t) * deriv σ (preActCLM X j α (θ t)) = p * σ (preActCLM X j α (θ t)))
    (hflow : ∀ t ∈ s, HasDerivAt θ (horizField (twoLayerNet σ X) (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    neuronBalance p (θ t₁) j = neuronBalance p (θ t₂) j

theorem multiNeuron_a02_witnesses :
    (let X1 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
     let θ1 : TwoLayerParam 2 2 :=
       twoLayerVec ![2, 1] ![fun k => if k = 0 then 1 else 0, fun k => if k = 0 then 1 else 0]
     let v1 := splitModeVec (0 : Fin 2) 1 2 1 (fun k => if k = 1 then 1 else 0)
     v1 ∈ vertSpace (twoLayerNet id X1) θ1 ∧
     inner ℝ v1 (vertCouplingMinus (twoLayerNet id X1) θ1 (stdE 0) (stdE 1)) = 1 / 4) ∧
    (let X2 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1]]
     let θ2 : TwoLayerParam 2 2 :=
       twoLayerVec ![1, 1] ![fun k => if k = 0 then 1 else 0, fun k => if k = 0 then 1 else 0]
     let u2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
     let δw2 : Fin 2 → ℝ := fun k => if k = 1 then 1 else 0
     ∀ c : ℝ,
       let σc : ℝ → ℝ := fun z => z + (c / 2) * z ^ 2
       (∑ k : Fin 2, featG σc X2 θ2 u2 0 k * δw2 k = 0) ∧
       (θ2 (Sum.inl 0) * ∑ α : Fin 2,
         u2 α * deriv (deriv σc) (preActCLM X2 0 α θ2) * (∑ k : Fin 2, δw2 k * X2 α k) ^ 2 =
         2 * c)) ∧
    ((∀ z : ℝ, z * deriv (fun t : ℝ => t) z = 1 * z) ∧
     (∀ z : ℝ, z * deriv (fun t : ℝ => t ^ 2) z = 2 * z ^ 2))

```

### `A03` — A03 (Pillar 4.3): Deep Residual Chains (ResNet Propagation & Branch-Scaling Geometry)
*File*: `TheoryLab/NNSubRiemannian/A03DeepResidualChains.lean` (502 lines | 10 theorems, 4 lemmas, 7 defs)

```lean
theorem resRealize_zero_eq_one {L d : ℕ} (α : ℝ) :
    resRealize (L := L) (d := d) α 0 = 1

theorem resRealize_adjoint {L d : ℕ} (α : ℝ)
    (W δW : Fin L → Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin d) (Fin d) ℝ) :
    frobInner U (resDRealize α W δW) =
      ∑ k : Fin L, frobInner (resHorizStep α W U k) (δW k)

theorem resNTK2_at_zero_vs_product {L d : ℕ} (α : ℝ) (U V : Matrix (Fin d) (Fin d) ℝ) :
    resNTK2 (L := L) α 0 U V = (L : ℝ) * α ^ 2 * frobInner U V

theorem product_horizStep_zero_at_origin {m d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (k : Fin (m + 2)) :
    deepHorizStep (L := m + 2) (dims := fun _ => d) (0 : DeepWeights (m + 2) (fun _ => d) ℝ) U k = 0

theorem resNTK2_sqrt_scaling_at_zero {L d : ℕ} (hL : 0 < L)
    (U V : Matrix (Fin d) (Fin d) ℝ) :
    resNTK2 (L := L) (1 / Real.sqrt (L : ℝ)) 0 U V = frobInner U V

theorem nonlinear_resChain_ode_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} (hL : 0 < L) (f : ℕ → E → E) (h₀ : E) {M B : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : ∀ k < L, ∀ x : E, ‖f k x‖ ≤ M * ‖x‖ + B) :
    ‖nonlinearResState (1 / (L : ℝ)) f h₀ L‖ ≤
      (1 + M / (L : ℝ)) ^ L * (‖h₀‖ + B) ∧
    ‖nonlinearResState (1 / (L : ℝ)) f h₀ L‖ ≤
      Real.exp M * (‖h₀‖ + B)

theorem resnet_aligned_branch_trichotomy {c : ℝ} (hc : 0 < c) :
    (∀ L : ℕ, 1 + (L : ℝ) * c ≤ (1 + c) ^ L) ∧
    (∀ L : ℕ, 0 < L → (1 + c / (L : ℝ)) ^ L ≤ Real.exp c) ∧
    Filter.Tendsto (fun L : ℕ => (1 + c / (L : ℝ)) ^ L) Filter.atTop (nhds (Real.exp c))

theorem resImbalance_expand {m d : ℕ} (α : ℝ)
    (W : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) (j : Fin m) :
    resImbalance α W j =
      α • (W j.castSucc + (W j.castSucc)ᵀ - W j.succ - (W j.succ)ᵀ) +
      α ^ 2 • (W j.castSucc * (W j.castSucc)ᵀ - (W j.succ)ᵀ * W j.succ)

theorem resImbalance_const_of_horizFlow_open {m d : ℕ} (α : ℝ)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ)
    (U : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hflow : ∀ t ∈ s, ∀ k a b,
      HasDerivAt (fun τ => W τ k a b) (resHorizStep α (W t) (U t) k a b) t)
    (j : Fin m) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    resImbalance α (W t₁) j = resImbalance α (W t₂) j

theorem resnet_a03_witnesses :
    (let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
     resNTK2 (L

```

### `A04` — A04 (Pillar 4.4): Softmax Cross-Entropy Loss Geometry, Sharp Smoothness & Implicit Margin Bias
*File*: `TheoryLab/NNSubRiemannian/A04CrossEntropyGeometry.lean` (1057 lines | 6 theorems, 4 lemmas, 4 defs)

```lean
theorem crossEntropy_deriv_and_hessian {T : ℕ} (hT : 0 < T)
    (y z : EuclideanSpace ℝ (Fin T)) :
    ((∑ i : Fin T, y i = 1) → ∀ c : ℝ,
      crossEntropy y (z + c • onesVec_a01) = crossEntropy y z) ∧
    HasGradientAt (crossEntropy y) (softmaxEucl z - y) z ∧
    gradient (crossEntropy y) z = softmaxEucl z - y ∧
    fderiv ℝ (gradient (crossEntropy y)) z = softmaxJac (fun k => softmaxEucl z k) ∧
    ((∀ i : Fin T, 0 < y i) → (∑ i : Fin T, y i = 1) →
      crossEntropy y z = klDiv_a04 (fun i => y i) (fun i => softmaxEucl z i) +
        shannonEntropy (fun i => y i)) ∧
    (∀ c : Fin T, crossEntropy (stdE c) z = -Real.log (softmaxEucl z c))

theorem softmaxJac_sharp_eigen_bound {T : ℕ} (hT : 0 < T)
    {p : Fin T → ℝ} (hnn : ∀ i : Fin T, 0 ≤ p i) (hsum : ∑ i : Fin T, p i = 1) :
    (∃ i₀ : Fin T, (∀ i : Fin T, p i ≤ p i₀) ∧
      ∀ v : EuclideanSpace ℝ (Fin T),
        inner ℝ v (softmaxJac p v) ≤ effSharpness (p i₀) * ‖v‖ ^ 2) ∧
    (∀ v : EuclideanSpace ℝ (Fin T),
      inner ℝ v (softmaxJac p v) ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2)

theorem crossEntropy_descent_lemma {T : ℕ} (hT : 0 < T) (y z : EuclideanSpace ℝ (Fin T)) :
    (∀ d : EuclideanSpace ℝ (Fin T),
      crossEntropy y (z + d) ≤
        crossEntropy y z + inner ℝ (softmaxEucl z - y) d + (1 / 4 : ℝ) * ‖d‖ ^ 2) ∧
    (∀ η : ℝ,
      let g := softmaxEucl z - y
      crossEntropy y (z - η • g) ≤ crossEntropy y z - η * (1 - η / 4) * ‖g‖ ^ 2) ∧
    (∀ c : Fin T,
      let p := softmaxEucl z
      ‖p - stdE c‖ ^ 2 ≤ 2 * (1 - p c) ^ 2 ∧
      2 * (1 - p c) ^ 2 ≤ 2 * (1 - p c) ∧
      2 * (1 - p c) ≤ 2 * crossEntropy (stdE c) z)

theorem onehot_vs_label_smoothing {T : ℕ} (hT : 2 ≤ T) (c : Fin T) :
    (∀ z : EuclideanSpace ℝ (Fin T), 0 < crossEntropy (stdE c) z) ∧
    (∀ (z : EuclideanSpace ℝ (Fin T)) (γ : ℝ),
      (∀ j : Fin T, j ≠ c → γ ≤ z c - z j) →
      (∃ j₀ : Fin T, j₀ ≠ c ∧ z c - z j₀ = γ) →
      Real.log (1 + Real.exp (-γ)) ≤ crossEntropy (stdE c) z ∧
      crossEntropy (stdE c) z ≤ Real.log (1 + ((T : ℝ) - 1) * Real.exp (-γ))) ∧
    (∀ u : EuclideanSpace ℝ (Fin T), (∀ j : Fin T, j ≠ c → u j < u c) →
      Tendsto (fun t : ℝ => crossEntropy (stdE c) (t • u)) atTop (nhds 0)) ∧
    (∀ z_seq : ℕ → EuclideanSpace ℝ (Fin T),
      Tendsto (fun n => crossEntropy (stdE c) (z_seq n)) atTop (nhds 0) →
      Tendsto (fun n => softmaxEucl (z_seq n) c) atTop (nhds 1) ∧
      Tendsto (fun n => ∑ i : Fin T, softmaxJac (fun k => softmaxEucl (z_seq n) k) (stdE i) i)
        atTop (nhds 0)) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < 1 →
      let y := labelSmoothTarget c ε
      let z_star : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 (fun i => Real.log (y i))
      gradient (crossEntropy y) z_star = 0 ∧
      (∀ j : Fin T, j ≠ c → z_star c - z_star j = Real.log (1 + (T : ℝ) * (1 - ε) / ε)) ∧
      (∀ z : EuclideanSpace ℝ (Fin T), crossEntropy y z_star ≤ crossEntropy y z) ∧
      (∀ z : EuclideanSpace ℝ (Fin T),
        crossEntropy y z = crossEntropy y z_star ↔ softmaxEucl z = y))

theorem linear_ce_separable_norm_growth {T S d : ℕ} (hT : 2 ≤ T) (hS : 0 < S)
    (x : Fin S → EuclideanSpace ℝ (Fin d)) (c : Fin S → Fin T) :
    let logits : (Fin T → EuclideanSpace ℝ (Fin d)) → Fin S → EuclideanSpace ℝ (Fin T) :=
      fun W s => WithLp.toLp 2 (fun i => inner ℝ (W i) (x s))
    let loss : (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun W => (S : ℝ)⁻¹ * ∑ s : Fin S, crossEntropy (stdE (c s)) (logits W s)
    (∀ W, 0 < loss W) ∧
    (∀ (U : Fin T → EuclideanSpace ℝ (Fin d)) (γ : ℝ), 0 < γ →
      (∀ s : Fin S, ∀ j : Fin T, j ≠ c s → γ ≤ inner ℝ (U (c s)) (x s) - inner ℝ (U j) (x s)) →
      (∀ t : ℝ, 0 ≤ t → loss (fun i => t • U i) ≤
        Real.log (1 + ((T : ℝ) - 1) * Real.exp (-(t * γ)))) ∧
      Tendsto (fun t : ℝ => loss (fun i => t • U i)) atTop (nhds 0)) ∧
    (∀ W_seq : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)),
      Tendsto (fun n => loss (W_seq n)) atTop (nhds 0) →
      Tendsto (fun n => ∑ i : Fin T, ‖W_seq n i‖ ^ 2) atTop atTop)

theorem crossEntropy_a04_witnesses :
    (let p0 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
     inner ℝ v (softmaxJac p0 v) = (1 / 2 : ℝ) * ‖v‖ ^ 2 ∧
     effSharpness (1 / 2) = 1 / 2) ∧
    (let z1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 3, 0]
     let p1 := softmaxEucl z1
     effSharpness (p1 0) = 3 / 8 ∧
     crossEntropy (stdE 0) z1 = Real.log (4 / 3) ∧
     ‖p1 - stdE 0‖ ^ 2 = 1 / 8 ∧
     2 * (1 - p1 0) ^ 2 = 1 / 8) ∧
    (let y := labelSmoothTarget (T := 2) 0 (1 / 10)
     let z_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i => Real.log (y i))
     y 0 = 19 / 20 ∧ y 1 = 1 / 20 ∧
     z_star 0 - z_star 1 = Real.log 19 ∧
     gradient (crossEntropy y) z_star = 0 ∧
     (∀ t : ℝ, 0 < crossEntropy (stdE 0) (t • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)))) ∧
     Tendsto (fun t : ℝ =>
       crossEntropy (stdE 0) (t • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))))
       atTop (nhds 0))

```

### `A05` — A05 (Pillar 4.5): Rotary Position Embedding (RoPE) Geometry, QK-Norm Lock & Conformal Symmetry Breaking
*File*: `TheoryLab/NNSubRiemannian/A05RoPEGeometry.lean` (598 lines | 5 theorems, 2 lemmas, 11 defs)

```lean
theorem rope_group_and_relative_invariance {F : ℕ} (θ : Fin F → ℝ) :
    (∀ α β : ℝ, ∀ v : ℝ × ℝ, ropeRot (α + β) v = ropeRot α (ropeRot β v)) ∧
    (∀ α : ℝ, ∀ v : ℝ × ℝ, pairNormSq (ropeRot α v) = pairNormSq v) ∧
    (∀ (m n : ℝ) (q k : Fin F → ℝ × ℝ),
      ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ n k) =
        ropeInner_a05 q (ropeApply_a05 θ (n - m) k)) ∧
    (∀ (m n t : ℝ) (q k : Fin F → ℝ × ℝ),
      ropeInner_a05 (ropeApply_a05 θ (m + t) q) (ropeApply_a05 θ (n + t) k) =
        ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ n k)) ∧
    (∀ {T : ℕ} (m t τ : ℝ) (n : Fin T → ℝ) (q : Fin F → ℝ × ℝ) (K : Fin T → Fin F → ℝ × ℝ),
      softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ (m + t) q) (ropeApply_a05 θ (n j + t) (K j)) / τ) =
      softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ (n j) (K j)) / τ)) ∧
    (∀ {T : ℕ}, 2 ≤ T → ∀ {τ R_q R_k : ℝ}, 0 < τ → 0 ≤ R_q →
      ∀ (m : ℝ) (n : Fin T → ℝ) (q : Fin F → ℝ × ℝ) (K : Fin T → Fin F → ℝ × ℝ),
        ropeNormSq q ≤ R_q ^ 2 →
        (∀ j : Fin T, ropeNormSq (K j) ≤ R_k ^ 2) →
        0 ≤ R_k →
        let p := softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ (n j) (K j)) / τ)
        let floor := (1 + ((T : ℝ) - 1) * Real.exp (2 * R_q * R_k / τ))⁻¹
        0 < floor ∧
        (∀ j : Fin T, floor ≤ p j) ∧
        ((T : ℝ) - 1) * floor ≤ 1 - ∑ k : Fin T, p k ^ 2 ∧
        ((T : ℝ) - 1) * floor ≤ shannonEntropy p)

theorem rope_calculus_and_lipschitz :
    (∀ v : ℝ × ℝ, sympJ (sympJ v) = -v ∧ pairInner v (sympJ v) = 0 ∧
      pairNormSq (sympJ v) = pairNormSq v) ∧
    (∀ (θ : ℝ) (q k : ℝ × ℝ) (δ : ℝ),
      HasDerivAt (fun t : ℝ => pairInner q (ropeRot (t * θ) k))
        (θ * pairInner q (sympJ (ropeRot (δ * θ) k))) δ ∧
      HasDerivAt (fun t : ℝ => θ * pairInner q (sympJ (ropeRot (t * θ) k)))
        (-(θ ^ 2) * pairInner q (ropeRot (δ * θ) k)) δ) ∧
    (∀ (m n : ℝ) (q k : ℝ × ℝ) (θ : ℝ),
      HasDerivAt (fun ω : ℝ => pairInner (ropeRot (m * ω) q) (ropeRot (n * ω) k))
        ((n - m) * pairInner q (sympJ (ropeRot ((n - m) * θ) k))) θ) ∧
    (∀ (α : ℝ) (q k : ℝ × ℝ),
      |pairInner q (ropeRot α k) - pairInner q k| ≤
        |α| * Real.sqrt (pairNormSq q) * Real.sqrt (pairNormSq k))

theorem rope_kernel_psd_and_dirichlet {F : ℕ} (hF : 0 < F) (θ : Fin F → ℝ) :
    ropeKernel θ 0 = 1 ∧
    (∀ δ : ℝ, |ropeKernel θ δ| ≤ 1 ∧ ropeKernel θ (-δ) = ropeKernel θ δ) ∧
    (∀ δ : ℝ, (∃ f : Fin F, Real.cos (δ * θ f) < 1) → ropeKernel θ δ < 1) ∧
    (∀ {S : ℕ} (c m : Fin S → ℝ),
      0 ≤ ∑ i : Fin S, ∑ j : Fin S, c i * c j * ropeKernel θ (m j - m i)) ∧
    (∀ ω δ : ℝ,
      Real.sin (δ * ω / 2) * (∑ f : Fin F, Real.cos ((f.val : ℝ) * (δ * ω))) =
        Real.sin ((F : ℝ) * (δ * ω) / 2) * Real.cos (((F : ℝ) - 1) * (δ * ω) / 2)) ∧
    (∀ ω δ : ℝ, Real.sin (δ * ω / 2) ≠ 0 →
      |ropeKernel (fun f : Fin F => (f.val : ℝ) * ω) δ| ≤
        ((F : ℝ) * |Real.sin (δ * ω / 2)|)⁻¹)

theorem rope_conformal_symmetry_dichotomy (M : Matrix (Fin 2) (Fin 2) ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    (∀ (m n : ℝ) (q k : ℝ × ℝ),
      let a := (M 0 0 + M 1 1) / 2
      let b := (M 0 1 - M 1 0) / 2
      let c := (M 0 0 - M 1 1) / 2
      let d := (M 0 1 + M 1 0) / 2
      ropeBilinScore M θ m n q k =
        pairInner q (ropeRot ((n - m) * θ) (a * k.1 + b * k.2, -b * k.1 + a * k.2)) +
        pairInner q (ropeRot (-(m + n) * θ) (c * k.1 + d * k.2, d * k.1 - c * k.2))) ∧
    ((∀ m n t : ℝ, ∀ q k : ℝ × ℝ,
        ropeBilinScore M θ (m + t) (n + t) q k = ropeBilinScore M θ m n q k) ↔
      (M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0)) ∧
    ((∀ v : ℝ × ℝ, sympJ (mat2Apply M v) = mat2Apply M (sympJ v)) ↔
      (M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0))

theorem rope_a05_witnesses :
    (ropeKernel (fun f : Fin 4 => (f.val : ℝ) * (Real.pi / 2)) 1 = 0) ∧
    (let M : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 1]]
     ropeBilinScore M (Real.pi / 2) 0 0 (1, 0) (1, 0) = 2 ∧
     ropeBilinScore M (Real.pi / 2) 1 1 (1, 0) (1, 0) = 1 ∧
     ropeBilinScore M (Real.pi / 2) 1 1 (1, 0) (1, 0) ≠
       ropeBilinScore M (Real.pi / 2) 0 0 (1, 0) (1, 0)) ∧
    (∀ (m : ℝ) (n : Fin 2 → ℝ),
      let p := softmaxVec (fun j : Fin 2 =>
        ropeInner_a05 (ropeApply_a05 (fun _ : Fin 1 => (1 : ℝ)) m (fun _ => (1, 0)))
                  (ropeApply_a05 (fun _ : Fin 1 => (1 : ℝ)) (n j) (fun _ => if j = 0 then (1, 0) else (-1, 0))) / 1)
      (1 + Real.exp 2)⁻¹ ≤ p 0 ∧ (1 + Real.exp 2)⁻¹ ≤ p 1 ∧
      (1 + Real.exp 2)⁻¹ ≤ shannonEntropy p)

```

### `A06` — A06 (`A03 × D03 × A02` | Upgrades `A-3` & `D-2`): Pre-Norm vs. Post-Norm Deep Residual Propagation & Attention-MLP Counter-Balance Against Rank Collapse
*File*: `TheoryLab/NNSubRiemannian/A06PrePostNormAndRankBalance.lean` (1567 lines | 16 theorems, 5 lemmas, 6 defs)

```lean
theorem hasFDerivAt_radNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radNorm r) (radNormDeriv r x) x

theorem norm_fderiv_radNorm_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) {x : E} (hx : x ≠ 0) (v : E) :
    ‖radNormDeriv r x v‖ ^ 2 =
      (r / ‖x‖) ^ 2 * (‖v‖ ^ 2 - (inner ℝ x v) ^ 2 / ‖x‖ ^ 2) ∧
    ‖radNormDeriv r x v‖ ≤ (r / ‖x‖) * ‖v‖ ∧
    (inner ℝ x v = 0 → ‖radNormDeriv r x v‖ = (r / ‖x‖) * ‖v‖) ∧
    (∀ c : ℝ, radNormDeriv r x (c • x) = 0)

theorem preNorm_vs_postNorm_forward_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (L : ℕ) (F : ℕ → E → E) (x₀ : E) :
    ((∀ ℓ < L,
        postNormState r F x₀ ℓ + F ℓ (postNormState r F x₀ ℓ) ≠ 0) →
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ‖postNormState r F x₀ ℓ‖ = r) ∧
    (∀ {α B : ℝ}, 0 ≤ α → 0 ≤ B →
      (∀ ℓ < L, preNormState r α F x₀ ℓ ≠ 0) →
      (∀ ℓ < L, ∀ u : E, ‖u‖ = r → ‖F ℓ u‖ ≤ B) →
      ‖preNormState r α F x₀ L‖ ≤ ‖x₀‖ + (L : ℝ) * α * B) ∧
    (∀ {α c_lo c_hi : ℝ}, 0 ≤ c_lo → 0 ≤ c_hi →
      (∀ ℓ < L, inner ℝ (preNormState r α F x₀ ℓ) (F ℓ (radNorm r (preNormState r α F x₀ ℓ))) = 0) →
      (∀ ℓ < L, c_lo ≤ ‖F ℓ (radNorm r (preNormState r α F x₀ ℓ))‖ ∧
        ‖F ℓ (radNorm r (preNormState r α F x₀ ℓ))‖ ≤ c_hi) →
      ‖x₀‖ ^ 2 + (L : ℝ) * α ^ 2 * c_lo ^ 2 ≤ ‖preNormState r α F x₀ L‖ ^ 2 ∧
      ‖preNormState r α F x₀ L‖ ^ 2 ≤ ‖x₀‖ ^ 2 + (L : ℝ) * α ^ 2 * c_hi ^ 2)

theorem preNorm_unscaled_branch_ratio_decay {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r c_lo c_hi : ℝ} (hr : 0 < r) (hclo : 0 < c_lo) (hchi : 0 ≤ c_hi)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (F : ℕ → E → E) (x₀ : E)
    (horth : ∀ k < ℓ, inner ℝ (preNormState r 1 F x₀ k) (F k (radNorm r (preNormState r 1 F x₀ k))) = 0)
    (hbd : ∀ k < ℓ, c_lo ≤ ‖F k (radNorm r (preNormState r 1 F x₀ k))‖ ∧
      ‖F k (radNorm r (preNormState r 1 F x₀ k))‖ ≤ c_hi)
    (hcur : ‖F ℓ (radNorm r (preNormState r 1 F x₀ ℓ))‖ ≤ c_hi) :
    ‖F ℓ (radNorm r (preNormState r 1 F x₀ ℓ))‖ / ‖preNormState r 1 F x₀ ℓ‖ ≤
      (c_hi / c_lo) / Real.sqrt (ℓ : ℝ)

theorem hasFDerivAt_postNormLayer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) {F : E → E} {DF : E →L[ℝ] E} {x : E}
    (hF : HasFDerivAt F DF x) (hu : x + F x ≠ 0) :
    HasFDerivAt (fun y => radNorm r (y + F y))
      ((radNormDeriv r (x + F x)).comp (ContinuousLinearMap.id ℝ E + DF)) x

theorem hasFDerivAt_preNormLayer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r α : ℝ) {F : E → E} {DF : E →L[ℝ] E} {x : E}
    (hx : x ≠ 0) (hF : HasFDerivAt F DF (radNorm r x)) :
    HasFDerivAt (fun y => y + α • F (radNorm r y))
      (ContinuousLinearMap.id ℝ E + α • (DF.comp (radNormDeriv r x))) x

theorem postNorm_jacobian_decay_and_explosion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) (u : ℕ → E) (DF : ℕ → E →L[ℝ] E) :
    let J : ℕ → E → E := fun ℓ v => radNormDeriv r (u ℓ) (v + DF ℓ v)
    (∀ {ρ γ : ℝ}, 0 < ρ → 0 ≤ γ →
      (∀ ℓ, u ℓ ≠ 0 ∧ ρ * r ≤ ‖u ℓ‖) →
      (∀ ℓ v, ‖v + DF ℓ v‖ ≤ γ * ‖v‖) →
      (∀ L v, ‖composeJac J v L‖ ≤ (γ / ρ) ^ L * ‖v‖) ∧
      (γ < ρ → ∀ v, Tendsto (fun L : ℕ => ‖composeJac J v L‖) atTop (𝓝 0))) ∧
    (∀ {ρ_lo : ℝ}, 0 < ρ_lo →
      (∀ ℓ, u ℓ ≠ 0 ∧ ‖u ℓ‖ = ρ_lo * r) →
      (∀ ℓ, DF ℓ = 0) →
      ∀ L v, (∀ ℓ < L, inner ℝ (u ℓ) (composeJac J v ℓ) = 0) →
        ‖composeJac J v L‖ = (ρ_lo⁻¹) ^ L * ‖v‖)

theorem preNorm_jacobian_highway_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (x : ℕ → E) (DF : ℕ → E →L[ℝ] E) :
    let B : ℕ → E → E := fun ℓ w => DF ℓ (radNormDeriv r (x ℓ) w)
    let J : ℝ → ℕ → E → E := fun α ℓ w => w + α • B ℓ w
    (∀ α L v, composeJac (J α) v L =
      v + α • ∑ ℓ ∈ Finset.range L, B ℓ (composeJac (J α) v ℓ)) ∧
    (∀ {L : ℕ} (hL : 0 < L) {M_F : ℝ}, 0 ≤ M_F →
      (∀ ℓ < L, x ℓ ≠ 0 ∧ r ≤ ‖x ℓ‖) →
      (∀ ℓ < L, ∀ w, ‖DF ℓ w‖ ≤ M_F * ‖w‖) →
      ∀ v : E,
        ‖composeJac (J (1 / (L : ℝ))) v L - v‖ ≤ (Real.exp M_F - 1) * ‖v‖ ∧
        (2 - Real.exp M_F) * ‖v‖ ≤ ‖composeJac (J (1 / (L : ℝ))) v L‖ ∧
        ‖composeJac (J (1 / (L : ℝ))) v L‖ ≤ Real.exp M_F * ‖v‖) ∧
    (∀ {L : ℕ} (hL : 0 < L) {M : ℝ}, 0 ≤ M →
      (∀ ℓ < L, ∀ w, inner ℝ w (B ℓ w) = 0 ∧ ‖B ℓ w‖ ≤ M * ‖w‖) →
      ∀ v : E,
        ‖v‖ ^ 2 ≤ ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v L‖ ^ 2 ∧
        ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v L‖ ^ 2 ≤ Real.exp (M ^ 2) * ‖v‖ ^ 2)

theorem rowStoch_dobrushin_contraction {T : ℕ} (hT : 0 < T) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j : Fin T, A ℓ i j = 1)
    (hovlp : ∀ ℓ i₁ i₂, m ≤ ∑ k : Fin T, min (A ℓ i₁ k) (A ℓ i₂ k))
    (x₀ : Fin T → E) {D₀ : ℝ} (hD₀ : ∀ i j, ‖x₀ i - x₀ j‖ ≤ D₀) :
    let iterX : ℕ → Fin T → E := fun L => Nat.rec x₀ (fun ℓ x => attnApply (A ℓ) x) L
    ∀ L : ℕ,
      (∀ i j, ‖iterX L i - iterX L j‖ ≤ (1 - m) ^ L * D₀) ∧
      tokenVar (iterX L) ≤ ((T : ℝ) / 2) * (1 - m) ^ (2 * L) * D₀ ^ 2

theorem causal_sink_vector_contraction {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℕ → Matrix (Fin T) (Fin T) ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hsink : ∀ ℓ i, m ≤ causalWeight (S ℓ) i ⟨0, hT⟩)
    (x₀ : Fin T → E) {D₀ : ℝ} (hD₀ : ∀ i j, ‖x₀ i - x₀ j‖ ≤ D₀) :
    let iterX : ℕ → Fin T → E := fun L => Nat.rec x₀ (fun ℓ x => attnApply (causalWeight (S ℓ)) x) L
    ∀ L : ℕ, ∀ i j, ‖iterX L i - iterX L j‖ ≤ (1 - m) ^ L * D₀

theorem nonsym_l2_var_contraction {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Fin T → Fin T → ℝ) (hnn : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (x : Fin T → E) :
    (∀ {C_col : ℝ}, (∀ j, ∑ i, A i j ≤ C_col) →
      tokenVar (attnApply A x) ≤ C_col * tokenVar x) ∧
    ((∀ j, ∑ i, A i j = 1) → ∀ {m : ℝ}, 0 ≤ m → (∀ i j, m ≤ A i j) →
      tokenVar (attnApply A x) ≤ (1 - (T : ℝ) * m) ^ 2 * tokenVar x)

theorem resnet_skip_diversity_floor {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) {C_col : ℝ} (hC : 0 ≤ C_col)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j) (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcol : ∀ ℓ j, ∑ i, A ℓ i j ≤ C_col)
    {L : ℕ} (hL_big : 2 * (1 + Real.sqrt C_col) ≤ (L : ℝ))
    (x₀ : Fin T → E) :
    let step : (Fin T → E) → ℕ → (Fin T → E) := fun x ℓ =>
      fun i => (1 - (L : ℝ)⁻¹) • x i + (L : ℝ)⁻¹ • attnApply (A ℓ) x i
    let iterX : ℕ → Fin T → E := fun k => Nat.rec x₀ (fun ℓ x => step x ℓ) k
    Real.exp (-4 * (1 + Real.sqrt C_col)) * tokenVar x₀ ≤ tokenVar (iterX L)

theorem attention_mlp_variance_sandwich {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → Fin T → E} {A : ℝ → Fin T → Fin T → ℝ} {M : ℝ → Fin T → E}
    (hsym : ∀ t, 0 ≤ t → ∀ i j, A t i j = A t j i)
    (hode : ∀ t, 0 ≤ t → ∀ i,
      HasDerivAt (fun s => x s i) (∑ j : Fin T, A t i j • (x t j - x t i) + M t i) t) :
    (∀ t, 0 ≤ t →
      HasDerivAt (fun s => tokenVar (x s))
        (-(1 / 2 : ℝ) * ∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2 +
          ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t)) (M t i - tokenMean (M t))) t) ∧
    (∀ {m L_M : ℝ},
      (∀ t, 0 ≤ t → ∀ i j, i ≠ j → m ≤ A t i j) →
      (∀ t, 0 ≤ t → ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t)) (M t i - tokenMean (M t)) ≤
        2 * L_M * tokenVar (x t)) →
      ∀ t, 0 ≤ t → tokenVar (x t) ≤ tokenVar (x 0) * Real.exp (2 * (L_M - (T : ℝ) * m) * t)) ∧
    (∀ {M_A μ : ℝ},
      (∀ t, 0 ≤ t → ∀ i j, i ≠ j → A t i j ≤ M_A) →
      (∀ t, 0 ≤ t → 2 * μ * tokenVar (x t) ≤
        ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t)) (M t i - tokenMean (M t))) →
      ∀ t, 0 ≤ t → tokenVar (x 0) * Real.exp (2 * (μ - (T : ℝ) * M_A) * t) ≤ tokenVar (x t))

theorem bernoulli_diversity_equilibrium {μ ν V₀ : ℝ} (hμ : 1 < μ) (hν : 0 < ν) (hV₀ : 0 < V₀) :
    let Vstar : ℝ := (μ - 1) / ν
    let V : ℝ → ℝ := fun t => Vstar / (1 + (Vstar / V₀ - 1) * Real.exp (-(2 * (μ - 1)) * t))
    V 0 = V₀ ∧
    (∀ t : ℝ, 0 ≤ t → 0 < V t ∧ HasDerivAt V (2 * (μ - 1 - ν * V t) * V t) t) ∧
    Tendsto V atTop (𝓝 Vstar)

theorem tanh_mlp_attention_bifurcation :
    (∀ {T d : ℕ} (hT : 0 < T) {x : ℝ → Fin T → EuclideanSpace ℝ (Fin d)}
      {A : ℝ → Fin T → Fin T → ℝ} {m γ : ℝ}, 0 ≤ γ →
      (∀ t, 0 ≤ t → ∀ i j, A t i j = A t j i) →
      (∀ t, 0 ≤ t → ∀ i j, i ≠ j → m ≤ A t i j) →
      (let M : ℝ → Fin T → EuclideanSpace ℝ (Fin d) := fun t i =>
        WithLp.equiv 2 (Fin d → ℝ) |>.symm fun c => γ * Real.tanh (x t i c)
       (∀ t, 0 ≤ t → ∀ i,
         HasDerivAt (fun s => x s i) (∑ j : Fin T, A t i j • (x t j - x t i) + M t i) t) →
       ∀ t, 0 ≤ t → tokenVar (x t) ≤ tokenVar (x 0) * Real.exp (2 * (γ - (T : ℝ) * m) * t))) ∧
    (∀ {γ : ℝ}, 1 < γ → ∃ xstar : ℝ, 0 < xstar ∧ xstar < γ ∧ γ * Real.tanh xstar = xstar) ∧
    (∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 → ∀ x : ℝ, 0 < x → γ * Real.tanh x < x)

theorem prePostNorm_and_rankBalance_a06_witnesses :
    (∀ v : ℝ, (1 / Real.sqrt 2) ^ 20 * |v| = |v| / 1024) ∧
    (0 < 2 - Real.exp (1 / 2)) ∧
    (let A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
     let x₀ : Fin 2 → ℝ := ![1, -1]
     (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1) ∧
     (∀ α : ℝ, (fun i => (1 - α) * x₀ i + α * attnApply A x₀ i) = fun i => (1 - 2 * α) * x₀ i) ∧
     (∀ L : ℕ, 4 ≤ L →
       Real.exp (-8) * tokenVar x₀ ≤
         tokenVar (Nat.rec x₀ (fun _ x i => (1 - (L : ℝ)⁻¹) * x i + (L : ℝ)⁻¹ * attnApply A x i) L))) ∧
    ((∃ xstar : ℝ, 0 < xstar ∧ xstar < 2 ∧ 2 * Real.tanh xstar = xstar) ∧
     (∀ x : ℝ, 0 < x → 1 * Real.tanh x < x) ∧
     Tendsto (fun t : ℝ => (2 : ℝ) / (1 + 3 * Real.exp (-4 * t))) atTop (𝓝 2))

```

### `A07` — A07 (Pillar 4 | Fills `A-5` Causal/Multi-Head/MoE/SSM Duality + Upgrades `A-4` SwiGLU): — Gated MLPs, Causal Attention Sinks, Multi-Head Orthogonality, MoE Load-Balancing & SSM Dua
*File*: `TheoryLab/NNSubRiemannian/A07GatedCausalMoE.lean` (795 lines | 11 theorems, 0 lemmas, 7 defs)

```lean
theorem gatedNeuron_scaling_invariance {d d_out : ℕ} (σ : ℝ → ℝ) (p : ℕ)
    (hσ : ∀ c : ℝ, 0 < c → ∀ z : ℝ, σ (c * z) = c ^ p * σ z)
    (w₁ w₂ : Fin d → ℝ) (w₃ : Fin d_out → ℝ) (x : Fin d → ℝ)
    {s t u : ℝ} (ht : 0 < t) :
    gatedNeuron σ (s • w₁) (t • w₂) (u • w₃) x =
      (s * t ^ p * u) • gatedNeuron σ w₁ w₂ w₃ x

theorem gatedNeuron_norm_conservation_horizFlow {d d_out : ℕ}
    (σ σ' : ℝ → ℝ) (w₁ w₂ : ℝ → Fin d → ℝ) (w₃ : ℝ → Fin d_out → ℝ)
    (x : ℝ → Fin d → ℝ) (a : ℝ → Fin d_out → ℝ)
    (t : ℝ)
    (hw₁ : ∀ i, HasDerivAt (fun τ => w₁ τ i)
      ((a t ⬝ᵥ w₃ t) * σ (w₂ t ⬝ᵥ x t) * x t i) t)
    (hw₂ : ∀ i, HasDerivAt (fun τ => w₂ τ i)
      ((a t ⬝ᵥ w₃ t) * (w₁ t ⬝ᵥ x t) * σ' (w₂ t ⬝ᵥ x t) * x t i) t)
    (hw₃ : ∀ o, HasDerivAt (fun τ => w₃ τ o)
      ((w₁ t ⬝ᵥ x t) * σ (w₂ t ⬝ᵥ x t) * a t o) t) :
    HasDerivAt (fun τ => (w₁ τ ⬝ᵥ w₁ τ) - (w₃ τ ⬝ᵥ w₃ τ)) 0 t ∧
    (∀ p : ℝ, (w₂ t ⬝ᵥ x t) * σ' (w₂ t ⬝ᵥ x t) = p * σ (w₂ t ⬝ᵥ x t) →
      HasDerivAt (fun τ => (w₂ τ ⬝ᵥ w₂ τ) - p * (w₃ τ ⬝ᵥ w₃ τ)) 0 t ∧
      HasDerivAt (fun τ => (w₂ τ ⬝ᵥ w₂ τ) - p * (w₁ τ ⬝ᵥ w₁ τ)) 0 t)

theorem gated_vs_ungated_mixed_hessian {d : ℕ}
    (σ σ' σ'' : ℝ → ℝ)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, HasDerivAt σ' (σ'' z) z)
    (w₁ w₂ : Fin d → ℝ) (x : Fin d → ℝ) (i j : Fin d) :
    let shift : ℝ → ℝ → Fin d → ℝ := fun s t =>
      fun k => x k + (if k = j then s else 0) + (if k = i then t else 0)
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => σ (shift s t ⬝ᵥ w₂)) 0)
      (σ'' (x ⬝ᵥ w₂) * w₂ i * w₂ j) 0 ∧
    HasDerivAt (fun s : ℝ =>
      deriv (fun t : ℝ => (shift s t ⬝ᵥ w₁) * σ (shift s t ⬝ᵥ w₂)) 0)
      (σ' (x ⬝ᵥ w₂) * (w₁ i * w₂ j + w₁ j * w₂ i) +
        (x ⬝ᵥ w₁) * σ'' (x ⬝ᵥ w₂) * w₂ i * w₂ j) 0

theorem gated_bilinear_indefinite_det_neg
    (s' s'' a b c d_coef : ℝ) :
    let H_ungated : Matrix (Fin 2) (Fin 2) ℝ :=
      ![![s'' * a * a, s'' * a * b], ![s'' * b * a, s'' * b * b]]
    let H_gated_lin : Matrix (Fin 2) (Fin 2) ℝ :=
      ![![s' * (a * c + a * c), s' * (a * d_coef + b * c)],
        ![s' * (b * c + a * d_coef), s' * (b * d_coef + b * d_coef)]]
    H_ungated.det = 0 ∧
    H_gated_lin.det = -(s' ^ 2 * (a * d_coef - b * c) ^ 2) ∧
    (s' ≠ 0 → a * d_coef ≠ b * c → H_gated_lin.det < 0)

theorem causalSoftmaxAttn_props {T d : ℕ}
    (S S' : Matrix (Fin T) (Fin T) ℝ) (V V' : Matrix (Fin T) (Fin d) ℝ) :
    (∀ i j, 0 ≤ causalWeight S i j) ∧
    (∀ i, ∑ j : Fin T, causalWeight S i j = 1) ∧
    (∀ i j, i < j → causalWeight S i j = 0) ∧
    (∀ i₀ : Fin T,
      (∀ i j, i ≤ i₀ → j ≤ i → S i j = S' i j) →
      (∀ j, j ≤ i₀ → ∀ c, V j c = V' j c) →
      ∀ i, i ≤ i₀ → ∀ c, causalSoftmaxAttn S V i c = causalSoftmaxAttn S' V' i c) ∧
    (∀ (hT : 0 < T) (c : Fin d), causalSoftmaxAttn S V ⟨0, hT⟩ c = V ⟨0, hT⟩ c) ∧
    (∀ (i j : Fin T) (c c' : Fin d), i < j →
      HasDerivAt (fun t : ℝ => causalSoftmaxAttn S (fun r s =>
        if r = j ∧ s = c' then V r s + t else V r s) i c) 0 0)

theorem causal_bos_sink_contraction {T d : ℕ} (hT : 0 < T)
    (W : ℕ → Matrix (Fin T) (Fin T) ℝ) (m : ℝ)
    (_hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hnn : ∀ ℓ i j, 0 ≤ W ℓ i j)
    (hrow : ∀ ℓ i, ∑ j : Fin T, W ℓ i j = 1)
    (hcausal : ∀ ℓ i j, i < j → W ℓ i j = 0)
    (hsink : ∀ ℓ i, (⟨0, hT⟩ : Fin T) < i → m ≤ W ℓ i ⟨0, hT⟩)
    (V : Matrix (Fin T) (Fin d) ℝ) (c : Fin d) (M₀ : ℝ)
    (hM₀ : ∀ i : Fin T, |V i c - V ⟨0, hT⟩ c| ≤ M₀) :
    let iterV : ℕ → Matrix (Fin T) (Fin d) ℝ := fun ℓ => Nat.rec V (fun k Vk => W k * Vk) ℓ
    ∀ ℓ : ℕ,
      iterV ℓ ⟨0, hT⟩ c = V ⟨0, hT⟩ c ∧
      ∀ i : Fin T, |iterV ℓ i c - V ⟨0, hT⟩ c| ≤ (1 - m) ^ ℓ * M₀

theorem multiHead_orthogonal_decomposition {H T d d_h : ℕ}
    (W_O : Fin H → Matrix (Fin d) (Fin d_h) ℝ)
    (Z Z' : Fin H → Matrix (Fin T) (Fin d_h) ℝ)
    (horth : ∀ h₁ h₂ : Fin H, h₁ ≠ h₂ → (W_O h₁)ᵀ * W_O h₂ = 0) :
    let headOut : (Fin H → Matrix (Fin T) (Fin d_h) ℝ) → Fin H → Matrix (Fin T) (Fin d) ℝ :=
      fun M h => M h * (W_O h)ᵀ
    (∀ h₁ h₂ : Fin H, h₁ ≠ h₂ → (headOut Z h₁ * (headOut Z' h₂)ᵀ).trace = 0) ∧
    (((∑ h : Fin H, headOut Z h) * (∑ h : Fin H, headOut Z h)ᵀ).trace =
      ∑ h : Fin H, (headOut Z h * (headOut Z h)ᵀ).trace)

theorem moe_aux_loss_variance_and_bounds {E : ℕ} (hE : 0 < E) (p : Fin E → ℝ)
    (hp_nn : ∀ e, 0 ≤ p e) (hp_sum : ∑ e : Fin E, p e = 1) :
    moeAuxLoss p p = 1 + (E : ℝ) * ∑ e : Fin E, (p e - (E : ℝ)⁻¹) ^ 2 ∧
    1 ≤ moeAuxLoss p p ∧
    (moeAuxLoss p p = 1 ↔ ∀ e : Fin E, p e = (E : ℝ)⁻¹) ∧
    (∀ (e₀ : Fin E) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → 1 - δ ≤ p e₀ →
      (E : ℝ) * (1 - δ) ^ 2 ≤ moeAuxLoss p p)

theorem moe_aux_loss_grad_and_restoring_force {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) :
    let p : Fin E → ℝ := moeRouter s
    let meanP : ℝ := ∑ k : Fin E, p k * p k
    (∀ e : Fin E,
      HasDerivAt (fun t : ℝ => moeAuxLoss p (moeRouter (Function.update s e (s e + t))))
        ((E : ℝ) * p e * (p e - meanP)) 0) ∧
    (∀ e_hi e_lo : Fin E,
      (∀ k, p k ≤ p e_hi) → (∀ k, p e_lo ≤ p k) → p e_lo < p e_hi →
      0 < (E : ℝ) * p e_hi * (p e_hi - meanP) ∧
      (E : ℝ) * p e_lo * (p e_lo - meanP) < 0) ∧
    ((∀ e : Fin E, (E : ℝ) * p e * (p e - meanP) = 0) ↔ ∀ e : Fin E, p e = (E : ℝ)⁻¹)

theorem ssm_linear_attention_duality {d_k d_v : ℕ}
    (a : ℕ → ℝ) (q k : ℕ → Fin d_k → ℝ) (v : ℕ → Fin d_v → ℝ) (t : ℕ) :
    (∀ c r, ssmState a k v t c r =
      ∑ j ∈ Finset.Iic t, causalDecay a t j * (v j c * k j r)) ∧
    (∀ c, (ssmState a k v t *ᵥ q t) c =
      ∑ j ∈ Finset.Iic t, causalDecay a t j * (q t ⬝ᵥ k j) * v j c) ∧
    ((∀ m, a m = 1) → ∀ c, (ssmState a k v t *ᵥ q t) c =
      ∑ j ∈ Finset.Iic t, (q t ⬝ᵥ k j) * v j c)

theorem gatedCausalMoE_a07_witnesses :
    (Matrix.det (![![(0 : ℝ), 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
     Matrix.det (![![(0 : ℝ), 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ) = -1 ∧
     Matrix.det (![![(0 : ℝ), 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ) < 0) ∧
    (∀ (W : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ ℓ i j, 0 ≤ W ℓ i j) → (∀ ℓ i, ∑ j : Fin 3, W ℓ i j = 1) →
      (∀ ℓ i j, i < j → W ℓ i j = 0) →
      (∀ ℓ i, (⟨0, by decide⟩ : Fin 3) < i → (1 / 2 : ℝ) ≤ W ℓ i ⟨0, by decide⟩) →
      ∀ (V : Matrix (Fin 3) (Fin 1) ℝ) (M₀ : ℝ),
        (∀ i : Fin 3, |V i 0 - V ⟨0, by decide⟩ 0| ≤ M₀) →
        ∀ i : Fin 3,
          |(Nat.rec (motive

```

### `A08` — A08 (`A01 × A03 × A07 × C03` | Deepens `A-1`, `A-3`, `A-5`): — Online Softmax (`FlashAttention`) Tiling Associativity & Dynamic `tanh` (`DyT`) Normalization-Free Stability
*File*: `TheoryLab/NNSubRiemannian/A08FlashAttnAndDyT.lean` (532 lines | 7 theorems, 2 lemmas, 8 defs)

```lean
theorem mergeSummary_comm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s₁ s₂ : AttnSummary V) :
    mergeSummary s₁ s₂ = mergeSummary s₂ s₁

theorem mergeSummary_assoc {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s₁ s₂ s₃ : AttnSummary V) :
    mergeSummary (mergeSummary s₁ s₂) s₃ = mergeSummary s₁ (mergeSummary s₂ s₃)

theorem onlineFold_invariants {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : ℝ × V) (as : List (ℝ × V)) :
    let xs := a :: as
    let s := onlineFold a as
    (∀ p ∈ xs, p.1 ≤ s.m) ∧
    (∃ p ∈ xs, p.1 = s.m) ∧
    (∀ p ∈ xs, 0 < Real.exp (p.1 - s.m) ∧ Real.exp (p.1 - s.m) ≤ 1) ∧
    (1 ≤ s.l ∧ s.l ≤ (xs.length : ℝ)) ∧
    (s.l = Real.exp (-s.m) * rawDenom xs) ∧
    (s.o = Real.exp (-s.m) • rawNumer xs) ∧
    (s.l⁻¹ • s.o = fullSoftmaxAttn xs)

theorem flashAttn_arbitrary_split_exact {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x₀ : ℝ × V) (xs : List (ℝ × V)) (y₀ : ℝ × V) (ys : List (ℝ × V)) (c : ℝ) :
    let s := mergeSummary (onlineFold x₀ xs) (onlineFold y₀ ys)
    (s.l⁻¹ • s.o = fullSoftmaxAttn ((x₀ :: xs) ++ (y₀ :: ys))) ∧
    (fullSoftmaxAttn ((x₀ :: xs).map fun p => (p.1 + c, p.2)) = fullSoftmaxAttn (x₀ :: xs))

theorem dyt_bounds_and_deriv {d : ℕ} (α : ℝ) (γ β x : Fin d → ℝ) :
    (∀ i, |γ i * Real.tanh (α * x i)| ≤ |γ i|) ∧
    (∀ i, γ i ≠ 0 → |γ i * Real.tanh (α * x i)| < |γ i|) ∧
    (∑ i : Fin d, (γ i * Real.tanh (α * x i)) ^ 2 ≤ ∑ i : Fin d, (γ i) ^ 2) ∧
    (∀ i, HasDerivAt (fun t => γ i * Real.tanh (α * t) + β i)
      (γ i * α * (1 - (Real.tanh (α * x i)) ^ 2)) (x i)) ∧
    (∀ i, HasDerivAt (fun t => γ i * Real.tanh (α * t) + β i) (γ i * α) 0) ∧
    (∀ i (u v : ℝ), |(γ i * Real.tanh (α * u) + β i) - (γ i * Real.tanh (α * v) + β i)| ≤
      |α * γ i| * |u - v|)

theorem dyt_l2_scale_and_depth_stability {d : ℕ} {α γ_max : ℝ} {γ β : Fin d → ℝ}
    (hγ_max : 0 ≤ γ_max) (hγ : ∀ i, |γ i| ≤ γ_max) :
    (∀ x y : EuclideanSpace ℝ (Fin d),
      ‖(WithLp.toLp 2 (dyt α γ β x) : EuclideanSpace ℝ (Fin d)) -
        WithLp.toLp 2 (dyt α γ β y)‖ ≤ |α| * γ_max * ‖x - y‖) ∧
    (∀ (i : Fin d) (x : Fin d → ℝ) (c : ℝ),
      α ≠ 0 → γ i ≠ 0 → x i ≠ 0 → c ≠ 1 →
      dyt α γ (fun _ => 0) (fun j => c * x j) i ≠ dyt α γ (fun _ => 0) x i) ∧
    (∀ (L : ℕ) (B G : ℝ), 1 ≤ L → 0 ≤ B → 0 ≤ G →
      (1 + B * G / (L : ℝ)) ^ L ≤ Real.exp (B * G))

theorem flashAttn_dyt_a08_witness :
    (let xs : List (ℝ × ℝ) := [(1, 2), (3, 4)]
     let ys : List (ℝ × ℝ) := [(2, -1), (3, 6)]
     let s := mergeSummary (onlineFold (1, 2) [(3, 4)]) (onlineFold (2, -1) [(3, 6)])
     s.m = 3 ∧ (1 ≤ s.l ∧ s.l ≤ 4) ∧ s.l⁻¹ • s.o = fullSoftmaxAttn (xs ++ ys)) ∧
    (let γ : Fin 2 → ℝ := fun i => match i with | 0 => 2 | 1 => 1
     let β : Fin 2 → ℝ := fun _ => 0
     let x : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 0
     HasDerivAt (fun t => γ 0 * Real.tanh ((1 / 2 : ℝ) * t) + β 0) 1 0 ∧
     HasDerivAt (fun t => γ 1 * Real.tanh ((1 / 2 : ℝ) * t) + β 1) (1 / 2) 0 ∧
     dyt (1 / 2) γ β (fun j => 2 * x j) 0 ≠ dyt (1 / 2) γ β x 0 ∧
     ∀ L : ℕ, 1 ≤ L → (1 + 1 / (L : ℝ)) ^ L ≤ Real.exp 1)

```

### `A09` — A09 (`A03 × A05 × A07 × A08` | Deepens `A-2`, `A-3`, `A-5`): — Grouped-Query Attention (`GQA`) Rank/KV-Cache Bounds & Pre-DyT `L`-Layer Residual `HasFDerivAt` Composition
*File*: `TheoryLab/NNSubRiemannian/A09GQARankAndPreDyTComp.lean` (713 lines | 10 theorems, 1 lemmas, 8 defs)

```lean
theorem gqa_kvCache_and_balance (T H G d_h : ℕ) (hG : 0 < G) (hdiv : G ∣ H) :
    kvCacheElems T H d_h = (H / G) * kvCacheElems T G d_h ∧
    (0 < T → 0 < d_h →
      (kvCacheElems T H d_h : ℝ) / (kvCacheElems T G d_h : ℝ) = (H : ℝ) / (G : ℝ)) ∧
    (∀ c : Fin G,
      (Finset.univ.filter fun h : Fin H => gqaGroup H G hG hdiv h = c).card = H / G)

theorem gqa_logit_matrix_rank_le {H G T d_h : ℕ} (g : Fin H → Fin G)
    (Q : Fin H → Fin d_h → ℝ) (K : Fin G → Fin T → Fin d_h → ℝ) :
    (gqaLogits g Q K).rank ≤ min H (min T (G * d_h))

theorem gqa_vs_mha_rank_separation {H G T d_h : ℕ}
    (hd : 0 < d_h) (hHT : H ≤ T) (hgap : G * d_h < H) (g : Fin H → Fin G) :
    (∀ (Q : Fin H → Fin d_h → ℝ) (K : Fin G → Fin T → Fin d_h → ℝ),
      (gqaLogits g Q K).rank ≤ G * d_h ∧ (gqaLogits g Q K).rank < H) ∧
    (∃ (Q_mha : Fin H → Fin d_h → ℝ) (K_mha : Fin H → Fin T → Fin d_h → ℝ),
      (gqaLogits id Q_mha K_mha).rank = H)

theorem gqa_intragroup_shared_kv_invariance {H G T F d_v : ℕ}
    (g : Fin H → Fin G) (θ : Fin F → ℝ)
    (Q_rope : Fin H → Fin F → ℝ × ℝ) (K_rope : Fin G → Fin T → Fin F → ℝ × ℝ)
    (V : Fin G → Fin T → Fin d_v → ℝ) :
    (∀ (h : Fin H) (m t τ : ℝ) (n : Fin T → ℝ),
      softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ (m + t) (Q_rope h))
        (ropeApply_a05 θ (n j + t) (K_rope (g h) j)) / τ) =
      softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ m (Q_rope h))
        (ropeApply_a05 θ (n j) (K_rope (g h) j)) / τ)) ∧
    (2 ≤ T → ∀ {τ R_q R_k : ℝ}, 0 < τ → 0 ≤ R_q → 0 ≤ R_k →
      ∀ (h : Fin H) (m : ℝ) (n : Fin T → ℝ),
        ropeNormSq (Q_rope h) ≤ R_q ^ 2 →
        (∀ j : Fin T, ropeNormSq (K_rope (g h) j) ≤ R_k ^ 2) →
        let p := softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ m (Q_rope h))
          (ropeApply_a05 θ (n j) (K_rope (g h) j)) / τ)
        let floor := (1 + ((T : ℝ) - 1) * Real.exp (2 * R_q * R_k / τ))⁻¹
        0 < floor ∧ (∀ j : Fin T, floor ≤ p j) ∧ ((T : ℝ) - 1) * floor ≤ shannonEntropy p) ∧
    (∀ (h₁ h₂ : Fin H) (c : Fin G) (z₁ z₂ : Fin T → ℝ) (w : Fin d_v → ℝ),
      g h₁ = c → g h₂ = c →
      (∀ j : Fin T, ∑ a : Fin d_v, w a * V c j a = 0) →
      (∑ a : Fin d_v, w a * (∑ j : Fin T, softmaxVec z₁ j * V (g h₁) j a) = 0) ∧
      (∑ a : Fin d_v, w a * (∑ j : Fin T, softmaxVec z₂ j * V (g h₂) j a) = 0)) ∧
    (∀ (h₁ h₂ : Fin H) (c : Fin G) (S₁ S₂ : Matrix (Fin T) (Fin T) ℝ) (i : Fin T) (w : Fin d_v → ℝ),
      g h₁ = c → g h₂ = c →
      (∀ j : Fin T, j ≤ i → ∑ a : Fin d_v, w a * V c j a = 0) →
      (∑ a : Fin d_v, w a * causalSoftmaxAttn S₁ (V (g h₁)) i a = 0) ∧
      (∑ a : Fin d_v, w a * causalSoftmaxAttn S₂ (V (g h₂)) i a = 0) ∧
      (∀ (hT : 0 < T) (a : Fin d_v), causalSoftmaxAttn S₁ (V (g h₁)) ⟨0, hT⟩ a = V c ⟨0, hT⟩ a))

theorem hasFDerivAt_dytPi {d : ℕ} (α : ℝ) (γ β x : Fin d → ℝ) :
    HasFDerivAt (dyt α γ β) (dytDerivPiCLM α γ x) x ∧
    (∀ {G : ℝ}, 0 ≤ G → (∀ i, |α * γ i| ≤ G) → ‖dytDerivPiCLM α γ x‖ ≤ G)

theorem hasFDerivAt_dytEucl {d : ℕ} (α : ℝ) (γ β : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (dytEucl α γ β) (dytDerivEuclCLM α γ x) x ∧
    (∀ {G : ℝ}, 0 ≤ G → (∀ i, |α * γ i| ≤ G) → ‖dytDerivEuclCLM α γ x‖ ≤ G)

theorem preResNet_hasFDerivAt_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} {B G : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (normLayer : ℕ → E → E) (F : ℕ → E → E)
    (hN : ∀ ℓ, ℓ < L → ∀ y : E, ∃ DN : E →L[ℝ] E, HasFDerivAt (normLayer ℓ) DN y ∧ ‖DN‖ ≤ G)
    (hF : ∀ ℓ, ℓ < L → ∀ z : E, ∃ DF : E →L[ℝ] E, HasFDerivAt (F ℓ) DF z ∧ ‖DF‖ ≤ B) :
    ∀ k, k ≤ L → ∀ x : E,
      ∃ J : E →L[ℝ] E,
        HasFDerivAt (preResNet L normLayer F k) J x ∧
        ‖J‖ ≤ (1 + B * G / (L : ℝ)) ^ k ∧
        (B * G ≤ (L : ℝ) → ∀ v : E, (1 - B * G / (L : ℝ)) ^ k * ‖v‖ ≤ ‖J v‖)

theorem preDytNetPi_hasFDerivAt_and_opNorm_bound {d L : ℕ} {B G : ℝ}
    (hL : 1 ≤ L) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (α : ℕ → ℝ) (γ β : ℕ → Fin d → ℝ)
    (F : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (hαβγ : ∀ ℓ, ℓ < L → ∀ i : Fin d, |α ℓ * γ ℓ i| ≤ G)
    (hF : ∀ ℓ, ℓ < L → ∀ z : Fin d → ℝ,
      ∃ DF : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ), HasFDerivAt (F ℓ) DF z ∧ ‖DF‖ ≤ B)
    (x : Fin d → ℝ) :
    ∃ J : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ),
      HasFDerivAt (preResNet L (fun ℓ => dyt (α ℓ) (γ ℓ) (β ℓ)) F L) J x ∧
      ‖J‖ ≤ (1 + B * G / (L : ℝ)) ^ L ∧
      ‖J‖ ≤ Real.exp (B * G) ∧
      (B * G ≤ (L : ℝ) → ∀ v : Fin d → ℝ, (1 - B * G / (L : ℝ)) ^ L * ‖v‖ ≤ ‖J v‖)

theorem preDytNetEucl_hasFDerivAt_and_opNorm_bound {d L : ℕ} {B G : ℝ}
    (hL : 1 ≤ L) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (α : ℕ → ℝ) (γ β : ℕ → Fin d → ℝ)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hαβγ : ∀ ℓ, ℓ < L → ∀ i : Fin d, |α ℓ * γ ℓ i| ≤ G)
    (hF : ∀ ℓ, ℓ < L → ∀ z : EuclideanSpace ℝ (Fin d),
      ∃ DF : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        HasFDerivAt (F ℓ) DF z ∧ ‖DF‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      HasFDerivAt (preResNet L (fun ℓ => dytEucl (α ℓ) (γ ℓ) (β ℓ)) F L) J x ∧
      ‖J‖ ≤ (1 + B * G / (L : ℝ)) ^ L ∧
      ‖J‖ ≤ Real.exp (B * G) ∧
      (B * G ≤ (L : ℝ) → ∀ v : EuclideanSpace ℝ (Fin d),
        (1 - B * G / (L : ℝ)) ^ L * ‖v‖ ≤ ‖J v‖)

theorem gqa_preDyt_a09_witness :
    (let g := gqaGroup 8 2 (by norm_num) (by norm_num)
     kvCacheElems 8 8 1 = 128 ∧
     kvCacheElems 8 2 1 = 32 ∧
     kvCacheElems 8 8 1 = 4 * kvCacheElems 8 2 1 ∧
     (∀ c : Fin 2, (Finset.univ.filter fun h : Fin 8 => g h = c).card = 4) ∧
     (∀ (Q : Fin 8 → Fin 1 → ℝ) (K : Fin 2 → Fin 8 → Fin 1 → ℝ),
       (gqaLogits g Q K).rank ≤ 2) ∧
     (∃ (Q_mha : Fin 8 → Fin 1 → ℝ) (K_mha : Fin 8 → Fin 8 → Fin 1 → ℝ),
       (gqaLogits (id : Fin 8 → Fin 8) Q_mha K_mha).rank = 8) ∧
     (g 0 = 0 ∧ g 1 = 0 ∧
       let K0 : Fin 8 → ℝ := fun j => if j = 1 then 1 else 0
       softmaxVec (fun j => (0 : ℝ) * K0 j) 1 ≠ softmaxVec (fun j => (1 : ℝ) * K0 j) 1)) ∧
    (let α : ℕ → ℝ := fun _ => 1 / 2
     let γ : ℕ → Fin 2 → ℝ := fun _ i => match i with | 0 => 2 | 1 => 1
     let β : ℕ → Fin 2 → ℝ := fun _ _ => 0
     let F : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ z => z
     let J : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
       LinearMap.toContinuousLinearMap
         { toFun

```

### `A10` — A10 (`A03 × A06 × C01 × M01` | Deepens `A-3`, `A-4`, `A-5`): — `LoRA` Low-Rank Adapter Geometry, `rsLoRA` (`α/√r`) Rank-Stable Scaling & `DoRA` Magnitude-Direction Decoupling
*File*: `TheoryLab/NNSubRiemannian/A10LoRArsLoRAAndDoRA.lean` (336 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem lora_rank_tangent_and_init_asymmetry {m n r : ℕ} (s : ℝ)
    (W₀ G : Matrix (Fin m) (Fin n) ℝ)
    (B dB : Matrix (Fin m) (Fin r) ℝ) (A dA : Matrix (Fin r) (Fin n) ℝ) :
    (loraDelta s B A).rank ≤ min r (min m n) ∧
    (loraTangent s B dB A dA).rank ≤ 2 * r ∧
    (loraTangent s 0 dB A dA).rank ≤ r ∧
    (Gᵀ * loraTangent s B dB A dA).trace =
      ((s • (G * Aᵀ))ᵀ * dB).trace + ((s • (Bᵀ * G))ᵀ * dA).trace ∧
    W₀ + loraDelta s 0 A = W₀ ∧
    (s • ((0 : Matrix (Fin m) (Fin r) ℝ)ᵀ * G) = 0) ∧
    (s ≠ 0 → G * Aᵀ ≠ 0 → s • (G * Aᵀ) ≠ 0)

theorem rslora_vs_lora_scaling {m n r : ℕ} (s α σA σB : ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ)
    (hA : A * Aᵀ = (σA ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ))
    (hB : Bᵀ * B = (σB ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ)) :
    matFrobSq (loraDelta s B A) = s ^ 2 * (r : ℝ) * σA ^ 2 * σB ^ 2 ∧
    (1 ≤ r →
      matFrobSq (loraDelta (α / (r : ℝ)) B A) = α ^ 2 * σA ^ 2 * σB ^ 2 / (r : ℝ)) ∧
    (1 ≤ r →
      matFrobSq (loraDelta (α / Real.sqrt (r : ℝ)) B A) = α ^ 2 * σA ^ 2 * σB ^ 2) ∧
    Tendsto (fun k : ℕ => α ^ 2 * σA ^ 2 * σB ^ 2 / (k : ℝ)) atTop (𝓝 0)

theorem dora_decoupling_and_pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℝ) {v : E} (hv : v ≠ 0) :
    let D : ℝ × E →L[ℝ] E :=
      (ContinuousLinearMap.fst ℝ ℝ E).smulRight (radNorm 1 v) +
        m • ((radNormDeriv 1 v).comp (ContinuousLinearMap.snd ℝ ℝ E))
    (0 ≤ m → ‖doraVec (m, v)‖ = m) ∧
    HasFDerivAt doraVec D (m, v) ∧
    (∀ δv : E, inner ℝ (radNorm 1 v) (radNormDeriv 1 v δv) = 0) ∧
    (∀ (δm : ℝ) (δv : E), ‖D (δm, δv)‖ ^ 2 = δm ^ 2 + m ^ 2 * ‖radNormDeriv 1 v δv‖ ^ 2)

theorem lora_rslora_dora_a10_witness :
    (∀ (B dB : Matrix (Fin 8) (Fin 2) ℝ) (A dA : Matrix (Fin 2) (Fin 8) ℝ),
      (loraDelta 1 B A).rank ≤ 2 ∧ (loraTangent 1 B dB A dA).rank ≤ 4 ∧
      (1 : ℝ) • ((0 : Matrix (Fin 8) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 8) (Fin 8) ℝ)) = 0) ∧
    (∃ (G : Matrix (Fin 8) (Fin 8) ℝ) (A : Matrix (Fin 2) (Fin 8) ℝ),
      (1 : ℝ) • (G * Aᵀ) ≠ 0) ∧
    (∀ r ∈ ({1, 16, 100} : Finset ℕ),
      (∀ (B : Matrix (Fin r) (Fin r) ℝ) (A : Matrix (Fin r) (Fin r) ℝ),
        A * Aᵀ = 1 → Bᵀ * B = 1 →
        matFrobSq (loraDelta (1 / Real.sqrt (r : ℝ)) B A) = 1 ∧
        matFrobSq (loraDelta (1 / (r : ℝ)) B A) = 1 / (r : ℝ))) ∧
    (let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
     let δv : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, 3]
     let D : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
       (ContinuousLinearMap.fst ℝ ℝ _).smulRight (radNorm 1 v) +
         (2 : ℝ) • ((radNormDeriv 1 v).comp (ContinuousLinearMap.snd ℝ ℝ _))
     v ≠ 0 ∧ ‖doraVec (2, v)‖ = 2 ∧ ‖D (1, δv)‖ ^ 2 = 5)

```

### `A11` — A11 (`A01 × A04 × A07 × M11` | Deepens `A-1`, `A-4`, `A-5`): — Gemma-2 Logit Soft-Capping Geometry, `μP` `1/d_h` vs. `1/√d_h` Attention Scaling & `SiLU`/`SwiGLU` Smooth Bounds
*File*: `TheoryLab/NNSubRiemannian/A11SoftcapMuPAttnAndSwiGLU.lean` (344 lines | 6 theorems, 0 lemmas, 3 defs)

```lean
theorem softcap_bounds_deriv_and_lip {c : ℝ} (hc : 0 < c) :
    (∀ z : ℝ, |logitSoftcap c z| < c) ∧
    (∀ z : ℝ, HasDerivAt (logitSoftcap c) (logitSoftcapDeriv c z) z ∧
      logitSoftcapDeriv c z = 1 - (Real.tanh (z / c)) ^ 2 ∧
      0 < logitSoftcapDeriv c z ∧ logitSoftcapDeriv c z ≤ 1 ∧
      (logitSoftcapDeriv c z = 1 ↔ z = 0)) ∧
    (∀ x y : ℝ, |logitSoftcap c x - logitSoftcap c y| ≤ |x - y|)

theorem softcap_softmax_max_weight_cap {T : ℕ} (hT : 2 ≤ T) {c : ℝ} (hc : 0 < c)
    (z : Fin T → ℝ) (i : Fin T) :
    softmaxVec (fun k => logitSoftcap c (z k)) i ≤
      Real.exp (2 * c) / (Real.exp (2 * c) + ((T : ℝ) - 1)) ∧
    Real.exp (2 * c) / (Real.exp (2 * c) + ((T : ℝ) - 1)) < 1

theorem mup_attn_vs_std_scaling :
    (∀ (d : ℕ), 1 ≤ d → ∀ (α : ℝ) (q K : Fin d → ℝ),
      (∀ k : Fin d, q k * K k = α) →
      (d : ℝ)⁻¹ * ∑ k : Fin d, q k * K k = α ∧
      (Real.sqrt (d : ℝ))⁻¹ * ∑ k : Fin d, q k * K k = α * Real.sqrt (d : ℝ)) ∧
    (∀ α : ℝ, 0 < α → Tendsto (fun d : ℕ => α * Real.sqrt (d : ℝ)) atTop atTop) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (q K : Fin d → ℝ),
      (∑ k : Fin d, (q k * K k) ^ 2 = (d : ℝ)) →
      ((Real.sqrt (d : ℝ))⁻¹) ^ 2 * ∑ k : Fin d, (q k * K k) ^ 2 = 1 ∧
      ((d : ℝ)⁻¹) ^ 2 * ∑ k : Fin d, (q k * K k) ^ 2 = (d : ℝ)⁻¹) ∧
    Tendsto (fun d : ℕ => ((d : ℝ)⁻¹)) atTop (𝓝 0)

theorem hasDerivAt_silu_and_floor :
    (∀ x : ℝ, 0 < sigmoid x ∧ sigmoid x < 1) ∧
    (∀ x : ℝ, HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x) ∧
    (∀ x : ℝ, HasDerivAt silu (sigmoid x * (1 + x * (1 - sigmoid x))) x) ∧
    (∀ x : ℝ, -1 < silu x ∧ |silu x| ≤ |x|) ∧
    (silu 0 = 0 ∧ sigmoid 0 * (1 + 0 * (1 - sigmoid 0)) = 1 / 2)

theorem swiglu_gate_partial_bounds (u v : ℝ) :
    HasDerivAt (fun t => swiglu t v) ((sigmoid u * (1 + u * (1 - sigmoid u))) * v) u ∧
    HasDerivAt (fun s => swiglu u s) (silu u) v ∧
    (∀ U V : ℝ, |u| ≤ U → |v| ≤ V → |swiglu u v| ≤ U * V)

theorem softcap_mup_swiglu_a11_witness :
    (|logitSoftcap 1 100| < 1 ∧
      ∀ z : Fin 3 → ℝ, ∀ i : Fin 3,
        softmaxVec (fun k => logitSoftcap 1 (z k)) i ≤ Real.exp 2 / (Real.exp 2 + 2) ∧
        Real.exp 2 / (Real.exp 2 + 2) < 1) ∧
    ((let q : Fin 64 → ℝ := fun _ => 1
      let K : Fin 64 → ℝ := fun _ => 1
      (64 : ℝ)⁻¹ * ∑ k : Fin 64, q k * K k = 1 ∧
      (Real.sqrt (64 : ℝ))⁻¹ * ∑ k : Fin 64, q k * K k = 8) ∧
     ((Real.sqrt (64 : ℝ))⁻¹) ^ 2 * (64 : ℝ) = 1 ∧
     ((64 : ℝ)⁻¹) ^ 2 * (64 : ℝ) = 1 / 64) ∧
    (silu 0 = 0 ∧ sigmoid 0 * (1 + 0 * (1 - sigmoid 0)) = 1 / 2 ∧ -1 < silu (-2))

```

### `A12` — A12 (`A01 × A04 × A05 × A07 × A09 × M12` | Deepens `A-2`, `A-5`, `M-4`): — `ALiBi` Exponential Decay, Weight-Tied Embedding/LM-Head Gradient Coupling & `KV`-Cache Arithmetic Intens
*File*: `TheoryLab/NNSubRiemannian/A12ALiBiWeightTieAndKVAI.lean` (721 lines | 5 theorems, 0 lemmas, 10 defs)

```lean
theorem alibi_causal_decay_and_slope_hierarchy {T : ℕ}
    (S : Matrix (Fin T) (Fin T) ℝ) {m B : ℝ} (hm : 0 < m)
    (i : Fin T) (hB : ∀ k : Fin T, k ≤ i → |S i k| ≤ B) :
    (∀ j : Fin T, j ≤ i →
      0 < causalWeight (alibiLogits S m) i i ∧
      Real.exp (-2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) ≤
        causalWeight (alibiLogits S m) i j / causalWeight (alibiLogits S m) i i ∧
      causalWeight (alibiLogits S m) i j / causalWeight (alibiLogits S m) i i ≤
        Real.exp (2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) ∧
      causalWeight (alibiLogits S m) i j ≤
        Real.exp (2 * B - m * ((i.val : ℝ) - (j.val : ℝ)))) ∧
    (∀ j : Fin T, j ≤ i →
      causalWeight (alibiLogits (0 : Matrix (Fin T) (Fin T) ℝ) m) i j /
        causalWeight (alibiLogits (0 : Matrix (Fin T) (Fin T) ℝ) m) i i =
          Real.exp (-m * ((i.val : ℝ) - (j.val : ℝ)))) ∧
    (∀ W : ℕ,
      ∑ j ∈ Finset.univ.filter (fun j : Fin T => j ≤ i ∧ W ≤ i.val - j.val),
        causalWeight (alibiLogits S m) i j ≤
          Real.exp (2 * B - m * (W : ℝ)) / (1 - Real.exp (-m))) ∧
    (∀ (j : Fin T) (m₁ m₂ : ℝ), j < i → m₁ < m₂ →
      causalWeight (alibiLogits S m₂) i j / causalWeight (alibiLogits S m₂) i i <
        causalWeight (alibiLogits S m₁) i j / causalWeight (alibiLogits S m₁) i i) ∧
    (∀ (H : ℕ), 0 < H →
      alibiSlope H 0 = 1 ∧
      alibiSlope H H = 1 / 256 ∧
      ∀ h : ℕ,
        0 < alibiSlope H h ∧
        alibiSlope H (h + 1) / alibiSlope H h = (2 : ℝ) ^ (-(8 / (H : ℝ))) ∧
        alibiSlope H (h + 1) < alibiSlope H h)

theorem diagonal_chain_rule_hasGradientAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : E × E → ℝ) (W g_in g_out : E)
    (hL : HasFDerivAt L
      ((innerSL ℝ g_in).comp (ContinuousLinearMap.fst ℝ E E) +
        (innerSL ℝ g_out).comp (ContinuousLinearMap.snd ℝ E E)) (W, W)) :
    HasGradientAt (fun W' : E => L (W', W')) (g_in + g_out) W ∧
    gradient (fun W' : E => L (W', W')) W = g_in + g_out

theorem weight_tied_transformer_grad_and_savings {V d : ℕ} (hV : 0 < V)
    (y : EuclideanSpace ℝ (Fin V))
    (W : EuclideanSpace ℝ (Fin V × Fin d))
    (x_t : Fin V)
    (body : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hbody : HasFDerivAt body B (embedRowCLM x_t W)) :
    let h := body (embedRowCLM x_t W)
    let δ := softmaxEucl (lmHeadBilin W h) - y
    let b : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j => ∑ v : Fin V, W (v, j) * δ v)
    let a : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j => inner ℝ b (B (stdE j)))
    let g_in : EuclideanSpace ℝ (Fin V × Fin d) :=
      WithLp.toLp 2 (fun p => if p.1 = x_t then a p.2 else 0)
    let g_out : EuclideanSpace ℝ (Fin V × Fin d) :=
      WithLp.toLp 2 (fun p => δ p.1 * h p.2)
    let L_untied : EuclideanSpace ℝ (Fin V × Fin d) × EuclideanSpace ℝ (Fin V × Fin d) → ℝ :=
      fun pair => crossEntropy y (lmHeadBilin pair.2 (body (embedRowCLM x_t pair.1)))
    HasGradientAt (fun W' => L_untied (W', W')) (g_in + g_out) W ∧
    gradient (fun W' => L_untied (W', W')) W = g_in + g_out ∧
    (∀ j : Fin d, (g_in + g_out) (x_t, j) = a j + δ x_t * h j) ∧
    (∀ v : Fin V, v ≠ x_t → ∀ j : Fin d, (g_in + g_out) (v, j) = δ v * h j) ∧
    untiedEmbedParams V d = 2 * tiedEmbedParams V d ∧
    (0 < d → (untiedEmbedParams V d : ℝ) / (tiedEmbedParams V d : ℝ) = 2 ∧
      tiedEmbedParams V d < untiedEmbedParams V d)

theorem kv_cache_arithmetic_intensity {B H G T d_h b : ℕ}
    (hB : 0 < B) (hH : 0 < H) (hG : 0 < G) (hT : 0 < T) (hd : 0 < d_h) (hb : 0 < b) :
    let aiBase : ℝ := (2 / (b : ℝ)) * ((H : ℝ) / (G : ℝ))
    let aiMHA : ℝ := 2 / (b : ℝ)
    (∑ q : Fin T, 4 * B * H * (q.val + 1) * d_h = causalPrefillAttnFlops B H T d_h) ∧
    ((attnFlops B H 1 (T + 1) d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ) = aiBase) ∧
    ((attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ) =
      ((T : ℝ) / ((T : ℝ) + 1)) * aiBase) ∧
    ((attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ) < aiBase) ∧
    ((attnFlops B H T T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ) = (T : ℝ) * aiBase) ∧
    ((causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ) =
      (((T : ℝ) + 1) / 2) * aiBase) ∧
    (2 ≤ T → aiBase < (causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ)) ∧
    (((attnFlops B H 1 (T + 1) d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ)) /
      ((attnFlops B H 1 (T + 1) d_h : ℝ) / (kvDecodeBytes B T H d_h b : ℝ)) = (H : ℝ) / (G : ℝ)) ∧
    (((attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ)) /
      ((attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T H d_h b : ℝ)) = (H : ℝ) / (G : ℝ)) ∧
    (((attnFlops B H T T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ)) /
      ((attnFlops B H T T d_h : ℝ) / (kvCacheBytes B T H d_h b : ℝ)) = (H : ℝ) / (G : ℝ)) ∧
    (((causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ)) /
      ((causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T H d_h b : ℝ)) = (H : ℝ) / (G : ℝ)) ∧
    (aiBase / aiMHA = (H : ℝ) / (G : ℝ))

theorem alibi_weight_tie_kv_a12_witness :
    (causalWeight (alibiLogits (0 : Matrix (Fin 5) (Fin 5) ℝ) (1 / 2)) ⟨4, by norm_num⟩ ⟨0, by norm_num⟩ /
      causalWeight (alibiLogits (0 : Matrix (Fin 5) (Fin 5) ℝ) (1 / 2)) ⟨4, by norm_num⟩ ⟨4, by norm_num⟩ =
        Real.exp (-2)) ∧
    (alibiSlope 8 1 = 1 / 2 ∧ alibiSlope 8 8 = 1 / 256 ∧
      alibiSlope 8 2 / alibiSlope 8 1 = 1 / 2) ∧
    (let W : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
        WithLp.toLp 2 (fun p => if p.1 = p.2 then (1 : ℝ) else 0)
      let y : EuclideanSpace ℝ (Fin 2) := stdE ⟨1, by norm_num⟩
      let L_untied : EuclideanSpace ℝ (Fin 2 × Fin 2) × EuclideanSpace ℝ (Fin 2 × Fin 2) → ℝ :=
        fun pair => crossEntropy y (lmHeadBilin pair.2 (embedRowCLM ⟨0, by norm_num⟩ pair.1))
      gradient (fun W' => L_untied (W', W')) W (⟨0, by norm_num⟩, ⟨0, by norm_num⟩) =
        2 * Real.exp 1 / (Real.exp 1 + 1) ∧
      gradient (fun W' => L_untied (W', W')) W (⟨0, by norm_num⟩, ⟨1, by norm_num⟩) =
        -Real.exp 1 / (Real.exp 1 + 1) ∧
      gradient (fun W' => L_untied (W', W')) W (⟨1, by norm_num⟩, ⟨0, by norm_num⟩) =
        -Real.exp 1 / (Real.exp 1 + 1) ∧
      untiedEmbedParams 2 2 = 8 ∧ tiedEmbedParams 2 2 = 4 ∧
      (untiedEmbedParams 2 2 : ℝ) / (tiedEmbedParams 2 2 : ℝ) = 2) ∧
    ((attnFlops 1 32 1 1024 128 : ℝ) / (kvDecodeBytes 1 1023 8 128 2 : ℝ) = 4 ∧
      (attnFlops 1 32 1 1024 128 : ℝ) / (kvDecodeBytes 1 1023 32 128 2 : ℝ) = 1 ∧
      (causalPrefillAttnFlops 1 32 1023 128 : ℝ) / (kvCacheBytes 1 1023 8 128 2 : ℝ) = 2048)

```

### `A13` — A13 (`A03 × A05 × A09 × A12` | Deepens `A-2`, `A-3`, `A-5`): — DeepSeek `MLA` Absorption & KV Compression, `NTK`-Aware `RoPE` Scaling & Inverted Dropout Variance
*File*: `TheoryLab/NNSubRiemannian/A13MLARoPEYaRNAndDropout.lean` (280 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem mla_absorption_and_kv_compression {T d_m d_h d_c nKV : ℕ}
    (W_Q : Matrix (Fin d_h) (Fin d_m) ℝ)
    (W_UK : Matrix (Fin d_h) (Fin d_c) ℝ)
    (W_UV : Matrix (Fin d_h) (Fin d_c) ℝ)
    (q : Fin d_m → ℝ) (c : Fin d_c → ℝ)
    (w : Fin T → ℝ) (cs : Fin T → Fin d_c → ℝ) :
    (dotProduct (W_Q.mulVec q) (W_UK.mulVec c) = dotProduct ((W_UKᵀ * W_Q).mulVec q) c) ∧
    (∑ t : Fin T, w t • W_UV.mulVec (cs t) = W_UV.mulVec (∑ t : Fin T, w t • cs t)) ∧
    (0 < T → 0 < d_c →
      (kvCacheElems T nKV d_h : ℝ) / (mlaKvElems T d_c : ℝ) =
        (2 * (nKV : ℝ) * (d_h : ℝ)) / (d_c : ℝ) ∧
      (1 < (kvCacheElems T nKV d_h : ℝ) / (mlaKvElems T d_c : ℝ) ↔ d_c < 2 * nKV * d_h))

theorem ntk_aware_rope_scaling {d : ℕ} (hd : 4 ≤ d) {b s : ℝ} (hb : 1 < b) (hs : 1 < s) :
    let b' := ntkScaledBase b d s
    (∀ k : ℕ, ropeFreq b' d k = ropeFreq b d k * s ^ (-(2 * (k : ℝ) / ((d : ℝ) - 2)))) ∧
    (ropeFreq b' d 0 = 1 ∧ ropeFreq b d 0 = 1) ∧
    (∀ k : ℕ, 2 * k = d - 2 → ropeFreq b' d k = ropeFreq b d k / s) ∧
    (∀ k : ℕ, 0 < k → 2 * k < d - 2 →
      ropeFreq b d k / s < ropeFreq b' d k ∧ ropeFreq b' d k < ropeFreq b d k)

theorem inverted_dropout_and_stochastic_depth {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    dropoutMean p x = x ∧
    dropoutVar p x = ((1 - p) / p) * x ^ 2 ∧
    (x ≠ 0 → 0 < dropoutVar p x) ∧
    (∀ p₁ p₂ : ℝ, 0 < p₁ → p₁ < p₂ → p₂ < 1 → x ≠ 0 →
      dropoutVar p₂ x < dropoutVar p₁ x) ∧
    (∀ L : ℕ, 0 < p ^ L ∧ p ^ (L + 1) < p ^ L)

theorem mla_rope_dropout_a13_witness :
    (∀ T : ℕ, 0 < T →
      (kvCacheElems T 128 128 : ℝ) / (mlaKvElems T 512 : ℝ) = 64 ∧
      (kvCacheElems T 8 128 : ℝ) / (mlaKvElems T 512 : ℝ) = 4) ∧
    (ropeFreq (ntkScaledBase 10000 6 8) 6 0 = 1 ∧
      ropeFreq (ntkScaledBase 10000 6 8) 6 2 = ropeFreq 10000 6 2 / 8) ∧
    (dropoutMean (1 / 2) 2 = 2 ∧ dropoutVar (1 / 2) 2 = 4 ∧ dropoutVar (9 / 10) 2 = 4 / 9)

```

### `A14` — A14 (`A01 × A03 × A06 × A09 × A13` | Deepens `A-1`, `A-3`, `A-4`, `A-5`): — Sliding-Window Attention (`SWA`) KV Cap, `LayerNorm` Affine Invariance & `ReLU`/`LeakyReLU` Geometry
*File*: `TheoryLab/NNSubRiemannian/A14SWALayerNormAndReLU.lean` (284 lines | 4 theorems, 0 lemmas, 7 defs)

```lean
theorem swa_kv_cap_and_receptive_field (T W nKV d_h : ℕ) :
    (swaKvElems T W nKV d_h ≤ kvCacheElems W nKV d_h) ∧
    (W ≤ T → swaKvElems T W nKV d_h = kvCacheElems W nKV d_h) ∧
    (0 < W → W ≤ T → 0 < nKV → 0 < d_h →
      (kvCacheElems T nKV d_h : ℝ) / (swaKvElems T W nKV d_h : ℝ) = (T : ℝ) / (W : ℝ) ∧
      (W < T → 1 < (kvCacheElems T nKV d_h : ℝ) / (swaKvElems T W nKV d_h : ℝ))) ∧
    (∀ (rf : ℕ → ℕ), rf 0 = 0 → (∀ L, rf (L + 1) = rf L + W) → ∀ L, rf L = L * W)

theorem layernorm_affine_invariance {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    (∑ i : Fin d, layerNorm x i = 0) ∧
    (0 < lnVar x → (∑ i : Fin d, (layerNorm x i) ^ 2) / (d : ℝ) = 1) ∧
    (∀ c : ℝ, layerNorm (fun i => x i + c) = layerNorm x) ∧
    (∀ a : ℝ, 0 < a → layerNorm (fun i => a * x i) = layerNorm x)

theorem relu_and_leaky_relu_laws :
    (∀ x y : ℝ, |relu x - relu y| ≤ |x - y|) ∧
    (∀ c x : ℝ, 0 ≤ c → relu (c * x) = c * relu x) ∧
    (∀ x : ℝ, relu x - relu (-x) = x ∧ relu x + relu (-x) = |x|) ∧
    (∀ α : ℝ, 0 < α →
      StrictMono (leakyRelu α) ∧
      (∀ x : ℝ, leakyRelu α⁻¹ (leakyRelu α x) = x) ∧
      (∀ x : ℝ, leakyRelu α (leakyRelu α⁻¹ x) = x))

theorem swa_layernorm_relu_a14_witness :
    (∀ nKV d_h : ℕ, 0 < nKV → 0 < d_h →
      (kvCacheElems 32768 nKV d_h : ℝ) / (swaKvElems 32768 4096 nKV d_h : ℝ) = 8) ∧
    (let x : Fin 3 → ℝ := ![1, 3, 5];
      layerNorm x ⟨0, by norm_num⟩ = -Real.sqrt (3 / 2) ∧
      layerNorm x ⟨1, by norm_num⟩ = 0 ∧
      layerNorm x ⟨2, by norm_num⟩ = Real.sqrt (3 / 2) ∧
      layerNorm (fun i => 2 * x i + 10) = layerNorm x) ∧
    (leakyRelu (1 / 4) (-8) = -2 ∧ leakyRelu 4 (leakyRelu (1 / 4) (-8)) = -8)

```

### `A15` — A15 (`A02 × A03 × A06 × A07 × A11 × A14 × M12` | Deepens `A-3`, `A-4`, `A-5`): — Mixture-of-Depths FLOP Ratio, `GELU`/`SiLU` Odd-Part Symmetry & `RMSNorm` vs. `LayerNorm`
*File*: `TheoryLab/NNSubRiemannian/A15MoDGELURMSNorm.lean` (238 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem mod_sparse_flop_savings {C T d : ℕ} (L : ℕ) (hC : 0 < C) (hCT : C ≤ T) (hd : 0 < d) :
    ((modLayerFlops C d : ℝ) / (modLayerFlops T d : ℝ) = (C : ℝ) / (T : ℝ)) ∧
    (modLayerFlops C d < modLayerFlops T d ↔ C < T) ∧
    (L * modLayerFlops T d - L * modLayerFlops C d = (T - C) * L * d)

theorem sym_cdf_gate_odd_symmetry {Φ : ℝ → ℝ}
    (hsym : ∀ x : ℝ, Φ x + Φ (-x) = 1)
    (hrng : ∀ x : ℝ, 0 ≤ Φ x ∧ Φ x ≤ 1) :
    (∀ x : ℝ, symGate Φ x - symGate Φ (-x) = x) ∧
    (∀ x : ℝ, symGate Φ x + symGate Φ (-x) = x * (2 * Φ x - 1)) ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ symGate Φ x ∧ symGate Φ x ≤ x) ∧
    (∀ x : ℝ, x ≤ 0 → x ≤ symGate Φ x ∧ symGate Φ x ≤ 0) ∧
    (∀ x : ℝ, logisticSig x + logisticSig (-x) = 1 ∧
      0 ≤ logisticSig x ∧ logisticSig x ≤ 1 ∧
      symGate logisticSig x - symGate logisticSig (-x) = x)

theorem rmsnorm_vs_layernorm_separation {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    (∀ a : ℝ, 0 < a → rmsNorm (fun i => a * x i) = rmsNorm x) ∧
    (rmsSq x = lnVar x + lnMean x ^ 2) ∧
    (lnMean x = 0 → rmsNorm x = layerNorm x)

theorem mod_gelu_rmsnorm_a15_witness :
    ((modLayerFlops 1024 16 : ℝ) / (modLayerFlops 8192 16 : ℝ) = 1 / 8) ∧
    (symGate logisticSig 2 - symGate logisticSig (-2) = 2) ∧
    (let x0 : Fin 3 → ℝ := ![-2, 0, 2]
     let x : Fin 3 → ℝ := ![1, 3, 5]
     rmsNorm x0 = layerNorm x0 ∧
     layerNorm (fun i => x i + 2) = layerNorm x ∧
     rmsNorm (fun i => x i + 2) 0 ≠ rmsNorm x 0)

```

### `A16` — A16 (`A01 × A03 × A07 × A08 × A14 × D03` | Deepens `A-1`, `A-3`, `A-4`, `A-5`): — Normed-Space Attention Dobrushin Contraction, `Sigmoid-GLU` Gradient Highway & `AdaLN-Zero` (DiT) 
*File*: `TheoryLab/NNSubRiemannian/A16AttnDobrushinGLUAndAdaLN.lean` (399 lines | 5 theorems, 0 lemmas, 5 defs)

```lean
theorem attention_dobrushin_contraction {T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Fin T → Fin T → ℝ) (V : Fin T → E)
    (hP_nn : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i, ∑ j : Fin T, P i j = 1) :
    (∀ (i : Fin T) (R : ℝ), (∀ j, ‖V j‖ ≤ R) → ‖attnOut P V i‖ ≤ R) ∧
    (∀ (i : Fin T) (c : E), attnOut P (fun j => V j + c) i = attnOut P V i + c) ∧
    (∀ (i₁ i₂ : Fin T) (D : ℝ), (∀ j k, ‖V j - V k‖ ≤ D) →
      ‖attnOut P V i₁ - attnOut P V i₂‖ ≤ (1 - rowOverlap (P i₁) (P i₂)) * D)

theorem attention_doubly_stochastic_energy {T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Fin T → Fin T → ℝ) (V : Fin T → E)
    (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_row : ∀ i, ∑ j : Fin T, P i j = 1)
    (hP_col : ∀ j, ∑ i : Fin T, P i j = 1) :
    ∑ i : Fin T, ‖attnOut P V i‖ ^ 2 ≤ ∑ j : Fin T, ‖V j‖ ^ 2

theorem sigmoid_glu_highway_and_bilinear :
    (∀ u : ℝ, 0 < sgluSig u ∧ sgluSig u < 1) ∧
    (∀ u v : ℝ, |sigmoidGLU u v| ≤ |v| ∧ (v ≠ 0 → |sigmoidGLU u v| < |v|)) ∧
    (∀ {d : ℕ} (u v : Fin d → ℝ),
      ∑ i : Fin d, (sigmoidGLU (u i) (v i)) ^ 2 ≤ ∑ i : Fin d, (v i) ^ 2) ∧
    (∀ u v : ℝ, HasDerivAt (fun x => sigmoidGLU u x) (sgluSig u) v ∧ |sgluSig u| < 1) ∧
    (∀ u v : ℝ,
      HasDerivAt (fun x => sigmoidGLU x v) (sgluSig u * (1 - sgluSig u) * v) u ∧
      |sgluSig u * (1 - sgluSig u) * v| ≤ |v| / 4) ∧
    (∀ u₁ u₂ v₁ v₂ : ℝ, |u₁ * v₁ - u₂ * v₂| ≤ |u₁| * |v₁ - v₂| + |v₂| * |u₁ - u₂|)

theorem adaln_zero_identity_and_symmetry_breaking {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h hNorm β : E) (α γ : ℝ) :
    adaLNZero h hNorm 0 γ β = h ∧
    HasDerivAt (fun a : ℝ => adaLNZero h hNorm a γ β) ((1 + γ) • hNorm + β) α ∧
    HasDerivAt (fun g : ℝ => adaLNZero h hNorm α g β) (α • hNorm) γ ∧
    (α = 0 → α • hNorm = 0) ∧
    (α ≠ 0 → hNorm ≠ 0 → α • hNorm ≠ 0) ∧
    HasFDerivAt (fun b : E => adaLNZero h hNorm α γ b)
      (α • ContinuousLinearMap.id ℝ E) β ∧
    (α = 0 → (α • ContinuousLinearMap.id ℝ E) = 0)

theorem attn_glu_adaln_a16_witness :
    (let P : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
     let v0 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
     let v1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![4, 0]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![v0, v1]
     rowOverlap (P 0) (P 1) = 1 / 2 ∧
     ‖attnOut P V 0 - attnOut P V 1‖ = 2 ∧
     ∑ i : Fin 2, ‖attnOut P V i‖ ^ 2 = 10 ∧
     ∑ j : Fin 2, ‖V j‖ ^ 2 = 16 ∧
     ∑ i : Fin 2, ‖attnOut P V i‖ ^ 2 < ∑ j : Fin 2, ‖V j‖ ^ 2) ∧
    (sgluSig 0 = 1 / 2 ∧
     ∑ i : Fin 2, (sigmoidGLU (![0, 0] i) (![3, -4] i)) ^ 2 = 25 / 4 ∧
     ∑ i : Fin 2, (sigmoidGLU (![0, 0] i) (![3, -4] i)) ^ 2 <
       ∑ i : Fin 2, ((![3, -4] : Fin 2 → ℝ) i) ^ 2) ∧
    (let h : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 2]
     let hNorm : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]
     let β : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
     adaLNZero h hNorm 0 0 β = h ∧
     (1 / 2 : ℝ) • hNorm ≠ 0 ∧
     ((1 / 2 : ℝ) • hNorm) 0 = 1)

```

### `A17` — A17 (`A01 × A03 × A05 × A11 × A13 × A15 × A16` | Deepens `A-1`, `A-2`, `A-3`, `A-5` — **100th Lean File!**): — Normed-Space `Residual` Lipschitz Envelope, Hilbert `Cosine/QK-Norm` 
*File*: `TheoryLab/NNSubRiemannian/A17ResCosAttnAndConv1D.lean` (337 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem residual_chain_lipschitz_envelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α M : ℕ → ℝ) (F : ℕ → E → E)
    (hα : ∀ k, 0 ≤ α k) (hM : ∀ k, 0 ≤ M k)
    (hLip : ∀ k x y, ‖F k x - F k y‖ ≤ M k * ‖x - y‖) (x y : E) :
    (∀ L : ℕ, ‖resChain α F L x - resChain α F L y‖ ≤
      (∏ k ∈ Finset.range L, (1 + α k * M k)) * ‖x - y‖) ∧
    (∀ L : ℕ, ‖resChain α F L x - resChain α F L y‖ ≤
      Real.exp (∑ k ∈ Finset.range L, α k * M k) * ‖x - y‖) ∧
    (∀ (L : ℕ) (c Mmax : ℝ), 1 ≤ L → 0 ≤ c → 0 ≤ Mmax → (∀ k, M k ≤ Mmax) →
      ‖resChain (fun _ => c / (L : ℝ)) F L x - resChain (fun _ => c / (L : ℝ)) F L y‖ ≤
        Real.exp (c * Mmax) * ‖x - y‖)

theorem cosine_qknorm_attention_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 0 < γ) :
    (∀ (q k : E) (a b : ℝ), 0 < a → 0 < b →
      cosLogit γ (a • q) (b • k) = cosLogit γ q k) ∧
    (∀ (q k : E), q ≠ 0 → k ≠ 0 → |cosLogit γ q k| ≤ γ) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∀ (q : E) (keys : Fin K → E) (i : Fin K),
      q ≠ 0 → (∀ j, keys j ≠ 0) →
      1 / (1 + ((K : ℝ) - 1) * Real.exp (2 * γ)) ≤ cosAttnWeight γ q keys i ∧
      cosAttnWeight γ q keys i ≤ Real.exp (2 * γ) / (Real.exp (2 * γ) + ((K : ℝ) - 1)))

theorem depthwise_separable_conv_ratio {cIn cOut k : ℝ}
    (hIn : 0 < cIn) (hOut : 0 < cOut) (hk : 0 < k) :
    dsRatio cIn cOut k = 1 / cOut + 1 / k ∧
    (dsRatio cIn cOut k < 1 ↔ cOut + k < cOut * k) ∧
    ((2 ≤ cOut ∧ 3 ≤ k) ∨ (3 ≤ cOut ∧ 2 ≤ k) → dsRatio cIn cOut k < 1)

theorem res_cosattn_dws_a17_witness :
    (∏ _k ∈ Finset.range 10, (1 + (1 / 10 : ℝ) * 2) ≤ Real.exp 2 ∧
     Real.exp 2 < (1 + (2 : ℝ)) ^ 10) ∧
    (let q : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 4]
     let k₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 8]
     cosLogit 1 q k₀ = 1 ∧
     cosLogit 1 ((5 : ℝ) • q) ((7 : ℝ) • k₀) = 1 ∧
     ∀ keys : Fin 4 → EuclideanSpace ℝ (Fin 2), (∀ j, keys j ≠ 0) →
       cosAttnWeight 1 q keys 0 ≤ Real.exp 2 / (Real.exp 2 + 3)) ∧
    (dsRatio 16 64 4 = 17 / 64 ∧ dsRatio 16 64 4 < 1)

```

### `A18` — A18 (`A03 × A09 × A13 × A14 × A15 × A16 × M16` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5`): — Hilbert Unit-Sphere `1`-Lipschitz Normalization, `Softplus` Uniform `ReLU` Sandwich &
*File*: `TheoryLab/NNSubRiemannian/A18SphereSoftplusGQA.lean` (264 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem hilbert_unit_sphere_lip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖unitProj x‖ = 1 ∧
    ‖unitProj y‖ = 1 ∧
    ‖x - y‖ ^ 2 - ‖unitProj x - unitProj y‖ ^ 2 =
      (‖x‖ - ‖y‖) ^ 2 + 2 * (‖x‖ * ‖y‖ - 1) * (1 - inner ℝ (unitProj x) (unitProj y)) ∧
    ‖unitProj x - unitProj y‖ ≤ ‖x - y‖

theorem softplus_relu_sandwich_and_deriv :
    (∀ x : ℝ, max x 0 < softplus x ∧ softplus x ≤ max x 0 + Real.log 2) ∧
    (∀ x : ℝ, softplus x - softplus (-x) = x) ∧
    (∀ x : ℝ, HasDerivAt softplus (sgluSig x) x) ∧
    StrictMono softplus ∧
    (∀ x y : ℝ, |softplus x - softplus y| ≤ |x - y|)

theorem gqa_int4_kv_compression :
    (∀ H_kv H_q : ℝ, 1 < H_kv → H_kv < H_q → 1 / H_q < H_kv / H_q ∧ H_kv / H_q < 1) ∧
    (∀ (H_q H_kv b₀ b_q b_s : ℝ) (G : ℕ),
      0 < H_q → 0 < H_kv → 0 < b₀ → 0 < kvEffBits b_q b_s G →
      (H_q / H_kv) * kvCompRatio b₀ b_q b_s G = (H_q * b₀) / (H_kv * kvEffBits b_q b_s G))

theorem sphere_softplus_gqa_a18_witness :
    (let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 4]
     let y : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 2]
     ‖unitProj x - unitProj y‖ ^ 2 = 2 / 5 ∧
     ‖x - y‖ ^ 2 = 13 ∧
     ‖unitProj x - unitProj y‖ ≤ ‖x - y‖) ∧
    (softplus 0 = Real.log 2 ∧ softplus 2 - softplus (-2) = 2) ∧
    ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128 = 1024 / 33 ∧
     (31 : ℝ) < (64 / 8 : ℝ) * kvCompRatio 16 4 16 128)

```

### `A19` — A19 (`A03 × A05 × A10 × A15 × A17 × A18 × O19` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5`): — `LayerNorm` Mean-Centering Orthogonal Projection, `LoRA` `BA` Submultiplicative Norm 
*File*: `TheoryLab/NNSubRiemannian/A19MeanCenterLoRAAndSoftplusRes.lean` (379 lines | 4 theorems, 0 lemmas, 3 defs)

```lean
theorem layernorm_center_proj {d : ℕ} (hd : 1 ≤ d) :
    (∀ x : EuclideanSpace ℝ (Fin d), vecMean (centerVec x) = 0) ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)) (c : ℝ), centerVec (x + c • onesVec d) = centerVec x) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), centerVec (centerVec x) = centerVec x) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), inner ℝ (centerVec x) (onesVec d) = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ^ 2 = ‖centerVec x‖ ^ 2 + (d : ℝ) * (vecMean x) ^ 2) ∧
    (∀ x y : EuclideanSpace ℝ (Fin d), ‖centerVec x - centerVec y‖ ≤ ‖x - y‖)

theorem lora_ba_frobenius_submult {m r n : ℕ}
    (B : Fin m → Fin r → ℝ) (A : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin m, ∑ j : Fin n, (∑ k : Fin r, B i k * A k j) ^ 2 ≤
      (∑ i : Fin m, ∑ k : Fin r, B i k ^ 2) * (∑ k : Fin r, ∑ j : Fin n, A k j ^ 2)) ∧
    (∑ i : Fin m, (∑ k : Fin r, B i k * (∑ j : Fin n, A k j * x j)) ^ 2 ≤
      (∑ i : Fin m, ∑ k : Fin r, B i k ^ 2) *
        (∑ k : Fin r, ∑ j : Fin n, A k j ^ 2) *
        (∑ j : Fin n, x j ^ 2))

theorem softplus_reschain_envelope :
    (∀ (α : ℝ) (L : ℕ) (x y : ℝ),
      |resChain (fun _ => α) (fun _ => softplus) L x -
        resChain (fun _ => α) (fun _ => softplus) L y| ≤
        (1 + |α|) ^ L * |x - y|) ∧
    (∀ (α : ℝ) (L : ℕ) (x y : ℝ),
      |resChain (fun _ => α) (fun _ => softplus) L x -
        resChain (fun _ => α) (fun _ => softplus) L y| ≤
        Real.exp ((L : ℝ) * |α|) * |x - y|) ∧
    (∀ (c : ℝ) (L : ℕ) (x y : ℝ), 1 ≤ L →
      |resChain (fun _ => c / (L : ℝ)) (fun _ => softplus) L x -
        resChain (fun _ => c / (L : ℝ)) (fun _ => softplus) L y| ≤
        Real.exp |c| * |x - y|)

theorem center_lora_softplus_a19_witness :
    (let x : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 4, 7]
     vecMean x = 4 ∧
     inner ℝ (centerVec x) (onesVec 3) = 0 ∧
     ‖x‖ ^ 2 = 66 ∧
     ‖centerVec x‖ ^ 2 = 18 ∧
     ‖x‖ ^ 2 = ‖centerVec x‖ ^ 2 + 48) ∧
    (let B : Fin 2 → Fin 1 → ℝ := ![![3], ![4]]
     let A : Fin 1 → Fin 2 → ℝ := ![![1, 2]]
     let x₁ : Fin 2 → ℝ := ![1, 1]
     let x₂ : Fin 2 → ℝ := ![1, 2]
     (∑ i : Fin 2, (∑ k : Fin 1, B i k * (∑ j : Fin 2, A k j * x₁ j)) ^ 2 = 225) ∧
     (∑ i : Fin 2, (∑ k : Fin 1, B i k * (∑ j : Fin 2, A k j * x₁ j)) ^ 2 ≤ 250) ∧
     (∑ i : Fin 2, (∑ k : Fin 1, B i k * (∑ j : Fin 2, A k j * x₂ j)) ^ 2 =
       (∑ i : Fin 2, ∑ k : Fin 1, B i k ^ 2) *
         (∑ k : Fin 1, ∑ j : Fin 2, A k j ^ 2) *
         (∑ j : Fin 2, x₂ j ^ 2))) ∧
    (∀ x y : ℝ,
      |resChain (fun _ => (1 / 4 : ℝ)) (fun _ => softplus) 4 x -
        resChain (fun _ => (1 / 4 : ℝ)) (fun _ => softplus) 4 y| ≤ (625 / 256 : ℝ) * |x - y| ∧
      |resChain (fun _ => (-1 / 4 : ℝ)) (fun _ => softplus) 4 x -
        resChain (fun _ => (-1 / 4 : ℝ)) (fun _ => softplus) 4 y| ≤ (625 / 256 : ℝ) * |x - y|)

```

### `A20` — A20 (`A01 × A03 × A05 × A10 × A15 × A17 × A18 × A19` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **20th `A` Milestone**): — `F`-Pair `RoPE` Orthogonal Group Isometry, `MHA` Outpu
*File*: `TheoryLab/NNSubRiemannian/A20RoPEMHAAndVecSoftplus.lean` (318 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem rope_nd_isometry_and_relpos {F : ℕ} (ω : Fin F → ℝ) :
    (∀ (p : ℝ) (v : Fin F → ℝ × ℝ), ropeSqNorm (ropeApply ω p v) = ropeSqNorm v) ∧
    (∀ v : Fin F → ℝ × ℝ, ropeApply ω 0 v = v) ∧
    (∀ (p₁ p₂ : ℝ) (v : Fin F → ℝ × ℝ),
      ropeApply ω p₁ (ropeApply ω p₂ v) = ropeApply ω (p₁ + p₂) v) ∧
    (∀ (p : ℝ) (v : Fin F → ℝ × ℝ), ropeApply ω (-p) (ropeApply ω p v) = v) ∧
    (∀ (p₁ p₂ : ℝ) (q k : Fin F → ℝ × ℝ),
      ropeInner (ropeApply ω p₁ q) (ropeApply ω p₂ k) = ropeInner (ropeApply ω (p₁ - p₂) q) k)

theorem mha_concat_and_center_bound {d H dh : ℕ} (hd : 1 ≤ d)
    (W_O : Fin d → Fin H → Fin dh → ℝ) (z : Fin H → Fin dh → ℝ) :
    ‖centerVec (concatProj W_O z)‖ ^ 2 ≤ ‖concatProj W_O z‖ ^ 2 ∧
    ‖concatProj W_O z‖ ^ 2 ≤
      (∑ i : Fin d, ∑ h : Fin H, ∑ j : Fin dh, W_O i h j ^ 2) *
        (∑ h : Fin H, ∑ j : Fin dh, z h j ^ 2)

theorem coord_softplus_reschain_hilbert {d : ℕ} :
    (∀ x y : EuclideanSpace ℝ (Fin d), ‖vecSoftplus x - vecSoftplus y‖ ≤ ‖x - y‖) ∧
    (∀ (α : ℝ) (L : ℕ) (x y : EuclideanSpace ℝ (Fin d)),
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L x -
        resChain (fun _ => α) (fun _ => vecSoftplus) L y‖ ≤
        (1 + |α|) ^ L * ‖x - y‖) ∧
    (∀ (α : ℝ) (L : ℕ) (x y : EuclideanSpace ℝ (Fin d)),
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L x -
        resChain (fun _ => α) (fun _ => vecSoftplus) L y‖ ≤
        Real.exp ((L : ℝ) * |α|) * ‖x - y‖) ∧
    (∀ (c : ℝ) (L : ℕ) (x y : EuclideanSpace ℝ (Fin d)), 1 ≤ L →
      ‖resChain (fun _ => c / (L : ℝ)) (fun _ => vecSoftplus) L x -
        resChain (fun _ => c / (L : ℝ)) (fun _ => vecSoftplus) L y‖ ≤
        Real.exp |c| * ‖x - y‖)

theorem rope_mha_vsp_a20_witness :
    (let ω : Fin 2 → ℝ := ![1, 2]
     let q : Fin 2 → ℝ × ℝ := ![(1, 2), (3, 4)]
     let k : Fin 2 → ℝ × ℝ := ![(2, -1), (0, 5)]
     ropeSqNorm (ropeApply ω 3 q) = 30 ∧
     ropeInner (ropeApply ω 3 q) (ropeApply ω 1 k) = ropeInner (ropeApply ω 2 q) k) ∧
    (let W_O : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i h j =>
       if i = h then (if j = 0 then 1 else 0) else 0
     let z : Fin 2 → Fin 2 → ℝ := fun h j => if j = 0 then (if h = 0 then 2 else 4) else 0
     ‖centerVec (concatProj W_O z)‖ ^ 2 = 2 ∧
     ‖concatProj W_O z‖ ^ 2 = 20 ∧
     ‖centerVec (concatProj W_O z)‖ ^ 2 ≤
       (∑ i : Fin 2, ∑ h : Fin 2, ∑ j : Fin 2, W_O i h j ^ 2) *
         (∑ h : Fin 2, ∑ j : Fin 2, z h j ^ 2)) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 3),
      ‖resChain (fun _ => (-1 / 2 : ℝ)) (fun _ => vecSoftplus) 3 x -
        resChain (fun _ => (-1 / 2 : ℝ)) (fun _ => vecSoftplus) 3 y‖ ≤
        (27 / 8 : ℝ) * ‖x - y‖)

```

### `A21` — A21 (`A03 × A05 × A09 × A10 × A15 × A17 × A18 × A19 × A20 × O21` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5`): — `LoRA` Multi-Adapter Convex Merging (Pythagorean Diversity Gain), `
*File*: `TheoryLab/NNSubRiemannian/A21LoRASoupRoPEQKAndBlock.lean` (311 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem lora_soup_pythagorean_and_bound {M m r n : ℕ}
    (w : Fin M → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hsw : ∑ s : Fin M, w s = 1)
    (B : Fin M → Fin m → Fin r → ℝ) (A : Fin M → Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ s : Fin M, w s * ∑ i : Fin m, loraAct (B s) (A s) x i ^ 2 =
      (∑ i : Fin m, loraSoupAct w B A x i ^ 2) +
        ∑ s : Fin M, w s * ∑ i : Fin m,
          (loraAct (B s) (A s) x i - loraSoupAct w B A x i) ^ 2) ∧
    (∑ i : Fin m, loraSoupAct w B A x i ^ 2 ≤
      ∑ s : Fin M, w s * ∑ i : Fin m, loraAct (B s) (A s) x i ^ 2) ∧
    (∑ i : Fin m, loraSoupAct w B A x i ^ 2 ≤
      (∑ s : Fin M, w s *
          (∑ i : Fin m, ∑ k : Fin r, B s i k ^ 2) *
          (∑ k : Fin r, ∑ j : Fin n, A s k j ^ 2)) *
        (∑ j : Fin n, x j ^ 2))

theorem rope_qknorm_logit_invariance_and_cap {F : ℕ} (ω : Fin F → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p₁ p₂ : ℝ) (q k : Fin F → ℝ × ℝ)
    (hq : 0 < ropeSqNorm q) (hk : 0 < ropeSqNorm k) :
    (∀ a b : ℝ, 0 < a → 0 < b →
      ropeCosLogit γ ω p₁ p₂ (ropeScale a q) (ropeScale b k) =
        ropeCosLogit γ ω (p₁ - p₂) 0 q k) ∧
    |ropeCosLogit γ ω p₁ p₂ q k| ≤ γ

theorem unitproj_vecsoftplus_block_envelope {d : ℕ} (α : ℝ) (L : ℕ)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj x) -
      resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj y)‖ ≤
      (1 + |α|) ^ L * ‖x - y‖ ∧
    ‖resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj x) -
      resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj y)‖ ≤
      Real.exp ((L : ℝ) * |α|) * ‖x - y‖

theorem soup_ropeattn_block_a21_witness :
    (let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let B : Fin 2 → Fin 2 → Fin 1 → ℝ := fun s i _ => if s = i then 1 else 0
     let A : Fin 2 → Fin 1 → Fin 2 → ℝ := fun s _ j => if s = j then 2 else 0
     let x : Fin 2 → ℝ := ![1, 1]
     ∑ s : Fin 2, w s * ∑ i : Fin 2, loraAct (B s) (A s) x i ^ 2 = 4 ∧
     ∑ i : Fin 2, loraSoupAct w B A x i ^ 2 = 2 ∧
     ∑ s : Fin 2, w s * ∑ i : Fin 2, (loraAct (B s) (A s) x i - loraSoupAct w B A x i) ^ 2 = 2) ∧
    (let ω : Fin 2 → ℝ := ![1, 2]
     let q : Fin 2 → ℝ × ℝ := ![(1, 2), (3, 4)]
     let k : Fin 2 → ℝ × ℝ := ![(2, -1), (0, 5)]
     ropeCosLogit 1 ω 3 1 (ropeScale 5 q) (ropeScale 7 k) = ropeCosLogit 1 ω 2 0 q k ∧
     |ropeCosLogit 1 ω 3 1 q k| ≤ 1) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ → 1 ≤ ‖y‖ →
      ‖resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj x) -
        resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj y)‖ ≤
        (9 / 4 : ℝ) * ‖x - y‖)

```

### `A22` — A22 (`A01 × A04 × A06 × A17 × A18 × A19 × A20 × A21 × M22` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **120th Lean File Milestone!**): — `LogSumExp` Shift-Equivariance & `ℓ_∞` `
*File*: `TheoryLab/NNSubRiemannian/A22LSEShiftTropicalAndBlock.lean` (216 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem lse_shift_and_smax_invariance {K : ℕ} (hK : 1 ≤ K) :
    (∀ (z : Fin K → ℝ) (c : ℝ), lseVec (fun i => z i + c) = lseVec z + c) ∧
    (∀ (z : Fin K → ℝ) (c : ℝ), smaxVec (fun i => z i + c) = smaxVec z) ∧
    (∀ (z w : Fin K → ℝ) (M : ℝ), (∀ i, |z i - w i| ≤ M) → |lseVec z - lseVec w| ≤ M)

theorem lse_max_sandwich {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℝ) (zMax : ℝ)
    (hle : ∀ i : Fin K, z i ≤ zMax) (heq : ∃ i₀ : Fin K, z i₀ = zMax) :
    (zMax ≤ lseVec z ∧ lseVec z ≤ zMax + Real.log K) ∧
    (∀ β : ℝ, 0 < β →
      zMax ≤ lseVec (fun i => β * z i) / β ∧
      lseVec (fun i => β * z i) / β ≤ zMax + Real.log K / β)

theorem layernorm_unitproj_softplus_block {d : ℕ} (hd : 1 ≤ d) (α : ℝ) (L : ℕ) :
    (∀ (x : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec (x + c • onesVec d))) =
        resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec x))) ∧
    (∀ x y : EuclideanSpace ℝ (Fin d), 1 ≤ ‖centerVec x‖ → 1 ≤ ‖centerVec y‖ →
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec x)) -
        resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec y))‖ ≤
        (1 + |α|) ^ L * ‖x - y‖ ∧
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec x)) -
        resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec y))‖ ≤
        Real.exp ((L : ℝ) * |α|) * ‖x - y‖)

theorem lse_tropical_block_a22_witness :
    (let z : Fin 4 → ℝ := ![1, 2, 3, 5]
     (5 ≤ lseVec z ∧ lseVec z ≤ 5 + Real.log 4) ∧
     (5 ≤ lseVec (fun i => 10 * z i) / 10 ∧
       lseVec (fun i => 10 * z i) / 10 ≤ 5 + Real.log 4 / 10) ∧
     lseVec (fun i => z i + 10) = lseVec z + 10 ∧
     smaxVec (fun i => z i + 10) = smaxVec z) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖centerVec x‖ → 1 ≤ ‖centerVec y‖ →
      ‖resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj (centerVec x)) -
        resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj (centerVec y))‖ ≤
        (9 / 4 : ℝ) * ‖x - y‖)

```

### `A23` — A23 (`A01 × A04 × A15 × A18 × A19 × A21 × A22 × M22 × M23` | Deepens `A-1`, `A-3`, `A-4`, `A-5` — opens Round 15): — Exact `Softmax` Jacobian (`diag(p) - p pᵀ`), `Popoviciu` Varian
*File*: `TheoryLab/NNSubRiemannian/A23SoftmaxJacobianSparsemaxAndRMS.lean` (646 lines | 4 theorems, 0 lemmas, 3 defs)

```lean
theorem softmax_jacobian_popoviciu_bound {K : ℕ} (hK : 1 ≤ K) (z v : Fin K → ℝ)
    (vMin vMax : ℝ) (hv : ∀ i : Fin K, vMin ≤ v i ∧ v i ≤ vMax) :
    let p := smaxVec z
    (∀ i : Fin K,
      HasDerivAt (fun t : ℝ => smaxVec (fun j => z j + t * v j) i) (smaxJacApp p v i) 0) ∧
    (∑ i : Fin K, v i * smaxJacApp p v i = discVar p v ∧ 0 ≤ discVar p v) ∧
    (discVar p v ≤ (1 / 4) * (vMax - vMin) ^ 2) ∧
    (discVar p v ≤ (1 / 2) * ∑ i : Fin K, (v i) ^ 2) ∧
    (∑ i : Fin K, (smaxJacApp p v i) ^ 2 ≤ (1 / 4) * ∑ i : Fin K, (v i) ^ 2 ∧
      Real.sqrt (∑ i : Fin K, (smaxJacApp p v i) ^ 2) ≤
        (1 / 2) * Real.sqrt (∑ i : Fin K, (v i) ^ 2))

theorem sparsemax_kkt_uniqueness_and_nonexp {K : ℕ} :
    (∀ z p q : Fin K → ℝ, IsSparsemaxKKT z p → (∀ i, 0 ≤ q i) → ∑ i : Fin K, q i = 1 →
      0 ≤ ∑ i : Fin K, (q i - p i) * (p i - z i) ∧
      (∑ i : Fin K, (p i - z i) ^ 2 + ∑ i : Fin K, (q i - p i) ^ 2 ≤
        ∑ i : Fin K, (q i - z i) ^ 2) ∧
      (∑ i : Fin K, (q i - z i) ^ 2 ≤ ∑ i : Fin K, (p i - z i) ^ 2 → q = p)) ∧
    (∀ z p : Fin K → ℝ, ∀ c : ℝ, IsSparsemaxKKT z p → IsSparsemaxKKT (fun i => z i + c) p) ∧
    (∀ z z' p p' : Fin K → ℝ, IsSparsemaxKKT z p → IsSparsemaxKKT z' p' →
      ∑ i : Fin K, (p i - p' i) ^ 2 ≤ ∑ i : Fin K, (p i - p' i) * (z i - z' i) ∧
      ∑ i : Fin K, (p i - p' i) ^ 2 ≤ ∑ i : Fin K, (z i - z' i) ^ 2 ∧
      Real.sqrt (∑ i : Fin K, (p i - p' i) ^ 2) ≤ Real.sqrt (∑ i : Fin K, (z i - z' i) ^ 2))

theorem unitproj_tangent_jacobian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) (v : E) :
    let u := unitProj x
    let Jv := ‖x‖⁻¹ • (v - inner ℝ u v • u)
    HasDerivAt (fun t : ℝ => unitProj (x + t • v)) Jv 0 ∧
    ‖x‖⁻¹ • (x - inner ℝ u x • u) = 0 ∧
    inner ℝ u Jv = 0 ∧
    ‖Jv‖ ^ 2 = (‖x‖⁻¹) ^ 2 * (‖v‖ ^ 2 - (inner ℝ u v) ^ 2) ∧
    ‖Jv‖ ≤ ‖v‖ / ‖x‖

theorem softmax_sparsemax_unitproj_a23_witness :
    (let p := smaxVec (![0, 0] : Fin 2 → ℝ)
     let v : Fin 2 → ℝ := ![1, -1]
     smaxJacApp p v 0 = 1 / 2 ∧ smaxJacApp p v 1 = -(1 / 2) ∧
     discVar p v = 1 ∧
     Real.sqrt (∑ i : Fin 2, (smaxJacApp p v i) ^ 2) =
       (1 / 2) * Real.sqrt (∑ i : Fin 2, (v i) ^ 2)) ∧
    (let z : Fin 3 → ℝ := ![2, 3 / 2, 0]
     let p : Fin 3 → ℝ := ![3 / 4, 1 / 4, 0]
     let u : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
     IsSparsemaxKKT z p ∧ p 2 = 0 ∧
     ∑ i : Fin 3, (p i - z i) ^ 2 < ∑ i : Fin 3, (u i - z i) ^ 2) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     let v : EuclideanSpace ℝ (Fin 2) := e ![-4, 3]
     let u := unitProj x
     let Jv := ‖x‖⁻¹ • (v - inner ℝ u v • u)
     ‖x‖⁻¹ • (x - inner ℝ u x • u) = 0 ∧
     Jv 0 = -(4 / 5) ∧ Jv 1 = 3 / 5 ∧ ‖Jv‖ = 1)

```

### `A24` — A36 (`A-7` | Level-2 Frontier: Generative Flow Matching & Rectified Flow Geometry): — Conditional Flow Matching Unbiasedness, Benamou-Brenier Straight-Line Optimality, — 1-Step Rec
*File*: `TheoryLab/NNSubRiemannian/A24FlowMatchingAndRectifiedFlow.lean` (651 lines | 5 theorems, 3 lemmas, 5 defs)

```lean
theorem cfm_pythagorean_unbiasedness_and_gradient
    [Fintype ι] [Fintype α] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (pos : ι → α) (u : ι → E) :
    (∀ v : α → E, cfmLoss w pos u v = fmLoss w pos u v + condVar w pos u) ∧
    0 ≤ condVar w pos u ∧
    (∀ v : α → E, condVar w pos u ≤ cfmLoss w pos u v) ∧
    (∀ v : α → E, cfmLoss w pos u v = condVar w pos u ↔
      ∀ a : α, 0 < fiberWeight w pos a → v a = condVel w pos u a) ∧
    (∀ v h : α → E,
      HasDerivAt (fun s : ℝ => cfmLoss w pos u (fun a => v a + s • h a))
        (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫) 0 ∧
      HasDerivAt (fun s : ℝ => fmLoss w pos u (fun a => v a + s • h a))
        (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫) 0) ∧
    (0 < condVar w pos u ↔ ∃ i : ι, 0 < w i ∧ u i ≠ condVel w pos u (pos i))

theorem cfm_linear_interpolant_identity [Fintype ι] [DecidableEq E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x₀ x₁ : ι → E) (t : ℝ) (v : E → E) :
    let xt : ι → E := fun i => (1 - t) • x₀ i + t • x₁ i
    let u : ι → E := fun i => x₁ i - x₀ i
    let img := (Finset.univ.image xt)
    let p : E → ℝ := fun x => ∑ i ∈ Finset.univ.filter (fun i => xt i = x), w i
    let vStar : E → E := fun x => (p x)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i => xt i = x), w i • u i
    (∑ i : ι, w i * ‖v (xt i) - u i‖ ^ 2) =
      (∑ x ∈ img, p x * ‖v x - vStar x‖ ^ 2) +
      (∑ i : ι, w i * ‖vStar (xt i) - u i‖ ^ 2)

theorem benamou_brenier_straight_line_optimality
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (γ γ' : ℝ → E) (x₀ x₁ : E)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hcont : ContinuousOn γ' (Set.Icc (0 : ℝ) 1))
    (h0 : γ 0 = x₀) (h1 : γ 1 = x₁) :
    (∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) =
      ‖x₁ - x₀‖ ^ 2 + ∫ t in (0 : ℝ)..1, ‖γ' t - (x₁ - x₀)‖ ^ 2 ∧
    ‖x₁ - x₀‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2 ∧
    ((∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) = ‖x₁ - x₀‖ ^ 2 ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = (1 - t) • x₀ + t • x₁) ∧
    ‖x₁ - x₀‖ ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ∧
    (∫ t in (0 : ℝ)..1, ‖γ' t‖) ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2

theorem reflow_kinetic_energy_contraction {K : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (w : Fin K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (x₀ x₁ : Fin K → E) (γ γ' : Fin K → ℝ → E) (cVar : ℝ → ℝ)
    (hderiv : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (γ k) (γ' k t) t)
    (hcont : ∀ k, ContinuousOn (γ' k) (Set.Icc (0 : ℝ) 1))
    (hcVar_cont : ContinuousOn cVar (Set.Icc (0 : ℝ) 1))
    (hcVar_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cVar t)
    (hmatch : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ k : Fin K, w k * ‖γ' k t‖ ^ 2 = (∑ k : Fin K, w k * ‖x₁ k - x₀ k‖ ^ 2) - cVar t) :
    let costOrig := ∑ k : Fin K, w k * ‖x₁ k - x₀ k‖ ^ 2
    let costReflow := ∑ k : Fin K, w k * ‖γ k 1 - γ k 0‖ ^ 2
    let bendDeficit := ∑ k : Fin K, w k * ∫ t in (0 : ℝ)..1, ‖γ' k t - (γ k 1 - γ k 0)‖ ^ 2
    let crossDeficit := ∫ t in (0 : ℝ)..1, cVar t
    costReflow + bendDeficit + crossDeficit = costOrig ∧
    costReflow ≤ costOrig ∧
    ((∃ k, 0 < w k ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, γ k t ≠ (1 - t) • γ k 0 + t • γ k 1) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < cVar t) →
      costReflow < costOrig)

theorem l1_vs_l2_cfm_separation_and_a36_witness :
    let e : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![p.1, p.2]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e (-1, 1), e (-1, -1)]
    let x₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e (1, -1), e (1, 1)]
    let x₁' : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e (1, 1), e (1, -1)]
    let xt : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => (1 / 2 : ℝ) • x₀ i + (1 / 2 : ℝ) • x₁ i
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => x₁ i - x₀ i
    let vStar : EuclideanSpace ℝ (Fin 2) := e (2, 0)
    (∀ i : Fin 2, xt i = 0) ∧
    (∑ i : Fin 2, w i * ‖vStar - u i‖ ^ 2) = 4 ∧
    (∀ δ : ℝ, ∑ i : Fin 2, w i * ‖e (2, δ) - u i‖ ^ 2 = 4 + δ ^ 2) ∧
    (∑ i : Fin 2, w i * ‖x₁ i - x₀ i‖ ^ 2) = 8 ∧
    (∑ i : Fin 2, w i * ‖x₁' i - x₀ i‖ ^ 2) = 4 ∧
    (let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e (2 * t - 1, 4 * t * (1 - t))
     let γ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e (2, 4 - 8 * t)
     γ 0 = e (-1, 0) ∧ γ 1 = e (1, 0) ∧
     (∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) = 28 / 3 ∧
     ‖γ 1 - γ 0‖ ^ 2 = 4) ∧
    (let u3 : Fin 3 → ℝ := ![0, 0, 1]
     (∑ i : Fin 3, (1 / 3 : ℝ) * (u3 i - 1 / 3) ^ 2) = 2 / 9 ∧
     (∑ i : Fin 3, (1 / 3 : ℝ) * (u3 i - 0) ^ 2) = 1 / 3 ∧
     (∑ i : Fin 3, (1 / 3 : ℝ) * |u3 i - 0|) = 1 / 3 ∧
     (∑ i : Fin 3, (1 / 3 : ℝ) * |u3 i - 1 / 3|) = 4 / 9)

```

### `A25` — A37 (`A-6` | Level-2 Frontier): Permutation-Invariant Attention vs. Recurrent State-Tracking Separation
*File*: `TheoryLab/NNSubRiemannian/A25AttentionVsRNNStateTracking.lean` (502 lines | 4 theorems, 0 lemmas, 9 defs)

```lean
theorem perm_invariant_pooling_impossibility
    {T : ℕ} {α β γ : Type*}
    (pool : (Fin T → α) → β) (read : β → γ)
    (hinv : ∀ (x : Fin T → α) (π : Equiv.Perm (Fin T)), pool (x ∘ π) = pool x) :
    (∀ (x : Fin T → α) (π : Equiv.Perm (Fin T)), read (pool (x ∘ π)) = read (pool x)) ∧
    (∀ (hT : 2 ≤ T) (a b : α), a ≠ b →
      ∀ (x : Fin T → α),
        x ⟨0, by omega⟩ = a → x ⟨1, by omega⟩ = b →
        let π := Equiv.swap (⟨0, by omega⟩ : Fin T) ⟨1, by omega⟩
        let x' := x ∘ π
        x' ⟨0, by omega⟩ = b ∧ x' ⟨1, by omega⟩ = a ∧
        x ≠ x' ∧ read (pool x) = read (pool x')) ∧
    (∀ (v : α → ℝ) (x : Fin T → α) (π : Equiv.Perm (Fin T)),
      unifAttn v (x ∘ π) = unifAttn v x) ∧
    (∀ (v : α → ℝ) (x y : Fin T → α) (i₀ : Fin T),
      (∀ i : Fin T, i ≠ i₀ → x i = y i) →
      |unifAttn v x - unifAttn v y| = |v (x i₀) - v (y i₀)| / (T : ℝ))

theorem bounded_logit_soft_attention_dilution
    {T : ℕ} (hT : 0 < T) {α : Type*}
    (s_x s_y : Fin T → ℝ) (v : α → ℝ) (x y : Fin T → α)
    (i₀ : Fin T) (c B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hagree_x : ∀ i : Fin T, i ≠ i₀ → x i = y i)
    (hagree_s : ∀ i : Fin T, i ≠ i₀ → s_x i = s_y i)
    (hsx_lo : ∀ i : Fin T, c ≤ s_x i) (hsx_hi : ∀ i : Fin T, s_x i ≤ c + B)
    (hsy_lo : ∀ i : Fin T, c ≤ s_y i) (hsy_hi : ∀ i : Fin T, s_y i ≤ c + B)
    (hv_bound : ∀ a : α, |v a| ≤ M) :
    let wx := fun i => Real.exp (s_x i) / ∑ j : Fin T, Real.exp (s_x j)
    let wy := fun i => Real.exp (s_y i) / ∑ j : Fin T, Real.exp (s_y j)
    (∑ i : Fin T, |wx i - wy i|) ≤ 2 * (Real.exp B - 1) / (T : ℝ) ∧
    |softmaxAttn s_x v x - softmaxAttn s_y v y| ≤ (3 * Real.exp B - 1) * M / (T : ℝ)

theorem rnn_ssm_parity_zk_and_s3_state_tracking :
    (∀ l : List Bool, parityRun l = (-1 : ℝ) ^ (l.count true) ∧ |parityRun l| = 1) ∧
    (∀ l₁ l₂ : List Bool, parityRun (l₁ ++ l₂) = parityRun l₁ * parityRun l₂) ∧
    (∀ (l₁ l₂ : List Bool) (b : Bool),
      |parityRun (l₁ ++ b :: l₂) - parityRun (l₁ ++ (!b) :: l₂)| = 2) ∧
    (∀ (k : ℕ) (l : List (ZMod k)), modRun k l = l.sum) ∧
    (∀ (k : ℕ), modRun k (List.replicate k (1 : ZMod k)) = 0) ∧
    (∀ l : List (Equiv.Perm (Fin 3)),
      s3Run l = permMat (l.foldl (fun g σ => σ * g) 1)) ∧
    (∀ l₁ l₂ : List (Equiv.Perm (Fin 3)), s3Run (l₁ ++ l₂) = s3Run l₂ * s3Run l₁) ∧
    (s3Run [Equiv.swap 0 1, Equiv.swap 1 2] ≠ s3Run [Equiv.swap 1 2, Equiv.swap 0 1])

theorem attention_vs_rnn_a37_witness :
    let v : Bool → ℝ := fun b => if b then -1 else 1
    let x100 : Fin 100 → Bool := fun _ => false
    let y100 : Fin 100 → Bool := fun i => if i = 0 then true else false
    (|unifAttn v x100 - unifAttn v y100| = 1 / 50) ∧
    (∀ (sx sy : Fin 100 → ℝ),
      (∀ i : Fin 100, i ≠ 0 → sx i = sy i) →
      (∀ i : Fin 100, 0 ≤ sx i ∧ sx i ≤ 1) →
      (∀ i : Fin 100, 0 ≤ sy i ∧ sy i ≤ 1) →
      |softmaxAttn sx v x100 - softmaxAttn sy v y100| ≤ (3 * Real.exp 1 - 1) / 100 ∧
      (3 * Real.exp 1 - 1) / 100 < 8 / 100) ∧
    (|parityRun (List.replicate 100 false) - parityRun (true :: List.replicate 99 false)| = 2) ∧
    (let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
     (∀ {β γ : Type*} (pool : (Fin 2 → Equiv.Perm (Fin 3)) → β) (read : β → γ),
       (∀ (z : Fin 2 → Equiv.Perm (Fin 3)) (π : Equiv.Perm (Fin 2)), pool (z ∘ π) = pool z) →
       read (pool ![s01, s12]) = read (pool ![s12, s01])) ∧
     s3Run [s01, s12] 0 1 = 1 ∧
     s3Run [s12, s01] 0 1 = 0)

```

### `A26` — A38 (`A-8` | Level-2 Frontier: Equivariant, Geometric, Graph & Multimodal Architectures): — DeepSets `S_n` Equivariance Characterization, Reynolds Group Averaging, GNN Oversmoothin
*File*: `TheoryLab/NNSubRiemannian/A26EquivariantGNNAndWL.lean` (512 lines | 6 theorems, 0 lemmas, 6 defs)

```lean
theorem deepSets_sn_equivariance_iff {n : ℕ} (hn : 2 ≤ n) (W : Matrix (Fin n) (Fin n) ℝ) :
    (∀ (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ), W *ᵥ (x ∘ π) = (W *ᵥ x) ∘ π) ↔
      ∃ a b : ℝ, W = deepSetsMat a b

theorem reynolds_projection_and_closure {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G → Matrix (Fin n) (Fin n) ℝ)
    (hρ_mul : ∀ g h, ρ (g * h) = ρ g * ρ h)
    (hρ_one : ρ 1 = 1)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    let Wbar : Matrix (Fin n) (Fin n) ℝ :=
      (1 / (Fintype.card G : ℝ)) • ∑ g : G, ρ g⁻¹ * W * ρ g
    (∀ h : G, Wbar * ρ h = ρ h * Wbar) ∧
    ((∀ h : G, W * ρ h = ρ h * W) → Wbar = W) ∧
    (∀ (f₁ f₂ : (Fin n → ℝ) → (Fin n → ℝ)) (r : (Fin n → ℝ) → ℝ),
      (∀ g x, f₁ (ρ g *ᵥ x) = ρ g *ᵥ f₁ x) →
      (∀ g x, f₂ (ρ g *ᵥ x) = ρ g *ᵥ f₂ x) →
      (∀ g x, r (ρ g *ᵥ x) = r x) →
      (∀ g x, f₂ (f₁ (ρ g *ᵥ x)) = ρ g *ᵥ f₂ (f₁ x)) ∧
      (∀ g x, r (f₁ (ρ g *ᵥ x)) = r (f₁ x)))

theorem gnn_dirichlet_energy_oversmoothing {n : ℕ} (hn : 0 < n)
    (w P : Matrix (Fin n) (Fin n) ℝ)
    (hw_nn : ∀ i j, 0 ≤ w i j) (hw_sym : ∀ i j, w i j = w j i)
    (dMax : ℝ) (hd : ∀ i, ∑ j : Fin n, w i j ≤ dMax)
    (hP_row : P *ᵥ constVec 1 = constVec 1)
    (hP_col : ∀ j, ∑ i : Fin n, P i j = 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hgap : ∀ u : Fin n → ℝ, ∑ i : Fin n, u i = 0 →
      sqNorm (P *ᵥ u) ≤ (1 - γ) ^ 2 * sqNorm u)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h0 : Fin n → ℝ) :
    let step : (Fin n → ℝ) → (Fin n → ℝ) := fun h => (1 - α) • h + α • (P *ᵥ h)
    let c : ℝ := (∑ i : Fin n, h0 i) / (n : ℝ)
    (∀ ℓ : ℕ, ∑ i : Fin n, (step^[ℓ] h0) i = ∑ i : Fin n, h0 i) ∧
    (∀ ℓ : ℕ, sqNorm (step^[ℓ] h0 - constVec c) ≤ (1 - α * γ) ^ (2 * ℓ) * sqNorm (h0 - constVec c)) ∧
    (∀ ℓ : ℕ, dirichletEnergy w (step^[ℓ] h0) ≤
      2 * dMax * (1 - α * γ) ^ (2 * ℓ) * sqNorm (h0 - constVec c)) ∧
    (0 < α * γ → Tendsto (fun ℓ : ℕ => dirichletEnergy w (step^[ℓ] h0)) atTop (nhds 0))

theorem wl1_c6_vs_two_triangles_impossibility {β : Type*} [AddCommMonoid β] :
    (adjC6ᵀ = adjC6 ∧ adj2K3ᵀ = adj2K3) ∧
    ((∀ i : Fin 6, adjC6 i i = 0) ∧ (∀ i : Fin 6, adj2K3 i i = 0)) ∧
    ((∀ i : Fin 6, ∑ j : Fin 6, adjC6 i j = 2) ∧ (∀ i : Fin 6, ∑ j : Fin 6, adj2K3 i j = 2)) ∧
    (∀ (upd : β → β → β) (c₀ : β),
      let mp := fun (A : Matrix (Fin 6) (Fin 6) ℝ) (h : Fin 6 → β) (i : Fin 6) =>
        upd (h i) (∑ j : Fin 6, if A i j = 1 then h j else 0)
      ∀ L : ℕ, ∃ cL : β,
        (∀ i : Fin 6, (mp adjC6)^[L] (fun _ => c₀) i = cL) ∧
        (∀ i : Fin 6, (mp adj2K3)^[L] (fun _ => c₀) i = cL)) ∧
    (Matrix.trace (adjC6 * adjC6 * adjC6) = 0 ∧ Matrix.trace (adj2K3 * adj2K3 * adj2K3) = 12)

theorem clip_modality_gap_invariance {K d : ℕ} (u v : Fin K → Fin d → ℝ) (Δ : Fin d → ℝ)
    (τ : ℝ) (horth : ∀ j : Fin K, dotProduct Δ (v j) = 0) :
    let uShift := fun i => u i + Δ
    let clipLoss := fun (a b : Fin K → Fin d → ℝ) =>
      ∑ i : Fin K, -Real.log
        (Real.exp (dotProduct (a i) (b i) / τ) /
          ∑ j : Fin K, Real.exp (dotProduct (a i) (b j) / τ))
    (∀ i j : Fin K, dotProduct (uShift i) (v j) = dotProduct (u i) (v j)) ∧
    clipLoss uShift v = clipLoss u v

theorem equivariant_gnn_wl_clip_a38_witness :
    (∀ (π : Equiv.Perm (Fin 5)) (x : Fin 5 → ℝ),
      deepSetsMat 2 3 *ᵥ (x ∘ π) = (deepSetsMat 2 3 *ᵥ x) ∘ π) ∧
    (¬ ∀ (π : Equiv.Perm (Fin 5)) (x : Fin 5 → ℝ),
      (fun i j : Fin 5 => if i = 0 ∧ j = 1 then (1 : ℝ) else 0) *ᵥ (x ∘ π) =
        ((fun i j : Fin 5 => if i = 0 ∧ j = 1 then (1 : ℝ) else 0) *ᵥ x) ∘ π) ∧
    (let wK3 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j then 0 else 1
     let PK3 : Matrix (Fin 3) (Fin 3) ℝ := fun _ _ => (1 / 3 : ℝ)
     let step : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun h => (1 / 2 : ℝ) • h + (1 / 2 : ℝ) • (PK3 *ᵥ h)
     ∀ ℓ : ℕ, dirichletEnergy wK3 (step^[ℓ] ![1, -1, 0]) ≤ 8 * (1 / 4 : ℝ) ^ ℓ) ∧
    (let u : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0]]
     let Δ : Fin 3 → ℝ := ![0, 0, 10]
     ∀ i j : Fin 2, dotProduct (u i + Δ) (u j) = dotProduct (u i) (u j))

```

### `A27` — A39 (`A-9` | Level-2 Frontier: Test-Time Compute, Looped / Universal Transformers & Adaptive Depth): — DEQ Fixed-Point Implicit Differentiation & `O(1)`-Memory Neumann Backward, — 
*File*: `TheoryLab/NNSubRiemannian/A27LoopedDEQAndCoTScratchpad.lean` (1107 lines | 5 theorems, 1 lemmas, 15 defs)

```lean
theorem deq_banach_fixed_point_and_implicit_grad
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℝ) (hL0 : 0 ≤ L) (hL1 : L < 1) :
    (∀ f : E → E, (∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) →
      ∃ zStar : E,
        f zStar = zStar ∧
        (∀ z : E, f z = z → z = zStar) ∧
        (∀ z₀ : E, ∀ t : ℕ, ‖f^[t] z₀ - zStar‖ ≤ L ^ t * ‖z₀ - zStar‖) ∧
        (∀ z₀ : E, Tendsto (fun t : ℕ => f^[t] z₀) atTop (nhds zStar)) ∧
        (∀ z : E, ‖z - zStar‖ ≤ ‖f z - z‖ / (1 - L))) ∧
    (∀ z₀ : ℝ, |(L * z₀ - z₀)| / (1 - L) = |z₀ - 0|) ∧
    (∀ J : E →L[ℝ] E, ‖J‖ ≤ L →
      (∀ K : ℕ, ∀ v : E, (1 - J) (neumannSum J K v) = v - (J ^ K) v) ∧
      (∀ K : ℕ, ∀ v : E, neumannSum J K ((1 - J) v) = v - (J ^ K) v) ∧
      (∀ v w : E, (1 - J) w = v →
        ‖w‖ ≤ ‖v‖ / (1 - L) ∧
        (∀ K : ℕ, ‖neumannSum J K v - w‖ ≤ L ^ K / (1 - L) * ‖v‖) ∧
        Tendsto (fun K : ℕ => neumannSum J K v) atTop (nhds w))) ∧
    (∀ (F : E × ℝ → E) (zStar : ℝ → E) (θ₀ : ℝ) (F' : E × ℝ →L[ℝ] E) (dz : E),
      HasFDerivAt F F' (zStar θ₀, θ₀) →
      HasDerivAt zStar dz θ₀ →
      (∀ θ : ℝ, zStar θ = F (zStar θ, θ)) →
      let J := F'.comp (ContinuousLinearMap.inl ℝ E ℝ)
      let b := F' (0, 1)
      (1 - J) dz = b) ∧
    (∀ (pair : E → E → ℝ) (J Jadj : E →L[ℝ] E) (g dz b lamStar : E),
      (∀ x y, pair (Jadj x) y = pair x (J y)) →
      (∀ x y z, pair (x - y) z = pair x z - pair y z) →
      (∀ x y z, pair x (y - z) = pair x y - pair x z) →
      (1 - J) dz = b →
      lamStar = Jadj lamStar + g →
      pair g dz = pair lamStar b)

theorem looped_transformer_linear_solver_and_chebyshev_depth
    {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hU : IsOrthMat U)
    (lam : Fin n → ℝ) (b h₀ : Fin n → ℝ) (lamMin lamMax η : ℝ)
    (hmin_pos : 0 < lamMin) (hmin_le_max : lamMin ≤ lamMax)
    (hlam_lo : ∀ i, lamMin ≤ lam i) (hlam_hi : ∀ i, lam i ≤ lamMax)
    (hη0 : 0 < η) (hη_hi : η < 2 / lamMax) :
    let A := U * Matrix.diagonal lam * U.transpose
    let hStar := (U * Matrix.diagonal (fun i => (lam i)⁻¹) * U.transpose).mulVec b
    let step : (Fin n → ℝ) → (Fin n → ℝ) := fun h => h - η • (A.mulVec h - b)
    let ρ := max |1 - η * lamMin| |1 - η * lamMax|
    A.mulVec hStar = b ∧
    step hStar = hStar ∧
    0 ≤ ρ ∧ ρ < 1 ∧
    (∀ t : ℕ, vecNormSq (step^[t] h₀ - hStar) ≤ ρ ^ (2 * t) * vecNormSq (h₀ - hStar)) ∧
    Tendsto (fun t : ℕ => vecNormSq (step^[t] h₀ - hStar)) atTop (nhds 0) ∧
    (let ηOpt := 2 / (lamMin + lamMax)
     let κ := lamMax / lamMin
     lamMin ≤ lamMax →
       0 < ηOpt ∧ ηOpt < 2 / lamMax ∧
       max |1 - ηOpt * lamMin| |1 - ηOpt * lamMax| = (κ - 1) / (κ + 1) ∧
       (lamMin = lamMax → max |1 - ηOpt * lamMin| |1 - ηOpt * lamMax| = 0)) ∧
    (∀ t : ℕ, ∀ θ : ℝ, chebLoop t (Real.cos θ) = Real.cos ((2 ^ t : ℝ) * θ)) ∧
    (∀ t : ℕ, (chebPoly t).natDegree = 2 ^ t ∧ ∀ x : ℝ, (chebPoly t).eval x = chebLoop t x)

theorem cot_scratchpad_parity_and_bellman_ford :
    (∀ (d : ℕ) (x : Fin d → Bool), scratchpadParity x = paritySign x) ∧
    (∀ (d : ℕ), 2 ≤ d → ∀ (w₀ : ℝ) (w : Fin d → ℝ),
      (2 : ℝ)⁻¹ ^ d * ∑ x : Fin d → Bool,
        (w₀ + ∑ i : Fin d, w i * bitSign (x i) - paritySign x) ^ 2 =
      w₀ ^ 2 + ∑ i : Fin d, w i ^ 2 + 1) ∧
    (∀ (n : ℕ) (w : Fin n → Fin n → WithTop ℝ) (src : Fin n),
      (∀ u v, 0 ≤ w u v) → (∀ u, w u u = 0) →
      (∀ t v, bfDist w src (t + 1) v ≤ bfDist w src t v) ∧
      (∀ (t : ℕ) (v : Fin n), t ≥ 1 →
        (∀ p : List (Fin n), p.length ≤ t - 1 → bfDist w src t v ≤ walkCost w src v p)) ∧
      (∀ (hn : 1 ≤ n) (t : ℕ) (v : Fin n), n - 1 ≤ t →
        bfDist w src t v = bfDist w src (n - 1) v)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let w : Fin n → Fin n → WithTop ℝ := fun u v =>
        if u = v then 0 else if u.val + 1 = v.val then (1 : WithTop ℝ) else ⊤
      (∀ t : ℕ, t < n - 1 → bfDist w ⟨0, by omega⟩ t ⟨n - 1, by omega⟩ = ⊤) ∧
      bfDist w ⟨0, by omega⟩ (n - 1) ⟨n - 1, by omega⟩ = ((n - 1 : ℕ) : WithTop ℝ))

theorem adaptive_depth_halting_compute_tradeoff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q tE tH L ε : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (htE0 : 0 < tE) (htEH : tE < tH)
    (hL0 : 0 ≤ L) (hL1 : L < 1) :
    tH - actAvgCompute q tE tH = (tH - tE) * (1 - q) ∧
    actAvgCompute q tE tH < tH ∧
    1 - actAvgCompute q tE tH / tH = (1 - q) * (1 - tE / tH) ∧
    0 < 1 - actAvgCompute q tE tH / tH ∧
    1 - actAvgCompute q tE tH / tH < 1 ∧
    (∀ (f : E → E) (zStar z₀ : E) (t : ℕ),
      (∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) →
      f zStar = zStar →
      ‖f^[t + 1] z₀ - f^[t] z₀‖ ≤ (1 - L) * ε →
      ‖f^[t] z₀ - zStar‖ ≤ ε)

theorem looped_deq_cot_a39_witness :
    (|(1 / 2 : ℝ) * 4 - 4| / (1 - 1 / 2) = |(4 : ℝ) - 0|) ∧
    (let J : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then (if i = 0 then 1 / 2 else -1 / 3) else 0
     let g : Fin 2 → ℝ := ![1, 1]
     let b : Fin 2 → ℝ := ![1, 2]
     let dz : Fin 2 → ℝ := ![2, 3 / 2]
     let lam : Fin 2 → ℝ := ![2, 3 / 4]
     (∀ i, dz i - ∑ j, J i j * dz j = b i) ∧
     (∀ i, lam i = (∑ j, J j i * lam j) + g i) ∧
     (∑ i, g i * dz i = 7 / 2 ∧ ∑ i, lam i * b i = 7 / 2)) ∧
    (max |(1 : ℝ) - (1 / 2) * 1| |(1 : ℝ) - (1 / 2) * 3| = 1 / 2) ∧
    ((chebPoly 3).natDegree = 8 ∧ ∀ θ : ℝ, chebLoop 3 (Real.cos θ) = Real.cos (8 * θ)) ∧
    ((∀ x : Fin 8 → Bool, scratchpadParity x = paritySign x) ∧
     (∀ (w₀ : ℝ) (w : Fin 8 → ℝ),
       1 ≤ (2 : ℝ)⁻¹ ^ 8 * ∑ x : Fin 8 → Bool,
         (w₀ + ∑ i : Fin 8, w i * bitSign (x i) - paritySign x) ^ 2)) ∧
    (let w : Fin 4 → Fin 4 → WithTop ℝ := fun u v =>
       if u = v then 0 else if u.val + 1 = v.val then (1 : WithTop ℝ) else ⊤
     bfDist w 0 2 3 = ⊤ ∧ bfDist w 0 3 3 = (3 : WithTop ℝ)) ∧
    (actAvgCompute (1 / 5) 2 10 = 18 / 5 ∧
      10 - actAvgCompute (1 / 5) 2 10 = 32 / 5 ∧
      1 - actAvgCompute (1 / 5) 2 10 / 10 = 16 / 25)

```

### `A28` — A40 (`A-7` | Level-2 Deepening toward `SOLID`: Generative Models & Continuous-Time Flows): — Exact Tweedie Formula, Hyvärinen Score-Matching Equivalence, Probability-Flow ODE Conti
*File*: `TheoryLab/NNSubRiemannian/A28ScoreMatchingTweedieAndPFODE.lean` (615 lines | 4 theorems, 0 lemmas, 14 defs)

```lean
theorem tweedie_formula_and_score_velocity_bridge :
    (∀ {K : ℕ} (w μ : Fin K → ℝ) (α α' σ σ' x : ℝ),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k → α ≠ 0 → 0 < σ →
      HasDerivAt (fun y => Real.log (gmmPdf w μ α σ y)) (gmmScore w μ α σ x) x ∧
      gmmPostMean w μ α σ x = (x + σ ^ 2 * gmmScore w μ α σ x) / α ∧
      gmmVel w μ α α' σ σ' x = (α' / α) * x - σ * (σ' - (α' / α) * σ) * gmmScore w μ α σ x) ∧
    (∀ {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (α σ : ℝ) (x : Fin d → ℝ) (i : Fin d),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k → α ≠ 0 → 0 < σ →
      HasDerivAt (fun t => Real.log (gmmKerD w μ α σ (Function.update x i t)))
        (gmmScoreD w μ α σ x i) (x i) ∧
      gmmPostMeanD w μ α σ x i = (x i + σ ^ 2 * gmmScoreD w μ α σ x i) / α)

theorem esm_dsm_ism_equivalence :
    (∀ {K : ℕ} (w μ : Fin K → ℝ) (α σ x sVal : ℝ),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k → 0 < σ →
      dsmIntegrand w μ α σ x sVal =
        gmmPdf w μ α σ x * (sVal - gmmScore w μ α σ x) ^ 2 + gmmCondScoreVar w μ α σ x ∧
      0 ≤ gmmCondScoreVar w μ α σ x ∧
      gmmCondScoreVar w μ α σ x ≤ dsmIntegrand w μ α σ x sVal ∧
      (dsmIntegrand w μ α σ x sVal = gmmCondScoreVar w μ α σ x ↔ sVal = gmmScore w μ α σ x)) ∧
    (∀ (p score s s' : ℝ → ℝ) (a b : ℝ),
      (∀ x, HasDerivAt p (p x * score x) x) →
      (∀ x, HasDerivAt s (s' x) x) →
      Continuous p → Continuous score → Continuous s → Continuous s' →
      (∫ x in a..b, p x * (s x - score x) ^ 2) =
        (∫ x in a..b, p x * (s x ^ 2 + 2 * s' x)) +
        (∫ x in a..b, p x * score x ^ 2) - 2 * (p b * s b - p a * s a)) ∧
    (∀ (p s : ℝ → ℝ),
      Tendsto (fun R : ℝ => p R * s R) atTop (nhds 0) →
      Tendsto (fun R : ℝ => p (-R) * s (-R)) atTop (nhds 0) →
      Tendsto (fun R : ℝ => 2 * (p R * s R - p (-R) * s (-R))) atTop (nhds 0))

theorem pfode_continuity_and_vp_fokker_planck_pde :
    (∀ {K : ℕ} (w μ : Fin K → ℝ) (α σ : ℝ → ℝ) (α' σ' t x : ℝ),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k →
      HasDerivAt α α' t → HasDerivAt σ σ' t → 0 < σ t →
      ∃ pt dxvp : ℝ,
        HasDerivAt (fun τ => gmmPdf w μ (α τ) (σ τ) x) pt t ∧
        HasDerivAt (fun y => gmmVel w μ (α t) α' (σ t) σ' y * gmmPdf w μ (α t) (σ t) y) dxvp x ∧
        pt + dxvp = 0) ∧
    (∀ {K : ℕ} (w μ : Fin K → ℝ) (β t x : ℝ),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k → 0 < β → 0 < t →
      let α := vpAlpha β t
      let σ := vpSigma β t
      let α' := -(1 / 2) * β * α
      let σ' := (1 / 2) * β * α ^ 2 / σ
      HasDerivAt (vpAlpha β) α' t ∧
      HasDerivAt (vpSigma β) σ' t ∧
      α ^ 2 + σ ^ 2 = 1 ∧
      σ * (σ' - (α' / α) * σ) = (1 / 2) * β ∧
      gmmVel w μ α α' σ σ' x = -(1 / 2) * β * (x + gmmScore w μ α σ x) ∧
      ∃ pt ddrift ddiff : ℝ,
        HasDerivAt (fun τ => gmmPdf w μ (vpAlpha β τ) (vpSigma β τ) x) pt t ∧
        HasDerivAt (fun y => (1 / 2) * β * y * gmmPdf w μ α σ y) ddrift x ∧
        HasDerivAt (fun y => ∑ k : Fin K, w k * (-((y - α * μ k) / σ ^ 2) * gauss1d (α * μ k) σ y))
          ddiff x ∧
        pt = ddrift + (1 / 2) * β * ddiff) ∧
    (∀ (α σ : ℝ), 0 < α → 0 < σ →
      0 < snrFlowTime α σ ∧ snrFlowTime α σ < 1 ∧
      snrFlowTime α σ / (1 - snrFlowTime α σ) = α / σ)

theorem score_tweedie_pfode_a40_witness :
    (∀ α σ x : ℝ, α ≠ 0 → 0 < σ →
      let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let μ : Fin 2 → ℝ := ![-1, 1]
      gmmPostMean w μ α σ x = Real.tanh (α * x / σ ^ 2) ∧
      gmmScore w μ α σ x = (-x + α * Real.tanh (α * x / σ ^ 2)) / σ ^ 2) ∧
    (gmmScore ![1 / 2, 1 / 2] ![-1, 1] 1 1 0 = 0 ∧
      gmmPostMean ![1 / 2, 1 / 2] ![-1, 1] 1 1 0 = 0 ∧
      gmmCondScoreVar ![1 / 2, 1 / 2] ![-1, 1] 1 1 0 =
        gmmPdf ![1 / 2, 1 / 2] ![-1, 1] 1 1 0) ∧
    (snrFlowTime 3 1 = 3 / 4 ∧ snrFlowTime 3 1 / (1 - snrFlowTime 3 1) = 3)

```

### `A29` — A41 (`A-8` | Level-2 Deepening toward `SOLID`: Equivariant, Geometric, Graph & Multimodal Architectures): — `SO(2)`/`SO(3)` Schur Equivariance & Cross-Product Parity Separation, — 
*File*: `TheoryLab/NNSubRiemannian/A29SO3SchurAPPNP2WLAndProcrustes.lean` (883 lines | 4 theorems, 0 lemmas, 13 defs)

```lean
theorem so2_and_so3_equivariance_schur_law :
    (∀ W : Matrix (Fin 2) (Fin 2) ℝ,
      ((∀ θ : ℝ, W * rot2 θ = rot2 θ * W) ↔ ∃ a b : ℝ, W = a • 1 + b • J2) ∧
      ((W * J2 = J2 * W) ↔ ∃ a b : ℝ, W = a • 1 + b • J2)) ∧
    ((Rx3ᵀ * Rx3 = 1 ∧ Rx3.det = 1) ∧
     (Ry3ᵀ * Ry3 = 1 ∧ Ry3.det = 1) ∧
     (Rz3ᵀ * Rz3 = 1 ∧ Rz3.det = 1)) ∧
    (∀ W : Matrix (Fin 3) (Fin 3) ℝ,
      ((∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 → W * R = R * W) ↔
        ∃ c : ℝ, W = c • 1) ∧
      ((W * Rx3 = Rx3 * W ∧ W * Ry3 = Ry3 * W ∧ W * Rz3 = Rz3 * W) ↔
        ∃ c : ℝ, W = c • 1)) ∧
    (∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 →
      (∀ u v : Fin 3 → ℝ, dotProduct (R *ᵥ u) (R *ᵥ v) = dotProduct u v) ∧
      (R.det = 1 →
        (∀ u v : Fin 3 → ℝ, cross3 (R *ᵥ u) (R *ᵥ v) = R *ᵥ cross3 u v) ∧
        (∀ w u v : Fin 3 → ℝ,
          (Matrix.of ![R *ᵥ w, R *ᵥ u, R *ᵥ v]).det = (Matrix.of ![w, u, v]).det))) ∧
    (let P : Matrix (Fin 3) (Fin 3) ℝ := -(1 : Matrix (Fin 3) (Fin 3) ℝ)
     Pᵀ * P = 1 ∧ P.det = -1 ∧
     (∀ u v : Fin 3 → ℝ,
       cross3 (P *ᵥ u) (P *ᵥ v) = cross3 u v ∧ P *ᵥ cross3 u v = -(cross3 u v)))

theorem appnp_teleport_anti_oversmoothing_and_2wl_separation :
    (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (h₀ : Fin n → ℝ),
      (∀ t : ℕ, (appnpStep α P h₀)^[t] h₀ =
        ((1 - α) ^ t) • (P ^ t *ᵥ h₀) +
        α • ∑ k ∈ Finset.range t, ((1 - α) ^ k) • (P ^ k *ᵥ h₀)) ∧
      (0 < α → α ≤ 1 → (∀ u : Fin n → ℝ, sqNorm (P *ᵥ u) ≤ sqNorm u) →
        ∃ hStar : Fin n → ℝ,
          appnpStep α P h₀ hStar = hStar ∧
          (∀ h', appnpStep α P h₀ h' = h' → h' = hStar) ∧
          (∀ t : ℕ, sqNorm ((appnpStep α P h₀)^[t] h₀ - hStar) ≤
            (1 - α) ^ (2 * t) * sqNorm (h₀ - hStar)) ∧
          Tendsto (fun t : ℕ => sqNorm ((appnpStep α P h₀)^[t] h₀ - hStar)) atTop (nhds 0))) ∧
    (∀ {n : ℕ} (hn : 0 < n) (w : Matrix (Fin n) (Fin n) ℝ) (hw_nn : ∀ i j, 0 ≤ w i j)
      (α β : ℝ), 0 < α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
      ∀ h₀ : Fin n → ℝ,
        let r := (1 - α) * (1 - β)
        let lamStar := α / (1 - r)
        let P := completeProp n β
        (α ≤ lamStar ∧ lamStar ≤ 1) ∧
        (∀ t : ℕ, dirichletEnergy w ((appnpStep α P h₀)^[t] h₀) =
          (lamStar + (1 - lamStar) * r ^ t) ^ 2 * dirichletEnergy w h₀) ∧
        (∀ t : ℕ, α ^ 2 * dirichletEnergy w h₀ ≤
          dirichletEnergy w ((appnpStep α P h₀)^[t] h₀)) ∧
        Tendsto (fun t : ℕ => dirichletEnergy w ((appnpStep α P h₀)^[t] h₀))
          atTop (nhds (lamStar ^ 2 * dirichletEnergy w h₀))) ∧
    ((∀ A : Matrix (Fin 6) (Fin 6) ℝ, A.IsSymm → wl2TriCount A = Matrix.trace (A * A * A)) ∧
     (∀ i j : Fin 6, adjC6 i j = 1 → wl2Common adjC6 i j = 0) ∧
     (∀ i j : Fin 6, adj2K3 i j = 1 → wl2Common adj2K3 i j = 1) ∧
     wl2TriCount adjC6 = 0 ∧ wl2TriCount adj2K3 = 12)

theorem symmetric_clip_gap_and_orthogonal_procrustes :
    (∀ {m d : ℕ} (u v : Fin m → Fin d → ℝ) (ΔI ΔT : Fin d → ℝ) (c : ℝ),
      (∀ j : Fin m, dotProduct ΔI (v j) = 0) →
      (∀ i : Fin m, dotProduct ΔT (u i) = 0) →
      dotProduct ΔI ΔT = c →
      let S := fun i j => dotProduct (u i) (v j)
      let S' := fun i j => dotProduct (u i + ΔI) (v j + ΔT)
      (∀ i j, S' i j = S i j + c) ∧
      (∀ i j, smax (S' i) j = smax (S i) j) ∧
      (∀ j i, smax (fun k => S' k j) i = smax (fun k => S k j) i) ∧
      symClipLoss S' = symClipLoss S) ∧
    (∀ {d : ℕ} (QStar S : Matrix (Fin d) (Fin d) ℝ),
      QStarᵀ * QStar = 1 →
      S.IsHermitian →
      (∀ x : Fin d → ℝ, 0 ≤ dotProduct x (S *ᵥ x)) →
      let A := QStar * S
      ∀ Q : Matrix (Fin d) (Fin d) ℝ, Qᵀ * Q = 1 →
        Matrix.trace (Qᵀ * A) ≤ Matrix.trace S ∧
        Matrix.trace (QStarᵀ * A) = Matrix.trace S ∧
        ((∀ x : Fin d → ℝ, x ≠ 0 → 0 < dotProduct x (S *ᵥ x)) →
          (Matrix.trace (Qᵀ * A) = Matrix.trace S ↔ Q = QStar)))

theorem equivariant_appnp_wl2_clip_a41_witness :
    ((∀ θ : ℝ, ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (4 : ℝ) • J2) * rot2 θ =
        rot2 θ * ((3 : ℝ) • 1 + (4 : ℝ) • J2)) ∧
     Matrix.diagonal (![2, 1] : Fin 2 → ℝ) * J2 ≠ J2 * Matrix.diagonal ![2, 1]) ∧
    (Matrix.diagonal (![1, 1, 2] : Fin 3 → ℝ) * Rx3 ≠ Rx3 * Matrix.diagonal ![1, 1, 2] ∧
     cross3 (Rz3 *ᵥ ![1, 0, 0]) (Rz3 *ᵥ ![0, 1, 0]) = Rz3 *ᵥ cross3 ![1, 0, 0] ![0, 1, 0] ∧
     cross3 ((-(1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ![1, 0, 0])
            ((-(1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ![0, 1, 0]) ≠
       (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ cross3 ![1, 0, 0] ![0, 1, 0]) ∧
    (let wK3 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j then 0 else 1
     let h₀ : Fin 3 → ℝ := ![1, -1, 0]
     dirichletEnergy wK3 h₀ = 6 ∧
     (∀ t : ℕ, 1 ≤ t → dirichletEnergy wK3 ((appnpStep (1 / 2) (completeProp 3 1) h₀)^[t] h₀) = 3 / 2) ∧
     (∀ t : ℕ, (8 / 3 : ℝ) ≤ dirichletEnergy wK3 ((appnpStep (1 / 2) (completeProp 3 (1 / 2)) h₀)^[t] h₀))) ∧
    (adjC6 0 1 = 1 ∧ adj2K3 0 1 = 1 ∧
     wl2Common adjC6 0 1 = 0 ∧ wl2Common adj2K3 0 1 = 1 ∧
     wl2TriCount adjC6 = 0 ∧ wl2TriCount adj2K3 = 12) ∧
    (let u : Fin 2 → Fin 4 → ℝ := ![![1, 0, 0, 0], ![0, 1, 0, 0]]
     let v : Fin 2 → Fin 4 → ℝ := ![![1, 0, 0, 0], ![0, 1, 0, 0]]
     let ΔI : Fin 4 → ℝ := ![0, 0, 5, 0]
     let ΔT : Fin 4 → ℝ := ![0, 0, 5, 7]
     (∀ i j, dotProduct (u i + ΔI) (v j + ΔT) = dotProduct (u i) (v j) + 25) ∧
     symClipLoss (fun i j => dotProduct (u i + ΔI) (v j + ΔT)) =
       symClipLoss (fun i j => dotProduct (u i) (v j))) ∧
    (let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
     let A : Matrix (Fin 2) (Fin 2) ℝ := J2 * S
     Matrix.trace (J2ᵀ * A) = 4 ∧
     Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * A) = 0 ∧
     Matrix.trace ((Matrix.diagonal (![1, -1] : Fin 2 → ℝ))ᵀ * A) = 0 ∧
     (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Qᵀ * Q = 1 →
       Matrix.trace (Qᵀ * A) ≤ 4 ∧ (Matrix.trace (Qᵀ * A) = 4 ↔ Q = J2)))

```

### `A30` — A42 (`A-6` | Level-2 Deepening): Dyck-1 / `a^n b^n` vs. Finite-State Automata, Associative Recall & `IP₂` Lindsey Communication Lower Bound, and Telgarsky ReLU Sawtooth Depth–Width
*File*: `TheoryLab/NNSubRiemannian/A30DyckAssociativeRecallIP2AndTelgarsky.lean` (1555 lines | 4 theorems, 0 lemmas, 29 defs)

```lean
theorem causal_attention_dyck1_anbn_vs_fsa :
    (∀ t : ℕ, layer1Bos t = 1 / ((t + 1 : ℕ) : ℝ)) ∧
    (∀ w : List Bool,
      (dyckScore w = 0 ↔ isDyck1 w) ∧
      (dyckScoreSum w = 0 ↔ isDyck1 w) ∧
      (¬ isDyck1 w →
        1 / ((w.length + 1 : ℕ) : ℝ) ≤ dyckScoreSum w ∧
        1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ dyckScore w)) ∧
    (∀ w : List Bool,
      (anbnScore w = 0 ↔ isAnBn w) ∧
      (anbnScoreSum w = 0 ↔ isAnBn w) ∧
      (¬ isAnBn w →
        1 / ((w.length + 1 : ℕ) : ℝ) ≤ anbnScoreSum w ∧
        1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ anbnScore w)) ∧
    (∀ (Q : ℕ) (step : Fin Q → Bool → Fin Q) (q₀ : Fin Q) (accept : Fin Q → Bool),
      ¬ (∀ w : List Bool, accept (w.foldl step q₀) = true ↔ isDyck1 w) ∧
      ¬ (∀ w : List Bool, accept (w.foldl step q₀) = true ↔ isAnBn w))

theorem associative_recall_and_ip2_lindsey_lower_bound (k : ℕ) :
    (∀ (M : ℕ) (enc : (Fin k → Bool) → Fin M) (dec : Fin M → Fin k → Bool),
      (kvExactRecallGood enc dec).card ≤ M ∧
      ((kvExactRecallGood enc dec).card : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ) / ((2 ^ k : ℕ) : ℝ) ∧
      ((∀ v : Fin k → Bool, dec (enc v) = v) → 2 ^ k ≤ M)) ∧
    (∀ (hk : 2 ≤ k) (δ : ℝ), 0 < δ → δ < 1 →
      ∀ β : ℝ, Real.log ((((k : ℝ) - 1) * (1 - δ)) / δ) ≤ β →
        1 - δ ≤ softmaxMatchWeight k β) ∧
    (∀ (hk : 1 ≤ k), 2 / 3 ≤ softmaxMatchWeight k (Real.log (2 * (k : ℝ)))) ∧
    ((hadamard k).transpose = hadamard k ∧
     (hadamard k).transpose * hadamard k = ((2 ^ k : ℕ) : ℝ) • 1 ∧
     (hadamard k).rank = 2 ^ k ∧
     ∀ (u v : (Fin k → Bool) → ℝ),
       (∑ x, ∑ y, u x * hadamard k x y * v y) ^ 2 ≤
         ((2 ^ k : ℕ) : ℝ) * (∑ x, u x ^ 2) * (∑ y, v y ^ 2)) ∧
    (∀ (M R : ℕ) (p : ℝ), 1 / 2 ≤ p →
      ∀ (μ : Fin R → ℝ)
        (q : Fin R → (Fin k → Bool) → Fin M → ℝ)
        (out : Fin R → Fin M → (Fin k → Bool) → ℝ),
        (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
        (∀ r x m, 0 ≤ q r x m) → (∀ r x, ∑ m, q r x m = 1) →
        (∀ r m y, |out r m y| ≤ 1) →
        (2 * p - 1) * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
          ∑ r, μ r * (∑ x, ∑ y, hadamard k x y * (∑ m, q r x m * out r m y)) →
        (2 * p - 1) ^ 2 * ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ)) ∧
    (∀ (M : ℕ) (p : ℝ), 1 / 2 ≤ p →
      ∀ (msg : (Fin k → Bool) → Fin M) (out : Fin M → (Fin k → Bool) → ℝ),
        (∀ m y, out m y = 1 ∨ out m y = -1) →
        p * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
          ((Finset.univ.filter (fun z : (Fin k → Bool) × (Fin k → Bool) =>
            out (msg z.1) z.2 = hadamard k z.1 z.2)).card : ℝ) →
        (2 * p - 1) ^ 2 * ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ)) ∧
    (∀ (r : ℕ) (A B p : ℝ), 0 ≤ A → 0 ≤ B → 1 / 2 ≤ p →
      ∀ (a b : (Fin k → Bool) → Fin r → ℝ),
        (∀ x, ∑ j, (a x j) ^ 2 ≤ A ^ 2) →
        (∀ y, ∑ j, (b y j) ^ 2 ≤ B ^ 2) →
        (2 * p - 1) * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
          ∑ x, ∑ y, hadamard k x y * (∑ j, a x j * b y j) →
        (2 * p - 1) * Real.sqrt ((2 ^ k : ℕ) : ℝ) ≤ A * B)

theorem telgarsky_relu_sawtooth_depth_width_separation (L : ℕ) (hL : 1 ≤ L) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, sawtooth L x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ m : ℕ, m ≤ 2 ^ L → sawtooth L ((m : ℝ) / ((2 ^ L : ℕ) : ℝ)) = if Even m then 0 else 1) ∧
    (∀ (K : ℕ), K < 2 ^ (L - 1) →
      ∀ (a w b : Fin K → ℝ) (c : ℝ),
        ∃ m : ℕ, m ≤ 2 ^ L ∧
          (m : ℝ) / ((2 ^ L : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 / 2 : ℝ) ≤ |shallowReLU a w b c ((m : ℝ) / ((2 ^ L : ℕ) : ℝ)) -
            sawtooth L ((m : ℝ) / ((2 ^ L : ℕ) : ℝ))|)

theorem expressivity_a42_witness :
    let w1 := [true, true, false, false]
    let w2 := [true, false, true, false]
    let w3 := [false, true]
    (isDyck1 w1 ∧ isAnBn w1 ∧ dyckScore w1 = 0 ∧ anbnScore w1 = 0) ∧
    (isDyck1 w2 ∧ ¬ isAnBn w2 ∧ dyckScore w2 = 0 ∧ (1 / 25 : ℝ) ≤ anbnScore w2) ∧
    (¬ isDyck1 w3 ∧ ¬ isAnBn w3 ∧ (1 / 9 : ℝ) ≤ dyckScore w3 ∧ (1 / 9 : ℝ) ≤ anbnScore w3) ∧
    (∀ (M : ℕ) (enc : (Fin 4 → Bool) → Fin M) (dec : Fin M → Fin 4 → Bool),
      M < 16 → ((kvExactRecallGood enc dec).card : ℝ) / 16 < 1) ∧
    ((9 / 10 : ℝ) < softmaxMatchWeight 4 4) ∧
    ((hadamard 3).transpose * hadamard 3 = (8 : ℝ) • 1 ∧ (hadamard 3).rank = 8 ∧
      (∀ (M R : ℕ) (μ : Fin R → ℝ)
        (q : Fin R → (Fin 3 → Bool) → Fin M → ℝ)
        (out : Fin R → Fin M → (Fin 3 → Bool) → ℝ),
        (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
        (∀ r x m, 0 ≤ q r x m) → (∀ r x, ∑ m, q r x m = 1) →
        (∀ r m y, |out r m y| ≤ 1) →
        (1 / 2 : ℝ) * 64 ≤
          ∑ r, μ r * (∑ x, ∑ y, hadamard 3 x y * (∑ m, q r x m * out r m y)) →
        (2 : ℝ) ≤ (M : ℝ)) ∧
      (∀ (r : ℕ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
        ∀ (a b : (Fin 3 → Bool) → Fin r → ℝ),
        (∀ x, ∑ j, (a x j) ^ 2 ≤ A ^ 2) →
        (∀ y, ∑ j, (b y j) ^ 2 ≤ B ^ 2) →
        (1 / 2 : ℝ) * 64 ≤ ∑ x, ∑ y, hadamard 3 x y * (∑ j, a x j * b y j) →
        Real.sqrt 2 ≤ A * B)) ∧
    (∀ (K : ℕ), K < 8 → ∀ (a w b : Fin K → ℝ) (c : ℝ),
      ∃ m : ℕ, m ≤ 16 ∧ (1 / 2 : ℝ) ≤ |shallowReLU a w b c ((m : ℝ) / 16) - sawtooth 4 ((m : ℝ) / 16)|) ∧
    (∀ (K : ℕ), K < 512 → ∀ (a w b : Fin K → ℝ) (c : ℝ),
      ∃ m : ℕ, m ≤ 1024 ∧ (1 / 2 : ℝ) ≤ |shallowReLU a w b c ((m : ℝ) / 1024) - sawtooth 10 ((m : ℝ) / 1024)|)

```

### `A31` — A43 (`A-9` | Level-2 Deepening): Contractive DEQ Parameter Sensitivity, — Anchored vs. Collapsing Looped Attention & PonderNet Geometric Halting Budget Law
*File*: `TheoryLab/NNSubRiemannian/A31DEQSensitivityAnchoredAttentionAndPonderNet.lean` (849 lines | 4 theorems, 0 lemmas, 10 defs)

```lean
theorem contractive_deq_param_sensitivity_and_ift
    {Θ E : Type*} [SeminormedAddCommGroup Θ] [SeminormedAddCommGroup E]
    (f : Θ → E → E) (zStar : Θ → E) {L Lθ : ℝ}
    (hL0 : 0 ≤ L) (hL1 : L < 1) (hLθ : 0 ≤ Lθ)
    (hcontr : ∀ θ z₁ z₂, ‖f θ z₁ - f θ z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip : ∀ θ₁ θ₂ z, ‖f θ₁ z - f θ₂ z‖ ≤ Lθ * ‖θ₁ - θ₂‖)
    (hfix : ∀ θ, f θ (zStar θ) = zStar θ) :
    (∀ θ z, f θ z = z → ‖z - zStar θ‖ = 0) ∧
    (∀ θ₁ θ₂, ‖zStar θ₁ - zStar θ₂‖ ≤ (Lθ / (1 - L)) * ‖θ₁ - θ₂‖) ∧
    (∀ θ₁ θ₂ (k : ℕ),
      ‖(f θ₂)^[k] (zStar θ₁) - zStar θ₂‖ ≤ L ^ k * ((Lθ / (1 - L)) * ‖θ₁ - θ₂‖)) ∧
    (∀ (θ : ℕ → Θ) (z : ℕ → E) (η G : ℝ), 0 ≤ η → 0 ≤ G →
      (∀ t, z (t + 1) = f (θ (t + 1)) (z t)) →
      (∀ t, ‖θ (t + 1) - θ t‖ ≤ η * G) →
      ∀ t : ℕ, ‖z t - zStar (θ t)‖ ≤
        L ^ t * ‖z 0 - zStar (θ 0)‖ + Lθ * η * G / (1 - L) ^ 2) ∧
    (∀ θ₁ θ₂, 0 < ‖θ₁ - θ₂‖ → ‖zStar θ₁ - zStar θ₂‖ / ‖θ₁ - θ₂‖ ≤ Lθ / (1 - L)) ∧
    (∀ (g : ℝ → ℝ) (J b θ h : ℝ), J ≠ 1 → h ≠ 0 →
      (∀ u, g u = J * g u + u * b) →
      (g (θ + h) - g θ) / h = (1 - J)⁻¹ * b)

theorem looped_attention_anchoring_vs_collapse
    {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hAnn : ∀ i j, 0 ≤ A i j) (hArow : ∀ i, ∑ j : Fin n, A i j = 1) :
    (∀ γ : ℝ, 0 < γ → (∀ i j, γ ≤ A i j) →
      (n : ℝ) * γ ≤ 1 ∧
      (∀ v : Fin n → ℝ, vecSpan hn (attnMul A v) ≤ (1 - (n : ℝ) * γ) * vecSpan hn v) ∧
      (∀ h0 : Fin n → ℝ, ∀ t : ℕ,
        vecSpan hn ((attnMul A)^[t] h0) ≤ (1 - (n : ℝ) * γ) ^ t * vecSpan hn h0) ∧
      (∀ h0 : Fin n → ℝ, Tendsto (fun t : ℕ => vecSpan hn ((attnMul A)^[t] h0)) atTop (𝓝 0))) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 →
      (∀ h0 v₁ v₂ : Fin n → ℝ,
        supNorm hn (fun i => anchorStep α A h0 v₁ i - anchorStep α A h0 v₂ i) ≤
          (1 - α) * supNorm hn (fun i => v₁ i - v₂ i)) ∧
      (∀ h0 hStar v0 : Fin n → ℝ, anchorStep α A h0 hStar = hStar →
        (∀ t : ℕ, supNorm hn (fun i => (anchorStep α A h0)^[t] v0 i - hStar i) ≤
          (1 - α) ^ t * supNorm hn (fun i => v0 i - hStar i)) ∧
        Tendsto (fun t : ℕ => supNorm hn (fun i => (anchorStep α A h0)^[t] v0 i - hStar i))
          atTop (𝓝 0)) ∧
      (∀ h0 h0' hStar hStar' : Fin n → ℝ,
        anchorStep α A h0 hStar = hStar →
        anchorStep α A h0' hStar' = hStar' →
        (α / (2 - α)) * supNorm hn (fun i => h0 i - h0' i) ≤
          supNorm hn (fun i => hStar i - hStar' i))) ∧
    (∀ α β : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
      let Alazy : Matrix (Fin n) (Fin n) ℝ :=
        fun i j => (if i = j then 1 - β else 0) + β / (n : ℝ)
      let c := fun t : ℕ => α / (α + β - α * β) +
        (1 - α / (α + β - α * β)) * ((1 - α) * (1 - β)) ^ t
      (∀ h0 : Fin n → ℝ,
        (α = 0 → ∀ t : ℕ, dirEnergy ((attnMul Alazy)^[t] h0) = (1 - β) ^ (2 * t) * dirEnergy h0) ∧
        (0 < α → ∀ t : ℕ, 0 < α + β - α * β →
          dirEnergy ((anchorStep α Alazy h0)^[t] h0) = (c t) ^ 2 * dirEnergy h0 ∧
          α ^ 2 * dirEnergy h0 ≤ dirEnergy ((anchorStep α Alazy h0)^[t] h0))))

theorem pondernet_geometric_halting_budget_and_kl_reg :
    (∀ (lam : ℕ → ℝ) (N : ℕ),
      (∑ k ∈ Finset.range N, ponderProb lam k) + ponderSurvive lam N = 1) ∧
    (∀ (lam : ℕ → ℝ), (∀ k, 0 ≤ lam k ∧ lam k ≤ 1) →
      ∀ N : ℕ, 0 ≤ ponderSurvive lam N ∧ ponderSurvive lam N ≤ 1 ∧
        ∀ k, 0 ≤ ponderProb lam k) ∧
    (∀ (p : ℝ), 0 < p → p ≤ 1 →
      (∀ k : ℕ, ponderSurvive (fun _ => p) k = (1 - p) ^ k) ∧
      (∀ N : ℕ,
        (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => p) k) +
          (N : ℝ) * (1 - p) ^ N = (1 - (1 - p) ^ N) / p) ∧
      Tendsto (fun N : ℕ =>
        ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => p) k) atTop (𝓝 (1 / p))) ∧
    (∀ (lam : ℕ → ℝ) (pPrior : ℝ) (N : ℕ),
      0 < pPrior → pPrior < 1 →
      (∀ k, 0 ≤ lam k ∧ lam k < 1) →
      let klTot := ∑ k ∈ Finset.range N, ponderSurvive lam k * bernKL (lam k) pPrior
      0 ≤ klTot ∧ (klTot = 0 ↔ ∀ k < N, lam k = pPrior)) ∧
    (∀ (E0 β : ℝ), 0 < E0 → 0 < β →
      (β < E0 →
        let pStar := Real.sqrt (β / E0)
        0 < pStar ∧ pStar < 1 ∧ 1 / pStar = Real.sqrt (E0 / β) ∧
        E0 * pStar + β / pStar = 2 * Real.sqrt (E0 * β) ∧
        ∀ p : ℝ, 0 < p → p ≤ 1 → p ≠ pStar →
          E0 * pStar + β / pStar < E0 * p + β / p) ∧
      (E0 ≤ β → ∀ p : ℝ, 0 < p → p < 1 →
        E0 * 1 + β / 1 < E0 * p + β / p))

theorem deq_looped_ponder_a43_witness :
    ‖(2 : ℝ) * 1 - 2 * 0‖ ≤ (1 / (1 - 1 / 2)) * ‖(1 : ℝ) - 0‖ ∧
    ‖(fun z : ℝ => z / 2 + 1)^[3] 0 - 2‖ ≤ (1 / 2 : ℝ) ^ 3 * 2 ∧
    (let A : Matrix (Fin 3) (Fin 3) ℝ :=
       ![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4], ![1 / 4, 1 / 4, 1 / 2]]
     (∀ h0 : Fin 3 → ℝ, ∀ t : ℕ,
       vecSpan (by norm_num) ((attnMul A)^[t] h0) ≤ (1 / 4 : ℝ) ^ t * vecSpan (by norm_num) h0) ∧
     (∀ hStar hStar' : Fin 3 → ℝ,
       anchorStep (1 / 2) A ![1, 0, 0] hStar = hStar →
       anchorStep (1 / 2) A ![0, 0, 0] hStar' = hStar' →
       (1 / 3 : ℝ) ≤ supNorm (by norm_num) (fun i => hStar i - hStar' i))) ∧
    ponderProb (fun _ => 1 / 4) 0 + ponderProb (fun _ => 1 / 4) 1 +
      ponderSurvive (fun _ => 1 / 4) 2 = 1 ∧
    Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => 1 / 4) k) atTop (𝓝 4) ∧
    Real.sqrt ((1 : ℝ) / 16) = 1 / 4 ∧
    (16 : ℝ) * (1 / 4) + 1 / (1 / 4) = 8 ∧
    (8 : ℝ) < 16 * 1 + 1 / 1

```

### `A32` — A44 (`A-10` | New Level-2 Frontier: Mechanistic Interpretability, Superposition & Concept Erasure): — Welch Bound & Superposition Phase Transition, Mutual-Coherence `ℓ₁` / SAE Reco
*File*: `TheoryLab/NNSubRiemannian/A32SuperpositionSAERecoveryAndLEACE.lean` (1201 lines | 4 theorems, 0 lemmas, 15 defs)

```lean
theorem welch_bound_and_superposition_phase :
    (∀ (m d : ℕ) (hd : 0 < d) (W : Fin m → Fin d → ℝ),
      (∀ i : Fin m, gramEntry W i i = 1) →
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2) -
          (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) =
        ∑ r : Fin d, ∑ s : Fin d,
          (frameEntry W r s - if r = s then (m : ℝ) / (d : ℝ) else 0) ^ 2 ∧
      (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) ≤
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 ∧
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 =
          (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) ↔
        ∀ r s : Fin d, frameEntry W r s = if r = s then (m : ℝ) / (d : ℝ) else 0)) ∧
    (∀ (m d : ℕ) (hd : 0 < d) (hdm : d < m) (W : Fin m → Fin d → ℝ) (μ : ℝ),
      0 ≤ μ → (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → |gramEntry W i j| ≤ μ) →
      let wVal := Real.sqrt (((m : ℝ) - (d : ℝ)) / ((d : ℝ) * ((m : ℝ) - 1)))
      wVal ≤ μ ∧
      (μ = wVal ↔
        (∀ r s : Fin d, frameEntry W r s = if r = s then (m : ℝ) / (d : ℝ) else 0) ∧
        (∀ i j : Fin m, i ≠ j → |gramEntry W i j| = μ))) ∧
    (∀ (m d : ℕ) (W : Fin m → Fin d → ℝ) (k : Fin m) (t : ℝ),
      (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → gramEntry W i j ≤ 0) →
      0 ≤ t →
      superposLoss W (fun i => if i = k then t else 0) = 0) ∧
    (∀ (d : ℕ) (hd : 0 < d),
      (∀ i : Fin (d + 1), ∑ j : Fin (d + 1), simplexVec d i j = 0) ∧
      (∀ i j : Fin (d + 1), gramEntry (simplexVec d) i j = if i = j then 1 else -1 / (d : ℝ)) ∧
      (∀ i j : Fin (2 * d),
        gramEntry (antipodalDict d) i j =
          if i = j then 1 else if i.val % d = j.val % d then -1 else 0)) ∧
    (let pCrit := (Real.sqrt 33 - 3) / 6
     (∀ p : ℝ, superposRiskMB p = (3 / 2) * p ^ 2 + (3 / 2) * p ^ 3) ∧
     (∀ p : ℝ, orthRiskMB p = p) ∧
     (0 < pCrit ∧ pCrit < 1 / 2) ∧
     (∀ p : ℝ, 0 < p → p < pCrit → superposRiskMB p < orthRiskMB p) ∧
     superposRiskMB pCrit = orthRiskMB pCrit ∧
     (∀ p : ℝ, pCrit < p → p ≤ 1 → orthRiskMB p < superposRiskMB p))

theorem mutual_coherence_exact_l1_and_sae_recovery :
    (∀ (m d : ℕ) (W : Fin m → Fin d → ℝ) (μ : ℝ) (h : Fin m → ℝ),
      0 ≤ μ → (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → |gramEntry W i j| ≤ μ) →
      (∀ r : Fin d, dictMul W h r = 0) → h ≠ 0 →
      let S := Finset.univ.filter (fun i : Fin m => h i ≠ 0)
      1 ≤ μ * ((S.card : ℝ) - 1)) ∧
    (∀ (m d : ℕ) (W : Fin m → Fin d → ℝ) (μ : ℝ) (z z' : Fin m → ℝ),
      0 ≤ μ → (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → |gramEntry W i j| ≤ μ) →
      let S := Finset.univ.filter (fun i : Fin m => z i ≠ 0)
      (2 * (S.card : ℝ) - 1) * μ < 1 →
      (∀ r : Fin d, dictMul W z' r = dictMul W z r) →
      z' ≠ z →
      ∑ i : Fin m, |z i| < ∑ i : Fin m, |z' i|) ∧
    (∀ (m d : ℕ) (W : Fin m → Fin d → ℝ) (μ : ℝ) (z : Fin m → ℝ) (b zMin zMax : ℝ),
      0 ≤ μ → 0 ≤ zMax → 0 ≤ b →
      (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → |gramEntry W i j| ≤ μ) →
      (∀ i : Fin m, 0 ≤ z i ∧ z i ≤ zMax) →
      let S := Finset.univ.filter (fun i : Fin m => z i ≠ 0)
      let zHat := fun i : Fin m => relu ((∑ r : Fin d, W i r * dictMul W z r) - b)
      (∀ i ∈ S, zMin ≤ z i) →
      ((S.card : ℝ) * μ * zMax ≤ b → ∀ i : Fin m, i ∉ S → zHat i = 0) ∧
      (1 ≤ S.card → b + ((S.card : ℝ) - 1) * μ * zMax < zMin →
        ∀ i ∈ S, 0 < zHat i ∧ |zHat i - z i| ≤ b + ((S.card : ℝ) - 1) * μ * zMax) ∧
      (μ = 0 → 0 < b → b < zMin →
        (∀ i ∈ S, zHat i = z i - b ∧ zHat i < z i) ∧
        (∀ θ : ℝ, 0 < θ → θ < zMin →
          ∀ i : Fin m, jumpReLU θ (∑ r : Fin d, W i r * dictMul W z r) = z i)))

theorem leace_oblique_concept_erasure_and_linear_mediation :
    (∀ (n d : ℕ) (hn : 0 < n) (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (u : Fin d → ℝ),
      let c := covXy X y
      c ≠ 0 →
      (∀ r : Fin d, ∑ s : Fin d, covXX X r s * u s = c r) →
      let α := ∑ r : Fin d, u r * c r
      let vStar := fun r : Fin d => u r / α
      0 < α ∧
      (∀ v : Fin d → ℝ,
        (∀ r : Fin d, covXy (fun t => rank1Erase c v (X t)) y r = 0) ↔
          ∑ r : Fin d, v r * c r = 1) ∧
      (∀ v : Fin d → ℝ, ∑ r : Fin d, v r * c r = 1 →
        ∀ x : Fin d → ℝ, rank1Erase c v (rank1Erase c v x) = rank1Erase c v x) ∧
      (∀ v : Fin d → ℝ, ∑ r : Fin d, v r * c r = 1 →
        avgDistSq X c v = avgDistSq X c vStar +
          (∑ r : Fin d, (c r) ^ 2) *
            ((∑ t : Fin n, (∑ r : Fin d, (v r - vStar r) * X t r) ^ 2) / (n : ℝ)) ∧
        avgDistSq X c vStar ≤ avgDistSq X c v ∧
        (avgDistSq X c v = avgDistSq X c vStar ↔
          ∀ r : Fin d, ∑ s : Fin d, covXX X r s * (v s - vStar s) = 0)) ∧
      (∀ β : Fin d → ℝ,
        (∑ t : Fin n, (y t - ∑ r : Fin d, β r * rank1Erase c vStar (X t) r) ^ 2) / (n : ℝ) =
        (∑ t : Fin n, (y t) ^ 2) / (n : ℝ) +
          (∑ t : Fin n, (∑ r : Fin d, β r * rank1Erase c vStar (X t) r) ^ 2) / (n : ℝ) ∧
        (∑ t : Fin n, (y t) ^ 2) / (n : ℝ) ≤
          (∑ t : Fin n, (y t - ∑ r : Fin d, β r * rank1Erase c vStar (X t) r) ^ 2) / (n : ℝ))) ∧
    (∀ (L d : ℕ) (h0 h0' u : Fin d → ℝ) (a m a' m' : Fin L → Fin d → ℝ) (S : Finset (Fin L)),
      let hClean := fun r : Fin d => h0 r + ∑ ℓ : Fin L, (a ℓ r + m ℓ r)
      let hPatch := fun r : Fin d =>
        h0' r + ∑ ℓ : Fin L, ((if ℓ ∈ S then a' ℓ r else a ℓ r) + (if ℓ ∈ S then m' ℓ r else m ℓ r))
      (∑ r : Fin d, u r * (hPatch r - hClean r)) =
        (∑ r : Fin d, u r * (h0' r - h0 r)) +
        ∑ ℓ ∈ S, ((∑ r : Fin d, u r * (a' ℓ r - a ℓ r)) + (∑ r : Fin d, u r * (m' ℓ r - m ℓ r))))

theorem mech_interp_a44_witness :
    ((∀ i j : Fin 3, i ≠ j → |gramEntry wMB i j| = 1 / 2) ∧
     (∀ r s : Fin 2, frameEntry wMB r s = if r = s then 3 / 2 else 0) ∧
     (∀ k : Fin 3, superposLoss wMB (fun i => if i = k then (1 : ℝ) else 0) = 0) ∧
     superposRiskMB (1 / 4) = 15 / 128 ∧ superposRiskMB (1 / 4) < orthRiskMB (1 / 4) ∧
     superposRiskMB (1 / 2) = 9 / 16 ∧ orthRiskMB (1 / 2) < superposRiskMB (1 / 2)) ∧
    ((∀ z' : Fin 3 → ℝ,
        (∀ r : Fin 2, dictMul wMB z' r = dictMul wMB ![1, 0, 0] r) →
        z' ≠ ![1, 0, 0] →
        (1 : ℝ) < ∑ i : Fin 3, |z' i|) ∧
     ((∀ r : Fin 2, dictMul wMB ![0, 0, -1] r = dictMul wMB ![1, 1, 0] r) ∧
      (∑ i : Fin 3, |(![0, 0, -1] : Fin 3 → ℝ) i|) = 1 ∧
      (∑ i : Fin 3, |(![1, 1, 0] : Fin 3 → ℝ) i|) = 2)) ∧
    (let X : Fin 4 → Fin 2 → ℝ := ![![1, 2], ![-1, -2], ![1, 0], ![-1, 0]]
     let y : Fin 4 → ℝ := ![1, -1, 1, -1]
     let c : Fin 2 → ℝ := ![1, 1]
     let vStar : Fin 2 → ℝ := ![1, 0]
     let vOrth : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     (∀ r : Fin 2, covXy X y r = c r) ∧
     (∀ r : Fin 2, covXy (fun t => rank1Erase c vStar (X t)) y r = 0) ∧
     (∀ r : Fin 2, covXy (fun t => rank1Erase c vOrth (X t)) y r = 0) ∧
     avgDistSq X c vStar = 2 ∧
     avgDistSq X c vOrth = 5 / 2)

```

### `A33` — A45 (`A-11` | New Level-2 Frontier: Approximation Theory, Barron Spaces & Depth-Rate Separations): — Maurey–Barron `O(1/m)` Rate, Kolmogorov `m`-Width, Yarotsky `4^{-(K+1)}` ReLU D
*File*: `TheoryLab/NNSubRiemannian/A33ApproximationBarronAndYarotsky.lean` (1454 lines | 4 theorems, 0 lemmas, 7 defs)

```lean
theorem maurey_barron_and_kolmogorov_width :
    (∀ {Ω E : Type u} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (p : Ω → ℝ) (_hp_nn : ∀ ω, 0 ≤ p ω) (_hp_sum : ∑ ω : Ω, p ω = 1)
      (g : Ω → E) (B : ℝ) (_hB : 0 ≤ B) (_hg_bdd : ∀ ω, ‖g ω‖ ≤ B)
      (m : ℕ) (_hm : 1 ≤ m),
      let f : E := ∑ ω : Ω, p ω • g ω
      let w : (Fin m → Ω) → ℝ := fun s => ∏ j : Fin m, p (s j)
      let avg : (Fin m → Ω) → E := fun s => (1 / (m : ℝ)) • ∑ j : Fin m, g (s j)
      (∑ s : Fin m → Ω, w s * ‖avg s - f‖ ^ 2 =
          (1 / (m : ℝ)) * ((∑ ω : Ω, p ω * ‖g ω‖ ^ 2) - ‖f‖ ^ 2)) ∧
      (∑ s : Fin m → Ω, w s * ‖avg s - f‖ ^ 2 ≤ (B ^ 2 - ‖f‖ ^ 2) / (m : ℝ)) ∧
      (∃ s : Fin m → Ω, ‖avg s - f‖ ^ 2 ≤ (B ^ 2 - ‖f‖ ^ 2) / (m : ℝ) ∧
        ‖avg s - f‖ ^ 2 ≤ B ^ 2 / (m : ℝ))) ∧
    (∀ {Ω : Type u} [Fintype Ω]
      (p : Ω → ℝ) (_hp_nn : ∀ ω, 0 ≤ p ω) (_hp_sum : ∑ ω : Ω, p ω = 1)
      (k : Ω → ℝ) (B : ℝ) (_hB : 0 ≤ B) (_hk_bdd : ∀ ω, |k ω| ≤ B ^ 2)
      (m : ℕ) (_hm : 1 ≤ m),
      let K : ℝ := ∑ ω : Ω, p ω * k ω
      let w : (Fin m → Ω) → ℝ := fun s => ∏ j : Fin m, p (s j)
      ∑ s : Fin m → Ω, w s * ((1 / (m : ℝ)) * (∑ j : Fin m, k (s j)) - K) ^ 2 ≤
        (B ^ 4 - K ^ 2) / (m : ℝ)) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {N m : ℕ} (_hN : 1 ≤ N) (_hm : m < N)
      (e : Fin N → E) (_he : ∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0)
      (v : Fin m → E) (_hv : ∀ r s, ⟪v r, v s⟫ = if r = s then 1 else 0),
      let proj : E → E := fun x => ∑ r : Fin m, ⟪v r, x⟫ • v r
      (N : ℝ) - (m : ℝ) ≤ ∑ i : Fin N, ‖e i - proj (e i)‖ ^ 2 ∧
      ∃ i : Fin N, ∀ c : Fin m → ℝ,
        1 - (m : ℝ) / (N : ℝ) ≤ ‖e i - ∑ r : Fin m, c r • v r‖ ^ 2) ∧
    (∀ (d m : ℕ) (_hm : m < 2 ^ d)
      (v : Fin m → EuclideanSpace ℝ (Fin d → Bool))
      (_hv : ∀ r s, ⟪v r, v s⟫ = if r = s then 1 else 0),
      ∃ S : Fin d → Bool, ∀ c : Fin m → ℝ,
        1 - (m : ℝ) / (2 : ℝ) ^ d ≤ ‖walshBasis d S - ∑ r : Fin m, c r • v r‖ ^ 2)

theorem yarotsky_exponential_depth_and_shallow_lower_bound :
    (∀ (K : ℕ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ yarotskySq K x - x ^ 2 ∧ yarotskySq K x - x ^ 2 ≤ 1 / (4 : ℝ) ^ (K + 1)) ∧
    (∀ (K : ℕ),
      yarotskySq K (1 / (2 : ℝ) ^ (K + 1)) - (1 / (2 : ℝ) ^ (K + 1)) ^ 2 = 1 / (4 : ℝ) ^ (K + 1) ∧
      ∀ (j : ℕ), j ≤ 2 ^ K →
        yarotskySq K ((j : ℝ) / (2 : ℝ) ^ K) = ((j : ℝ) / (2 : ℝ) ^ K) ^ 2) ∧
    (∀ (K : ℕ) (x y : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → y ∈ Set.Icc (-1 : ℝ) 1 →
      |yarotskyMul K x y - x * y| ≤ 1 / (4 : ℝ) ^ (K + 1)) ∧
    (∀ (m : ℕ) (c w₀ : ℝ) (a b : Fin m → ℝ),
      let h : ℝ → ℝ := fun x => c + w₀ * x + ∑ r : Fin m, a r * relu (x - b r)
      ∃ x ∈ Set.Icc (0 : ℝ) 1, 1 / (8 * ((m : ℝ) + 1) ^ 2) ≤ |h x - x ^ 2|) ∧
    (∀ (M : ℕ) (t : Fin (M + 2) → ℝ) (y₀ : ℝ) (s : Fin (M + 1) → ℝ),
      StrictMono t →
      let f : ℝ → ℝ := fun x =>
        y₀ + s 0 * (x - t 0) +
          ∑ j : Fin M, (s j.succ - s j.castSucc) * relu (x - t j.succ.castSucc)
      f (t 0) = y₀ ∧
      ∀ (k : Fin (M + 1)) (x : ℝ), t k.castSucc ≤ x → x ≤ t k.succ →
        f x = f (t k.castSucc) + s k * (x - t k.castSucc))

theorem bernstein_rate_and_chebyshev_polynomial_obstruction :
    (∀ (n : ℕ) (_hn : 1 ≤ n) (x : ℝ),
      bernstein n (fun _ => 1) x = 1 ∧
      bernstein n id x = x ∧
      bernstein n (fun t => (t - x) ^ 2) x = x * (1 - x) / (n : ℝ)) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n) (f : ℝ → ℝ) (L : ℝ) (_hL : 0 ≤ L)
      (_hlip : ∀ s t, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → |f s - f t| ≤ L * |s - t|)
      (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      |bernstein n f x - f x| ≤ L * Real.sqrt (x * (1 - x) / (n : ℝ)) ∧
      |bernstein n f x - f x| ≤ L / (2 * Real.sqrt n)) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n) (f : ℝ → ℝ) (x g M : ℝ) (_hM : 0 ≤ M)
      (_htay : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - f x - g * (t - x)| ≤ (M / 2) * (t - x) ^ 2),
      x ∈ Set.Icc (0 : ℝ) 1 →
      |bernstein n f x - f x| ≤ M / (8 * (n : ℝ))) ∧
    (∀ (D : ℕ) (p : Polynomial ℝ), p.natDegree ≤ D →
      ∃ j : Fin (D + 2),
        1 ≤ |p.eval (Real.cos ((j : ℝ) * Real.pi / ((D : ℝ) + 1))) - Real.cos ((j : ℝ) * Real.pi)|) ∧
    (∀ (D : ℕ),
      (∀ q : Polynomial ℝ, q.natDegree ≤ D →
        ∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 / (2 : ℝ) ^ D ≤ |x ^ (D + 1) - q.eval x|) ∧
      ∃ qstar : Polynomial ℝ, qstar.natDegree ≤ D ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, |x ^ (D + 1) - qstar.eval x| ≤ 1 / (2 : ℝ) ^ D) ∧
    (∀ (D m : ℕ) (c : ℝ) (a w b : Fin m → ℝ) (deg : Fin m → ℕ),
      (∀ r : Fin m, deg r ≤ D) →
      let net : ℝ → ℝ := fun x => c + ∑ r : Fin m, a r * (w r * x + b r) ^ deg r
      ∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 ≤ |net x - (chebPoly (D + 1)).eval x|)

theorem approx_barron_yarotsky_a45_witness :
    ((∑ s : Fin 4 → Fin 2, (∏ _j : Fin 4, (1 / 2 : ℝ)) *
        ((1 / 4 : ℝ) * ∑ j : Fin 4, (if s j = 0 then (1 : ℝ) else -1) - 0) ^ 2) = 1 / 4) ∧
    (∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2 → Bool)),
      (∀ r s, ⟪v r, v s⟫ = if r = s then 1 else 0) →
      ∃ S : Fin 2 → Bool, ∀ c : Fin 1 → ℝ,
        3 / 4 ≤ ‖walshBasis 2 S - ∑ r : Fin 1, c r • v r‖ ^ 2) ∧
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ yarotskySq 3 x - x ^ 2 ∧ yarotskySq 3 x - x ^ 2 ≤ 1 / 256) ∧
      yarotskySq 3 (1 / 16) - (1 / 16 : ℝ) ^ 2 = 1 / 256 ∧
      yarotskySq 3 (1 / 2) = 1 / 4) ∧
    (∀ (c w₀ : ℝ) (a b : Fin 3 → ℝ),
      ∃ x ∈ Set.Icc (0 : ℝ) 1,
        1 / 128 ≤ |(c + w₀ * x + ∑ r : Fin 3, a r * relu (x - b r)) - x ^ 2|) ∧
    (bernstein 4 (fun t => t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2 = 1 / 16) ∧
    ((∀ q : Polynomial ℝ, q.natDegree ≤ 2 →
        ∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 / 4 ≤ |x ^ 3 - q.eval x|) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |x ^ 3 - (3 / 4 : ℝ) * x| ≤ 1 / 4)

```

### `A34` — A46 (`A-12` | NEW Level-2 Frontier: Modern Hopfield Networks, Dense Associative Memory & Attention Equivalence)
*File*: `TheoryLab/NNSubRiemannian/A34ModernHopfieldAndAssociativeMemory.lean` (1454 lines | 6 theorems, 11 lemmas, 11 defs)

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

### `A35` — A35 (P0 Flagship #1, Stage 1): Training-Order Variance from Vertical Holonomy
*File*: `TheoryLab/NNSubRiemannian/A35HolonomyOrderVariance.lean` (2736 lines | 10 theorems, 11 lemmas, 6 defs)

```lean
theorem eulerEpoch_sub_reverse_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) {θ₀ : E}
    (hYs : ∀ Y ∈ Ys, DifferentiableAt ℝ Y θ₀) :
    Filter.Tendsto
      (fun η : ℝ => (η ^ 2)⁻¹ • (eulerEpoch Ys η θ₀ - eulerEpoch Ys.reverse η θ₀))
      (nhdsWithin 0 {0}ᶜ) (nhds (pairBrackets Ys θ₀))

theorem pairBrackets_ofFn_eq_sum_pairs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {N : ℕ} (Ys : Fin N → E → E) {θ₀ : E},
      (∀ i : Fin N, DifferentiableAt ℝ (Ys i) θ₀) →
      pairBrackets (List.ofFn Ys) θ₀ =
        ∑ a : Fin N, ∑ c : Fin N, if a < c then lieBracket (Ys a) (Ys c) θ₀ else 0
  | 0, _, _, _ => by simp [pairBrackets]
  | n + 1, Ys, θ₀, hYs => by
      rw [List.ofFn_succ, pairBrackets,
        pairBrackets_ofFn_eq_sum_pairs (fun i : Fin n => Ys i.succ) (fun i => hYs i.succ)]
      have hsf : sumFields (List.ofFn (fun i : Fin n => Ys i.succ)) =
          fun x => ∑ i : Fin n, Ys i.succ x

theorem nearestPoint_fderiv_eq_vertProj
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {P : E → E} {θ₀ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ₀))
    (hP0 : P θ₀ = θ₀)
    (hP_diff : DifferentiableAt ℝ P θ₀)
    (hP_mem : ∀ᶠ x in nhds θ₀, Φ (P x) = Φ θ₀)
    (hP_min : ∃ δ > 0, ∀ x ∈ Metric.ball θ₀ δ, ∀ y ∈ Metric.ball θ₀ δ,
      Φ y = Φ θ₀ → ‖x - P x‖ ≤ ‖x - y‖) :
    fderiv ℝ P θ₀ = (vertSpace Φ θ₀).starProjection

theorem lossGradField_vertProj_lieBracket
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {ℓ₁ ℓ₂ : F → ℝ} {θ₀ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hℓ₁ : ContDiffAt ℝ 2 ℓ₁ (Φ θ₀)) (hℓ₂ : ContDiffAt ℝ 2 ℓ₂ (Φ θ₀)) :
    vertProj Φ θ₀ (lieBracket (lossGradField Φ ℓ₁) (lossGradField Φ ℓ₂) θ₀) =
      -(2 : ℝ) • vertCouplingMinus Φ θ₀ (-gradient ℓ₁ (Φ θ₀)) (-gradient ℓ₂ (Φ θ₀))

theorem projected_epoch_reversal_holonomy_limit
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {N : ℕ} {Φ : E → F} {P : E → E} {θ₀ : E}
    (ℓ : Fin N → F → ℝ) (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ₀))
    (hℓ : ∀ i : Fin N, ContDiffAt ℝ 2 (ℓ i) (Φ θ₀))
    (hP0 : P θ₀ = θ₀)
    (hP_c1 : ContDiffAt ℝ 1 P θ₀)
    (hP_mem : ∀ᶠ x in nhds θ₀, Φ (P x) = Φ θ₀)
    (hP_min : ∃ δ > 0, ∀ x ∈ Metric.ball θ₀ δ, ∀ y ∈ Metric.ball θ₀ δ,
      Φ y = Φ θ₀ → ‖x - P x‖ ≤ ‖x - y‖)
    (π : Equiv.Perm (Fin N)) :
    let Fs : Fin N → E → E := fun i => lossGradField Φ (ℓ i)
    let us : Fin N → F := fun i => -gradient (ℓ i) (Φ θ₀)
    let bij : Fin N → Fin N → ℝ := fun i j => holonomyCoeff Φ θ₀ a b (us i) (us j)
    Filter.Tendsto
      (fun η : ℝ => (η ^ 2)⁻¹ *
        (ntk2 Φ (P (eulerEpoch (permFields Fs π) η θ₀)) a b -
         ntk2 Φ (P (eulerEpoch (permFields Fs (revOrder π)) η θ₀)) a b))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (orderedPairSum bij π))

theorem projected_epoch_order_variance_limit
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {N : ℕ} (hN : 1 ≤ N) {Φ : E → F} {P : E → E} {θ₀ : E}
    (ℓ : Fin N → F → ℝ) (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ₀))
    (hℓ : ∀ i : Fin N, ContDiffAt ℝ 2 (ℓ i) (Φ θ₀))
    (hP0 : P θ₀ = θ₀)
    (hP_c1 : ContDiffAt ℝ 1 P θ₀)
    (hP_mem : ∀ᶠ x in nhds θ₀, Φ (P x) = Φ θ₀)
    (hP_min : ∃ δ > 0, ∀ x ∈ Metric.ball θ₀ δ, ∀ y ∈ Metric.ball θ₀ δ,
      Φ y = Φ θ₀ → ‖x - P x‖ ≤ ‖x - y‖) :
    let Fs : Fin N → E → E := fun i => lossGradField Φ (ℓ i)
    let us : Fin N → F := fun i => -gradient (ℓ i) (Φ θ₀)
    let bij : Fin N → Fin N → ℝ := fun i j => holonomyCoeff Φ θ₀ a b (us i) (us j)
    let Δ : Equiv.Perm (Fin N) → ℝ → ℝ := fun π h =>
      ntk2 Φ (P (eulerEpoch (permFields Fs π) (h / (N : ℝ)) θ₀)) a b -
      ntk2 Φ (P (eulerEpoch (permFields Fs (revOrder π)) (h / (N : ℝ)) θ₀)) a b
    Filter.Tendsto
      (fun h : ℝ => (h ^ 4)⁻¹ * permUnifExpect N (fun π => (Δ π h) ^ 2))
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((1 / (3 * (N : ℝ) ^ 4)) *
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) +
         (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2))))

theorem tanh_unprojected_vs_projected_opposite_sign_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    let v₀ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0 | 2 => -(2 / 3 : ℝ)
    let ℓ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => (2⁻¹ : ℝ) * (y 0 - 1) ^ 2
    let ℓ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => (2⁻¹ : ℝ) * (y 1 - 3 / 2) ^ 2
    let F₁ := lossGradField tanhWitnessPhi ℓ₁
    let F₂ := lossGradField tanhWitnessPhi ℓ₂
    let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun θ => ntk2 tanhWitnessPhi θ e₀ e₀
    ContDiff ℝ 2 tanhWitnessPhi ∧
    v₀ ∈ vertSpace tanhWitnessPhi tanhWitnessPoint ∧
    fderiv ℝ q tanhWitnessPoint
      (lieBracket (horizField tanhWitnessPhi e₀) (horizField tanhWitnessPhi e₁) tanhWitnessPoint) = 0 ∧
    fderiv ℝ q tanhWitnessPoint
      (vertProj tanhWitnessPhi tanhWitnessPoint
        (lieBracket (horizField tanhWitnessPhi e₀) (horizField tanhWitnessPhi e₁) tanhWitnessPoint)) = 9 / 13 ∧
    fderiv ℝ q tanhWitnessPoint (lieBracket F₁ F₂ tanhWitnessPoint) = -(3 / 4 : ℝ) ∧
    fderiv ℝ q tanhWitnessPoint
      (vertProj tanhWitnessPhi tanhWitnessPoint (lieBracket F₁ F₂ tanhWitnessPoint)) = 9 / 13 ∧
    holonomyCoeff tanhWitnessPhi tanhWitnessPoint e₀ e₀
      (-gradient ℓ₁ (tanhWitnessPhi tanhWitnessPoint))
      (-gradient ℓ₂ (tanhWitnessPhi tanhWitnessPoint)) = 9 / 13

theorem euler_epoch_transposition_remainder_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {Fs : Fin N → E → E} {g : E → ℝ} {θ₀ : E}
    {r M L₁ L₂ G₁ G₂ h : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
    (hh_pos : 0 < h) (hh_le : h ≤ min 1 (r / (M + 1)))
    (hF_diff : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, DifferentiableAt ℝ (Fs i) x)
    (hF_bd : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ‖Fs i x‖ ≤ M)
    (hDF_bd : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ‖fderiv ℝ (Fs i) x‖ ≤ L₁)
    (hDF_lip : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ (Fs i) x - fderiv ℝ (Fs i) y‖ ≤ L₂ * ‖x - y‖)
    (hg_diff : ∀ x ∈ Metric.ball θ₀ r, DifferentiableAt ℝ g x)
    (hDg_bd : ∀ x ∈ Metric.ball θ₀ r, ‖fderiv ℝ g x‖ ≤ G₁)
    (hDg_lip : ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ G₂ * ‖x - y‖) :
    let η := h / (N : ℝ)
    let bij : Fin N → Fin N → ℝ := fun i j => fderiv ℝ g θ₀ (lieBracket (Fs i) (Fs j) θ₀)
    let Δ : Equiv.Perm (Fin N) → ℝ := fun π =>
      g (eulerEpoch (permFields Fs π) η θ₀) - g (eulerEpoch (permFields Fs (revOrder π)) η θ₀)
    |permUnifExpect N (fun π => (Δ π) ^ 2) -
      (h ^ 4 / (3 * (N : ℝ) ^ 4)) *
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) +
         (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2))| ≤
      stage2Const M L₁ L₂ G₁ G₂ * (h ^ 5 / (N : ℝ))

theorem projected_epoch_order_variance_quantitative_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {N : ℕ} (hN : 1 ≤ N) {Φ : E → F} {P : E → E} {θ₀ : E}
    (ℓ : Fin N → F → ℝ) (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ₀))
    (hℓ : ∀ i : Fin N, ContDiffAt ℝ 2 (ℓ i) (Φ θ₀))
    (hP0 : P θ₀ = θ₀)
    (hP_diff_0 : DifferentiableAt ℝ P θ₀)
    (hP_mem : ∀ᶠ x in nhds θ₀, Φ (P x) = Φ θ₀)
    (hP_min : ∃ δ > 0, ∀ x ∈ Metric.ball θ₀ δ, ∀ y ∈ Metric.ball θ₀ δ,
      Φ y = Φ θ₀ → ‖x - P x‖ ≤ ‖x - y‖)
    {r M L₁ L₂ G₁ G₂ h : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
    (hh_pos : 0 < h) (hh_le : h ≤ min 1 (r / (M + 1)))
    (hF_diff : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, DifferentiableAt ℝ (lossGradField Φ (ℓ i)) x)
    (hF_bd : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ‖lossGradField Φ (ℓ i) x‖ ≤ M)
    (hDF_bd : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ‖fderiv ℝ (lossGradField Φ (ℓ i)) x‖ ≤ L₁)
    (hDF_lip : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ (lossGradField Φ (ℓ i)) x - fderiv ℝ (lossGradField Φ (ℓ i)) y‖ ≤ L₂ * ‖x - y‖)
    (hg_diff : ∀ x ∈ Metric.ball θ₀ r, DifferentiableAt ℝ (fun z => ntk2 Φ (P z) a b) x)
    (hDg_bd : ∀ x ∈ Metric.ball θ₀ r, ‖fderiv ℝ (fun z => ntk2 Φ (P z) a b) x‖ ≤ G₁)
    (hDg_lip : ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ (fun z => ntk2 Φ (P z) a b) x - fderiv ℝ (fun z => ntk2 Φ (P z) a b) y‖ ≤
        G₂ * ‖x - y‖) :
    let Fs : Fin N → E → E := fun i => lossGradField Φ (ℓ i)
    let us : Fin N → F := fun i => -gradient (ℓ i) (Φ θ₀)
    let bij : Fin N → Fin N → ℝ := fun i j => holonomyCoeff Φ θ₀ a b (us i) (us j)
    let Δ : Equiv.Perm (Fin N) → ℝ := fun π =>
      ntk2 Φ (P (eulerEpoch (permFields Fs π) (h / (N : ℝ)) θ₀)) a b -
      ntk2 Φ (P (eulerEpoch (permFields Fs (revOrder π)) (h / (N : ℝ)) θ₀)) a b
    |permUnifExpect N (fun π => (Δ π) ^ 2) -
      (h ^ 4 / (3 * (N : ℝ) ^ 4)) *
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) +
         (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2))| ≤
      stage2Const M L₁ L₂ G₁ G₂ * (h ^ 5 / (N : ℝ))

theorem a35_stage2_sharpness_witness (h : ℝ) (hh_pos : 0 < h) (hh_le : h ≤ 1 / 3) :
    let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0
    let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1 | 2 => 0
    let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1
    let Fs : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun i x =>
      match i with | 0 => e0 | 1 => x 0 • e1 + (x 0) ^ 2 • e2
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => x 1 + x 2
    let θ₀ : EuclideanSpace ℝ (Fin 3) := 0
    let bij : Fin 2 → Fin 2 → ℝ := fun i j => fderiv ℝ g θ₀ (lieBracket (Fs i) (Fs j) θ₀)
    let Δ : Equiv.Perm (Fin 2) → ℝ := fun π =>
      g (eulerEpoch (permFields Fs π) (h / 2) θ₀) -
      g (eulerEpoch (permFields Fs (revOrder π)) (h / 2) θ₀)
    permUnifExpect 2 (fun π => (Δ π) ^ 2) = h ^ 4 / 16 + h ^ 5 / 16 + h ^ 6 / 64 ∧
    (h ^ 4 / (3 * (2 : ℝ) ^ 4)) *
      ((∑ i : Fin 2, ∑ j : Fin 2, if i < j then (bij i j) ^ 2 else 0) +
       (∑ i : Fin 2, (∑ j : Fin 2, bij i j) ^ 2)) = h ^ 4 / 16 ∧
    |permUnifExpect 2 (fun π => (Δ π) ^ 2) - h ^ 4 / 16| ≤
      stage2Const 2 3 2 2 0 * (h ^ 5 / 2)

```

### `A36` — A36 (`A-3` | `A03 × A06 × E05 × E08`): — Trained Deep Residual Stack Signal & Gradient Conditioning Along Gradient Flow and Finite-Step GD
*File*: `TheoryLab/NNSubRiemannian/A36TrainedResNetConditioning.lean` (1959 lines | 12 theorems, 25 lemmas, 9 defs)

```lean
theorem prod_sub_one_specLe {L d : ℕ} (B : Fin L → Matrix (Fin d) (Fin d) ℝ) {b : ℝ}
    (_hb : 0 ≤ b) (hB : ∀ k, SpecLe (B k) b) :
    (∀ (i : ℕ) (hi : i ≤ L),
      SpecLe (prefixProd (L

theorem prefixProd_taylor_frob_le {L d : ℕ} (A Δ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    {a b f : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (hA : ∀ k, SpecLe (A k) a) (hΔs : ∀ k, SpecLe (Δ k) b) (hΔf : ∀ k, frobNorm (Δ k) ≤ f) :
    ∀ (i : ℕ) (hi : i ≤ L),
      frobNorm (prefixProd (L

theorem prefixProd_taylor_spec_le {L d : ℕ} (A Δ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ k, SpecLe (A k) a) (hΔ : ∀ k, SpecLe (Δ k) b) :
    ∀ (i : ℕ) (hi : i ≤ L),
      SpecLe (prefixProd (L

theorem resFlow_balanced_conditioning {m d : ℕ} (α : ℝ)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ)
    (U : ℝ → Matrix (Fin d) (Fin d) ℝ)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hinit : W t₀ = 0)
    (hflow : ∀ τ ∈ s, ∀ k a b,
      HasDerivAt (fun r => W r k a b) (resHorizStep α (W τ) (U τ) k a b) τ)
    {cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : cLo ≤ cHi)
    (hR : ∀ v : Fin d → ℝ,
      cLo ^ 2 * dotProduct v v ≤
        dotProduct ((resRealize α (W t)).mulVec v) ((resRealize α (W t)).mulVec v) ∧
      dotProduct ((resRealize α (W t)).mulVec v) ((resRealize α (W t)).mulVec v) ≤
        cHi ^ 2 * dotProduct v v) :
    (∀ j : Fin m, resImbalance α (W t) j = 0) ∧
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ m + 1) (v : Fin d → ℝ),
      cLo ^ (2 * (ℓ : ℝ) / ((m + 1 : ℕ) : ℝ)) * dotProduct v v ≤
        dotProduct ((prefixProd (L

theorem hasDerivAt_resLoss_entry {L d : ℕ} (α : ℝ) (Y : Matrix (Fin d) (Fin d) ℝ)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) (k₀ : Fin L) (a₀ b₀ : Fin d) :
    HasDerivAt (fun τ : ℝ => resLoss α Y (fun k =>
        if k = k₀ then W k + τ • Matrix.single a₀ b₀ (1 : ℝ) else W k))
      (resGrad α Y W k₀ a₀ b₀) 0

theorem resGD_scaling_invariance {L d : ℕ} (hL : 0 < L)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (s : ℝ) (Y : Matrix (Fin d) (Fin d) ℝ) :
    ∀ t : ℕ,
      resWeights α₁ (resGDTraj (L

theorem resGD_uniform_depth_convergence_and_conditioning {L d : ℕ} (hL : 0 < L)
    {α δ s : ℝ} (hα : 0 < α) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 40) (hs0 : 0 < s) (hs : s ≤ 1 / 2)
    (Y : Matrix (Fin d) (Fin d) ℝ) (hY : SpecLe (Y - 1) δ) :
    let η := s / ((L : ℝ) * α ^ 2)
    let W := resGDTraj (L := L) α η Y
    ∀ t : ℕ,
      SpecLe (resRealize α (W t) - Y) ((1 - s / 2) ^ t * δ) ∧
      frobNorm (resRealize α (W t) - Y) ≤ (1 - s / 2) ^ t * frobNorm (1 - Y) ∧
      (∀ k : Fin L, SpecLe (W t k) (1 / (16 * (L : ℝ) * α))) ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (v : Fin d → ℝ),
        (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤
          Real.sqrt (dotProduct ((prefixProd (L

theorem hasFDerivAt_nonlinearResFlow {L d : ℕ} (α : ℝ) (σ σ' : ℝ → ℝ)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (W : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    ∀ (ℓ₁ n : ℕ) (h : ℓ₁ + n ≤ L) (x : Fin d → ℝ),
      HasFDerivAt (nonlinearResFlow α σ W ℓ₁ n h)
        ((nonlinearResJac α σ σ' W ℓ₁ n h x).mulVecLin.toContinuousLinearMap) x

theorem nonlinearRes_signal_and_jacobian_conditioning {L d : ℕ} (hL : 0 < L)
    (α : ℝ) (hα : 0 < α) (σ σ' : ℝ → ℝ)
    (hσ0 : σ 0 = 0) (hσd : ∀ z, HasDerivAt σ (σ' z) z)
    {Lσ R : ℝ} (hLσ : 0 ≤ Lσ) (hR : 0 ≤ R) (hRL : R * Lσ ≤ 1 / 16)
    (hσb : ∀ z, |σ' z| ≤ Lσ)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ k, SpecLe (W k) (R / (α * (L : ℝ)))) :
    let c := R * Lσ
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (x : Fin d → ℝ),
      (14 / 15 : ℝ) * Real.sqrt (dotProduct x x) ≤
        Real.sqrt (dotProduct (nonlinearResFlow α σ W 0 ℓ (by omega) x)
          (nonlinearResFlow α σ W 0 ℓ (by omega) x)) ∧
      Real.sqrt (dotProduct (nonlinearResFlow α σ W 0 ℓ (by omega) x)
          (nonlinearResFlow α σ W 0 ℓ (by omega) x)) ≤
        (16 / 15 : ℝ) * Real.sqrt (dotProduct x x)) ∧
    (∀ (ℓ₁ n : ℕ) (h : ℓ₁ + n ≤ L) (x v : Fin d → ℝ),
      let J := nonlinearResJac α σ σ' W ℓ₁ n h x
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ∧
      Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v) ∧
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ∧
      Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v))

theorem tanhRes_signal_and_jacobian_conditioning {L d : ℕ} (hL : 0 < L)
    (α : ℝ) (hα : 0 < α) (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ k, SpecLe (W k) (1 / (16 * α * (L : ℝ)))) :
    let σ' := fun z : ℝ => (Real.cosh z ^ 2)⁻¹
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (x : Fin d → ℝ),
      (14 / 15 : ℝ) * Real.sqrt (dotProduct x x) ≤
        Real.sqrt (dotProduct (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)
          (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)) ∧
      Real.sqrt (dotProduct (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)
          (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)) ≤
        (16 / 15 : ℝ) * Real.sqrt (dotProduct x x)) ∧
    (∀ (ℓ₁ n : ℕ) (h : ℓ₁ + n ≤ L) (x v : Fin d → ℝ),
      let J := nonlinearResJac α Real.tanh σ' W ℓ₁ n h x
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ∧
      Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v) ∧
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ∧
      Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v))

theorem resGD_unscaled_alpha_one_explosion {L d : ℕ} (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) :
    resRealize (L

theorem a36_trained_resnet_witness :
    let E01 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 40 : ℝ) • E01
    let W2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := resGDTraj (1 / 2) 1 Y 2
    SpecLe (Y - 1) (1 / 40) ∧
    (∀ (L : ℕ), 0 < L → ∀ t : ℕ,
      SpecLe (resRealize (L

```

### `A37` — A37 (`A-5` | `A07 × E08`): — Non-Commuting Selective-SSM (Mamba/DeltaNet) Stability & Learned Softmax MoE Routing Dynamics
*File*: `TheoryLab/NNSubRiemannian/A37SelectiveSSMAndLearnedMoE.lean` (1614 lines | 14 theorems, 5 lemmas, 7 defs)

```lean
theorem selSSM_state_expansion {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (u : ℕ → Fin N → ℝ) (t : ℕ) :
    selState A u t = ∑ j ∈ Finset.Iic t, (selProd A j t).mulVec (u j)

theorem selProd_scalar_eq_causalDecay {N : ℕ} (a : ℕ → ℝ) {j t : ℕ} (hjt : j ≤ t) :
    selProd (fun m => a (m + 1) • (1 : Matrix (Fin N) (Fin N) ℝ)) j t =
      causalDecay a t j • (1 : Matrix (Fin N) (Fin N) ℝ)

theorem selSSM_contraction_and_bibo {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (hA : ∀ t, SpecLe (A t) ρ) :
    (∀ j t, j ≤ t → SpecLe (selProd A j t) (ρ ^ (t - j))) ∧
    (∀ (u u' : ℕ → Fin N → ℝ) (s t : ℕ), s ≤ t →
      (∀ m, s < m → m ≤ t → u m = u' m) →
      dotProduct (selState A u t - selState A u' t) (selState A u t - selState A u' t) ≤
        ρ ^ (2 * (t - s)) *
          dotProduct (selState A u s - selState A u' s) (selState A u s - selState A u' s)) ∧
    (∀ (u : ℕ → Fin N → ℝ) (U : ℝ) (t : ℕ), 0 ≤ U →
      (∀ j ≤ t, Real.sqrt (dotProduct (u j) (u j)) ≤ U) →
      Real.sqrt (dotProduct (selState A u t) (selState A u t)) ≤ U / (1 - ρ))

theorem deltaNet_specLe_and_action {N : ℕ} {α β : ℝ} (k : Fin N → ℝ)
    (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hk : dotProduct k k ≤ 1) :
    SpecLe (deltaNetMat α β k) α ∧
    (∀ v : Fin N → ℝ, dotProduct k v = 0 → (deltaNetMat α β k).mulVec v = α • v) ∧
    (dotProduct k k = 1 → (deltaNetMat α β k).mulVec k = (α * (1 - β)) • k)

theorem selSSM_common_lyapunov_stability {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) {m M γ : ℝ}
    (hm : 0 < m) (hM : m ≤ M) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlo : ∀ v : Fin N → ℝ, m * dotProduct v v ≤ dotProduct v (P.mulVec v))
    (hhi : ∀ v : Fin N → ℝ, dotProduct v (P.mulVec v) ≤ M * dotProduct v v)
    (hdec : ∀ t (v : Fin N → ℝ),
      dotProduct ((A t).mulVec v) (P.mulVec ((A t).mulVec v)) ≤
        γ ^ 2 * dotProduct v (P.mulVec v)) :
    (∀ j t, j ≤ t → SpecLe (selProd A j t) (Real.sqrt (M / m) * γ ^ (t - j))) ∧
    (∀ (u : ℕ → Fin N → ℝ) (U : ℝ) (t : ℕ), 0 ≤ U →
      (∀ j ≤ t, Real.sqrt (dotProduct (u j) (u j)) ≤ U) →
      Real.sqrt (dotProduct (selState A u t) (selState A u t)) ≤
        Real.sqrt (M / m) * U / (1 - γ))

theorem spectral_radius_lt_one_noncommuting_explosion :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 2], ![0, 0]]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![2, 0]]
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t => if Even t then A₁ else A₀
    A₀ * A₀ = 0 ∧ A₁ * A₁ = 0 ∧ A₀ * A₁ ≠ A₁ * A₀ ∧
    ∀ k : ℕ, (selProd A 0 (2 * k)).mulVec ![1, 0] = ![(4 : ℝ) ^ k, 0] ∧
      dotProduct ((selProd A 0 (2 * k)).mulVec ![1, 0])
        ((selProd A 0 (2 * k)).mulVec ![1, 0]) = (16 : ℝ) ^ k

theorem hasDerivAt_moeTaskLoss_plus_aux {E : ℕ} (hE : 0 < E) (lam : ℝ)
    (r s : Fin E → ℝ) (e : Fin E) :
    let p := moeRouter s
    let rBar := ∑ k : Fin E, p k * r k
    let pBar := ∑ k : Fin E, p k * p k
    HasDerivAt
      (fun t : ℝ =>
        moeTaskLoss r (moeRouter (Function.update s e (s e + t))) +
          lam * moeAuxLoss p (moeRouter (Function.update s e (s e + t))))
      (-(p e * (r e - rBar)) + lam * (E : ℝ) * p e * (p e - pBar)) 0

theorem moe_no_aux_self_reinforcing_collapse {E : ℕ} (hE : 2 ≤ E) {η : ℝ} (hη : 0 < η)
    (s₀ : Fin E → ℝ) (e₀ : Fin E) (hlead : ∀ e : Fin E, e ≠ e₀ → s₀ e < s₀ e₀) :
    let s : ℕ → Fin E → ℝ := fun t => (moeNoAuxSelfStep η)^[t] s₀
    (∀ t e, e ≠ e₀ → s t e < s t e₀ ∧ s t e₀ - s t e < s (t + 1) e₀ - s (t + 1) e) ∧
    (∀ M : ℝ, ∃ T : ℕ, ∀ t ≥ T, ∀ e : Fin E, e ≠ e₀ → M ≤ s t e₀ - s t e) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, 1 - ε ≤ moeRouter (s t) e₀) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ T : ℕ, ∀ t ≥ T, (E : ℝ) * (1 - ε) ^ 2 ≤ moeAuxLoss (moeRouter (s t)) (moeRouter (s t)))

theorem moeKL_l2_sandwich {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) :
    let p := moeRouter s
    (2 * (E : ℝ))⁻¹ * ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 ≤ moeKL s ∧
    moeKL s ≤ ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 / p k ∧
    0 ≤ moeKL s ∧
    (moeKL s = 0 ↔ ∀ k : Fin E, p k = (E : ℝ)⁻¹)

theorem moe_aux_global_exp_convergence {E : ℕ} (hE : 0 < E) (s₀ : Fin E → ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη_le : η ≤ (4 * (E : ℝ))⁻¹) :
    let s : ℕ → Fin E → ℝ := fun t => (moeRouterStep η 1 0)^[t] s₀
    let c₀ : ℝ := ((E : ℝ)⁻¹) ^ E * Real.exp (-(E : ℝ) * moeKL s₀)
    0 < c₀ ∧ 0 ≤ 1 - η * (E : ℝ) * c₀ ^ 2 / 2 ∧
    (∀ t, moeKL (s (t + 1)) ≤ moeKL (s t) -
      (η * (E : ℝ) / 2) * ∑ k : Fin E, moeRouter (s t) k *
        (moeRouter (s t) k - ∑ j : Fin E, moeRouter (s t) j * moeRouter (s t) j) ^ 2) ∧
    (∀ t k, c₀ ≤ moeRouter (s t) k) ∧
    (∀ t, moeKL (s t) ≤ (1 - η * (E : ℝ) * c₀ ^ 2 / 2) ^ t * moeKL s₀) ∧
    (∀ t, moeAuxLoss (moeRouter (s t)) (moeRouter (s t)) - 1 ≤
      2 * (E : ℝ) ^ 2 * (1 - η * (E : ℝ) * c₀ ^ 2 / 2) ^ t * moeKL s₀)

theorem moe_aux_starved_expert_revival {E : ℕ} (hE : 2 ≤ E) {η lam R : ℝ}
    (hη : 0 < η) (hR : 0 ≤ R) (hlam : 2 * R < lam)
    (r s : Fin E → ℝ) (hrange : ∀ i j : Fin E, r i - r j ≤ R)
    (j : Fin E) (hstarve : moeRouter s j ≤ (2 * (E : ℝ))⁻¹) :
    s j + η * moeRouter s j * (lam / 2 - R) ≤ moeRouterStep η lam r s j ∧
    s j < moeRouterStep η lam r s j

theorem moe_aux_stationary_balance {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (_hR : 0 ≤ R)
    (r s : Fin E → ℝ) (hrange : ∀ i j : Fin E, r i - r j ≤ R)
    (hstat : moeRouterStep η lam r s = s) :
    (∀ e : Fin E, (1 - R / lam) * (E : ℝ)⁻¹ ≤ moeRouter s e) ∧
    (∀ i j : Fin E, moeRouter s i - moeRouter s j ≤ R / (lam * (E : ℝ)))

theorem a37_selective_ssm_witness :
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 2], ![0, 0]]
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![1/4, 5/4], ![0, 0]]
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i => if i = 0 then B₀ else B₁
    (dotProduct ((selProd (fun t => if Even t then ![![0, 0], ![2, 0]] else ![![0, 2], ![0, 0]])
        0 10).mulVec ![1, 0])
      ((selProd (fun t => if Even t then ![![0, 0], ![2, 0]] else ![![0, 2], ![0, 0]])
        0 10).mulVec ![1, 0]) = 1048576) ∧
    (B₀ * B₁ ≠ B₁ * B₀ ∧
      1 < dotProduct (B₀.mulVec ![0, 1]) (B₀.mulVec ![0, 1]) ∧
      1 < dotProduct (B₁.mulVec ![0, 1]) (B₁.mulVec ![0, 1]) ∧
      ∀ (σ : ℕ → Fin 2) (j t : ℕ), j ≤ t →
        SpecLe (selProd (fun m => B (σ m)) j t) (4 * (1 / 2 : ℝ) ^ (t - j))) ∧
    (SpecLe (deltaNetMat (1 / 2) 1 ![1, 0]) (1 / 2) ∧
      (deltaNetMat (1 / 2) 1 ![1, 0]).mulVec ![1, 0] = 0 ∧
      (deltaNetMat (1 / 2) 1 ![1, 0]).mulVec ![0, 1] = ![0, 1 / 2] ∧
      (deltaNetMat (1 / 2) 2 ![1, 0]).mulVec ![1, 0] = ![-1 / 2, 0])

theorem a37_learned_moe_witness :
    let c₀ : ℝ := ((2 : ℝ)⁻¹) ^ 2 * Real.exp (-2 * moeKL (![1, 0] : Fin 2 → ℝ))
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ T : ℕ, ∀ t ≥ T,
        1 - ε ≤ moeRouter ((moeNoAuxSelfStep 1)^[t] ![1, 0]) 0 ∧
        2 * (1 - ε) ^ 2 ≤ moeAuxLoss (moeRouter ((moeNoAuxSelfStep 1)^[t] ![1, 0]))
          (moeRouter ((moeNoAuxSelfStep 1)^[t] ![1, 0]))) ∧
    (0 < c₀ ∧ ∀ t : ℕ,
      moeKL ((moeRouterStep (1 / 8) 1 0)^[t] ![1, 0]) ≤
        (1 - c₀ ^ 2 / 8) ^ t * moeKL (![1, 0] : Fin 2 → ℝ) ∧
      moeAuxLoss (moeRouter ((moeRouterStep (1 / 8) 1 0)^[t] ![1, 0]))
        (moeRouter ((moeRouterStep (1 / 8) 1 0)^[t] ![1, 0])) - 1 ≤
        8 * (1 - c₀ ^ 2 / 8) ^ t * moeKL (![1, 0] : Fin 2 → ℝ)) ∧
    (moeRouter (![2, 0] : Fin 2 → ℝ) 1 ≤ (4 : ℝ)⁻¹ ∧
      (![2, 0] : Fin 2 → ℝ) 1 < moeRouterStep (1 / 10) 3 ![1, 0] ![2, 0] 1 ∧
      ∀ s : Fin 2 → ℝ, moeRouterStep (1 / 10) 3 ![1, 0] s = s →
        (∀ e : Fin 2, (1 / 3 : ℝ) ≤ moeRouter s e) ∧
        (∀ i j : Fin 2, moeRouter s i - moeRouter s j ≤ (1 / 6 : ℝ)))

```

### `A38` — A38 (`A-4` | `A11 × M31`): — SwiGLU Exact Gate–Value Balance, SiLU Euler Asymmetry & Multi-Feature Specialization Dynamics
*File*: `TheoryLab/NNSubRiemannian/A38SwiGLUBalanceAndSpecialization.lean` (382 lines | 8 theorems, 2 lemmas, 4 defs)

```lean
theorem silu_sub_neg_eq_id (z : ℝ) : silu z - silu (-z) = z

theorem swiglu_antipodal_pair_eq_mul (u v : ℝ) :
    swiglu u v + swiglu (-u) (-v) = u * v

theorem silu_euler_residual_identity (z : ℝ) :
    z * siluDeriv z - silu z = z ^ 2 * sigmoid z * (1 - sigmoid z) ∧
    0 ≤ z * siluDeriv z - silu z ∧
    (z ≠ 0 → 0 < z * siluDeriv z - silu z)

theorem swiglu_tail_bounds :
    (∀ z : ℝ, 0 < z → z / 2 < silu z ∧ silu z < z) ∧
    (∀ z : ℝ, z < 0 → silu z < 0 ∧ |silu z| ≤ |z| * Real.exp z)

theorem swiglu_balance_and_gate_excess_ode {m d N : ℕ} (lam : ℝ)
    (X : Fin N → Fin d → ℝ)
    {a : ℝ → Fin m → ℝ} {Wg Wv : ℝ → Fin m → Fin d → ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * swiglu (vdot (Wg t j) (X α)) (vdot (Wv t j) (X α))) t)
    (hWv : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => Wv s j k)
        (-lam * Wv t j k + a t j * ∑ α : Fin N, u t α * silu (vdot (Wg t j) (X α)) * X α k) t)
    (hWg : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => Wg s j k)
        (-lam * Wg t j k +
          a t j * ∑ α : Fin N, u t α * siluDeriv (vdot (Wg t j) (X α)) * vdot (Wv t j) (X α) * X α k) t)
    (j : Fin m) :
    (∀ t : ℝ, 0 ≤ t →
      (∑ k : Fin d, Wv t j k ^ 2) - a t j ^ 2 =
        Real.exp (-(2 * lam) * t) * ((∑ k : Fin d, Wv 0 j k ^ 2) - a 0 j ^ 2)) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s => (∑ k : Fin d, Wg s j k ^ 2) - ∑ k : Fin d, Wv s j k ^ 2)
        (-(2 * lam) * ((∑ k : Fin d, Wg t j k ^ 2) - ∑ k : Fin d, Wv t j k ^ 2) +
          2 * a t j * ∑ α : Fin N, u t α * vdot (Wv t j) (X α) *
            (vdot (Wg t j) (X α) ^ 2 * sigmoid (vdot (Wg t j) (X α)) *
              (1 - sigmoid (vdot (Wg t j) (X α))))) t)

theorem swiglu_multi_feature_specialization {k d : ℕ} (v : Fin k → Fin d → ℝ)
    (horth : ∀ r₁ r₂ : Fin k, vdot (v r₁) (v r₂) = if r₁ = r₂ then 1 else 0)
    (c a s : Fin k → ℝ) :
    (∀ x : Fin d → ℝ, pairedSwiGLU v a s x = ∑ r : Fin k, (a r * s r ^ 2) * vdot (v r) x ^ 2) ∧
    (∀ r₀ : Fin k, pairedSwiGLU v a s (v r₀) = a r₀ * s r₀ ^ 2) ∧
    (∀ r₀ : Fin k,
      HasDerivAt (fun ar => multiFeatureSwiGLULoss v c (Function.update a r₀ ar) s)
        (-(s r₀ ^ 2 * (c r₀ - a r₀ * s r₀ ^ 2))) (a r₀)) ∧
    (∀ r₀ : Fin k,
      HasDerivAt (fun sr => multiFeatureSwiGLULoss v c a (Function.update s r₀ sr))
        (-(2 * a r₀ * s r₀ * (c r₀ - a r₀ * s r₀ ^ 2))) (s r₀))

theorem swiglu_paired_feature_balance_decay {lam : ℝ} {a s R : ℝ → ℝ}
    (ha : ∀ t, 0 ≤ t → HasDerivAt a (-lam * a t + R t * s t ^ 2) t)
    (hs : ∀ t, 0 ≤ t → HasDerivAt s (-lam * s t + 2 * R t * a t * s t) t) :
    ∀ t : ℝ, 0 ≤ t →
      s t ^ 2 - 2 * a t ^ 2 = Real.exp (-(2 * lam) * t) * (s 0 ^ 2 - 2 * a 0 ^ 2)

theorem a38_swiglu_witness :
    (swiglu 2 3 + swiglu (-2) (-3) = 6) ∧
    (0 < 1 * siluDeriv 1 - silu 1) ∧
    ((5 / 2 : ℝ) < silu 5 ∧ silu 5 < 5 ∧ silu (-5) < 0 ∧ |silu (-5)| ≤ 5 * Real.exp (-5)) ∧
    (let v : Fin 2 → Fin 2 → ℝ := fun r i => if r = i then 1 else 0
     pairedSwiGLU v ![1, 2] ![1, 1] (v 0) = 1 ∧
     pairedSwiGLU v ![1, 2] ![1, 1] (v 1) = 2 ∧
     HasDerivAt (fun ar => multiFeatureSwiGLULoss v ![2, 3] (Function.update ![1, 1] 0 ar) ![1, 1]) (-1) 1 ∧
     HasDerivAt (fun sr => multiFeatureSwiGLULoss v ![2, 3] ![1, 1] (Function.update ![1, 1] 0 sr)) (-2) 1)

```

### `A39` — A39 (`A-3` | `A06 × A36 × O40`): — Real `RMSNorm_ε` Pre-Norm vs. Post-Norm Gradient-Vanishing Dichotomy & Curse of Depth
*File*: `TheoryLab/NNSubRiemannian/A39PrePostRMSNormEpsDichotomy.lean` (1433 lines | 17 theorems, 6 lemmas, 10 defs)

```lean
theorem rmsNormEps_norm_sq_eq {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖rmsNormEps ε v‖ ^ 2 = ((d : ℝ) * ‖v‖ ^ 2) / (‖v‖ ^ 2 + (d : ℝ) * ε) ∧
    ‖rmsNormEps ε v‖ ^ 2 < (d : ℝ)

theorem hasFDerivAt_rmsNormEps {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (rmsNormEps (d := d) ε) (rmsNormEpsDerivCLM ε v) v

theorem rmsNormEpsDeriv_norm_le {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v h : EuclideanSpace ℝ (Fin d)) :
    ‖rmsNormEpsDeriv ε v h‖ ≤ (Real.sqrt (d : ℝ) / Real.sqrt (‖v‖ ^ 2 + (d : ℝ) * ε)) * ‖h‖

theorem rmsNormEpsDerivCLM_opNorm_le {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖rmsNormEpsDerivCLM ε v‖ ≤ Real.sqrt (d : ℝ) / Real.sqrt (‖v‖ ^ 2 + (d : ℝ) * ε)

theorem rmsNormEpsDeriv_radial_and_perp {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    let s := ‖v‖ ^ 2 + (d : ℝ) * ε
    let μPerp := Real.sqrt (d : ℝ) / Real.sqrt s
    let μRad := rmsNormEpsLeakage ε v * μPerp
    (rmsNormEpsDeriv ε v v = μRad • v) ∧
    (∀ h : EuclideanSpace ℝ (Fin d), inner ℝ v h = 0 → rmsNormEpsDeriv ε v h = μPerp • h) ∧
    (v ≠ 0 → 0 < μRad ∧ μRad < μPerp)

theorem postNormEps_forward_invariant {d : ℕ} {ε α b : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hx₀ : (1 - ε) * (d : ℝ) ≤ ‖x₀‖ ^ 2)
    (halign : ∀ ℓ, 0 ≤ inner ℝ (postNormEpsState ε α F x₀ ℓ)
      (F ℓ (postNormEpsState ε α F x₀ ℓ)))
    (hα : 0 ≤ α)
    (hnorm : ∀ ℓ, b ^ 2 * (d : ℝ) ≤ ‖F ℓ (postNormEpsState ε α F x₀ ℓ)‖ ^ 2) :
    ∀ ℓ : ℕ,
      (1 - ε) * (d : ℝ) ≤ ‖postNormEpsState ε α F x₀ ℓ‖ ^ 2 ∧
      (1 ≤ ℓ → ‖postNormEpsState ε α F x₀ ℓ‖ ^ 2 < (d : ℝ)) ∧
      (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
        ‖postNormEpsState ε α F x₀ ℓ + α • F ℓ (postNormEpsState ε α F x₀ ℓ)‖ ^ 2 +
          (d : ℝ) * ε

theorem postNormEps_zero_branch_exact {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : ‖x₀‖ ^ 2 = (d : ℝ)) :
    let F0 : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ => 0
    let u : ℕ → ℝ := fun ℓ => ‖postNormEpsState ε 1 F0 x₀ ℓ‖ ^ 2 / (d : ℝ)
    (∀ L : ℕ, 0 < u L ∧ (u L)⁻¹ = ∑ k ∈ Finset.range (L + 1), ε ^ k) ∧
    (ε < 1 → ∀ L : ℕ,
      u L = (1 - ε) / (1 - ε ^ (L + 1)) ∧
      ∏ k ∈ Finset.range L,
        (rmsNormEpsLeakage ε (postNormEpsState ε 1 F0 x₀ k) *
          (Real.sqrt (d : ℝ) / Real.sqrt (‖postNormEpsState ε 1 F0 x₀ k‖ ^ 2 + (d : ℝ) * ε))) ≤
        ε ^ L) ∧
    (ε = 1 → ∀ L : ℕ, u L = 1 / ((L : ℝ) + 1)) ∧
    (1 < ε → ∀ L : ℕ, u L ≤ (ε⁻¹) ^ L)

theorem hasFDerivAt_postNormEpsState {d : ℕ} {ε α : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hDF : ∀ k x, HasFDerivAt (F k) (DF k x) x) :
    ∀ (n ℓ : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (postNormEpsFlow ε α F ℓ n) (postNormEpsJac ε α F DF ℓ n x) x

theorem postNormEps_jacobian_exp_vanishing {d : ℕ} {ε α b L_F : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hα : 0 ≤ α) (hLF : 0 ≤ L_F)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    ∀ (n ℓ : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      (∀ k < n,
        (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
          ‖postNormEpsFlow ε α F ℓ k x + α • F (ℓ + k) (postNormEpsFlow ε α F ℓ k x)‖ ^ 2 +
            (d : ℝ) * ε) →
      (∀ k < n, ‖DF (ℓ + k) (postNormEpsFlow ε α F ℓ k x)‖ ≤ L_F) →
      let q := (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)
      ‖postNormEpsJac ε α F DF ℓ n x‖ ≤ q ^ n ∧
      ‖ContinuousLinearMap.adjoint (postNormEpsJac ε α F DF ℓ n x)‖ ≤ q ^ n

theorem postNormEps_param_grad_vanishing {d : ℕ} {ε α b L_F : ℝ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hLF : 0 ≤ L_F)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hDF : ∀ k x, HasFDerivAt (F k) (DF k x) x)
    (x₀ gL : EuclideanSpace ℝ (Fin d)) (ℓ L : ℕ) (hℓL : ℓ < L)
    (Bℓ : P → EuclideanSpace ℝ (Fin d)) (DBℓ : P →L[ℝ] EuclideanSpace ℝ (Fin d)) (θ₀ : P)
    (hB : HasFDerivAt Bℓ DBℓ θ₀)
    (hB_eq : Bℓ θ₀ = F ℓ (postNormEpsState ε α F x₀ ℓ))
    (hden : ∀ k, ℓ ≤ k → k < L →
      (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
        ‖postNormEpsState ε α F x₀ k + α • F k (postNormEpsState ε α F x₀ k)‖ ^ 2 + (d : ℝ) * ε)
    (hlip : ∀ k, ℓ < k → k < L → ‖DF k (postNormEpsState ε α F x₀ k)‖ ≤ L_F) :
    let xℓ := postNormEpsState ε α F x₀ ℓ
    let obj : P → ℝ := fun θ =>
      inner ℝ gL (postNormEpsFlow ε α F (ℓ + 1) (L - 1 - ℓ) (rmsNormEps ε (xℓ + α • Bℓ θ)))
    let gradCLM := (innerSL ℝ gL).comp
      ((postNormEpsJac ε α F DF (ℓ + 1) (L - 1 - ℓ) (postNormEpsState ε α F x₀ (ℓ + 1))).comp
        ((rmsNormEpsDerivCLM ε (xℓ + α • F ℓ xℓ)).comp (α • DBℓ)))
    let q := (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)
    HasFDerivAt obj gradCLM θ₀ ∧
    ‖gradCLM‖ ≤ q ^ (L - 1 - ℓ) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) * ‖DBℓ‖ * ‖gL‖

theorem preNormEps_forward_growth_and_damping {d : ℕ} {ε α b B : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hb : 0 ≤ b) (_hB : 0 ≤ B)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ((∀ k, ‖F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))‖ ≤ B * Real.sqrt (d : ℝ)) →
      ∀ ℓ : ℕ, ‖preNormEpsState ε α F x₀ ℓ‖ ≤ ‖x₀‖ + (ℓ : ℝ) * α * B * Real.sqrt (d : ℝ)) ∧
    ((∀ k, inner ℝ (preNormEpsState ε α F x₀ k)
        (F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))) = 0) →
      (∀ k, b * Real.sqrt (d : ℝ) ≤ ‖F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))‖ ∧
        ‖F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))‖ ≤ B * Real.sqrt (d : ℝ)) →
      ∀ ℓ : ℕ,
        ‖x₀‖ ^ 2 + (ℓ : ℝ) * α ^ 2 * b ^ 2 * (d : ℝ) ≤ ‖preNormEpsState ε α F x₀ ℓ‖ ^ 2 ∧
        ‖preNormEpsState ε α F x₀ ℓ‖ ^ 2 ≤ ‖x₀‖ ^ 2 + (ℓ : ℝ) * α ^ 2 * B ^ 2 * (d : ℝ) ∧
        ‖rmsNormEpsDerivCLM ε (preNormEpsState ε α F x₀ ℓ)‖ ≤
          1 / Real.sqrt (‖x₀‖ ^ 2 / (d : ℝ) + (ℓ : ℝ) * α ^ 2 * b ^ 2 + ε))

theorem hasFDerivAt_preNormEpsState {d : ℕ} {ε α : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hDF : ∀ k z, HasFDerivAt (F k) (DF k z) z) :
    ∀ (n ℓ : ℕ) (h : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (preNormEpsFlow ε α F ℓ n) (preNormEpsJac ε α F DF ℓ n h) h

theorem preNormEps_jacobian_two_sided_bounds {d : ℕ} {ε α : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hα : 0 ≤ α)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (γ : ℕ → ℝ) :
    ∀ (n ℓ : ℕ) (h : EuclideanSpace ℝ (Fin d)),
      (∀ k < n, 0 ≤ γ (ℓ + k) ∧ γ (ℓ + k) ≤ 1) →
      (∀ k < n,
        α * ‖DF (ℓ + k) (rmsNormEps ε (preNormEpsFlow ε α F ℓ k h))‖ *
          (Real.sqrt (d : ℝ) /
            Real.sqrt (‖preNormEpsFlow ε α F ℓ k h‖ ^ 2 + (d : ℝ) * ε)) ≤ γ (ℓ + k)) →
      let J := preNormEpsJac ε α F DF ℓ n h
      (∀ v : EuclideanSpace ℝ (Fin d),
        (∏ k ∈ Finset.range n, (1 - γ (ℓ + k))) * ‖v‖ ≤ ‖J v‖ ∧
        ‖J v‖ ≤ (∏ k ∈ Finset.range n, (1 + γ (ℓ + k))) * ‖v‖) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        (∏ k ∈ Finset.range n, (1 - γ (ℓ + k))) * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint J v‖ ∧
        ‖ContinuousLinearMap.adjoint J v‖ ≤ (∏ k ∈ Finset.range n, (1 + γ (ℓ + k))) * ‖v‖)

theorem preNormEps_inv_depth_uniform_conditioning {d L : ℕ} {ε c₀ L_F : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hc₀ : 0 < c₀) (hLF : 0 ≤ L_F)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hγ_lt : L_F / Real.sqrt (c₀ + ε) < 1)
    (hnorm_lo : ∀ k < L, c₀ * (d : ℝ) ≤ ‖preNormEpsState ε (1 / (L : ℝ)) F x₀ k‖ ^ 2)
    (hlip : ∀ k < L, ‖DF k (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ k))‖ ≤ L_F) :
    let γ := L_F / Real.sqrt (c₀ + ε)
    ∀ ℓ ≤ L,
      let J := preNormEpsJac ε (1 / (L : ℝ)) F DF ℓ (L - ℓ) (preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ)
      (∀ v : EuclideanSpace ℝ (Fin d), (1 - γ) * ‖v‖ ≤ ‖J v‖ ∧ ‖J v‖ ≤ Real.exp γ * ‖v‖) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        (1 - γ) * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint J v‖ ∧
        ‖ContinuousLinearMap.adjoint J v‖ ≤ Real.exp γ * ‖v‖)

theorem preNormEps_unscaled_skew_damping {ε : ℝ} (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (hx₀ : ‖x₀‖ ^ 2 = 2) :
    ∀ ℓ : ℕ,
      1 + (ℓ : ℝ) / (1 + ε) ≤ ‖preNormEpsState ε 1 (fun _ => skew2) x₀ ℓ‖ ^ 2 / 2 ∧
      ‖rmsNormEpsDerivCLM ε (preNormEpsState ε 1 (fun _ => skew2) x₀ ℓ)‖ ≤
        1 / Real.sqrt (1 + (ℓ : ℝ) / (1 + ε) + ε)

theorem tanhShift_post_vs_pre_dichotomy :
    let F : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ z => WithLp.toLp 2 ![1, 1] + (1 / 8 : ℝ) • tanhVec2 z
    let DF : ℕ → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))

theorem a39_pre_post_rmsnorm_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let F0 : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ => 0
    let Ftanh : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ z => WithLp.toLp 2 ![1, 1] + (1 / 8 : ℝ) • tanhVec2 z
    let DFtanh : ℕ → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))

```

### `A40` — A40 (`A-5` | `A07 × A37`): — Coupled Task + Load-Balancing MoE Joint Training Trajectories, — Exact `λ_crit` Phase Transition, KL Lyapunov & Starved-Expert Extinction
*File*: `TheoryLab/NNSubRiemannian/A40CoupledMoEJointTraining.lean` (2288 lines | 12 theorems, 3 lemmas, 4 defs)

```lean
theorem hasDerivAt_moeJointPotential {E : ℕ} (hE : 0 < E) (lam : ℝ)
    (r s : Fin E → ℝ) (e : Fin E) :
    let p := moeRouter s
    let rBar := ∑ k : Fin E, p k * r k
    let pBar := ∑ k : Fin E, p k * p k
    HasDerivAt
      (fun t : ℝ => moeJointPotential lam r (moeRouter (Function.update s e (s e + t))))
      (-(p e * (r e - rBar)) + lam * (E : ℝ) * p e * (p e - pBar)) 0

theorem moeJointPotential_strong_convex_diff {E : ℕ} (lam : ℝ) (r p q : Fin E → ℝ) :
    moeJointPotential lam r p - moeJointPotential lam r q =
      (∑ e : Fin E, (p e - q e) * (lam * (E : ℝ) * q e - r e)) +
        (lam * (E : ℝ) / 2) * ∑ e : Fin E, (p e - q e) ^ 2

theorem moeJointPotential_interior_minimizer {E : ℕ} (hE : 0 < E) {lam : ℝ}
    (r : Fin E → ℝ)
    (hlam : ∀ e : Fin E, (E : ℝ)⁻¹ * (∑ k : Fin E, r k) - r e < lam) :
    let rMean := (E : ℝ)⁻¹ * ∑ k : Fin E, r k
    let rVar := (E : ℝ)⁻¹ * ∑ k : Fin E, (r k - rMean) ^ 2
    let pStar : Fin E → ℝ := fun e => (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))
    (∀ e, 0 < pStar e) ∧
    (∑ e : Fin E, pStar e = 1) ∧
    (∀ p : Fin E → ℝ, (∑ e : Fin E, p e = 1) →
      moeJointPotential lam r p - moeJointPotential lam r pStar =
        (lam * (E : ℝ) / 2) * ∑ e : Fin E, (p e - pStar e) ^ 2) ∧
    (moeAuxLoss pStar pStar = 1 + rVar / lam ^ 2) ∧
    (moeTaskLoss r pStar = -rMean - rVar / lam)

theorem moeJointPotential_collapse_minimizer {E : ℕ} {lam Δ : ℝ}
    (hlam : 0 ≤ lam) (r : Fin E → ℝ) (e₀ : Fin E)
    (hΔ : ∀ e : Fin E, e ≠ e₀ → Δ ≤ r e₀ - r e)
    (p : Fin E → ℝ) (hp_nn : ∀ e, 0 ≤ p e) (hp_sum : ∑ e : Fin E, p e = 1) :
    (Δ - lam * (E : ℝ)) * (1 - p e₀) ≤
      moeJointPotential lam r p - moeJointPotential lam r (Pi.single (M := fun _ => ℝ) e₀ 1)

theorem moeRouterStep_kl_descent {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη0 : 0 < η) (hlam : 0 < lam)
    (r s : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hlam_int : ∀ e : Fin E, (E : ℝ)⁻¹ * (∑ k : Fin E, r k) - r e < lam)
    (hη_lam : η * lam * (E : ℝ) ≤ 1 / 4)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 2) :
    let rMean := (E : ℝ)⁻¹ * ∑ k : Fin E, r k
    let pStar : Fin E → ℝ := fun e => (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))
    let p := moeRouter s
    let s' := moeRouterStep η lam r s
    let u : Fin E → ℝ := fun k => p k - pStar k
    let uBar := ∑ k : Fin E, p k * u k
    klDiv pStar (moeRouter s') - klDiv pStar p ≤
      -(η * lam * (E : ℝ) / 2) * ∑ k : Fin E, p k * (u k - uBar) ^ 2

theorem moe_coupled_aux_noncollapse_and_convergence {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη0 : 0 < η) (hlam : 0 < lam)
    (r s₀ : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hlam_int : ∀ e : Fin E, (E : ℝ)⁻¹ * (∑ k : Fin E, r k) - r e < lam)
    (hη_lam : η * lam * (E : ℝ) ≤ 1 / 4)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 2) :
    let traj : ℕ → Fin E → ℝ := fun t => (moeRouterStep η lam r)^[t] s₀
    let rMean := (E : ℝ)⁻¹ * ∑ k : Fin E, r k
    let pStar : Fin E → ℝ := fun e => (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))
    ∃ c₀ : ℝ, 0 < c₀ ∧ 0 < η * lam * (E : ℝ) * c₀ ^ 2 / 2 ∧ η * lam * (E : ℝ) * c₀ ^ 2 / 2 < 1 ∧
      (∀ t e, c₀ ≤ moeRouter (traj t) e) ∧
      (∀ t, klDiv pStar (moeRouter (traj t)) ≤
        (1 - η * lam * (E : ℝ) * c₀ ^ 2 / 2) ^ t * klDiv pStar (moeRouter s₀)) ∧
      (∀ t, ∑ e : Fin E, (moeRouter (traj t) e - pStar e) ^ 2 ≤
        2 * (1 - η * lam * (E : ℝ) * c₀ ^ 2 / 2) ^ t * klDiv pStar (moeRouter s₀))

theorem moe_coupled_subcritical_collapse {E : ℕ} (hE : 2 ≤ E) {η lam R Δ : ℝ}
    (hη0 : 0 < η) (hlam : 0 ≤ lam)
    (r s₀ : Fin E → ℝ) (e₀ : Fin E)
    (hr : ∀ i j, r i - r j ≤ R)
    (hΔ : ∀ e : Fin E, e ≠ e₀ → Δ ≤ r e₀ - r e)
    (hsub : lam * (E : ℝ) < Δ)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 4)
    (hbasin : (lam * (E : ℝ) + R) * (1 - moeRouter s₀ e₀) ≤ Δ - lam * (E : ℝ)) :
    let traj : ℕ → Fin E → ℝ := fun t => (moeRouterStep η lam r)^[t] s₀
    let a : ℕ → ℝ := fun t => -Real.log (moeRouter (traj t) e₀)
    let c := (η / 2) * (Δ - lam * (E : ℝ)) * (moeRouter s₀ e₀) ^ 3
    0 < c ∧
    (∀ t, moeRouter s₀ e₀ ≤ moeRouter (traj t) e₀) ∧
    (∀ t, a t ≤ a 0 / (1 + c * a 0 * (t : ℝ))) ∧
    Tendsto (fun t => moeRouter (traj t) e₀) atTop (nhds 1) ∧
    Tendsto (fun t => moeAuxLoss (moeRouter (traj t)) (moeRouter (traj t))) atTop (nhds (E : ℝ))

theorem hasDerivAt_moeJointLoss_w_and_s {E d : ℕ} (hE : 0 < E) (lam lamW : ℝ)
    (y : Fin E → Fin d → ℝ) (s : Fin E → ℝ) (w : Fin E → Fin d → ℝ)
    (e : Fin E) (i : Fin d) :
    let p := moeRouter s
    let r : Fin E → ℝ := fun k => -(1 / 2 : ℝ) * ∑ j : Fin d, (w k j - y k j) ^ 2
    let rBar := ∑ k : Fin E, p k * r k
    let pBar := ∑ k : Fin E, p k * p k
    HasDerivAt
      (fun t : ℝ => moeJointLoss lam lamW y s
        (Function.update w e (Function.update (w e) i (w e i + t))))
      (p e * (w e i - y e i) + lamW * w e i) 0 ∧
    HasDerivAt
      (fun t : ℝ => moeJointLoss lam lamW y (Function.update s e (s e + t)) w)
      (-(p e * (r e - rBar)) + lam * (E : ℝ) * p e * (p e - pBar)) 0

theorem moe_joint_no_aux_collapse_and_extinction {E d : ℕ} (hE : 2 ≤ E)
    {ηs ηw lamW M : ℝ}
    (hηs : 0 < ηs) (hηw : 0 < ηw) (hlamW0 : 0 < lamW) (hlamW1 : lamW ≤ 1 / 6) (hM : 0 < M)
    (y : Fin E → Fin d → ℝ) (hy : ∀ e, ∑ i : Fin d, y e i ^ 2 = M)
    (s₀ : Fin E → ℝ) (e₀ : Fin E)
    (hsym : ∀ e₁ e₂, e₁ ≠ e₀ → e₂ ≠ e₀ → s₀ e₁ = s₀ e₂)
    (hp₀ : 1 - lamW / 2 ≤ moeRouter s₀ e₀)
    (hηw_step : ηw * (1 + lamW) ≤ 1)
    (hηs_step : ηs * (M / 2) ≤ 1 / 4) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw 0 lamW y)^[t] (s₀, fun _ _ => 0)
    let p : ℕ → Fin E → ℝ := fun t => moeRouter (traj t).1
    (∀ t, p t e₀ ≤ p (t + 1) e₀) ∧
    (∃ T₀ : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ k : ℕ, -Real.log (p (T₀ + k) e₀) ≤
        (-Real.log (p T₀ e₀)) / (1 + c * (-Real.log (p T₀ e₀)) * (k : ℝ))) ∧
    Tendsto (fun t => p t e₀) atTop (nhds 1) ∧
    Tendsto (fun t => moeAuxLoss (p t) (p t)) atTop (nhds (E : ℝ)) ∧
    Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e₀ i - (1 + lamW)⁻¹ * y e₀ i) ^ 2) atTop (nhds 0) ∧
    (∀ e ≠ e₀, Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e i) ^ 2) atTop (nhds 0))

theorem moe_joint_aux_noncollapse {E d : ℕ} (hE : 0 < E)
    {ηs ηw lam lamW B : ℝ}
    (hηs : 0 < ηs) (hηw : 0 < ηw) (hlam : 0 < lam) (hlamW : 0 ≤ lamW) (hB : 0 < B)
    (y : Fin E → Fin d → ℝ) (hy : ∀ e, ∑ i : Fin d, y e i ^ 2 ≤ B ^ 2)
    (s₀ : Fin E → ℝ)
    (hkl₀ : klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (moeRouter s₀) ≤ 1 / (2 * (E : ℝ)))
    (hlam_bd : 200 * (E : ℝ) * (B ^ 2 / 2) ^ 2 ≤ lam ^ 2)
    (hηw_step : ηw * (1 + lamW) ≤ 1)
    (hηs_lam : ηs * lam * (E : ℝ) ≤ 1 / 16)
    (hηs_G : ηs * (lam * (E : ℝ) + B ^ 2 / 2) ≤ 1 / 2) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw lam lamW y)^[t] (s₀, fun _ _ => 0)
    let p : ℕ → Fin E → ℝ := fun t => moeRouter (traj t).1
    let c₀ := 1 / (5 * (E : ℝ))
    let α : ℕ → Fin E → ℝ :=
      Nat.rec (fun _ => 0) (fun t prev e => (1 - ηw * (p t e + lamW)) * prev e + ηw * p t e)
    (∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤ B ^ 2) ∧
    (∀ t, klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (p t) ≤ 1 / (2 * (E : ℝ))) ∧
    (∀ t e, c₀ ≤ p t e) ∧
    (∀ t e, (c₀ / (c₀ + lamW)) * (1 - (1 - ηw * (c₀ + lamW)) ^ t) ≤ α t e)

theorem moe_joint_aux_zero_wd_convergence {E d : ℕ} (hE : 0 < E)
    {ηs ηw lam B : ℝ}
    (hηs : 0 < ηs) (hηw : 0 < ηw) (hlam : 0 < lam) (hB : 0 < B)
    (y : Fin E → Fin d → ℝ) (s₀ : Fin E → ℝ) (w₀ : Fin E → Fin d → ℝ)
    (hw₀ : ∀ e, ∑ i : Fin d, (w₀ e i - y e i) ^ 2 ≤ B ^ 2)
    (hkl₀ : klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (moeRouter s₀) ≤ 1 / (2 * (E : ℝ)))
    (hlam_bd : 200 * (E : ℝ) * (B ^ 2 / 2) ^ 2 ≤ lam ^ 2)
    (hηw_step : ηw ≤ 1)
    (hηs_lam : ηs * lam * (E : ℝ) ≤ 1 / 16)
    (hηs_G : ηs * (lam * (E : ℝ) + B ^ 2 / 2) ≤ 1 / 2) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw lam 0 y)^[t] (s₀, w₀)
    let p : ℕ → Fin E → ℝ := fun t => moeRouter (traj t).1
    let c₀ := 1 / (5 * (E : ℝ))
    (∀ t e, c₀ ≤ p t e) ∧
    (∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤
      (1 - ηw * c₀) ^ (2 * t) * ∑ i : Fin d, (w₀ e i - y e i) ^ 2) ∧
    (∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧
      ∀ t, klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (p t) ≤ C * γ ^ t) ∧
    (∀ e, Tendsto (fun t => p t e) atTop (nhds (E : ℝ)⁻¹)) ∧
    Tendsto (fun t => moeAuxLoss (p t) (p t)) atTop (nhds 1)

theorem a40_coupled_moe_witness :
    let r : Fin 2 → ℝ := ![1, 0]
    let sSub : Fin 2 → ℝ := ![Real.log 4, 0]
    let yExt : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
    let sExt : Fin 2 → ℝ := ![Real.log 11, 0]
    let yAux : Fin 2 → Fin 1 → ℝ := fun _ _ => 1 / 4
    let sAux : Fin 2 → ℝ := ![Real.log 2, 0]
    (Tendsto (fun t => moeAuxLoss (moeRouter ((moeRouterStep (1 / 10) (1 / 4) r)^[t] sSub))
        (moeRouter ((moeRouterStep (1 / 10) (1 / 4) r)^[t] sSub))) atTop (nhds 2)) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t e, c₁ ≤ moeRouter ((moeRouterStep (1 / 12) 1 r)^[t] 0) e) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ t e, c₂ ≤ moeRouter ((moeRouterStep (1 / 20) 2 r)^[t] 0) e) ∧
    (Tendsto (fun t => ∑ i : Fin 1, (((moeJointStep (1 / 2) (1 / 2) 0 (1 / 6) yExt)^[t]
        (sExt, fun _ _ => 0)).2 1 i) ^ 2) atTop (nhds 0)) ∧
    (∀ t e, (1 / 10 : ℝ) ≤ moeRouter ((moeJointStep (1 / 32) (1 / 2) 1 (1 / 6) yAux)^[t]
        (sAux, fun _ _ => 0)).1 e) ∧
    (Tendsto (fun t => moeAuxLoss
        (moeRouter ((moeJointStep (1 / 32) (1 / 2) 1 0 yAux)^[t] (sAux, fun _ _ => 0)).1)
        (moeRouter ((moeJointStep (1 / 32) (1 / 2) 1 0 yAux)^[t] (sAux, fun _ _ => 0)).1))
      atTop (nhds 1))

```

### `A41` — A41 (`A-3` | `A39 × M31`): — Trained Zero-Bias `tanh` + Real `RMSNorm_ε` Pre-Norm vs. Post-Norm Finite-Step GD Trajectories
*File*: `TheoryLab/NNSubRiemannian/A41TrainedTanhPrePostNormGD.lean` (2053 lines | 10 theorems, 22 lemmas, 16 defs)

```lean
theorem hasFDerivAt_tanhVec {d : ℕ} (z : Euc d) :
    HasFDerivAt tanhVec (tanhVecDeriv z) z

theorem tanhVecDeriv_opNorm_le_one {d : ℕ} (z : Euc d) :
    ‖tanhVecDeriv z‖ ≤ 1

theorem matCLM_opNorm_le_frobNorm {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    ‖matCLM W‖ ≤ frobNorm W

theorem norm_rmsNormEps_sub_le_two {d : ℕ} {ε c₀ : ℝ} (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 < c₀)
    {h h' : Euc d} (hh : c₀ * (d : ℝ) ≤ ‖h‖ ^ 2) (hh' : c₀ * (d : ℝ) ≤ ‖h'‖ ^ 2) :
    ‖rmsNormEps ε h' - rmsNormEps ε h‖ ≤ (2 / Real.sqrt (c₀ + ε)) * ‖h' - h‖

theorem norm_rmsNormEps_taylor_rem_le {d : ℕ} {ε c₀ : ℝ} (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 < c₀)
    {h h' : Euc d} (hh : c₀ * (d : ℝ) ≤ ‖h‖ ^ 2) (hh' : c₀ * (d : ℝ) ≤ ‖h'‖ ^ 2) :
    ‖rmsNormEps ε h' - rmsNormEps ε h - rmsNormEpsDerivCLM ε h (h' - h)‖ ≤
      (3 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖h' - h‖ ^ 2

theorem postNorm_tanh_gd_early_layer_freezing {d L T : ℕ} {ε α b L_F η : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hLF : 0 ≤ L_F) (hη : 0 ≤ η)
    (x₀ yStar : Euc d) (W₀ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hden : ∀ t < T, ∀ k < L,
      let Wt := postNormTanhGD ε α η x₀ yStar W₀ t
      let F := fun j => if hj : j < L then tanhBlock (Wt ⟨j, hj⟩) else fun _ => 0
      (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
        ‖postNormEpsState ε α F x₀ k + α • F k (postNormEpsState ε α F x₀ k)‖ ^ 2 + (d : ℝ) * ε)
    (hlip : ∀ t < T, ∀ k (hk : k < L),
      let Wt := postNormTanhGD ε α η x₀ yStar W₀ t
      let F := fun j => if hj : j < L then tanhBlock (Wt ⟨j, hj⟩) else fun _ => 0
      ‖tanhBlockDeriv (Wt ⟨k, hk⟩) (postNormEpsState ε α F x₀ k)‖ ≤ L_F) :
    let q := (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)
    ∀ ℓ : Fin L,
      (∀ t < T,
        frobNorm (postNormTanhGrad ε α x₀ yStar (postNormTanhGD ε α η x₀ yStar W₀ t) ℓ) ≤
          q ^ (L - 1 - ℓ.val) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) * Real.sqrt (d : ℝ) *
            (Real.sqrt (d : ℝ) + ‖yStar‖)) ∧
      frobNorm (postNormTanhGD ε α η x₀ yStar W₀ T ℓ - W₀ ℓ) ≤
        η * (T : ℝ) * q ^ (L - 1 - ℓ.val) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) *
          Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + ‖yStar‖)

theorem postNorm_tanh_saturated_ball_freezing {L : ℕ}
    (W : Fin L → Matrix (Fin 2) (Fin 2) ℝ)
    (hball : ∀ ℓ : Fin L, frobNorm (W ℓ - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2) :
    let x₀ : Euc 2 := WithLp.toLp 2 ![1, 1]
    let F := fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0
    (∀ ℓ ≤ L, ∀ i : Fin 2,
      (4 : ℝ) / 5 ≤ postNormEpsState (1 / 4) 1 F x₀ ℓ i ∧
      postNormEpsState (1 / 4) 1 F x₀ ℓ i ≤ (6 : ℝ) / 5) ∧
    (∀ k (hk : k < L),
      (1 + (133 / 10 : ℝ) ^ 2) * 2 ≤
        ‖postNormEpsState (1 / 4) 1 F x₀ k + F k (postNormEpsState (1 / 4) 1 F x₀ k)‖ ^ 2 + 2 * (1 / 4) ∧
      ‖tanhBlockDeriv (W ⟨k, hk⟩) (postNormEpsState (1 / 4) 1 F x₀ k)‖ ≤ (1158 : ℝ) / 100) ∧
    (1 + (1158 : ℝ) / 100) / Real.sqrt (1 + (133 / 10 : ℝ) ^ 2) ≤ (19 : ℝ) / 20

theorem preNorm_tanh_ball_conditioning_and_balance {d L : ℕ} {ε R : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hR_pos : 0 < R) (hR_lt : R < 1)
    (hγ_lt : R / Real.sqrt ((1 - R) ^ 2 + ε) < 1)
    (x₀ yStar : Euc d) (hx₀_lo : Real.sqrt (d : ℝ) ≤ ‖x₀‖)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R) :
    let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
    let mv := Real.sqrt ((1 - R) ^ 2 / ((1 - R) ^ 2 + ε)) / Real.cosh (Real.sqrt (d : ℝ))
    let F := fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0
    let DF := fun k z => if hk : k < L then tanhBlockDeriv (W ⟨k, hk⟩) z else 0
    (∀ ℓ ≤ L, (1 - R) * Real.sqrt (d : ℝ) ≤ ‖preNormTanhState ε x₀ W ℓ‖) ∧
    (∀ ℓ ≤ L,
      let J := preNormEpsJac ε (1 / (L : ℝ)) F DF ℓ (L - ℓ) (preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ)
      (∀ v : Euc d, (1 - γ) * ‖v‖ ≤ ‖J v‖ ∧ ‖J v‖ ≤ Real.exp γ * ‖v‖) ∧
      (∀ v : Euc d,
        (1 - γ) * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint J v‖ ∧
        ‖ContinuousLinearMap.adjoint J v‖ ≤ Real.exp γ * ‖v‖)) ∧
    (∀ ℓ : Fin L,
      ((1 - γ) * mv * Real.sqrt (d : ℝ) / (L : ℝ)) * ‖preNormTanhState ε x₀ W L - yStar‖ ≤
        frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ∧
      frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ≤
        (Real.exp γ * Real.sqrt (d : ℝ) / (L : ℝ)) * ‖preNormTanhState ε x₀ W L - yStar‖) ∧
    (2 * ((1 - γ) * mv) ^ 2 * (d : ℝ) / (L : ℝ)) * preNormTanhLoss ε x₀ yStar W ≤
      ∑ ℓ : Fin L, frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ^ 2

theorem preNorm_tanh_global_gd_convergence {d L : ℕ} {ε R η₀ : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hR_pos : 0 < R) (hR_lt : R < 1)
    (hγ_lt : R / Real.sqrt ((1 - R) ^ 2 + ε) < 1)
    (x₀ yStar : Euc d) (hx₀_lo : Real.sqrt (d : ℝ) ≤ ‖x₀‖)
    (hη₀_pos : 0 < η₀)
    (hη₀_le :
      let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
      let c₀ := (1 - R) ^ 2
      let mv := Real.sqrt (c₀ / (c₀ + ε)) / Real.cosh (Real.sqrt (d : ℝ))
      let μ₀ := ((1 - γ) * mv) ^ 2 * (d : ℝ)
      let Lφ := 2 / Real.sqrt (c₀ + ε)
      let Kφ := 4 / (c₀ + ε) + 3 / ((c₀ + ε) * Real.sqrt (d : ℝ))
      let K1 := Lφ * Real.exp (2 * γ) * Real.sqrt (d : ℝ) + R * Kφ * Real.exp (4 * γ) * (d : ℝ)
      let Cs := Real.exp γ * Real.sqrt (d : ℝ)
      let Cpos := (Real.exp (2 * γ) * Real.sqrt (d : ℝ) + Real.exp γ * K1) ^ 2 * Cs ^ 2 +
        2 * Real.exp γ * K1 * Cs ^ 2
      η₀ * Cs ≤ 1 ∧ η₀ ≤ μ₀ / Cpos ∧ η₀ * μ₀ ≤ 1)
    (hr₀_le :
      let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
      let c₀ := (1 - R) ^ 2
      let mv := Real.sqrt (c₀ / (c₀ + ε)) / Real.cosh (Real.sqrt (d : ℝ))
      let μ₀ := ((1 - γ) * mv) ^ 2 * (d : ℝ)
      let Cs := Real.exp γ * Real.sqrt (d : ℝ)
      ‖x₀ - yStar‖ ≤ 1 ∧ (2 * Cs / μ₀) * ‖x₀ - yStar‖ ≤ R) :
    let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
    let c₀ := (1 - R) ^ 2
    let mv := Real.sqrt (c₀ / (c₀ + ε)) / Real.cosh (Real.sqrt (d : ℝ))
    let μ₀ := ((1 - γ) * mv) ^ 2 * (d : ℝ)
    let Wt := preNormTanhGD ε (η₀ * (L : ℝ)) x₀ yStar (fun _ => 0)
    ∀ t : ℕ,
      (∀ ℓ : Fin L, frobNorm (Wt t ℓ) ≤ R) ∧
      (∀ ℓ : Fin L,
        frobNorm (Wt t ℓ) ≤
          (2 * Real.exp γ * Real.sqrt (d : ℝ) / μ₀) * ‖x₀ - yStar‖) ∧
      preNormTanhLoss ε x₀ yStar (Wt t) ≤
        (1 - η₀ * μ₀) ^ t * preNormTanhLoss ε x₀ yStar (fun _ : Fin L => 0)

theorem a41_trained_tanh_pre_post_witness :
    let x₀ : Euc 2 := WithLp.toLp 2 ![1, 1]
    (∀ (L T : ℕ) (η : ℝ) (yStar : Euc 2) (W₀ : Fin L → Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ η →
      (∀ t < T, ∀ ℓ : Fin L,
        frobNorm (postNormTanhGD (1 / 4) 1 η x₀ yStar W₀ t ℓ -
          (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2) →
      ∀ ℓ : Fin L,
        frobNorm (postNormTanhGD (1 / 4) 1 η x₀ yStar W₀ T ℓ - W₀ ℓ) ≤
          η * (T : ℝ) * ((19 : ℝ) / 20) ^ (L - 1 - ℓ.val) *
            (1 / Real.sqrt (1 + (133 / 10 : ℝ) ^ 2)) * Real.sqrt 2 * (Real.sqrt 2 + ‖yStar‖)) ∧
    ((2 / 5 : ℝ) / Real.sqrt ((1 - (2 / 5 : ℝ)) ^ 2 + 1 / 4) < 4 / 7) ∧
    (∀ (L : ℕ), 0 < L →
      ∃ (η₀ r₀ : ℝ), 0 < η₀ ∧ 0 < r₀ ∧
        ∀ yStar : Euc 2, ‖x₀ - yStar‖ ≤ r₀ →
          let γ := (2 / 5 : ℝ) / Real.sqrt ((1 - (2 / 5 : ℝ)) ^ 2 + 1 / 4)
          let c₀ := (1 - (2 / 5 : ℝ)) ^ 2
          let mv := Real.sqrt (c₀ / (c₀ + 1 / 4)) / Real.cosh (Real.sqrt 2)
          let μ₀ := ((1 - γ) * mv) ^ 2 * 2
          let Wt := preNormTanhGD (1 / 4) (η₀ * (L : ℝ)) x₀ yStar (fun _ => 0)
          ∀ t : ℕ,
            (∀ ℓ : Fin L, frobNorm (Wt t ℓ) ≤ 2 / 5) ∧
            preNormTanhLoss (1 / 4) x₀ yStar (Wt t) ≤
              (1 - η₀ * μ₀) ^ t * preNormTanhLoss (1 / 4) x₀ yStar (fun _ : Fin L => 0))

```

## === Pillar `O` (42 modules) ===

### `O01` — O01 (Pillar 3.1): Heavy-Ball Momentum & Stateful EMA AdamW Equilibrium Dynamics
*File*: `TheoryLab/NNSubRiemannian/O01MomentumAndAdamW.lean` (526 lines | 9 theorems, 1 lemmas, 3 defs)

```lean
theorem heavyBall_imbalance_second_order_ode
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ V₁ : ℝ → Matrix r d_in ℝ) (W₂ V₂ : ℝ → Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ) (m γ lam t : ℝ) (hm : m ≠ 0)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (V₁ t i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (V₂ t i j) t)
    (hV₁ : ∀ i j, HasDerivAt (fun τ => V₁ τ i j)
      ((horizStep1 (W₂ t) U i j - γ * V₁ t i j - lam * W₁ t i j) / m) t)
    (hV₂ : ∀ i j, HasDerivAt (fun τ => V₂ τ i j)
      ((horizStep2 (W₁ t) U i j - γ * V₂ t i j - lam * W₂ t i j) / m) t)
    (i j : r) :
    HasDerivAt (fun τ => imbalance (W₁ τ) (W₂ τ) i j) (imbalanceVel (W₁ t) (V₁ t) (W₂ t) (V₂ t) i j) t ∧
    HasDerivAt (fun τ => m * imbalanceVel (W₁ τ) (V₁ τ) (W₂ τ) (V₂ τ) i j)
      (-γ * imbalanceVel (W₁ t) (V₁ t) (W₂ t) (V₂ t) i j -
        2 * lam * imbalance (W₁ t) (W₂ t) i j +
        2 * m * imbalance (V₁ t) (V₂ t) i j) t

theorem heavyBall_noether_angular_momentum_ode
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ V₁ : ℝ → Matrix r d_in ℝ) (W₂ V₂ : ℝ → Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ) (m γ lam t : ℝ) (hm : m ≠ 0)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (V₁ t i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (V₂ t i j) t)
    (hV₁ : ∀ i j, HasDerivAt (fun τ => V₁ τ i j)
      ((horizStep1 (W₂ t) U i j - γ * V₁ t i j - lam * W₁ t i j) / m) t)
    (hV₂ : ∀ i j, HasDerivAt (fun τ => V₂ τ i j)
      ((horizStep2 (W₁ t) U i j - γ * V₂ t i j - lam * W₂ t i j) / m) t)
    (i j : r) :
    HasDerivAt (fun τ => noetherAngMom (W₁ τ) (V₁ τ) (W₂ τ) (V₂ τ) i j)
      (-(γ / m) * noetherAngMom (W₁ t) (V₁ t) (W₂ t) (V₂ t) i j) t

theorem heavyBall_noether_angular_momentum_decay_open
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W₁ V₁ : ℝ → Matrix r d_in ℝ) (W₂ V₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ) (m γ lam : ℝ) (hm : m ≠ 0)
    (hW₁ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (V₁ t i j) t)
    (hW₂ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (V₂ t i j) t)
    (hV₁ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => V₁ τ i j)
      ((horizStep1 (W₂ t) (U t) i j - γ * V₁ t i j - lam * W₁ t i j) / m) t)
    (hV₂ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => V₂ τ i j)
      ((horizStep2 (W₁ t) (U t) i j - γ * V₂ t i j - lam * W₂ t i j) / m) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    noetherAngMom (W₁ t) (V₁ t) (W₂ t) (V₂ t) =
      Real.exp (-(γ / m) * (t - t₀)) • noetherAngMom (W₁ t₀) (V₁ t₀) (W₂ t₀) (V₂ t₀)

theorem heavyBall_rotational_equilibrium_exact
    {η lam β c r : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hβ : β < 1) (hc : 0 < c) (hr : 0 < r) :
    let r_star := (1 - β) ^ (-(1 / 2 : ℝ)) * rotEqRadius η lam c
    let r_next_sq := (1 - η * lam) ^ 2 * r ^ 2 + η ^ 2 * (c / (r ^ 2 * (1 - β) ^ 2))
    (0 < r_star) ∧
    (r_next_sq = r ^ 2 ↔ r = r_star) ∧
    (r < r_star → r ^ 2 < r_next_sq) ∧
    (r_star < r → r_next_sq < r ^ 2)

theorem ema_rotating_tangent_steady_state {β φ s : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let D := 1 - 2 * β * Real.cos φ + β ^ 2
    let m_rad := (1 - β) * β * Real.sin φ / D * s
    let m_tan := (1 - β) * (1 - β * Real.cos φ) / D * s
    0 < D ∧
    (m_rad = β * (Real.cos φ * m_rad + Real.sin φ * m_tan)) ∧
    (m_tan = β * (-Real.sin φ * m_rad + Real.cos φ * m_tan) + (1 - β) * s) ∧
    (m_rad ^ 2 + m_tan ^ 2 = (1 - β) ^ 2 / D * s ^ 2) ∧
    (m_rad ^ 2 + m_tan ^ 2 ≤ s ^ 2)

theorem adamw_const_ema_exact (β x₀ g : ℝ) (n : ℕ) :
    emaIter β x₀ (fun _ => g) n = g + β ^ n * (x₀ - g)

theorem adamw_const_bias_corrected {β₁ β₂ g : ℝ} (hβ₁ : β₁ < 1) (hβ₁0 : 0 ≤ β₁)
    (hβ₂ : β₂ < 1) (hβ₂0 : 0 ≤ β₂) {n : ℕ} (hn : 1 ≤ n) :
    emaIter β₁ 0 (fun _ => g) n / (1 - β₁ ^ n) = g ∧
    emaIter β₂ 0 (fun _ => g ^ 2) n / (1 - β₂ ^ n) = g ^ 2

theorem adamw_alternating_noise_attenuation {β₁ s : ℝ} (hβ₁0 : 0 ≤ β₁)
    (hs : 0 < s) :
    let g : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * s
    let m_amp : ℝ := (1 - β₁) / (1 + β₁) * s
    (∀ n : ℕ, (g n) ^ 2 = s ^ 2) ∧
    (∀ n : ℕ, emaIter β₁ (-m_amp) g n = (-1 : ℝ) ^ (n + 1) * m_amp) ∧
    (m_amp / s = (1 - β₁) / (1 + β₁)) ∧
    (0 < β₁ → m_amp / s < 1)

theorem momentum_adamw_o01_witnesses :
    ((1 - (3 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) = 2) ∧
    (let β : ℝ := 1 / 2
     let D := 1 - 2 * β * Real.cos (Real.pi / 2) + β ^ 2
     (1 - β) ^ 2 / D = 1 / 5 ∧
     (1 - β) * β * Real.sin (Real.pi / 2) / D = 1 / 5) ∧
    ((1 - (9 / 10 : ℝ)) / (1 + (9 / 10 : ℝ)) = 1 / 19)

```

### `O02` — O02 (Pillar 3.2): Non-Euclidean Steepest-Descent Sub-Riemannian Geometry (Muon / Finsler Base)
*File*: `TheoryLab/NNSubRiemannian/O02NonEuclideanFinsler.lean` (327 lines | 7 theorems, 0 lemmas, 4 defs)

```lean
theorem steepest_descent_first_order_rate
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (u : F)
    {pNorm dNorm : E → ℝ} (hpair : IsDualPairing pNorm dNorm)
    {Δ : E} (hΔ : IsSteepestDir pNorm dNorm (horizField Φ u θ) Δ) :
    inner ℝ u (fderiv ℝ Φ θ Δ) = dNorm (horizField Φ u θ) ∧
    ∀ v : E, pNorm v ≤ 1 → inner ℝ u (fderiv ℝ Φ θ v) ≤ inner ℝ u (fderiv ℝ Φ θ Δ)

theorem euclidean_steepest_zero_vertical_leakage
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (u : F)
    {v₀ : E} (hv₀ : v₀ ∈ vertSpace Φ θ) :
    inner ℝ v₀ ((‖horizField Φ u θ‖)⁻¹ • horizField Φ u θ) = 0

theorem euclidean_dual_pairing_exact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsDualPairing (fun v : E => ‖v‖) (fun g : E => ‖g‖) ∧
    ∀ g : E, g ≠ 0 → IsSteepestDir (fun v : E => ‖v‖) (fun g : E => ‖g‖) g (‖g‖⁻¹ • g)

theorem linf_l1_dual_pairing_exact {d : ℕ} :
    IsDualPairing (lInfNorm (d

theorem frobInner_le_trace_of_isPolarDecomp_specLe {n : Type*} [Fintype n] [DecidableEq n]
    {G P S : Matrix n n ℝ} (hpol : IsPolarDecomp G P S) :
    SpecLe P 1 ∧
    frobInner G P = Matrix.trace S ∧
    ∀ V : Matrix n n ℝ, SpecLe V 1 → frobInner G V ≤ frobInner G P

theorem muon_artificial_conditioning_speedup_2x2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
    let nF := Real.sqrt (a ^ 2 + b ^ 2)
    IsPolarDecomp G 1 G ∧
    frobInner G 1 = a + b ∧
    nF < a + b ∧
    ((b / nF) / (a / nF) = b / a) ∧
    (((1 : ℝ) / 1) / ((b / nF) / (a / nF)) = a / b)

theorem finsler_muon_o02_witnesses :
    (let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -4]
     let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 3]
     ‖g‖ = 5 ∧ l1Norm g = 7 ∧ inner ℝ w g = 0 ∧ inner ℝ w (signVec g) = 1) ∧
    (let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![64, 1]
     frobInner G 1 = 65 ∧ Real.sqrt (64 ^ 2 + 1 ^ 2) < 65 ∧
     ((1 : ℝ) / 1) / ((1 / Real.sqrt (64 ^ 2 + 1 ^ 2)) / (64 / Real.sqrt (64 ^ 2 + 1 ^ 2))) = 64)

```

### `O03` — O03 (Pillar 3.3): Large-Step Stability & Edge of Stability (EoS) Self-Stabilization Boundary
*File*: `TheoryLab/NNSubRiemannian/O03EdgeOfStability.lean` (225 lines | 5 theorems, 1 lemmas, 3 defs)

```lean
theorem gd_quadratic_stability_trichotomy {η lam x₀ : ℝ} (hη : 0 < η) (hlam : 0 < lam) :
    (η * lam < 2 → Filter.Tendsto (quadGDIter η lam x₀) Filter.atTop (nhds 0)) ∧
    (η * lam = 2 → ∀ n : ℕ, quadGDIter η lam x₀ n = (-1 : ℝ) ^ n * x₀) ∧
    (2 < η * lam → x₀ ≠ 0 →
      Filter.Tendsto (fun n => |quadGDIter η lam x₀ n|) Filter.atTop Filter.atTop)

theorem bilinear_gd_exact_identities (a b y_star η : ℝ) :
    let r := a * b - y_star
    let a' := a - η * r * b
    let b' := b - η * r * a
    (a' * b' - y_star = r * (1 - η * (a ^ 2 + b ^ 2) + η ^ 2 * a * b * r)) ∧
    ((a' ^ 2 + b' ^ 2) - (a ^ 2 + b ^ 2) = η * r * (η * r * (a ^ 2 + b ^ 2) - 4 * a * b)) ∧
    (a' ^ 2 - b' ^ 2 = (a ^ 2 - b ^ 2) * (1 - η ^ 2 * r ^ 2))

theorem eos_self_stabilization_finite_crossing {η x₀ s₀ : ℝ} (hη : 0 < η) (hx₀ : x₀ ≠ 0) :
    (∀ n : ℕ, (eosIter η x₀ s₀ (n + 1)).2 ≤ (eosIter η x₀ s₀ n).2) ∧
    (∀ n : ℕ, 2 / η ≤ (eosIter η x₀ s₀ n).2 →
      |(eosIter η x₀ s₀ n).1| ≤ |(eosIter η x₀ s₀ (n + 1)).1|) ∧
    (∃ N : ℕ, (eosIter η x₀ s₀ N).2 < 2 / η)

theorem rmsnorm_gd_sharpness_strict_drop
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W g : E} {η c : ℝ}
    (hW : W ≠ 0) (hg : g ≠ 0) (horth : inner ℝ W g = 0) (hη : η ≠ 0) (hc : 0 < c) :
    ‖W‖ ^ 2 < ‖W + η • g‖ ^ 2 ∧
    c / ‖W + η • g‖ ^ 2 < c / ‖W‖ ^ 2

theorem eos_o03_witnesses :
    (∀ n : ℕ, quadGDIter 1 2 1 n = (-1 : ℝ) ^ n) ∧
    (let a0 : ℝ := 9 / 10
     let η : ℝ := 3 / 2
     let r0 := a0 * a0 - 1
     let a1 := a0 - η * r0 * a0
     let r1 := a1 * a1 - 1
     let a2 := a1 - η * r1 * a1
     2 * a2 ^ 2 < 2 * a0 ^ 2) ∧
    ((eosIter 1 1 3 1).2 = 5 / 2 ∧ (eosIter 1 1 3 2).2 = 1 / 2 ∧
     (eosIter 1 1 3 2).2 < 2 / 1)

```

### `O04` — O04 (Pillar 3.4): Newton-Schulz Polynomial Polar Orthogonalization (Real-World Muon Geometry)
*File*: `TheoryLab/NNSubRiemannian/O04NewtonSchulzMuon.lean` (985 lines | 11 theorems, 15 lemmas, 6 defs)

```lean
theorem nsMatPoly_orthogonal_equivariance {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (a b c : ℝ) (X : Matrix m n ℝ) (U : Matrix m m ℝ) (V : Matrix n n ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    nsMatPoly a b c (U * X * Vᵀ) = U * nsMatPoly a b c X * Vᵀ

theorem nsIter_rectangular_svd_action {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (a b c : ℝ) (k : ℕ) (Q : Matrix m n ℝ) (V : Matrix n n ℝ) (σ : n → ℝ)
    (hQ : Qᵀ * Q = 1) (hV : Vᵀ * V = 1) :
    nsIter a b c k (Q * Matrix.diagonal σ * Vᵀ) =
      Q * Matrix.diagonal (fun i => (nsScalar a b c)^[k] (σ i)) * Vᵀ

theorem nsIter_polar_metrics {n : Type*} [Fintype n] [DecidableEq n]
    {G P S : Matrix n n ℝ} (hpol : IsPolarDecomp G P S) :
    ∃ (U : Matrix n n ℝ) (σ : n → ℝ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ i, 0 < σ i) ∧
      S = U * Matrix.diagonal σ * Uᵀ ∧
      ∀ (a b c : ℝ) (k : ℕ),
        let Xk := nsIter a b c k G
        Xk = P * U * Matrix.diagonal (fun i => (nsScalar a b c)^[k] (σ i)) * Uᵀ ∧
        frobInner G Xk = ∑ i : n, σ i * (nsScalar a b c)^[k] (σ i) ∧
        frobInner G P - frobInner G Xk =
          ∑ i : n, σ i * (1 - (nsScalar a b c)^[k] (σ i)) ∧
        frobInner (Xk - P) (Xk - P) =
          ∑ i : n, ((nsScalar a b c)^[k] (σ i) - 1) ^ 2 ∧
        (∀ B : ℝ, 0 ≤ B → (∀ i, |(nsScalar a b c)^[k] (σ i)| ≤ B) → SpecLe Xk B)

theorem nsCubic_convergence_and_threshold :
    (∀ s : ℝ, 1 - nsCubic s = (1 - s) ^ 2 * (s + 2) / 2) ∧
    (∀ s : ℝ, 0 < s → s ≤ 1 →
      s ≤ nsCubic s ∧ nsCubic s ≤ 1) ∧
    (∀ s : ℝ, 0 < s → s < Real.sqrt 3 →
      Tendsto (fun k => nsCubic^[k] s) atTop (nhds 1)) ∧
    (∀ s : ℝ, 1 / 3 < s → s ≤ 1 → ∀ k : ℕ,
      0 ≤ 1 - nsCubic^[k] s ∧
      1 - nsCubic^[k] s ≤ (2 / 3) * ((3 / 2) * (1 - s)) ^ (2 ^ k)) ∧
    (nsCubic (Real.sqrt 3) = 0 ∧
      nsCubic 2 = -1 ∧ nsCubic (-1) = -1 ∧
      ∀ s : ℝ, 3 ≤ |s| → ∀ k : ℕ, 3 ^ k * |s| ≤ |nsCubic^[k] s|)

theorem nsFlat5_cubic_convergence :
    (∀ s : ℝ, 1 - nsFlat5 s = (1 - s) ^ 3 * (3 * s ^ 2 + 9 * s + 8) / 8) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → s ≤ nsFlat5 s ∧ nsFlat5 s ≤ 1) ∧
    (∀ s : ℝ, 1 / 2 ≤ s → s ≤ 1 → ∀ k : ℕ,
      0 ≤ 1 - nsFlat5^[k] s ∧
      1 - nsFlat5^[k] s ≤ (1 / 2) * (2 * (1 - s)) ^ (3 ^ k))

theorem nsJordan_maps_trap {s : ℝ} (hlo : 17 / 25 ≤ s) (hhi : s ≤ 6 / 5) :
    17 / 25 ≤ nsJordan s ∧ nsJordan s ≤ 6 / 5

theorem nsJordan_iter_mem_trap {s : ℝ} (hlo : 17 / 25 ≤ s) (hhi : s ≤ 6 / 5) (k : ℕ) :
    17 / 25 ≤ nsJordan^[k] s ∧ nsJordan^[k] s ≤ 6 / 5

theorem nsJordan_repelling_fixed_point :
    nsJordan 1 = 701 / 1000 ∧ nsJordan 1 ≠ 1 ∧
    ∃ r : ℝ, 86 / 100 < r ∧ r < 88 / 100 ∧
      nsJordan r = r ∧ deriv nsJordan r < -3 / 2

theorem specLe_approx_muon_envelope {m n : Type*} [Fintype m] [Fintype n]
    (W P : ℕ → Matrix m n ℝ) {s₀ B η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW₀ : SpecLe (W 0) s₀)
    (hP : ∀ k, SpecLe (P k) B)
    (hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • P k) :
    ∀ k : ℕ, SpecLe (W k) (B / lam + (1 - η * lam) ^ k * (s₀ - B / lam))

theorem nsJordan_muon_descent_guarantee {n : Type*} [Fintype n] [DecidableEq n]
    {G P S : Matrix n n ℝ} (hpol : IsPolarDecomp G P S)
    {U : Matrix n n ℝ} {σ : n → ℝ}
    (hspec : S = U * Matrix.diagonal σ * Uᵀ) (hU2 : Uᵀ * U = 1)
    (hσ : ∀ i : n, 17 / 25 ≤ σ i ∧ σ i ≤ 6 / 5) (k : ℕ) :
    let Xk := nsIter (6889 / 2000) (-191 / 40) (4063 / 2000) k G
    SpecLe Xk (6 / 5) ∧
    (17 / 25) * frobInner G P ≤ frobInner G Xk ∧
    frobInner G Xk ≤ (6 / 5) * frobInner G P ∧
    frobInner (Xk - P) (Xk - P) ≤ (Fintype.card n : ℝ) * (8 / 25) ^ 2

theorem ns_five_step_acceleration_witness :
    nsCubic^[5] (1 / 100) < 1 / 10 ∧
    nsFlat5^[5] (1 / 100) < 1 / 4 ∧
    (∀ k : ℕ, 4 ≤ k → 17 / 25 ≤ nsJordan^[k] (1 / 100) ∧ nsJordan^[k] (1 / 100) ≤ 6 / 5)

```

### `O05` — O05 (Pillar 3 | Fills `O-3` High-D Adaptive Preconditioning + `O-4` Critical Batch Size): — Block-Heterogeneous Curvature Dichotomy & Mini-Batch Critical Batch Size Pareto Law
*File*: `TheoryLab/NNSubRiemannian/O05AdaptiveAndCriticalBatch.lean` (660 lines | 6 theorems, 2 lemmas, 6 defs)

```lean
theorem block_gd_kappa_lower_bound {B : ℕ} {d : Fin B → ℕ}
    (lam : Fin B → ℝ) (hlam_pos : ∀ b, 0 < lam b)
    (b_max b_min : Fin B) (hlam_max : ∀ b, lam b ≤ lam b_max)
    (hκ : 2 < lam b_max / lam b_min) :
    let κ : ℝ := lam b_max / lam b_min
    (∀ η : ℝ, 0 < η → η < 2 / lam b_max → ∀ b : Fin B, |1 - η * lam b| < 1) ∧
    (∀ η : ℝ, 2 / lam b_max < η → 1 < |1 - η * lam b_max|) ∧
    (∀ η : ℝ, 0 < η → η < 2 / lam b_max →
      0 < 1 - 2 / κ ∧ 1 - 2 / κ < 1 - η * lam b_min ∧
      ∀ t : ℕ, Real.exp (-2 * (t : ℝ) / (κ - 2)) ≤ (1 - 2 / κ) ^ t) ∧
    (∀ η : ℝ, 0 < η → η < 2 / lam b_max →
      ∀ (x : (b : Fin B) → Fin (d b) → ℝ) (i : Fin (d b_min)), x b_min i ≠ 0 →
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℕ,
        (((blockGD lam η)^[t] x) b_min i) ^ 2 ≤ ε * (x b_min i) ^ 2 →
        ((κ - 2) / 4) * Real.log (1 / ε) ≤ (t : ℝ))

theorem block_sign_and_adam_kappa_independent {B : ℕ} {d : Fin B → ℕ}
    (lam : Fin B → ℝ) (hlam_pos : ∀ b, 0 < lam b) :
    (∀ (R : ℝ), 0 < R → ∀ x : (b : Fin B) → Fin (d b) → ℝ,
      (∀ b i, |x b i| ≤ R) →
      ∀ t : ℕ,
        (∀ b i, |iterSignGeom lam R x t b i| ≤ R / (2 : ℝ) ^ t) ∧
        blockQuadLoss lam (iterSignGeom lam R x t) ≤
          (1 / 4 : ℝ) ^ t * ((1 / 2 : ℝ) * ∑ b : Fin B, lam b * (d b : ℝ) * R ^ 2)) ∧
    (∀ (η : ℝ), 0 < η → ∀ x : (b : Fin B) → Fin (d b) → ℝ,
      ∀ t : ℕ, ∀ b i,
        |((blockSignSGD lam η)^[t] x) b i| ≤ max η (|x b i| - (t : ℝ) * η)) ∧
    (∀ (η : ℝ) (x : (b : Fin B) → Fin (d b) → ℝ) (t : ℕ),
      blockQuadLoss lam ((blockIdealAdam lam η)^[t] x) =
        (1 - η) ^ (2 * t) * blockQuadLoss lam x)

theorem minibatch_variance_scaling {ι_E : Type*} [Fintype ι_E] {B p : ℕ} (hB : 0 < B)
    (wt : ι_E → ℝ) (g : Fin B → ι_E → Fin p → ℝ) (μ : Fin p → ℝ) (σSq : ℝ)
    (hsum : ∑ ω, wt ω = 1)
    (hmean : ∀ i : Fin B, ∀ j : Fin p, ∑ ω, wt ω * (g i ω j - μ j) = 0)
    (hvar : ∀ i : Fin B, ∑ ω, wt ω * ((g i ω - μ) ⬝ᵥ (g i ω - μ)) = σSq)
    (huncorr : ∀ i₁ i₂ : Fin B, i₁ ≠ i₂ →
      ∑ ω, wt ω * ((g i₁ ω - μ) ⬝ᵥ (g i₂ ω - μ)) = 0) :
    let gB : ι_E → Fin p → ℝ := fun ω j => (B : ℝ)⁻¹ * ∑ i : Fin B, g i ω j
    (∀ j : Fin p, ∑ ω, wt ω * gB ω j = μ j) ∧
    (∑ ω, wt ω * ((gB ω - μ) ⬝ᵥ (gB ω - μ)) = σSq / (B : ℝ)) ∧
    (∑ ω, wt ω * (gB ω ⬝ᵥ gB ω) = μ ⬝ᵥ μ + σSq / (B : ℝ))

theorem critical_batch_size_and_pareto_law {L gSq σSq : ℝ}
    (hL : 0 < L) (hgSq : 0 < gSq) (hσSq : 0 ≤ σSq) :
    let Bcrit : ℝ := σSq / gSq
    let deltaMax : ℝ := gSq / (2 * L)
    let etaStar : ℝ → ℝ := fun B => (1 / L) * (B / (B + Bcrit))
    let deltaStar : ℝ → ℝ := fun B => deltaMax * (B / (B + Bcrit))
    (∀ B : ℝ, 0 < B → ∀ η : ℝ,
      batchDescent L gSq σSq η B =
        deltaStar B - (L / 2) * (gSq + σSq / B) * (η - etaStar B) ^ 2 ∧
      batchDescent L gSq σSq η B ≤ deltaStar B ∧
      (batchDescent L gSq σSq η B = deltaStar B ↔ η = etaStar B)) ∧
    (0 < σSq → ∀ D₀ : ℝ, 0 < D₀ →
      let Smin : ℝ := D₀ / deltaMax
      let Emin : ℝ := Smin * Bcrit
      let S : ℝ → ℝ := fun B => D₀ / deltaStar B
      let E : ℝ → ℝ := fun B => B * S B
      (deltaStar Bcrit = deltaMax / 2 ∧ S Bcrit = 2 * Smin ∧ E Bcrit = 2 * Emin) ∧
      (∀ B : ℝ, 0 < B →
        S B = Smin * (1 + Bcrit / B) ∧
        E B = Emin * (1 + B / Bcrit) ∧
        (S B / Smin - 1) * (E B / Emin - 1) = 1) ∧
      (∀ B : ℝ, 0 < B → B ≤ Bcrit →
        E B ≤ 2 * Emin ∧ deltaMax / (2 * Bcrit) ≤ deltaStar B / B) ∧
      (∀ B : ℝ, Bcrit < B →
        S B < 2 * Smin ∧ (B / Bcrit) * Emin < E B ∧ deltaStar B / B < deltaMax / (2 * Bcrit)))

theorem hessian_critical_batch_size {gSq curv noiseCurv : ℝ}
    (hgSq : 0 < gSq) (hcurv : 0 < curv) (hnc : 0 ≤ noiseCurv) :
    let BcritH : ℝ := noiseCurv / curv
    (∀ B : ℝ, 0 < B → ∀ η : ℝ,
      η * gSq - (η ^ 2 / 2) * (curv + noiseCurv / B) =
        (gSq ^ 2 / (2 * curv)) * (B / (B + BcritH)) -
          ((curv + noiseCurv / B) / 2) * (η - (gSq / curv) * (B / (B + BcritH))) ^ 2) ∧
    (∀ L σSq : ℝ, 0 < L →
      (L * σSq) / (L * gSq) = σSq / gSq)

theorem adaptiveAndCriticalBatch_o05_witnesses :
    (let lam : Fin 2 → ℝ := ![10 ^ 6, 1]
     ((∀ η : ℝ, 0 < η → η < 2 / lam 0 →
        ∀ (x : (b : Fin 2) → Fin 1 → ℝ), x 1 0 ≠ 0 → ∀ t : ℕ,
          (((blockGD lam η)^[t] x) 1 0) ^ 2 ≤ Real.exp (-4) * (x 1 0) ^ 2 →
          (999995 : ℝ) < (t : ℝ)) ∧
      (∀ (R : ℝ), 0 < R → ∀ x : (b : Fin 2) → Fin 1 → ℝ, (∀ b i, |x b i| ≤ R) →
        ∀ b i, (iterSignGeom lam R x 7 b i) ^ 2 ≤ (1 / 10000 : ℝ) * R ^ 2))) ∧
    (let gSq : ℝ := 1
     let σSq : ℝ := 100
     let L : ℝ := 2
     let Bcrit : ℝ := σSq / gSq
     let deltaMax : ℝ := gSq / (2 * L)
     let deltaStar : ℝ → ℝ := fun B => deltaMax * (B / (B + Bcrit))
     Bcrit = 100 ∧
     deltaStar 100 = 1 / 8 ∧
     (9 / 10 : ℝ) * (deltaMax / Bcrit) < deltaStar 10 / 10 ∧
     deltaStar 1000 / 1000 < (1 / 10 : ℝ) * (deltaMax / Bcrit))

```

### `O06` — O06 (Cross-Pillar `O01 × O03 × D04 × M03` | Upgrades `O-2` & `D-5`): — Heavy-Ball Momentum Edge of Stability (`2(1 + β)/η`) & Noise-Driven Flatness Drift
*File*: `TheoryLab/NNSubRiemannian/O06MomentumEoSAndFlatness.lean` (501 lines | 6 theorems, 1 lemmas, 3 defs)

```lean
theorem heavyBall_schur_stability_iff {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ μ : ℂ, hbCharPoly β α μ = 0 → ‖μ‖ < 1) ↔ (0 < α ∧ α < 2 * (1 + β))

theorem heavyBall_boundary_and_divergence {β : ℝ} (hβ0 : 0 ≤ β) :
    (∀ (η lam : ℝ), η * lam = 2 * (1 + β) →
      hbCharPoly β (η * lam) (-1) = 0 ∧
      ∀ t : ℕ, ((heavyBallStep β η lam)^[t] (1, 2)).1 = (-1 : ℝ) ^ t ∧
        ((heavyBallStep β η lam)^[t] (1, 2)).2 = 2 * (-1 : ℝ) ^ t) ∧
    (hbCharPoly β 0 1 = 0) ∧
    (∀ α : ℝ, 2 * (1 + β) < α → ∃ r : ℝ, hbCharPoly β α (r : ℂ) = 0 ∧ r < -1) ∧
    (∀ α : ℝ, α < 0 → ∃ r : ℝ, hbCharPoly β α (r : ℂ) = 0 ∧ 1 < r)

theorem heavyBall_optimal_contraction_rate {β η lam : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlo : (1 - Real.sqrt β) ^ 2 ≤ η * lam)
    (hhi : η * lam ≤ (1 + Real.sqrt β) ^ 2) :
    let b : ℝ := 1 + β - η * lam
    (b ^ 2 ≤ 4 * β) ∧
    (∀ μ : ℂ, hbCharPoly β (η * lam) μ = 0 → ‖μ‖ = Real.sqrt β) ∧
    (∀ s : ℝ × ℝ, ∀ t : ℕ,
      let st := (heavyBallStep β η lam)^[t] s
      let st1 := (heavyBallStep β η lam)^[t + 1] s
      let s1 := heavyBallStep β η lam s
      let V : ℝ → ℝ → ℝ := fun x y => x ^ 2 - b * x * y + β * y ^ 2
      V st1.1 st.1 = β ^ t * V s1.1 s.1 ∧
      (b ^ 2 < 4 * β →
        st1.1 ^ 2 ≤ (V s1.1 s.1 / (1 - b ^ 2 / (4 * β))) * β ^ t))

theorem valley_label_noise_exact_2step_drift {m : ℕ} {ι : Type*} [Fintype ι]
    (wt : ι → ℝ) (ε₀ ε₁ : ι → Fin m → ℝ) (η : ℝ) (s σSq : Fin m → ℝ)
    (hη : 0 < η) (hs : ∀ k, 0 < s k) (hσ : ∀ k, 0 < σSq k)
    (hvar0 : ∀ k, ∑ ω, wt ω * (ε₀ ω k) ^ 2 = σSq k)
    (hcross : ∀ k, ∑ ω, wt ω * (ε₀ ω k * ε₁ ω k) = 0) :
    let step1 := fun ω => valleyNoiseSGD η 0 s (ε₀ ω)
    let step2 := fun ω => valleyNoiseSGD η (step1 ω).1 (step1 ω).2 (ε₁ ω)
    (∀ ω k, (step1 ω).2 k = s k) ∧
    (∀ k, ∑ ω, wt ω * ((step2 ω).2 k - s k) = -(η ^ 3 * (s k) ^ 3 * σSq k)) ∧
    (∀ k, ∑ ω, wt ω * ((step2 ω).2 k - s k) < 0)

theorem valley_equilibrium_flatness_drift {η σSq s_k : ℝ}
    (hη : 0 < η) (hσ : 0 < σSq) (hs : 0 < s_k) (heos : η * s_k ^ 2 < 2) :
    let vStar : ℝ := η * σSq / (2 - η * s_k ^ 2)
    let drift : ℝ → ℝ := fun s => -(η ^ 2 * s * σSq / (2 - η * s ^ 2))
    ((1 - η * s_k ^ 2) ^ 2 * vStar + η ^ 2 * (s_k ^ 2 * σSq) = vStar) ∧
    (-η * s_k * vStar = drift s_k ∧ drift s_k < 0) ∧
    (∀ v₀ : ℝ, ∀ n : ℕ,
      noisyVarIter (fun _ => η) (s_k ^ 2) (s_k ^ 2 * σSq) v₀ n - vStar =
        (1 - η * s_k ^ 2) ^ (2 * n) * (v₀ - vStar)) ∧
    (∀ s_flat : ℝ, 0 < s_flat → s_flat < s_k → drift s_k < drift s_flat)

theorem momentumEoSAndFlatness_o06_witnesses :
    ((2 * (1 + (81 / 100 : ℝ)) = 181 / 50) ∧
     (∀ μ : ℂ, hbCharPoly (81 / 100) (5 / 2) μ = 0 → ‖μ‖ = 9 / 10) ∧
     (1 < |1 - (5 / 2 : ℝ)|) ∧
     (∀ t : ℕ, ((heavyBallStep (81 / 100) (181 / 50) 1)^[t] (1, 2)).1 = (-1 : ℝ) ^ t)) ∧
    (let drift : ℝ → ℝ := fun s => -((1 / 10 : ℝ) ^ 2 * s * 1 / (2 - (1 / 10 : ℝ) * s ^ 2))
     drift 4 = -(1 / 10) ∧
     drift 1 = -(1 / 190) ∧
     drift 4 = 19 * drift 1)

```

### `O07` — O07 (`O × M01` | Upgrades `O-1 → ✅`): Modular-Norm Steepest Descent & Heterogeneous Layerwise Duality
*File*: `TheoryLab/NNSubRiemannian/O07ModularSteepestDescent.lean` (910 lines | 7 theorems, 1 lemmas, 6 defs)

```lean
theorem exists_rect_polar_decomp {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ), IsRectPolar G P S

theorem rect_polar_vonNeumann_duality {m n : ℕ}
    {G P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hpol : IsRectPolar G P S) :
    frobInner G P = Matrix.trace S ∧
    (∀ V : Matrix (Fin m) (Fin n) ℝ, SpecLe V 1 → frobInner G V ≤ Matrix.trace S) ∧
    (∀ {c : ℝ}, 0 ≤ c → ∀ V : Matrix (Fin m) (Fin n) ℝ, SpecLe V c →
      frobInner G V ≤ c * Matrix.trace S)

theorem rmsOpLe_muon_dual_pairing {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {G P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hpol : IsRectPolar G P S) :
    let α : ℝ := Real.sqrt ((m : ℝ) / (n : ℝ))
    let Δstar : Matrix (Fin m) (Fin n) ℝ := α • P
    RmsOpLe Δstar 1 ∧
    frobInner G Δstar = α * Matrix.trace S ∧
    (∀ V : Matrix (Fin m) (Fin n) ℝ, RmsOpLe V 1 → frobInner G V ≤ frobInner G Δstar) ∧
    (∀ {η : ℝ}, 0 ≤ η →
      RmsOpLe (η • Δstar) η ∧
      frobInner G (η • Δstar) = η * α * Matrix.trace S ∧
      ∀ ΔW : Matrix (Fin m) (Fin n) ℝ, RmsOpLe ΔW η →
        frobInner G ΔW ≤ frobInner G (η • Δstar))

theorem embed_l1_to_rms_dual_pairing {V d : ℕ} (hd : 0 < d) (G : Fin V → Fin d → ℝ) :
    (∀ (E : Fin V → Fin d → ℝ) (c : ℝ),
      EmbedNormLe E c ↔
        0 ≤ c ∧ ∀ x : Fin V → ℝ, rmsNormSq (∑ t : Fin V, x t • E t) ≤ c ^ 2 * (∑ t : Fin V, |x t|) ^ 2) ∧
    EmbedNormLe (embedSteepest G) 1 ∧
    ∑ t : Fin V, dotProduct (G t) (embedSteepest G t) = (d : ℝ) * embedDualNorm G ∧
    (∀ (E : Fin V → Fin d → ℝ) {c : ℝ}, EmbedNormLe E c →
      ∑ t : Fin V, dotProduct (G t) (E t) ≤ c * ((d : ℝ) * embedDualNorm G))

theorem readout_rms_to_l2_dual_pairing {o d : ℕ} (hd : 0 < d)
    {G P : Matrix (Fin o) (Fin d) ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hpol : IsRectPolar G P S) :
    let β : ℝ := 1 / Real.sqrt (d : ℝ)
    let Δstar : Matrix (Fin o) (Fin d) ℝ := β • P
    (∀ (R : Matrix (Fin o) (Fin d) ℝ) (c : ℝ),
      RmsToL2Le R c ↔ SpecLe R (c / Real.sqrt (d : ℝ))) ∧
    RmsToL2Le Δstar 1 ∧
    frobInner G Δstar = Matrix.trace S / Real.sqrt (d : ℝ) ∧
    (∀ V : Matrix (Fin o) (Fin d) ℝ, RmsToL2Le V 1 → frobInner G V ≤ frobInner G Δstar)

theorem heterogeneous_modular_composition_bound {V o L : ℕ}
    (ho : 0 < o) {dims : ℕ → ℕ} (hdims : ∀ k, 0 < dims k)
    {E ΔE : Fin V → Fin (dims 0) → ℝ}
    {W ΔW : ∀ k : ℕ, Matrix (Fin (dims (k + 1))) (Fin (dims k)) ℝ}
    {R ΔR : Matrix (Fin o) (Fin (dims L)) ℝ}
    {δ : ℝ}
    (hE : EmbedNormLe E 1) (hΔE : EmbedNormLe ΔE δ)
    (hW : ∀ k, RmsOpLe (W k) 1) (hΔW : ∀ k, RmsOpLe (ΔW k) δ)
    (hR : RmsToL2Le R 1) (hΔR : RmsToL2Le ΔR δ)
    (tok : Fin V) :
    let y : Fin o → ℝ := R.mulVec ((modProd W L).mulVec (E tok))
    let y' : Fin o → ℝ := (R + ΔR).mulVec ((modProd (fun k => W k + ΔW k) L).mulVec (E tok + ΔE tok))
    dotProduct y y ≤ 1 ∧
    Real.sqrt (dotProduct (y' - y) (y' - y)) ≤ (1 + δ) ^ (L + 2) - 1 ∧
    (∀ η : ℝ, 0 ≤ η → δ = η / ((L + 2 : ℕ) : ℝ) →
      Real.sqrt (dotProduct (y' - y) (y' - y)) ≤ Real.exp η - 1)

theorem modular_steepest_o07_witnesses :
    (let G24 : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0
     let G42 : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0
     RmsOpLe ((1 / Real.sqrt 2) • G24) 1 ∧
     frobInner G24 ((1 / Real.sqrt 2) • G24) = Real.sqrt 2 ∧
     RmsOpLe (Real.sqrt 2 • G42) 1 ∧
     frobInner G42 (Real.sqrt 2 • G42) = 2 * Real.sqrt 2) ∧
    (let Gsing : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 0]
     let Psing : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
     IsRectPolar Gsing Psing Gsing ∧ frobInner Gsing Psing = 3) ∧
    (let GE : Fin 2 → Fin 4 → ℝ := fun t _ => if t = 0 then 3 else 4
     embedDualNorm GE = 7 ∧
     (1 / Real.sqrt (4 : ℝ) = 1 / 2))

```

### `O08` — O08 (`O01 × E04 × E07 × D04` | Upgrades `O-5 → ✅`): Discrete-Time Coupled `AdamW` + RMSNorm Effective Learning Rate & Weight-Norm Equilibrium
*File*: `TheoryLab/NNSubRiemannian/O08AdamWRmsNormEquilibrium.lean` (1163 lines | 13 theorems, 0 lemmas, 8 defs)

```lean
theorem adamw_effective_lr_and_angular_step {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W s : E} (hW : W ≠ 0) (η lam : ℝ) :
    let r := ‖W‖
    let wHat := r⁻¹ • W
    let sPerp := s - inner ℝ wHat s • wHat
    let W' := (1 - η * lam) • W + η • s
    let rEff := (1 - η * lam) * r + η * inner ℝ wHat s
    (W' = rEff • wHat + η • sPerp) ∧
    (inner ℝ wHat sPerp = 0) ∧
    (‖W'‖ ^ 2 = rEff ^ 2 + η ^ 2 * ‖sPerp‖ ^ 2) ∧
    (HasDerivAt (fun t : ℝ =>
        ‖(1 - t * lam) • W + t • s‖⁻¹ • ((1 - t * lam) • W + t • s))
      (r⁻¹ • sPerp) 0) ∧
    (0 ≤ η → 0 < rEff →
      0 < ‖W'‖ ∧
      inner ℝ (‖W'‖⁻¹ • W') wHat = rEff / ‖W'‖ ∧
      ‖‖W'‖⁻¹ • W' - wHat‖ ≤ η * ‖sPerp‖ / rEff)

theorem adamw_angular_stability_uniform {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W s : E} (hW : W ≠ 0) {η lam α : ℝ}
    (hη : 0 ≤ η) (hα : ‖s‖ ≤ α) (hsafe : η * α < (1 - η * lam) * ‖W‖) :
    let wHat := ‖W‖⁻¹ • W
    let sPerp := s - inner ℝ wHat s • wHat
    let W' := (1 - η * lam) • W + η • s
    (inner ℝ W s = 0 →
      η * ‖sPerp‖ / ((1 - η * lam) * ‖W‖ + η * inner ℝ wHat s) =
        (η / (1 - η * lam)) * (‖s‖ / ‖W‖)) ∧
    0 < (1 - η * lam) * ‖W‖ + η * inner ℝ wHat s ∧
    ‖‖W'‖⁻¹ • W' - wHat‖ ≤ η * α / ((1 - η * lam) * ‖W‖ - η * α)

theorem emaIter_zero_eq_sum (β : ℝ) (g : ℕ → ℝ) :
    ∀ n : ℕ, emaIter β 0 g n = (1 - β) * ∑ k ∈ Finset.range n, β ^ (n - 1 - k) * g k
  | 0 => by simp [emaIter]
  | n + 1 => by
    rw [emaIter, emaIter_zero_eq_sum β g n, Finset.sum_range_succ]
    have hsub : n + 1 - 1 - n = 0

theorem adamw_zero_eps_scale_invariant (β₁ β₂ c : ℝ) (hc : 0 < c) (g : ℕ → ℝ) (n : ℕ) :
    adamwRawCoord β₁ β₂ 0 (fun k => c⁻¹ * g k) n = adamwRawCoord β₁ β₂ 0 g n ∧
    adamwBiasCoord β₁ β₂ 0 (fun k => c⁻¹ * g k) n = adamwBiasCoord β₁ β₂ 0 g n

theorem adamw_kingmaBa_coord_bound {β₁ β₂ ε : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hγ : β₁ ^ 2 < β₂) (hε : 0 ≤ ε)
    (g : ℕ → ℝ) (n : ℕ) :
    let m := emaIter β₁ 0 g n
    let v := emaIter β₂ 0 (fun k => (g k) ^ 2) n
    let K := kingmaBaConstSq β₁ β₂
    0 ≤ v ∧
    0 < K ∧
    m ^ 2 ≤ K * v ∧
    |adamwRawCoord β₁ β₂ ε g n| ≤ Real.sqrt K ∧
    (1 ≤ n → |adamwBiasCoord β₁ β₂ ε g n| ≤
      (Real.sqrt (1 - β₂ ^ n) / (1 - β₁ ^ n)) * Real.sqrt K)

theorem adamw_ema_vec_norm_bound {d : ℕ} {β₁ β₂ ε : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hγ : β₁ ^ 2 < β₂) (hε : 0 ≤ ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ‖adamwRawVec β₁ β₂ ε g n‖ ≤ Real.sqrt (d : ℝ) * Real.sqrt (kingmaBaConstSq β₁ β₂)

theorem adamw_alternating_noise_vec_norm {d : ℕ} {β₁ β₂ : ℝ} (_hβ₁0 : 0 ≤ β₁) (_hβ₁1 : β₁ < 1)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ∀ i, u i ≠ 0) (n : ℕ) :
    let factor := (1 - β₁) / (1 + β₁)
    let g : ℕ → EuclideanSpace ℝ (Fin d) := fun k => ((-1 : ℝ) ^ k) • u
    let s : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i =>
      emaIter β₁ (-(factor * u i)) (fun k => g k i) n /
        Real.sqrt (emaIter β₂ ((u i) ^ 2) (fun k => (g k i) ^ 2) n)
    ‖s‖ ^ 2 = (d : ℝ) * factor ^ 2

theorem adamw_rmsnorm_zero_leakage_equilibrium
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    (θ s : ℕ → EuclideanSpace ℝ (dW ⊕ dR)) {η lam c_s : ℝ} {d : ℕ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hc : 0 < c_s) (hd : 0 < d)
    (hstep : ∀ n, θ (n + 1) = θ n + η • s n - (η * lam) • projW (θ n))
    (horth : ∀ n, inner ℝ (projW (θ n)) (projW (s n)) = 0)
    (hnorm : ∀ n, ‖projW (s n)‖ ^ 2 = c_s * (d : ℝ)) :
    let rStar := adamwEqRadius η lam c_s d
    (rStar ^ 2 = c_s * (d : ℝ) * η / (lam * (2 - η * lam))) ∧
    (∀ n, ‖projW (θ n)‖ ^ 2 - rStar ^ 2 =
      (1 - η * lam) ^ (2 * n) * (‖projW (θ 0)‖ ^ 2 - rStar ^ 2)) ∧
    Tendsto (fun n => ‖projW (θ n)‖) atTop (𝓝 rStar) ∧
    (effLR η rStar = Real.sqrt (η * lam * (2 - η * lam) / (c_s * (d : ℝ)))) ∧
    (η * lam ≤ 1 →
      Real.sqrt (c_s * (d : ℝ) * η / (2 * lam)) ≤ rStar ∧
      rStar ≤ Real.sqrt (c_s * (d : ℝ) * η / lam) ∧
      Real.sqrt (η * lam / (c_s * (d : ℝ))) ≤ effLR η rStar ∧
      effLR η rStar ≤ Real.sqrt (2 * η * lam / (c_s * (d : ℝ))))

theorem adamw_rmsnorm_expected_equilibrium
    {dW dR : Type*} [Fintype dW] [Fintype dR] {M : ℕ}
    (θ : EuclideanSpace ℝ (dW ⊕ dR)) (s : Fin M → EuclideanSpace ℝ (dW ⊕ dR))
    (p : Fin M → ℝ) {η lam c_s : ℝ} {d : ℕ}
    (hp_sum : ∑ i : Fin M, p i = 1)
    (hmean_leak : ∑ i : Fin M, p i * inner ℝ (projW θ) (projW (s i)) = 0)
    (hmean_sq : ∑ i : Fin M, p i * ‖projW (s i)‖ ^ 2 = c_s * (d : ℝ))
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hc : 0 < c_s) (_hd : 0 < d) :
    let uNext := ∑ i : Fin M, p i * ‖projW (θ + η • s i - (η * lam) • projW θ)‖ ^ 2
    let uStar := (adamwEqRadius η lam c_s d) ^ 2
    uNext = (1 - η * lam) ^ 2 * ‖projW θ‖ ^ 2 + η ^ 2 * (c_s * (d : ℝ)) ∧
    uNext - uStar = (1 - η * lam) ^ 2 * (‖projW θ‖ ^ 2 - uStar)

theorem adamw_radial_leakage_absorbing_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W s : ℕ → E) {η lam α δ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hpos : 0 < α ∨ 0 < δ)
    (hstep : ∀ n, W (n + 1) = (1 - η * lam) • W n + η • s n)
    (hsnorm : ∀ n, ‖s n‖ ≤ α)
    (hleak : ∀ n, |inner ℝ (W n) (s n)| ≤ δ * ‖W n‖) :
    let R := leakageAbsorbRadius η lam α δ
    let ρ := (1 + (1 - η * lam) ^ 2) / 2
    0 < R ∧
    ((1 - η * lam) ^ 2 * R ^ 2 + 2 * η * (1 - η * lam) * δ * R + η ^ 2 * α ^ 2 = R ^ 2) ∧
    (∀ n, ‖W n‖ ≤ R → ‖W (n + 1)‖ ≤ R) ∧
    (∀ n, max (‖W n‖ ^ 2 - R ^ 2) 0 ≤ ρ ^ n * max (‖W 0‖ ^ 2 - R ^ 2) 0) ∧
    (leakageAbsorbRadius η lam α 0 = normEqRadius η lam α) ∧
    (2 * (1 - η * lam) * δ / (lam * (2 - η * lam)) ≤ R)

theorem adamw_wsd_schedule_tracking {η_high η_low lam α : ℝ}
    (hlow : 0 < η_low) (hlt : η_low < η_high) (hlam : 0 < lam)
    (hhi1 : η_high * lam < 1) (hα : 0 < α) :
    let rHigh := normEqRadius η_high lam α
    let rLow := normEqRadius η_low lam α
    let u := normSgdwIter ((1 - η_low * lam) ^ 2) (η_low ^ 2 * α ^ 2) (rHigh ^ 2)
    rLow ^ 2 < rHigh ^ 2 ∧
    (∀ n, rLow ^ 2 < u (n + 1) ∧ u (n + 1) < u n ∧ u n ≤ rHigh ^ 2) ∧
    Tendsto (fun n => Real.sqrt (u n)) atTop (𝓝 rLow) ∧
    (∀ n, effLR η_low rHigh ≤ effLR η_low (Real.sqrt (u n)) ∧
      effLR η_low (Real.sqrt (u n)) ≤ effLR η_low rLow) ∧
    (η_low / η_high < effLR η_low rLow / effLR η_high rHigh)

theorem adamw_eps_crossover_unique {η lam g₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hg₀ : 0 < g₀) (hε : 0 < ε) :
    let R_adam := normEqRadius η lam 1
    let R_sgd := rotEqRadius η lam ((g₀ / ε) ^ 2)
    (∃! r : ℝ, 0 < r ∧
      (1 - η * lam) ^ 2 * r ^ 2 + η ^ 2 * (g₀ / (g₀ + ε * r)) ^ 2 = r ^ 2) ∧
    (∀ r : ℝ, 0 < r →
      (1 - η * lam) ^ 2 * r ^ 2 + η ^ 2 * (g₀ / (g₀ + ε * r)) ^ 2 = r ^ 2 →
      r < R_adam ∧
      (ε * r ≤ g₀ → R_adam / 2 ≤ r) ∧
      (g₀ ≤ ε * r → R_sgd / Real.sqrt 2 ≤ r ∧ r < R_sgd))

theorem adamw_rmsnorm_o08_witness :
    (kingmaBaConstSq (9 / 10) (999 / 1000) = 370 / 7) ∧
    (adamwEqRadius (1 / 10) (1 / 10) (((1 - (9 / 10 : ℝ)) / (1 + (9 / 10 : ℝ))) ^ 2) 2 /
      adamwEqRadius (1 / 10) (1 / 10) 1 2 = 1 / 19) ∧
    (effLR (1 / 10) (adamwEqRadius (1 / 10) (1 / 10) (((1 - (9 / 10 : ℝ)) / (1 + (9 / 10 : ℝ))) ^ 2) 2) /
      effLR (1 / 10) (adamwEqRadius (1 / 10) (1 / 10) 1 2) = 19) ∧
    (let W : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 2 | 1 => 1
     let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => -1
     let W' := (1 - (1 / 10 : ℝ) * (1 / 10)) • W + (1 / 10 : ℝ) • s
     ‖W'‖ ^ 2 = 10237 / 2000 ∧
     ‖‖W'‖⁻¹ • W' - ‖W‖⁻¹ • W‖ ≤ 6 / 101) ∧
    ((1 / 40 : ℝ) / (1 / 10) <
      effLR (1 / 40) (normEqRadius (1 / 40) 1 1) / effLR (1 / 10) (normEqRadius (1 / 10) 1 1))

```

### `O09` — O09 (`O03 × O06 × O08 × D04` | Deepens `O-2`, `O-5`): — Smooth Cosine LR Schedule Laws & Nonlinear Coupled EoS Sharpness Self-Stabilization
*File*: `TheoryLab/NNSubRiemannian/O09CosineAndNonlinearEoS.lean` (333 lines | 6 theorems, 0 lemmas, 4 defs)

```lean
theorem cosineLR_profile_and_derivative {η_min η_max T : ℝ}
    (hη : η_min < η_max) (hT : 0 < T) :
    cosineLR_o09 η_min η_max T 0 = η_max ∧
    cosineLR_o09 η_min η_max T T = η_min ∧
    cosineLR_o09 η_min η_max T (T / 2) = (η_max + η_min) / 2 ∧
    (∀ t : ℝ, η_min ≤ cosineLR_o09 η_min η_max T t ∧ cosineLR_o09 η_min η_max T t ≤ η_max) ∧
    (∀ t : ℝ, HasDerivAt (cosineLR_o09 η_min η_max T)
      (-(Real.pi * (η_max - η_min) / (2 * T)) * Real.sin (Real.pi * t / T)) t) ∧
    (HasDerivAt (cosineLR_o09 η_min η_max T) 0 0 ∧
     HasDerivAt (cosineLR_o09 η_min η_max T) 0 T) ∧
    StrictAntiOn (cosineLR_o09 η_min η_max T) (Set.Icc 0 T) ∧
    (∀ t : ℝ, cosineLR_o09 η_min η_max T t + cosineLR_o09 η_min η_max T (T - t) = η_max + η_min)

theorem cosineLR_discrete_sum_exact {η_min η_max T : ℝ} {N : ℕ}
    (hη : η_min < η_max) (hT : 0 < T) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), cosineLR_o09 η_min η_max T ((k : ℝ) * T / (N : ℝ)) =
      ((N + 1 : ℕ) : ℝ) / 2 * (η_max + η_min)

theorem cosineLR_equilibrium_radius_tracking {η_min η_max T lam c_s : ℝ} {d : ℕ}
    (hmin : 0 < η_min) (hη : η_min < η_max) (hT : 0 < T)
    (hlam : 0 < lam) (hhi2 : η_max * lam < 2) (hc : 0 ≤ c_s) (t : ℝ) :
    let ηt := cosineLR_o09 η_min η_max T t
    adamwEqRadius η_min lam c_s d ≤ adamwEqRadius ηt lam c_s d ∧
    adamwEqRadius ηt lam c_s d ≤ adamwEqRadius η_max lam c_s d

theorem eosCoupled_exact_grad_and_threshold {η x u : ℝ} (hη : 0 < η) :
    let p' := eosCoupledStep η (x, u)
    HasDerivAt (fun x' => eosCoupledLoss x' u) (u * x) x ∧
    HasDerivAt (fun u' => eosCoupledLoss x u') ((1 / 2 : ℝ) * x ^ 2) u ∧
    (0 < η * u → η * u < 2 → x ≠ 0 → |p'.1| < |x|) ∧
    (η * u = 2 → p'.1 = -x ∧ |p'.1| = |x|) ∧
    (2 < η * u → x ≠ 0 → |x| < |p'.1| ∧ p'.2 < u) ∧
    (0 ≤ p'.2 ↔ η * x ^ 2 ≤ 2 * u)

theorem eosCoupled_finite_step_self_stabilization {η x₀ u₀ : ℝ}
    (hη : 0 < η) (hx₀ : x₀ ≠ 0) (hu₀ : 2 / η < u₀) :
    let K := Nat.ceil (2 * (u₀ - 2 / η) / (η * x₀ ^ 2)) + 1
    ∃ N : ℕ, N ≤ K ∧ (eosCoupledIter η (x₀, u₀) N).2 ≤ 2 / η

theorem cosine_eos_o09_witness :
    (cosineLR_o09 0 1 4 0 = 1 ∧ cosineLR_o09 0 1 4 2 = 1 / 2 ∧ cosineLR_o09 0 1 4 4 = 0 ∧
     HasDerivAt (cosineLR_o09 0 1 4) 0 0 ∧ HasDerivAt (cosineLR_o09 0 1 4) 0 4 ∧
     ∑ k ∈ Finset.range 5, cosineLR_o09 0 1 4 ((k : ℝ) * 4 / 4) = 5 / 2) ∧
    (eosCoupledIter 1 (2, 5 / 2) 1 = (-3, 1 / 2) ∧
     eosCoupledIter 1 (2, 5 / 2) 2 = (-3 / 2, -4))

```

### `O10` — O10 (`O01 × O05 × O08 × O06` | Deepens `O-2`, `O-3`, `O-5`): — Exact `Adam` Bias-Correction Factor, Coupled-`L₂` vs. Decoupled-`AdamW` Non-Equivalence & `SAM` Dual-Norm Flatness Re
*File*: `TheoryLab/NNSubRiemannian/O10AdamBiasL2AndSAM.lean` (466 lines | 7 theorems, 1 lemmas, 8 defs)

```lean
theorem adam_bias_correction_unbiased {β₁ β₂ : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    (∀ g : ℝ, g ≠ 0 →
      emaIter β₁ 0 (fun _ => g) t / (1 - β₁ ^ t) = g ∧
      emaIter β₂ 0 (fun _ => g ^ 2) t / (1 - β₂ ^ t) = g ^ 2 ∧
      adamwBiasCoord β₁ β₂ 0 (fun _ => g) t = g / |g|) ∧
    (∀ g : ℕ → ℝ,
      adamwBiasCoord β₁ β₂ 0 g t = adamBiasFactor β₁ β₂ t * adamwRawCoord β₁ β₂ 0 g t)

theorem adam_bias_factor_dichotomy {β₁ β₂ : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) :
    (∀ t : ℕ, 1 ≤ t →
      (adamBiasFactor β₁ β₂ t ≤ 1 ↔ 1 - β₂ ^ t ≤ (1 - β₁ ^ t) ^ 2) ∧
      (1 < adamBiasFactor β₁ β₂ t ↔ (1 - β₁ ^ t) ^ 2 < 1 - β₂ ^ t)) ∧
    adamBiasFactor β₁ β₂ 1 = Real.sqrt (1 - β₂) / (1 - β₁) ∧
    Tendsto (adamBiasFactor β₁ β₂) atTop (nhds 1)

theorem adamw_vs_coupledL2_exact_and_impossibility {d : ℕ}
    (η lamW : ℝ) (w g s : Fin d → ℝ) :
    (∀ (lam2 : ℝ) (i : Fin d), η ≠ 0 → w i ≠ 0 → s i ≠ 0 →
      (coupledL2Update η lam2 (w i) (g i) (s i) = decoupledAdamWUpdate η lamW (w i) (g i) (s i) ↔
        lam2 = s i * lamW)) ∧
    (∀ (i j : Fin d), 0 < η → 0 < lamW → w i ≠ 0 → w j ≠ 0 → 0 < s i → 0 < s j → s i ≠ s j →
      ¬ ∃ lam2 : ℝ,
        coupledL2Update η lam2 (w i) (g i) (s i) = decoupledAdamWUpdate η lamW (w i) (g i) (s i) ∧
        coupledL2Update η lam2 (w j) (g j) (s j) = decoupledAdamWUpdate η lamW (w j) (g j) (s j)) ∧
    (∀ (lam2 : ℝ) (i j : Fin d), 0 < η → 0 < lam2 → 0 < s i → s i < s j →
      η * lam2 / s j < η * lam2 / s i) ∧
    (∀ (h : Fin d → ℝ) (lam2 : ℝ) (i : Fin d), 0 < h i → w i ≠ 0 →
      coupledL2Update η lam2 (w i) (h i * w i) (h i * |w i|) =
        (1 - η * lam2 / (h i * |w i|)) * w i - η * (w i / |w i|))

theorem sam_l2_dual_perturbation {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (g : Fin d → ℝ) :
    (∀ δ : Fin d → ℝ, vecL2Sq δ ≤ ρ ^ 2 → vecDot g δ ≤ ρ * vecL2 g) ∧
    (0 < vecL2 g →
      let δstar : Fin d → ℝ := fun i => (ρ / vecL2 g) * g i
      vecL2Sq δstar = ρ ^ 2 ∧ vecDot g δstar = ρ * vecL2 g)

theorem sam_linf_dual_perturbation {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (g : Fin d → ℝ) :
    (∀ δ : Fin d → ℝ, (∀ i, |δ i| ≤ ρ) → vecDot g δ ≤ ρ * vecL1 g) ∧
    (let δstar : Fin d → ℝ := fun i => if 0 ≤ g i then ρ else -ρ
     (∀ i, |δstar i| ≤ ρ) ∧ vecDot g δstar = ρ * vecL1 g)

theorem sam_quadratic_curvature_regularization {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h w : Fin d → ℝ) :
    let g : Fin d → ℝ := fun i => h i * w i
    let δstar : Fin d → ℝ := fun i => (ρ / vecL2 g) * g i
    (0 < vecL2 g →
      diagQuadLoss h (fun i => w i + δstar i) =
        diagQuadLoss h w + ρ * vecL2 g +
          (ρ ^ 2 / 2) * (∑ i : Fin d, (h i) ^ 3 * (w i) ^ 2) / (vecL2 g) ^ 2) ∧
    (0 < ρ → 0 < vecL2 g → ∀ i j : Fin d, 0 < h j → h j < h i →
      h i / h j < (h i * (1 + ρ * h i / vecL2 g)) / (h j * (1 + ρ * h j / vecL2 g)))

theorem adam_l2_sam_o10_witness :
    (adamBiasFactor (9 / 10) (999 / 1000) 1 < 1 ∧
     1 < adamBiasFactor (9 / 10) (1 / 2) 1 ∧
     ((19 / 20 : ℝ) < Real.sqrt (99 / 100) ∧ adamBiasFactor (19 / 20) (99 / 100) 1 = 2)) ∧
    (let w : Fin 2 → ℝ := fun _ => 1
     let g : Fin 2 → ℝ := fun _ => 1
     let s : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 10
     (¬ ∃ lam2 : ℝ,
       coupledL2Update (1 / 10) lam2 (w 0) (g 0) (s 0) =
         decoupledAdamWUpdate (1 / 10) (1 / 10) (w 0) (g 0) (s 0) ∧
       coupledL2Update (1 / 10) lam2 (w 1) (g 1) (s 1) =
         decoupledAdamWUpdate (1 / 10) (1 / 10) (w 1) (g 1) (s 1)) ∧
     ((1 / 10 : ℝ) * (1 / 10) / s 0 = 10 * ((1 / 10 : ℝ) * (1 / 10) / s 1))) ∧
    (let h : Fin 2 → ℝ := fun i => match i with | 0 => 10 | 1 => 1
     let w : Fin 2 → ℝ := fun _ => 1
     let g : Fin 2 → ℝ := fun i => h i * w i
     let δstar : Fin 2 → ℝ := fun i => (1 / vecL2 g) * g i
     diagQuadLoss h w = 11 / 2 ∧
     vecL2 g = Real.sqrt 101 ∧
     diagQuadLoss h (fun i => w i + δstar i) = 11 / 2 + Real.sqrt 101 + 1001 / 202 ∧
     vecL1 g = 11 ∧
     10 < (10 * (1 + 10 / vecL2 g)) / (1 * (1 + 1 / vecL2 g)))

```

### `O11` — O11 (`O01 × O02 × O06 × O10` | Deepens `O-1`, `O-2`, `O-4`): — `Lion` Sign-Momentum Absorbing Box, `Nesterov` (`NAG`) Sharp EoS Limit `2(1+β)/(1+2β)` & Hybrid `Muon+AdamW` Modular 
*File*: `TheoryLab/NNSubRiemannian/O11LionNesterovAndHybridBudget.lean` (390 lines | 5 theorems, 2 lemmas, 2 defs)

```lean
theorem lion_trust_region_and_absorbing_box {d : ℕ} {η lam β₂ G : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hβ0 : 0 ≤ β₂) (hβ1 : β₂ ≤ 1) :
    (∀ u : Fin d → ℝ,
      (∀ i, |η * lionSign (u i)| = η) ∧
      vecL2 (fun i => η * lionSign (u i)) = η * Real.sqrt (d : ℝ)) ∧
    (∀ (g δ : Fin d → ℝ), (∀ i, |δ i| ≤ η) →
      vecDot g δ ≤ vecDot g (fun i => η * lionSign (g i)) ∧
      vecDot g (fun i => η * lionSign (g i)) = η * vecL1 g) ∧
    (∀ (w s : ℝ), |s| ≤ 1 →
      (|w| ≤ 1 / lam → |(1 - η * lam) * w - η * s| ≤ 1 / lam) ∧
      (1 / lam < |w| → |(1 - η * lam) * w - η * s| < |w|)) ∧
    (∀ (w₀ : ℝ) (s : ℕ → ℝ), (∀ k, |s k| ≤ 1) →
      let wseq : ℕ → ℝ := fun k => Nat.rec w₀ (fun n wn => (1 - η * lam) * wn - η * s n) k
      ∀ k : ℕ, max 0 (|wseq k| - 1 / lam) ≤ (1 - η * lam) ^ k * max 0 (|w₀| - 1 / lam)) ∧
    (∀ (m₀ : ℝ) (g : ℕ → ℝ), |m₀| ≤ G → (∀ k, |g k| ≤ G) →
      let mseq : ℕ → ℝ := fun k => Nat.rec m₀ (fun n mn => β₂ * mn + (1 - β₂) * g n) k
      ∀ k : ℕ, |mseq k| ≤ G)

theorem nag_eos_jury_exact {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 < s)
    (hs_hi : s < 2 * (1 + β) / (1 + 2 * β)) :
    (0 < nagCharPoly β s 1) ∧
    (0 < nagCharPoly β s (-1)) ∧
    (|β * (1 - s)| < 1) ∧
    (∀ z : ℂ, z ^ 2 - ((1 - s) * (1 + β) : ℝ) * z + (β * (1 - s) : ℝ) = 0 → ‖z‖ < 1)

theorem nag_eos_vs_heavyball_and_instability :
    (∀ β : ℝ, 0 < β → β < 1 →
      2 * (1 + β) / (1 + 2 * β) = 1 + 1 / (1 + 2 * β) ∧
      (4 / 3 : ℝ) < 2 * (1 + β) / (1 + 2 * β) ∧
      2 * (1 + β) / (1 + 2 * β) < 2 ∧
      (2 : ℝ) < 2 * (1 + β)) ∧
    Tendsto (fun β : ℝ => 2 * (1 + β) / (1 + 2 * β)) (𝓝 1) (𝓝 (4 / 3)) ∧
    (∀ β : ℝ, 0 < β → β < 1 →
      let s_b := 2 * (1 + β) / (1 + 2 * β)
      let x : ℕ → ℝ := fun k => (-1 : ℝ) ^ k
      ∀ k : ℕ, x (k + 2) = (1 - s_b) * (1 + β) * x (k + 1) - β * (1 - s_b) * x k) ∧
    (∀ β s : ℝ, 0 < β → β < 1 → 2 * (1 + β) / (1 + 2 * β) < s →
      ∃ r : ℝ, r < -1 ∧ nagCharPoly β s r = 0)

theorem hybrid_modular_lipschitz_budget {L : ℕ} (η : Fin L → ℝ) {η_tot : ℝ}
    (hnn : ∀ ℓ, 0 ≤ η ℓ) (hsum : ∑ ℓ : Fin L, η ℓ ≤ η_tot) :
    (∏ ℓ : Fin L, (1 + η ℓ)) ≤ Real.exp (∑ ℓ : Fin L, η ℓ) ∧
    (∏ ℓ : Fin L, (1 + η ℓ)) ≤ Real.exp η_tot ∧
    (∏ ℓ : Fin L, (1 + η ℓ)) - 1 ≤ Real.exp η_tot - 1

theorem lion_nag_hybrid_o11_witness :
    (∀ u : Fin 100 → ℝ, vecL2 (fun i => (1 / 10 : ℝ) * lionSign (u i)) = 1) ∧
    (∀ s : ℝ, |s| ≤ 1 → |((1 - (1 / 10 : ℝ) * (1 / 10)) * 20 - (1 / 10) * s)| < 20) ∧
    ((4 / 3 : ℝ) < 2 * (1 + 9 / 10) / (1 + 2 * (9 / 10)) ∧
     (2 * (1 + 9 / 10) / (1 + 2 * (9 / 10)) : ℝ) = 19 / 14 ∧
     (19 / 14 : ℝ) < 2 ∧ (2 : ℝ) < 2 * (1 + 9 / 10) ∧
     (∃ r : ℝ, r < -1 ∧ nagCharPoly (9 / 10) (3 / 2) r = 0)) ∧
    (let η : Fin 3 → ℝ := fun i => match i with | 0 => 1 / 2 | 1 => 1 / 4 | 2 => 1 / 4
     (∏ ℓ : Fin 3, (1 + η ℓ)) = 75 / 32 ∧ (75 / 32 : ℝ) ≤ Real.exp 1)

```

### `O12` — O12 (`O01 × O02 × O05 × O11` | Deepens `O-1`, `O-3`, `O-4`): — `Adafactor` Factored Preconditioner Exactness, Global Gradient Clipping Descent & Cosine Decay Envelope
*File*: `TheoryLab/NNSubRiemannian/O12AdafactorClipAndCosine.lean` (287 lines | 4 theorems, 0 lemmas, 6 defs)

```lean
theorem adafactor_marginals_rank1_and_mem :
    (∀ {m n : ℕ} (V : Fin m → Fin n → ℝ), 0 < matTotalSum V →
      (∀ i : Fin m, matRowSum (adafactorApprox V) i = matRowSum V i) ∧
      (∀ j : Fin n, matColSum (adafactorApprox V) j = matColSum V j) ∧
      matTotalSum (adafactorApprox V) = matTotalSum V ∧
      ((∀ i j, 0 ≤ V i j) → ∀ i j, 0 ≤ adafactorApprox V i j)) ∧
    (∀ {m n : ℕ}, 0 < m → 0 < n → ∀ (u : Fin m → ℝ) (v : Fin n → ℝ),
      (∀ i, 0 < u i) → (∀ j, 0 < v j) →
      ∀ i j, adafactorApprox (fun a b => u a * v b) i j = u i * v j) ∧
    (∀ m n : ℕ, 3 ≤ m → 3 ≤ n → m + n < m * n)

theorem gradClip_norm_inner_and_descent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : ℝ} (hB : 0 < B) (g : E) :
    ‖gradClip_o12 B g‖ = min ‖g‖ B ∧
    ‖gradClip_o12 B g‖ ≤ B ∧
    inner ℝ g (gradClip_o12 B g) = min ‖g‖ B * ‖g‖ ∧
    (g ≠ 0 → 0 < inner ℝ g (gradClip_o12 B g)) ∧
    (∀ (fx fnext η L : ℝ), 0 < L → 0 < η → η ≤ L⁻¹ →
      fnext ≤ fx - η * inner ℝ g (gradClip_o12 B g) + (L * η ^ 2 / 2) * ‖gradClip_o12 B g‖ ^ 2 →
      fnext ≤ fx - (η / 2) * (min ‖g‖ B * ‖g‖))

theorem cosineLR_endpoints_bounds_and_antitone {η_min η_max T : ℝ}
    (hT : 0 < T) (hη : η_min ≤ η_max) :
    cosineLR η_min η_max T 0 = η_max ∧
    cosineLR η_min η_max T (T / 2) = (η_max + η_min) / 2 ∧
    cosineLR η_min η_max T T = η_min ∧
    AntitoneOn (cosineLR η_min η_max T) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T,
      η_min ≤ cosineLR η_min η_max T t ∧ cosineLR η_min η_max T t ≤ η_max)

theorem adafactor_clip_cosine_o12_witness :
    ((let u : Fin 3 → ℝ := fun i => match i with | 0 => 1 | 1 => 2 | 2 => 3
      let v : Fin 3 → ℝ := fun j => match j with | 0 => 1 | 1 => 1 | 2 => 2
      (∀ i j, adafactorApprox (fun a b => u a * v b) i j = u i * v j) ∧
        3 + 3 < 3 * 3) ∧
     (let I2 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
      adafactorApprox I2 0 0 = 1 / 2 ∧ adafactorApprox I2 0 0 ≠ I2 0 0) ∧
     (100 * 100 = 50 * (100 + 100))) ∧
    (‖gradClip_o12 1 (1000 : ℝ)‖ = 1 ∧
      ∀ fx fnext : ℝ,
        fnext ≤ fx - (1 / 2) * inner ℝ (1000 : ℝ) (gradClip_o12 1 (1000 : ℝ)) +
          (2 * (1 / 2 : ℝ) ^ 2 / 2) * ‖gradClip_o12 1 (1000 : ℝ)‖ ^ 2 →
        fnext ≤ fx - 250) ∧
    (cosineLR (1 / 10) 1 100 50 = 11 / 20)

```

### `O13` — O13 (`O02 × O03 × O04 × O05 × O12` | Deepens `O-1`, `O-2`, `O-3`, `O-4`): — Shampoo Rank-1 Polar Collapse, Linear-Warmup Curvature Stability & Gradient Accumulation vs. Micro-Clipp
*File*: `TheoryLab/NNSubRiemannian/O13ShampooWarmupAndGradAccum.lean` (522 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem shampoo_rank1_polar_and_mem {m n : ℕ}
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hu : 0 < vecNormSq u) (hv : 0 < vecNormSq v) :
    let G := rankOneMat u v
    let Gsh := shampooRank1Step u v
    (G * Gᵀ = vecNormSq v • rankOneMat u u) ∧
    (Gᵀ * G = vecNormSq u • rankOneMat v v) ∧
    ((G * Gᵀ).mulVec u = (vecNormSq u * vecNormSq v) • u) ∧
    ((Gᵀ * G).mulVec v = (vecNormSq u * vecNormSq v) • v) ∧
    (Gsh = rankOneMat (fun i => u i / vecNorm u) (fun j => v j / vecNorm v)) ∧
    (∑ i : Fin m, ∑ j : Fin n, Gsh i j ^ 2 = 1) ∧
    (∀ x : Fin n → ℝ, vecNormSq (Gsh.mulVec x) ≤ vecNormSq x) ∧
    (∀ c : ℝ, 0 < c → shampooRank1Step (fun i => c * u i) v = Gsh) ∧
    (∀ m' n' : ℕ, 2 ≤ m' → 2 ≤ n' → m' ^ 2 + n' ^ 2 < (m' * n') ^ 2)

theorem linear_warmup_stability_law {η_max lam0 c : ℝ} {W : ℕ}
    (hη : 0 < η_max) (hlam : 0 < lam0) (hc : 0 < c) (hW : 1 ≤ W) :
    (2 / η_max < lam0 → 1 < |1 - η_max * lam0|) ∧
    ((∀ t : ℕ, ∃ r : ℝ, 1 < r ∧
        ∀ (lamSeq : ℕ → ℝ) (θ : ℕ → ℝ),
          (∀ k, 2 / η_max < lamSeq k) →
          (∀ k, lam0 ≤ lamSeq k) →
          (∀ k, θ (k + 1) = (1 - η_max * lamSeq k) * θ k) →
          r ^ t * |θ 0| ≤ |θ t|) ∨ 2 / η_max ≥ lam0) ∧
    ((∀ t : ℕ, t < W → warmupLR η_max W t * (lam0 / (1 + c * (t : ℝ))) ≤ 2) ↔
      (η_max * lam0 ≤ 2 * (W : ℝ) ∧ η_max * lam0 ≤ 2 * (1 + c * ((W : ℝ) - 1)))) ∧
    ((η_max * lam0 ≤ 2 * (W : ℝ) ∧ η_max * lam0 ≤ 2 * (1 + c * ((W : ℝ) - 1))) →
      ∀ (lamSeq : ℕ → ℝ) (θ : ℕ → ℝ),
        (∀ t, 0 ≤ lamSeq t ∧ lamSeq t ≤ lam0 / (1 + c * (t : ℝ))) →
        (∀ t, θ (t + 1) = (1 - warmupLR η_max W t * lamSeq t) * θ t) →
        ∀ t, |1 - warmupLR η_max W t * lamSeq t| ≤ 1 ∧ |θ (t + 1)| ≤ |θ t|)

theorem grad_accum_exact_vs_microclip {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hK : 0 < K) (g : Fin K → E) {B : ℝ} (hB : 0 < B) :
    let mean : E := (K : ℝ)⁻¹ • ∑ k : Fin K, g k
    let macroClip : E := gradClip_o12 B mean
    let microClipMean : E := (K : ℝ)⁻¹ • ∑ k : Fin K, gradClip_o12 B (g k)
    (∑ k : Fin K, (K : ℝ)⁻¹ • g k = mean) ∧
    (‖macroClip‖ ≤ B) ∧
    (‖microClipMean‖ ≤ B) ∧
    ((∀ k : Fin K, ‖g k‖ ≤ B) → macroClip = mean ∧ microClipMean = mean)

theorem shampoo_warmup_accum_o13_witness :
    (let u : Fin 2 → ℝ := ![3, 4]
      let v : Fin 2 → ℝ := ![1, 0]
      let Gsh := shampooRank1Step u v
      Gsh ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ = 3 / 5 ∧
      Gsh ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ = 4 / 5 ∧
      Gsh ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ = 0 ∧
      ∑ i : Fin 2, ∑ j : Fin 2, Gsh i j ^ 2 = 1 ∧
      ((1024 * 1024) ^ 2 : ℕ) = 524288 * (1024 ^ 2 + 1024 ^ 2)) ∧
    (|1 - (1 / 2 : ℝ) * 10| = 4 ∧
      (∀ (lamSeq : ℕ → ℝ) (θ : ℕ → ℝ),
        (∀ t, 0 ≤ lamSeq t ∧ lamSeq t ≤ 10 / (1 + (1 / 2 : ℝ) * (t : ℝ))) →
        (∀ t, θ (t + 1) = (1 - warmupLR (1 / 2) 10 t * lamSeq t) * θ t) →
        ∀ t, |θ (t + 1)| ≤ |θ t|)) ∧
    (let g : Fin 2 → ℝ := ![10, -2]
      let mean : ℝ := (2 : ℝ)⁻¹ * ∑ k : Fin 2, g k
      let macroClip : ℝ := gradClip_o12 2 mean
      let microClipMean : ℝ := (2 : ℝ)⁻¹ * ∑ k : Fin 2, gradClip_o12 2 (g k)
      mean = 4 ∧ macroClip = 2 ∧ microClipMean = 0)

```

### `O14` — O14 (`O01 × O05 × O10 × O11 × D04 × D11` | Deepens `O-1`, `O-2`, `O-3`, `O-4`): — `Polyak–Ruppert` Optimal Variance (`σ² / (λ² T)`), `Adam` Scale Invariance & Armijo Line Search
*File*: `TheoryLab/NNSubRiemannian/O14PolyakAdamScaleAndArmijo.lean` (321 lines | 4 theorems, 0 lemmas, 3 defs)

```lean
theorem polyak_ruppert_variance_law {η lam σ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hσ : 0 < σ) (hstab : η * lam < 1) :
    let a := 1 - η * lam
    let vInf := sgdStatVar η lam σ
    (0 < a ∧ a < 1) ∧
    (vInf = η * σ ^ 2 / (lam * (2 - η * lam))) ∧
    (vInf * ((1 + a) / (1 - a)) = σ ^ 2 / lam ^ 2) ∧
    (∀ T : ℕ, 1 ≤ T → polyakVar T a vInf < σ ^ 2 / (lam ^ 2 * (T : ℝ))) ∧
    (∀ T : ℕ, 1 ≤ T → (2 - η * lam) / (η * lam) < (T : ℝ) → polyakVar T a vInf < vInf)

theorem adam_scale_invariance_and_damping {mHat vHat : ℝ} (hv : 0 < vHat) :
    (∀ c : ℝ, 0 < c → adamStep (c * mHat) (c ^ 2 * vHat) 0 = adamStep mHat vHat 0) ∧
    (|mHat| = Real.sqrt vHat → |adamStep mHat vHat 0| = 1) ∧
    (∀ {ε : ℝ}, 0 < ε → mHat ≠ 0 →
      (|adamStep mHat vHat ε| < |adamStep mHat vHat 0|) ∧
      (∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ →
        |adamStep (c₁ * mHat) (c₁ ^ 2 * vHat) ε| < |adamStep (c₂ * mHat) (c₂ ^ 2 * vHat) ε|) ∧
      (∀ c : ℝ, 0 < c → c * Real.sqrt vHat = ε →
        |adamStep (c * mHat) (c ^ 2 * vHat) ε| = |adamStep mHat vHat 0| / 2) ∧
      Tendsto (fun c : ℝ => |adamStep (c * mHat) (c ^ 2 * vHat) ε|)
        atTop (𝓝 |adamStep mHat vHat 0|))

theorem armijo_backtracking_termination {L gSq c₁ η₀ ρ fx : ℝ}
    (hL : 0 < L) (hg : 0 < gSq) (_hc1_0 : 0 < c₁) (hc1_1 : c₁ < 1)
    (hη₀ : 0 < η₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ η : ℝ, 0 < η → η ≤ 2 * (1 - c₁) / L →
      fx - η * gSq + (L * η ^ 2 / 2) * gSq ≤ fx - c₁ * η * gSq) ∧
    (∃ k : ℕ, η₀ * ρ ^ k ≤ 2 * (1 - c₁) / L) ∧
    (∀ k : ℕ, η₀ * ρ ^ k ≤ 2 * (1 - c₁) / L →
      fx - (η₀ * ρ ^ k) * gSq + (L * (η₀ * ρ ^ k) ^ 2 / 2) * gSq ≤
        fx - c₁ * (η₀ * ρ ^ k) * gSq)

theorem polyak_adam_armijo_o14_witness :
    (sgdStatVar 1 (1 / 10) 1 = 100 / 19 ∧
      polyakVar 1000 (1 - 1 * (1 / 10)) (sgdStatVar 1 (1 / 10) 1) < 1 / 10) ∧
    (adamStep 1 1 0 = 1 ∧ adamStep 1 1 1 = 1 / 2 ∧
      adamStep (100 * 1) (100 ^ 2 * 1) 1 = 100 / 101) ∧
    (∀ (fx gSq : ℝ), 0 < gSq →
      fx - (1 * (1 / 2 : ℝ) ^ 2) * gSq + (4 * (1 * (1 / 2 : ℝ) ^ 2) ^ 2 / 2) * gSq ≤
        fx - (1 / 2) * (1 * (1 / 2 : ℝ) ^ 2) * gSq)

```

### `O15` — O15 (`O02 × O03 × O05 × O11 × O12 × O14` | Deepens `O-1`, `O-2`, `O-3`, `O-5`): — `SignSGD` `ℓ_∞` Duality, `Heavy-Ball` Critical Damping & Decoupled Weight-Decay Absorbing Ball
*File*: `TheoryLab/NNSubRiemannian/O15SignSGDCritDampAndWDEnvelope.lean` (267 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem signsgd_linf_duality {n : ℕ} (g d : Fin n → ℝ) :
    ((∀ i, |d i| ≤ 1) → ∑ i : Fin n, g i * d i ≤ l1Norm_o15 g) ∧
    ((∀ i, |vecSign (g i)| ≤ 1) ∧ ∑ i : Fin n, g i * vecSign (g i) = l1Norm_o15 g) ∧
    (Real.sqrt (l2NormSq g) ≤ l1Norm_o15 g ∧ l1Norm_o15 g ≤ Real.sqrt (n : ℝ) * Real.sqrt (l2NormSq g))

theorem heavy_ball_critical_damping {η lam : ℝ} (hpos : 0 < η * lam) (hlt : η * lam < 1) :
    let rStar := 1 - Real.sqrt (η * lam)
    let βStar := rStar ^ 2
    (∀ r : ℝ, hbCharPoly_o15 η lam βStar r = (r - rStar) ^ 2) ∧
    ((1 - η * lam + βStar) ^ 2 - 4 * βStar = 0) ∧
    (0 < rStar ∧ rStar < 1 - η * lam ∧ 1 - η * lam < 1) ∧
    (∀ x : ℕ → ℝ, x 0 = 1 → x 1 = 1 →
      (∀ t : ℕ, x (t + 2) = (1 - η * lam + βStar) * x (t + 1) - βStar * x t) →
      ∀ t : ℕ, x t = rStar ^ t * (1 + (t : ℝ) * (1 - rStar) / rStar))

theorem decoupled_wd_absorbing_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w u : ℕ → E) {η lam B : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hstab : η * lam < 1) (hB : 0 ≤ B)
    (hu : ∀ t, ‖u t‖ ≤ B)
    (hstep : ∀ t, w (t + 1) = (1 - η * lam) • w t - η • u t) :
    (∀ t : ℕ, ‖w t‖ ≤ (1 - η * lam) ^ t * ‖w 0‖ + (B / lam) * (1 - (1 - η * lam) ^ t)) ∧
    (∀ t : ℕ, ‖w t‖ ≤ (1 - η * lam) ^ t * ‖w 0‖ + B / lam) ∧
    (‖w 0‖ ≤ B / lam → ∀ t : ℕ, ‖w t‖ ≤ B / lam)

theorem signsgd_hb_wd_o15_witness :
    (let g : Fin 2 → ℝ := ![3, -4];
      ∑ i : Fin 2, g i * vecSign (g i) = 7 ∧ Real.sqrt (l2NormSq g) = 5 ∧
      Real.sqrt (l2NormSq g) < l1Norm_o15 g) ∧
    (let rStar := 1 - Real.sqrt (1 / 4 : ℝ);
      rStar = 1 / 2 ∧ rStar ^ 2 = 1 / 4 ∧ rStar < 1 - (1 / 4 : ℝ) ∧
      ∀ x : ℕ → ℝ, x 0 = 1 → x 1 = 1 →
        (∀ t, x (t + 2) = (1 - (1 / 4 : ℝ) + rStar ^ 2) * x (t + 1) - rStar ^ 2 * x t) →
        x 2 = 3 / 4) ∧
    (∀ (w u : ℕ → ℝ), (∀ t, |u t| ≤ 1) →
      (∀ t, w (t + 1) = (1 - (1 / 4 : ℝ) * (1 / 2)) * w t - (1 / 4) * u t) →
      |w 0| ≤ 2 → ∀ t, |w t| ≤ 2)

```

### `O16` — O16 (`O01 × O06 × O10 × O11 × D09` | Deepens `O-2`, `O-3`, `O-4`, `O-5`): — `LAMB` Layerwise Trust Ratio, `EMA` Bias-Correction Exactness & `NAG` vs. `Heavy-Ball` Critical-Step Pha
*File*: `TheoryLab/NNSubRiemannian/O16LambEmaAndNagPhase.lean` (456 lines | 5 theorems, 0 lemmas, 5 defs)

```lean
theorem lamb_trust_ratio_scaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w u : E} {η : ℝ} (hη : 0 ≤ η) (hw : w ≠ 0) (hu : u ≠ 0) :
    0 < lambTrustRatio w u ∧
    ‖lambStep η w u‖ = η * ‖w‖ ∧
    ‖lambStep η w u‖ / ‖w‖ = η ∧
    (∀ c : ℝ, 0 < c → lambStep η w (c • u) = lambStep η w u) ∧
    (∀ M : ℝ, 0 < M →
      0 < lambCappedTrust M w u ∧
      lambCappedTrust M w u ≤ M ∧
      ‖lambCappedStep η M w u‖ = η * min ‖w‖ (M * ‖u‖) ∧
      ‖lambCappedStep η M w u‖ ≤ η * ‖w‖ ∧
      ‖lambCappedStep η M w u‖ ≤ η * M * ‖u‖ ∧
      ‖lambCappedStep η M w u‖ / ‖w‖ ≤ η ∧
      (‖lambCappedStep η M w u‖ / ‖w‖ = η ↔ η = 0 ∨ ‖w‖ ≤ M * ‖u‖))

theorem lamb_wd_orthogonal_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w u : E} {η lam : ℝ} (hη : 0 ≤ η) (hw : w ≠ 0) (hu : u ≠ 0) (horth : inner ℝ w u = 0) :
    ‖(1 - η * lam) • w - lambStep η w u‖ ^ 2 = ((1 - η * lam) ^ 2 + η ^ 2) * ‖w‖ ^ 2

theorem ema_bias_correction_and_variance {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ t : ℕ, ∀ g : ℝ, emaIter β 0 (fun _ => g) t = (1 - β ^ t) * g) ∧
    (∀ t : ℕ, 1 ≤ t → ∀ g : ℝ, emaIter β 0 (fun _ => g) t / (1 - β ^ t) = g) ∧
    (∀ t : ℕ, 1 ≤ t → emaVarFactorFinite β t / (1 - β ^ t) ^ 2 = emaBiasCorrVarFactor β t) ∧
    (∀ {S : Type*} [Fintype S] (p : S → ℝ) (ξ : ℕ → S → ℝ) {σsq : ℝ},
      (∀ k, ensVar p (ξ k) = σsq) →
      (∀ i j, i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) →
      ∀ t : ℕ, 1 ≤ t →
        ensVar p (fun ω => emaIter β 0 (fun k => ξ k ω) t / (1 - β ^ t)) =
          emaBiasCorrVarFactor β t * σsq) ∧
    (emaBiasCorrVarFactor β 1 = 1) ∧
    (∀ t : ℕ, 1 ≤ t →
      emaVarFactor β ≤ emaBiasCorrVarFactor β t ∧
      emaBiasCorrVarFactor β t ≤ 1 ∧
      (0 < β → emaVarFactor β < emaBiasCorrVarFactor β t) ∧
      (0 < β → 2 ≤ t → emaBiasCorrVarFactor β t < 1)) ∧
    (0 < β → ∀ t : ℕ, 1 ≤ t → emaBiasCorrVarFactor β (t + 1) < emaBiasCorrVarFactor β t) ∧
    Tendsto (fun t : ℕ => emaBiasCorrVarFactor β t) atTop (nhds (emaVarFactor β))

theorem nag_vs_heavyball_critical_step {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ z : ℝ, nagCharPoly β 1 z = z ^ 2) ∧
    (((1 - (1 : ℝ)) * (1 + β)) ^ 2 - 4 * (β * (1 - 1)) = 0) ∧
    (∀ z : ℂ, z ^ 2 - (((1 - (1 : ℝ)) * (1 + β) : ℝ) : ℂ) * z + ((β * (1 - 1) : ℝ) : ℂ) = 0 →
      z = 0) ∧
    (∀ x : ℕ → ℝ,
      (∀ t : ℕ, x (t + 2) = (1 - 1) * (1 + β) * x (t + 1) - β * (1 - 1) * x t) →
      ∀ t : ℕ, x (t + 2) = 0) ∧
    (β ^ 2 - 4 * β = β * (β - 4) ∧ β ^ 2 - 4 * β < 0) ∧
    (∀ μ : ℂ, hbCharPoly β 1 μ = 0 → μ.im ≠ 0 ∧ ‖μ‖ = Real.sqrt β) ∧
    (0 < Real.sqrt β ∧ Real.sqrt β < 1) ∧
    (∀ x : ℕ → ℝ, x 0 = 1 → x 1 = 0 →
      (∀ t : ℕ, x (t + 2) = (1 + β - 1) * x (t + 1) - β * x t) →
      x 2 = -β ∧ x 2 ≠ 0) ∧
    (∀ s : ℝ,
      ((1 - s) * (1 + β)) ^ 2 - 4 * (β * (1 - s)) = (1 - s) * ((1 - s) * (1 + β) ^ 2 - 4 * β) ∧
      (1 < s → 0 < ((1 - s) * (1 + β)) ^ 2 - 4 * (β * (1 - s))))

theorem lamb_ema_nag_o16_witness :
    (let w : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![3, 4]
     let u : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![6, -8]
     lambTrustRatio w u = 1 / 2 ∧
     ‖lambStep (1 / 10) w u‖ / ‖w‖ = 1 / 10 ∧
     lambStep (1 / 10) w ((7 : ℝ) • u) = lambStep (1 / 10) w u ∧
     ‖lambCappedStep (1 / 10) (1 / 4) w u‖ = 1 / 4 ∧
     ‖lambCappedStep (1 / 10) (1 / 4) w u‖ / ‖w‖ = 1 / 20) ∧
    (1 / (1 - (9 / 10 : ℝ) ^ 1) = 10 ∧
     emaBiasCorrVarFactor (9 / 10) 1 = 1 ∧
     1 / (1 - (9 / 10 : ℝ) ^ 10) = (10 : ℝ) ^ 10 / 6513215599 ∧
     emaBiasCorrVarFactor (9 / 10) 10 =
       ((10 : ℝ) ^ 10 + 9 ^ 10) / (19 * ((10 : ℝ) ^ 10 - 9 ^ 10)) ∧
     (1 / 19 : ℝ) < emaBiasCorrVarFactor (9 / 10) 10 ∧
     emaBiasCorrVarFactor (9 / 10) 10 < 1) ∧
    ((9 / 10 : ℝ) ^ 2 - 4 * (9 / 10) = -279 / 100 ∧
     (∀ μ : ℂ, hbCharPoly (9 / 10) 1 μ = 0 → μ.im ≠ 0 ∧ ‖μ‖ = Real.sqrt (9 / 10)) ∧
     (∀ x : ℕ → ℝ, x 0 = 1 → x 1 = 0 →
       (∀ t : ℕ, x (t + 2) = (1 + (9 / 10) - 1) * x (t + 1) - (9 / 10) * x t) →
       x 2 = -(9 / 10)) ∧
     (∀ x : ℕ → ℝ,
       (∀ t : ℕ, x (t + 2) = (1 - 1) * (1 + (9 / 10)) * x (t + 1) - (9 / 10) * (1 - 1) * x t) →
       x 2 = 0))

```

### `O17` — O17 (`O01 × O03 × O08 × O10 × O14 × O15 × O16` | Deepens `O-1`, `O-2`, `O-3`, `O-4`): — Hilbert-Space `L`-Smooth Descent & `O(1/T)` Stationarity, `Polyak` Step Size Contraction & `
*File*: `TheoryLab/NNSubRiemannian/O17SmoothPolyakAndAdamEnv.lean` (322 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem hilbert_lsmooth_descent_and_stationarity {L : ℝ} (hL : 0 < L) :
    (∀ η : ℝ, η * (1 - L * η / 2) ≤ 1 / (2 * L) ∧
      (η * (1 - L * η / 2) = 1 / (2 * L) ↔ η = 1 / L) ∧
      (0 < η * (1 - L * η / 2) ↔ 0 < η ∧ η < 2 / L)) ∧
    ((2 / L) * (1 - L * (2 / L) / 2) = 0) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (x g : E) (η : ℝ),
      f (x - η • g) ≤ f x - η * ‖g‖ ^ 2 + (L / 2) * ‖η • g‖ ^ 2 →
      f (x - η • g) ≤ f x - η * (1 - L * η / 2) * ‖g‖ ^ 2) ∧
    (∀ (fVal gNormSq : ℕ → ℝ) (fStar η : ℝ) (T : ℕ),
      1 ≤ T → 0 < η → η < 2 / L →
      (∀ t : ℕ, fStar ≤ fVal t) →
      (∀ t : ℕ, fVal (t + 1) ≤ fVal t - η * (1 - L * η / 2) * gNormSq t) →
      (∑ t ∈ Finset.range T, gNormSq t ≤ 2 * (fVal 0 - fStar) / (η * (2 - L * η))) ∧
      (∃ t ∈ Finset.range T,
        gNormSq t ≤ 2 * (fVal 0 - fStar) / ((T : ℝ) * η * (2 - L * η))))

theorem hilbert_polyak_step_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ (x xStar g : E) (fx fStar : ℝ),
      g ≠ 0 → fStar ≤ fx → fx - fStar ≤ inner ℝ g (x - xStar) →
      let η := (fx - fStar) / ‖g‖ ^ 2
      ‖(x - η • g) - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - (fx - fStar) ^ 2 / ‖g‖ ^ 2) ∧
    (∀ (x : ℕ → E) (xStar : E) {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 →
      (∀ t : ℕ, ‖x (t + 1) - xStar‖ ^ 2 ≤ (1 - ρ) * ‖x t - xStar‖ ^ 2) →
      ∀ T : ℕ, ‖x T - xStar‖ ^ 2 ≤ (1 - ρ) ^ T * ‖x 0 - xStar‖ ^ 2)

theorem adam_ema_linf_envelope (g : ℕ → ℝ) {G β₁ β₂ ε : ℝ}
    (hG : 0 ≤ G) (hg : ∀ k, |g k| ≤ G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t) :
    let m := emaIter β₁ 0 g t
    let v := emaIter β₂ 0 (fun k => (g k) ^ 2) t
    let mHat := m / (1 - β₁ ^ t)
    let vHat := v / (1 - β₂ ^ t)
    |m| ≤ (1 - β₁ ^ t) * G ∧
    |mHat| ≤ G ∧
    0 ≤ v ∧ v ≤ (1 - β₂ ^ t) * G ^ 2 ∧
    0 ≤ vHat ∧ vHat ≤ G ^ 2 ∧
    |mHat| / (Real.sqrt vHat + ε) ≤ G / ε

theorem smooth_polyak_adam_o17_witness :
    ((1 / 4 : ℝ) * (1 - 4 * (1 / 4) / 2) = 1 / 8 ∧
     (1 / 2 : ℝ) * (1 - 4 * (1 / 2) / 2) = 0 ∧
     ∀ (fVal gNormSq : ℕ → ℝ) (fStar : ℝ),
       (∀ t, fStar ≤ fVal t) →
       (∀ t, fVal (t + 1) ≤ fVal t - (1 / 4) * (1 - 4 * (1 / 4) / 2) * gNormSq t) →
       ∃ t ∈ Finset.range 10, gNormSq t ≤ (4 / 5) * (fVal 0 - fStar)) ∧
    (let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 4]
     let g₀ : EuclideanSpace ℝ (Fin 2) := (4 : ℝ) • x₀
     let f₀ : ℝ := 2 * ‖x₀‖ ^ 2
     let η₀ : ℝ := f₀ / ‖g₀‖ ^ 2
     f₀ = 50 ∧ η₀ = 1 / 8 ∧
     ‖x₀ - η₀ • g₀‖ ^ 2 = 25 / 4 ∧
     ‖x₀ - η₀ • g₀‖ ^ 2 ≤ ‖x₀‖ ^ 2 - f₀ ^ 2 / ‖g₀‖ ^ 2) ∧
    (∀ g : ℕ → ℝ, (∀ k, |g k| ≤ 5) →
      let mHat := emaIter (9 / 10) 0 g 10 / (1 - (9 / 10 : ℝ) ^ 10)
      let vHat := emaIter (99 / 100) 0 (fun k => (g k) ^ 2) 10 / (1 - (99 / 100 : ℝ) ^ 10)
      vHat ≤ 25 ∧ |mHat| / (Real.sqrt vHat + 1 / 2) ≤ 10)

```

### `O18` — O18 (`O01 × O04 × O05 × O12 × O15 × O16 × O17` | Deepens `O-1`, `O-2`, `O-3`, `O-5`): — Hilbert `Gradient Clipping` Projection Optimality, `AdaGrad` Telescoping Bound & `Newton–Sch
*File*: `TheoryLab/NNSubRiemannian/O18ClipAdaGradAndNS3.lean` (258 lines | 4 theorems, 0 lemmas, 3 defs)

```lean
theorem hilbert_grad_clip_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} (hC : 0 < C) (g : E) :
    (‖gradClip C g‖ ≤ C ∧ (‖gradClip C g‖ = C ↔ C ≤ ‖g‖)) ∧
    (∀ v : E, ‖v‖ ≤ C → inner ℝ (g - gradClip C g) (v - gradClip C g) ≤ 0) ∧
    (∀ v : E, ‖v‖ ≤ C → ‖g - gradClip C g‖ ≤ ‖g - v‖ ∧
      (C < ‖g‖ → v ≠ gradClip C g → ‖g - gradClip C g‖ < ‖g - v‖)) ∧
    (inner ℝ g (gradClip C g) = min ‖g‖ C * ‖g‖)

theorem adagrad_telescoping_bound (g : ℕ → ℝ) {ε : ℝ}
    (hg : ∀ k, 0 ≤ g k) (hε : 0 < ε) :
    (∀ t : ℕ, g t / Real.sqrt (ε + cumEnergy g (t + 1)) ≤
      2 * (Real.sqrt (ε + cumEnergy g (t + 1)) - Real.sqrt (ε + cumEnergy g t))) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, g t / Real.sqrt (ε + cumEnergy g (t + 1)) ≤
      2 * (Real.sqrt (ε + cumEnergy g T) - Real.sqrt ε)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, g t / Real.sqrt (ε + cumEnergy g (t + 1)) ≤
      2 * Real.sqrt (cumEnergy g T))

theorem newton_schulz_ns3_quadratic :
    (∀ x : ℝ, 1 - ns3Step x = (1 - x) ^ 2 * (2 + x) / 2) ∧
    (ns3Step 1 = 1) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      x ≤ ns3Step x ∧ ns3Step x ≤ 1 ∧
      0 ≤ 1 - ns3Step x ∧ 1 - ns3Step x ≤ (3 / 2) * (1 - x) ^ 2)

theorem clip_adagrad_ns3_o18_witness :
    (let g : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 8]
     let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 5]
     gradClip 5 g = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 4] ∧
     ‖g - gradClip 5 g‖ < ‖g - v‖) ∧
    (∑ t ∈ Finset.range 4, (1 : ℝ) / Real.sqrt (1 + cumEnergy (fun _ => (1 : ℝ)) (t + 1)) ≤
       2 * (Real.sqrt 5 - 1) ∧
     ∑ t ∈ Finset.range 4, (1 : ℝ) / Real.sqrt (1 + cumEnergy (fun _ => (1 : ℝ)) (t + 1)) ≤ 4) ∧
    (ns3Step (1 / 2) = 11 / 16 ∧
     1 - ns3Step (1 / 2) = 5 / 16 ∧
     1 - ns3Step (1 / 2) ≤ (3 / 2) * (1 - (1 / 2 : ℝ)) ^ 2)

```

### `O19` — O19 (`O01 × O04 × O15 × O16 × O17 × O18 × D16` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Hilbert Firm Non-Expansive Projected Subgradient `O(1/√T)` Regret, `NS-3` Multi-Step 
*File*: `TheoryLab/NNSubRiemannian/O19ProjSubgradNS3IterAndCond.lean` (372 lines | 5 theorems, 0 lemmas, 3 defs)

```lean
theorem hilbert_grad_clip_firm_nonexp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} (hC : 0 < C) (x y : E) :
    ‖gradClip C x - gradClip C y‖ ^ 2 +
        ‖(x - gradClip C x) - (y - gradClip C y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 ∧
    ‖gradClip C x - gradClip C y‖ ≤ ‖x - y‖

theorem hilbert_proj_subgrad_regret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} (hC : 0 < C) (x g : ℕ → E) (xStar : E) (hxStar : ‖xStar‖ ≤ C) :
    (∀ {η : ℝ}, 0 < η → ∀ T : ℕ,
      (∀ t < T, x (t + 1) = gradClip C (x t - η • g t)) →
      ∑ t ∈ Finset.range T, inner ℝ (g t) (x t - xStar) ≤
        ‖x 0 - xStar‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2) ∧
    (∀ {D G : ℝ} {T : ℕ}, 0 < D → 0 < G → 1 ≤ T →
      let η := D / (G * Real.sqrt T)
      ‖x 0 - xStar‖ ≤ D →
      (∀ t < T, ‖g t‖ ≤ G) →
      (∀ t < T, x (t + 1) = gradClip C (x t - η • g t)) →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, inner ℝ (g t) (x t - xStar) ≤
        D * G / Real.sqrt T)

theorem ns3_multistep_quadratic_rate :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ T : ℕ,
      x ≤ ns3Iter x T ∧ ns3Iter x T ≤ 1 ∧
      0 ≤ 1 - ns3Iter x T ∧
      1 - ns3Iter x T ≤ (2 / 3) * ((3 / 2) * (1 - x)) ^ (2 ^ T)) ∧
    (∀ x : ℝ, 1 / 3 < x → x ≤ 1 →
      0 ≤ (3 / 2) * (1 - x) ∧ (3 / 2) * (1 - x) < 1)

theorem gd_vs_hb_cond_separation {κ : ℝ} (hκ : 1 < κ) :
    (0 < hbCondRate κ ∧ hbCondRate κ < gdCondRate κ ∧ gdCondRate κ < 1) ∧
    ((1 - hbCondRate κ) / (1 - gdCondRate κ) = (κ + 1) / (Real.sqrt κ + 1) ∧
      Real.sqrt κ / 2 < (κ + 1) / (Real.sqrt κ + 1)) ∧
    (∀ T : ℕ,
      hbCondRate κ ^ T ≤ Real.exp (-2 * (T : ℝ) / (Real.sqrt κ + 1)) ∧
      gdCondRate κ ^ T ≤ Real.exp (-2 * (T : ℝ) / (κ + 1)))

theorem psgd_ns3_cond_o19_witness :
    (let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 8]
     let y : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 10]
     ‖gradClip 5 x - gradClip 5 y‖ ^ 2 = 10 ∧
     ‖(x - gradClip 5 x) - (y - gradClip 5 y)‖ ^ 2 = 10 ∧
     ‖x - y‖ ^ 2 = 40 ∧
     ‖gradClip 5 x - gradClip 5 y‖ ^ 2 + ‖(x - gradClip 5 x) - (y - gradClip 5 y)‖ ^ 2 ≤
       ‖x - y‖ ^ 2) ∧
    (ns3Iter (1 / 2) 1 = 11 / 16 ∧
     1 - ns3Iter (1 / 2) 3 ≤ 2187 / 32768 ∧
     (2187 / 32768 : ℝ) < 1 / 14) ∧
    (hbCondRate 100 = 9 / 11 ∧ gdCondRate 100 = 99 / 101 ∧
     (1 - hbCondRate 100) / (1 - gdCondRate 100) = 101 / 11 ∧
     (9 : ℝ) < (1 - hbCondRate 100) / (1 - gdCondRate 100))

```

### `O20` — O20 (`O01 × O02 × O15 × O17 × O18 × O19 × D15 × D16` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Hilbert Co-Coercive `(μ, L)`-GD Contraction (Grounding `O19.gdCondRate`), Proje
*File*: `TheoryLab/NNSubRiemannian/O20CoCoerciveFWAndKLProx.lean` (412 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem hilbert_sc_smooth_gd_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (g : E → E) (xStar : E) (hgStar : g xStar = 0)
    (hcoco : ∀ x : E,
      (μ * L / (μ + L)) * ‖x - xStar‖ ^ 2 + (1 / (μ + L)) * ‖g x - g xStar‖ ^ 2 ≤
        inner ℝ (g x - g xStar) (x - xStar)) :
    (∀ (η : ℝ) (x : E), 0 < η → η ≤ 2 / (L + μ) →
      ‖(x - η • g x) - xStar‖ ^ 2 ≤ (1 - 2 * η * μ * L / (μ + L)) * ‖x - xStar‖ ^ 2) ∧
    (∀ x : E,
      let ηStar := 2 / (L + μ)
      ‖(x - ηStar • g x) - xStar‖ ≤ gdCondRate (L / μ) * ‖x - xStar‖) ∧
    (∀ (x : ℕ → E) (T : ℕ),
      (∀ t < T, x (t + 1) = x t - (2 / (L + μ)) • g (x t)) →
      ‖x T - xStar‖ ≤ gdCondRate (L / μ) ^ T * ‖x 0 - xStar‖)

theorem hilbert_frank_wolfe_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (x s : ℕ → E) (xStar : E) {L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (T : ℕ)
    (hsmooth : ∀ u v : E, f v ≤ f u + inner ℝ (g u) (v - u) + (L / 2) * ‖v - u‖ ^ 2)
    (hconv : ∀ u : E, f u + inner ℝ (g u) (xStar - u) ≤ f xStar)
    (hstep : ∀ t < T,
      let γ := (2 : ℝ) / ((t : ℝ) + 2)
      x (t + 1) = (1 - γ) • x t + γ • s t)
    (hdiam : ∀ t < T, ‖s t - x t‖ ≤ D)
    (hlmo : ∀ t < T, inner ℝ (g (x t)) (s t - x t) ≤ inner ℝ (g (x t)) (xStar - x t)) :
    (∀ t : ℕ, 1 ≤ t → t ≤ T →
      f (x t) - f xStar ≤ 2 * L * D ^ 2 / ((t : ℝ) + 2)) ∧
    (1 ≤ T → f (x T) - f xStar ≤ 2 * L * D ^ 2 / ((T : ℝ) + 2))

theorem kl_prox_exact_softmax {K : ℕ} (hK : 1 ≤ K) (q g : Fin K → ℝ) (η : ℝ)
    (hq : ∀ i, 0 < q i) (hsq : ∑ i : Fin K, q i = 1) :
    let pStar := klProxDist q g η
    (0 < klProxZ q g η ∧ (∀ i, 0 < pStar i) ∧ ∑ i : Fin K, pStar i = 1) ∧
    (∀ p : Fin K → ℝ, (∀ i, 0 < p i) → ∑ i : Fin K, p i = 1 →
      ((η * ∑ i : Fin K, p i * g i + klDiv p q) -
        (η * ∑ i : Fin K, pStar i * g i + klDiv pStar q) = klDiv p pStar) ∧
      0 ≤ klDiv p pStar ∧
      (klDiv p pStar = 0 ↔ p = pStar))

theorem coco_fw_klprox_o20_witness :
    (gdCondRate 3 = 1 / 2 ∧
     let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun v => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, 3 * v 1]
     let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
     let x₁ : EuclideanSpace ℝ (Fin 2) := x₀ - ((2 : ℝ) / (3 + 1)) • g x₀
     ‖x₁‖ ≤ gdCondRate (3 / 1) * ‖x₀‖ ∧
     ‖x₁‖ ^ 2 = (1 / 4 : ℝ) * ‖x₀‖ ^ 2) ∧
    (2 * (2 : ℝ) * 1 ^ 2 / ((8 : ℝ) + 2) = 2 / 5 ∧
     let f : ℝ → ℝ := fun u => u ^ 2
     let g : ℝ → ℝ := fun u => 2 * u
     let x : ℕ → ℝ := fun t => if t = 0 then 1 else -1 / 2
     let s : ℕ → ℝ := fun _ => -1 / 2
     f (x 1) = 1 / 4 ∧ f (x 1) - f 0 ≤ 2 * 2 * (3 / 2 : ℝ) ^ 2 / ((1 : ℝ) + 2) ∧
     ‖s 0 - x 0‖ ≤ 3 / 2 ∧ inner ℝ (g (x 0)) (s 0 - x 0) ≤ inner ℝ (g (x 0)) (0 - x 0)) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let g : Fin 2 → ℝ := ![0, 1]
     klProxZ q g (Real.log 2) = 3 / 4 ∧
     klProxDist q g (Real.log 2) 0 = 2 / 3 ∧
     klProxDist q g (Real.log 2) 1 = 1 / 3)

```

### `O21` — O21 (`O01 × O02 × O04 × O15 × O17 × O18 × O19 × O20 × A20` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Hilbert `Proximal-Point` Firm Non-Expansiveness & Unconditional Contracti
*File*: `TheoryLab/NNSubRiemannian/O21ProxComplexityAndRoPEGauge.lean` (233 lines | 4 theorems, 0 lemmas, 1 defs)

```lean
theorem hilbert_proximal_firm_nonexp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E → E) {η : ℝ} (hη : 0 < η) {u v x y : E}
    (hu : u + η • T u = x) (hv : v + η • T v = y) :
    (0 ≤ inner ℝ (T u - T v) (u - v) →
      ‖u - v‖ ^ 2 + ‖(x - u) - (y - v)‖ ^ 2 ≤ ‖x - y‖ ^ 2 ∧
      ‖u - v‖ ≤ ‖x - y‖) ∧
    (∀ {μ : ℝ}, 0 < μ → μ * ‖u - v‖ ^ 2 ≤ inner ℝ (T u - T v) (u - v) →
      ‖u - v‖ ≤ (1 / (1 + η * μ)) * ‖x - y‖)

theorem iter_complexity_sqrt_kappa_law {κ ε : ℝ} (hκ : 1 < κ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ T : ℕ, ((κ + 1) / 2) * Real.log (1 / ε) ≤ (T : ℝ) → gdCondRate κ ^ T ≤ ε) ∧
    (∀ T : ℕ, ((Real.sqrt κ + 1) / 2) * Real.log (1 / ε) ≤ (T : ℝ) → hbCondRate κ ^ T ≤ ε) ∧
    ((((κ + 1) / 2) * Real.log (1 / ε)) / (((Real.sqrt κ + 1) / 2) * Real.log (1 / ε)) =
        (κ + 1) / (Real.sqrt κ + 1) ∧
      Real.sqrt κ / 2 < (κ + 1) / (Real.sqrt κ + 1))

theorem rope_gd_equivariance {F : ℕ} (ω : Fin F → ℝ) (p η : ℝ) (q g : Fin F → ℝ × ℝ) :
    ropeApply ω p (ropeGDStep η q g) = ropeGDStep η (ropeApply ω p q) (ropeApply ω p g) ∧
    ropeSqNorm (ropeApply ω p g) = ropeSqNorm g ∧
    ropeSqNorm (ropeApply ω p (ropeGDStep η q g)) = ropeSqNorm (ropeGDStep η q g)

theorem prox_complexity_rope_o21_witness :
    (let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 6]
     let u : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 2]
     ‖u‖ ≤ (1 / (1 + (1 : ℝ) * 2)) * ‖x‖ ∧ ‖u‖ ^ 2 = (1 / 9 : ℝ) * ‖x‖ ^ 2) ∧
    (((100 + 1 : ℝ) / 2) * Real.log (1 / Real.exp (-2)) = 101 ∧
     ((Real.sqrt 100 + 1) / 2) * Real.log (1 / Real.exp (-2)) = 11 ∧
     gdCondRate 100 ^ 101 ≤ Real.exp (-2) ∧
     hbCondRate 100 ^ 11 ≤ Real.exp (-2)) ∧
    (let ω : Fin 2 → ℝ := ![1, 2]
     let q : Fin 2 → ℝ × ℝ := ![(1, 2), (3, 4)]
     let g : Fin 2 → ℝ × ℝ := ![(2, -1), (0, 5)]
     ropeApply ω 3 (ropeGDStep (1 / 4) q g) =
       ropeGDStep (1 / 4) (ropeApply ω 3 q) (ropeApply ω 3 g) ∧
     ropeSqNorm (ropeApply ω 3 g) = 30)

```

### `O22` — O22 (`O01 × O02 × O15 × O17 × O18 × O19 × O20 × O21 × A21` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Hilbert `Mann–Krasnoselskii` Over-Relaxed (`λ ∈ (0, 2)`) Fejér Monotonici
*File*: `TheoryLab/NNSubRiemannian/O22MannOverRelaxAndKLSoup.lean` (257 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem hilbert_mann_fejer_monotone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E → E) (x : ℕ → E) (xStar : E) {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) (T : ℕ)
    (hfirm : ∀ u : E, ‖P u - xStar‖ ^ 2 + ‖u - P u‖ ^ 2 ≤ ‖u - xStar‖ ^ 2)
    (hstep : ∀ t < T, x (t + 1) = (1 - lam) • x t + lam • P (x t)) :
    (∀ t < T, ‖x (t + 1) - xStar‖ ^ 2 ≤
      ‖x t - xStar‖ ^ 2 - ((2 - lam) / lam) * ‖x (t + 1) - x t‖ ^ 2) ∧
    (∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (lam / (2 - lam)) * ‖x 0 - xStar‖ ^ 2) ∧
    (1 ≤ T → ∃ t < T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (lam / ((2 - lam) * (T : ℝ))) * ‖x 0 - xStar‖ ^ 2)

theorem gradclip_overrelaxed_fejer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C lam : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam2 : lam < 2)
    (x : ℕ → E) (xStar : E) (hxStar : ‖xStar‖ ≤ C) (T : ℕ)
    (hstep : ∀ t < T, x (t + 1) = (1 - lam) • x t + lam • gradClip C (x t)) :
    (∀ t < T, ‖x (t + 1) - xStar‖ ^ 2 ≤
      ‖x t - xStar‖ ^ 2 - ((2 - lam) / lam) * ‖x (t + 1) - x t‖ ^ 2) ∧
    (∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (lam / (2 - lam)) * ‖x 0 - xStar‖ ^ 2) ∧
    (1 ≤ T → ∃ t < T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (lam / ((2 - lam) * (T : ℝ))) * ‖x 0 - xStar‖ ^ 2)

theorem lora_soup_optimal_kl_merge {M m r n : ℕ} (hM : 1 ≤ M)
    (q ℓ : Fin M → ℝ) (η : ℝ) (hq : ∀ s, 0 < q s) (hsq : ∑ s : Fin M, q s = 1)
    (B : Fin M → Fin m → Fin r → ℝ) (A : Fin M → Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    let wStar := klProxDist q ℓ η
    (∀ w : Fin M → ℝ, (∀ s, 0 < w s) → ∑ s : Fin M, w s = 1 →
      ((η * ∑ s : Fin M, w s * ℓ s + klDiv w q) -
        (η * ∑ s : Fin M, wStar s * ℓ s + klDiv wStar q) = klDiv w wStar) ∧
      0 ≤ klDiv w wStar ∧ (klDiv w wStar = 0 ↔ w = wStar)) ∧
    (∑ s : Fin M, wStar s * ∑ i : Fin m, loraAct (B s) (A s) x i ^ 2 =
      (∑ i : Fin m, loraSoupAct wStar B A x i ^ 2) +
        ∑ s : Fin M, wStar s * ∑ i : Fin m,
          (loraAct (B s) (A s) x i - loraSoupAct wStar B A x i) ^ 2) ∧
    (∑ i : Fin m, loraSoupAct wStar B A x i ^ 2 ≤
      (∑ s : Fin M, wStar s *
          (∑ i : Fin m, ∑ k : Fin r, B s i k ^ 2) *
          (∑ k : Fin r, ∑ j : Fin n, A s k j ^ 2)) *
        (∑ j : Fin n, x j ^ 2))

theorem mann_mirrormerge_o22_witness :
    (let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 8]
     let x₁ : EuclideanSpace ℝ (Fin 2) := (1 - (3 / 2 : ℝ)) • x₀ + (3 / 2 : ℝ) • gradClip 5 x₀
     ‖x₁‖ ^ 2 = 25 / 4 ∧ ‖x₀‖ ^ 2 = 100 ∧ ‖x₁ - x₀‖ ^ 2 = 225 / 4 ∧
     ‖x₁‖ ^ 2 ≤ ‖x₀‖ ^ 2 - ((2 - (3 / 2 : ℝ)) / (3 / 2 : ℝ)) * ‖x₁ - x₀‖ ^ 2) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ℓ : Fin 2 → ℝ := ![0, 1]
     klProxDist q ℓ (Real.log 2) 0 = 2 / 3 ∧
     klProxDist q ℓ (Real.log 2) 1 = 1 / 3) ∧
    ((3 / 2 : ℝ) / ((2 - 3 / 2) * 12) = 1 / 4)

```

### `O23` — O23 (`O01 × O02 × O15 × O17 × O18 × O19 × O20 × O21 × O22 × A22 × M22` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Temperature-Scaled `Boltzmann–KL` Mirror Step, `gradClip ∘ ce
*File*: `TheoryLab/NNSubRiemannian/O23BoltzmannMirrorClipCenterAndLSEStab.lean` (270 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem boltzmann_kl_prox_and_shift_invariance {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    let q : Fin K → ℝ := fun _ => 1 / (K : ℝ)
    let bz : Fin K → ℝ := fun i => β * z i
    klProxDist q (fun i => -z i) β = smaxVec bz ∧
    (∀ c : ℝ, klProxDist q (fun i => -(z i + c)) β = klProxDist q (fun i => -z i) β) ∧
    (∀ p : Fin K → ℝ, (∀ i, 0 < p i) → ∑ i : Fin K, p i = 1 →
      lseVec bz - (β * ∑ i : Fin K, p i * z i + finEnt p) = klDiv p (smaxVec bz) ∧
      β * ∑ i : Fin K, p i * z i + finEnt p ≤ lseVec bz ∧
      (β * ∑ i : Fin K, p i * z i + finEnt p = lseVec bz ↔ p = smaxVec bz))

theorem nonexp_comp_and_clip_center_contraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ (f g : E → E),
      (∀ x y : E, ‖f x - f y‖ ≤ ‖x - y‖) →
      (∀ x y : E, ‖g x - g y‖ ≤ ‖x - y‖) →
      ∀ x y : E, ‖f (g x) - f (g y)‖ ≤ ‖x - y‖) ∧
    (∀ {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 0 < C),
      (∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradClip C (centerVec x) - gradClip C (centerVec y)‖ ≤ ‖x - y‖) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖gradClip C (centerVec x)‖ ≤ C) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), vecMean (gradClip C (centerVec x)) = 0) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        gradClip C (centerVec (x + c • onesVec d)) = gradClip C (centerVec x)) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ C → vecMean x = 0 →
        gradClip C (centerVec x) = x))

theorem klprox_logz_linf_stability {K : ℕ} (hK : 1 ≤ K) (q g g' : Fin K → ℝ) (η δ : ℝ)
    (hq : ∀ i, 0 < q i) (hη : 0 < η) (hdiff : ∀ i, |g i - g' i| ≤ δ) :
    0 < klProxZ q g η ∧ 0 < klProxZ q g' η ∧
    |Real.log (klProxZ q g η) - Real.log (klProxZ q g' η)| ≤ η * δ

theorem boltzmann_clip_lse_o23_witness :
    (let q : Fin 4 → ℝ := fun _ => 1 / 4
     let z : Fin 4 → ℝ := ![1, 2, 3, 5]
     klProxDist q (fun i => -z i) 10 = smaxVec (fun i => 10 * z i) ∧
     klProxDist q (fun i => -(z i + 10)) 10 = klProxDist q (fun i => -z i) 10) ∧
    (let e := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 3) := e ![1, 4, 7]
     let y : EuclideanSpace ℝ (Fin 3) := e ![2, 5, 8]
     let v : EuclideanSpace ℝ (Fin 3) := e ![-3, 0, 3]
     ‖gradClip 5 (centerVec x) - gradClip 5 (centerVec y)‖ = 0 ∧
     ‖gradClip 5 (centerVec x) - gradClip 5 (centerVec y)‖ ≤ ‖x - y‖ ∧
     gradClip 5 (centerVec v) = v) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let g : Fin 2 → ℝ := ![0, 0]
     let g' : Fin 2 → ℝ := ![2, 2]
     |Real.log (klProxZ q g (1 / 2)) - Real.log (klProxZ q g' (1 / 2))| = 1 ∧
     |Real.log (klProxZ q g (1 / 2)) - Real.log (klProxZ q g' (1 / 2))| ≤ 1)

```

### `O24` — O24 (`O02 × O04 × O15 × O20 × O23 × A23 × D21 × M23` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — `PPO` Clipped Surrogate Trust Region (`Schulman 2017`), `Muon` Spectral-to-Nucl
*File*: `TheoryLab/NNSubRiemannian/O24PPOMuonNuclearAndHedge.lean` (584 lines | 4 theorems, 0 lemmas, 1 defs)

```lean
theorem ppo_clipped_surrogate_trust_region {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) :
    (∀ A : ℝ, ppoClip 1 ε A = A) ∧
    (∀ r A : ℝ, ppoClip r ε A ≤ r * A) ∧
    (∀ r A : ℝ, 1 - ε ≤ r → r ≤ 1 + ε → ppoClip r ε A = r * A) ∧
    (∀ r A : ℝ, 0 ≤ A → ppoClip r ε A ≤ (1 + ε) * A ∧ (1 + ε ≤ r → ppoClip r ε A = (1 + ε) * A)) ∧
    (∀ r A : ℝ, A ≤ 0 → ppoClip r ε A ≤ (1 - ε) * A ∧ (r ≤ 1 - ε → ppoClip r ε A = (1 - ε) * A)) ∧
    (∀ r₁ r₂ A : ℝ, |ppoClip r₁ ε A - ppoClip r₂ ε A| ≤ |A| * |r₁ - r₂|)

theorem muon_polar_nuclear_duality {r : Type*} [Fintype r] [DecidableEq r]
    {G U P : Matrix r r ℝ} (hpol : IsPolarDecomp G U P) :
    (∀ X : Matrix r r ℝ, SpecLe X 1 → (Gᵀ * X).trace ≤ P.trace) ∧
    (Gᵀ * U).trace = P.trace

theorem hedge_optimal_sqrt_regret {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) {G : ℝ} (hG : 0 < G) :
    (∀ (η : ℝ), 0 < η → ∀ (ℓ : ℕ → Fin K → ℝ) (p : ℕ → Fin K → ℝ) (u : Fin K → ℝ),
      p 0 = (fun _ => 1 / (K : ℝ)) →
      (∀ i, 0 < u i) → ∑ i : Fin K, u i = 1 →
      (∀ t < T, p (t + 1) = klProxDist (p t) (ℓ t) η) →
      (∀ t < T, ∀ i : Fin K, 0 ≤ ℓ t i ∧ ℓ t i ≤ G) →
      ∑ t ∈ Finset.range T, ∑ i : Fin K, (p t i - u i) * ℓ t i ≤
        Real.log (K : ℝ) / η + (η / 8) * (T : ℝ) * G ^ 2) ∧
    (let ηStar := Real.sqrt (8 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2))
     0 < ηStar ∧
     Real.log (K : ℝ) / ηStar + (ηStar / 8) * (T : ℝ) * G ^ 2 =
       G * Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2) ∧
     ∀ η' : ℝ, 0 < η' →
       G * Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2) ≤
         Real.log (K : ℝ) / η' + (η' / 8) * (T : ℝ) * G ^ 2) ∧
    (let ηStd := Real.sqrt (2 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2))
     0 < ηStd ∧
     Real.log (K : ℝ) / ηStd + (ηStd / 2) * (T : ℝ) * G ^ 2 =
       G * Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ)) ∧
     ∀ η' : ℝ, 0 < η' →
       G * Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ)) ≤
         Real.log (K : ℝ) / η' + (η' / 2) * (T : ℝ) * G ^ 2)

theorem ppo_muon_hedge_o24_witness :
    (ppoClip 1 (1 / 5) 2 = 2 ∧
     ppoClip (3 / 2) (1 / 5) 2 = 12 / 5 ∧
     ppoClip (1 / 2) (1 / 5) (-2) = -(8 / 5) ∧
     ppoClip (9 / 10) (1 / 5) 2 = 9 / 5) ∧
    (let U : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]
     let P : Matrix (Fin 2) (Fin 2) ℝ := ![![3, 0], ![0, 1]]
     let G : Matrix (Fin 2) (Fin 2) ℝ := U * P
     IsPolarDecomp G U P ∧ (Gᵀ * U).trace = 4 ∧ (Gᵀ * 1).trace = 0 ∧
     (∀ X : Matrix (Fin 2) (Fin 2) ℝ, SpecLe X 1 → (Gᵀ * X).trace ≤ 4)) ∧
    (let ηStar := Real.sqrt (8 * Real.log 4 / 16)
     let ηStd := Real.sqrt (2 * Real.log 4 / 16)
     Real.log 4 / ηStar + (ηStar / 8) * 16 = Real.sqrt (8 * Real.log 4) ∧
     Real.log 4 / ηStd + (ηStd / 2) * 16 = Real.sqrt (32 * Real.log 4))

```

### `O25` — O37 (`O-8` | Level-2 Frontier: RL Policy-Gradient, Trust-Region Monotonic Improvement & Reward Hacking): — Exact Performance-Difference Lemma, KL-Mirror Symmetric Ascent & Goodhart
*File*: `TheoryLab/NNSubRiemannian/O25RLPolicyGradAndGoodhart.lean` (701 lines | 5 theorems, 3 lemmas, 6 defs)

```lean
theorem performance_difference_lemma [Fintype S] [Fintype A]
    (r : S → A → ℝ) (P : S → A → S → ℝ) (μ : S → ℝ) (_π π' : S → A → ℝ) (γ : ℝ)
    (V d : S → ℝ)
    (hπ'_sum : ∀ s, ∑ a : A, π' s a = 1)
    (hocc : ∀ s', d s' = μ s' + γ * ∑ s : S, d s * ∑ a : A, π' s a * P s a s') :
    let Q : S → A → ℝ := fun s a => r s a + γ * ∑ s' : S, P s a s' * V s'
    let adv : S → A → ℝ := fun s a => Q s a - V s
    let J' : ℝ := ∑ s : S, d s * ∑ a : A, π' s a * r s a
    let J : ℝ := ∑ s : S, μ s * V s
    J' - J = ∑ s : S, d s * ∑ a : A, π' s a * adv s a

theorem finite_horizon_performance_difference [Fintype S] [Fintype A]
    (r : S → A → ℝ) (P : S → A → S → ℝ) (μ : S → ℝ) (π π' : S → A → ℝ) (γ : ℝ)
    (hπ'_sum : ∀ s, ∑ a : A, π' s a = 1) (T : ℕ) :
    (∑ s : S, μ s * finiteValue r P π' γ T s) - (∑ s : S, μ s * finiteValue r P π γ T s) =
      ∑ t ∈ Finset.range T, γ ^ t * ∑ s : S, stateDist μ P π' t s *
        ∑ a : A, π' s a *
          (r s a + γ * (∑ s' : S, P s a s' * finiteValue r P π γ (T - 1 - t) s') -
            finiteValue r P π γ (T - t) s)

theorem kl_mirror_policy_improvement [Fintype A] [Nonempty A]
    (π r : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : ∑ a : A, π a = 1) {η : ℝ} (hη : 0 < η) :
    let π' := tiltedPolicy π r η
    let Z := tiltedZ π r η
    (∀ a, 0 < π' a) ∧ (∑ a : A, π' a = 1) ∧
    klDiv π' π = η * expect π' r - Real.log Z ∧
    klDiv π π' = Real.log Z - η * expect π r ∧
    klDiv π' π + klDiv π π' = η * (expect π' r - expect π r) ∧
    expect π' r - expect π r = (1 / η) * (klDiv π' π + klDiv π π') ∧
    expect π r ≤ expect π' r ∧
    (expect π r < expect π' r ↔ ∃ a b : A, r a ≠ r b) ∧
    (∀ q : A → ℝ, (∀ a, 0 ≤ q a) → (∑ a : A, q a = 1) →
      expect q r - (1 / η) * klDiv q π = (1 / η) * Real.log Z - (1 / η) * klDiv q π' ∧
      expect q r - (1 / η) * klDiv q π ≤ (1 / η) * Real.log Z ∧
      (expect q r - (1 / η) * klDiv q π = (1 / η) * Real.log Z ↔ q = π'))

theorem goodhart_reward_hacking_dichotomy [Fintype A] [Nonempty A]
    (πRef rTrue rHat : A → ℝ) (hπ : ∀ a, 0 < πRef a) (hsum : ∑ a : A, πRef a = 1) :
    let baseT := expect πRef rTrue
    let baseH := expect πRef rHat
    let cov := expect πRef (fun a => (rTrue a - baseT) * (rHat a - baseH))
    HasDerivAt (fun u : ℝ => expect (tiltedPolicy πRef rHat u) rTrue) cov 0 ∧
    (0 < cov → ∃ βStar > 0, ∀ β ≥ βStar,
      baseT < expect (tiltedPolicy πRef rHat (1 / β)) rTrue) ∧
    (∀ aHat : A, (∀ a : A, a ≠ aHat → rHat a < rHat aHat) →
      Tendsto (fun β : ℝ => expect (tiltedPolicy πRef rHat (1 / β)) rTrue)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (rTrue aHat)) ∧
      (rTrue aHat < baseT → ∃ β0 > 0, ∀ β ∈ Set.Ioo 0 β0,
        expect (tiltedPolicy πRef rHat (1 / β)) rTrue < baseT))

theorem rl_goodhart_o37_witness :
    let πRef : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let rTrue : Fin 3 → ℝ := ![3, 0, -1]
    let rHat : Fin 3 → ℝ := ![2, -2, 3]
    expect πRef rTrue = 2 / 3 ∧
    expect πRef (fun a => (rTrue a - 2 / 3) * (rHat a - 1)) = 1 / 3 ∧
    Tendsto (fun β : ℝ => expect (tiltedPolicy πRef rHat (1 / β)) rTrue)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) ∧
    2 / 3 < expect (tiltedPolicy πRef rHat (1 / 40)) rTrue ∧
    expect (tiltedPolicy πRef rHat 2) rTrue < 2 / 3 ∧
    (let π2 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let r2 : Fin 2 → ℝ := ![0, 1]
     let π2' := tiltedPolicy π2 r2 1
     klDiv π2' π2 + klDiv π2 π2' = expect π2' r2 - 1 / 2 ∧
     1 / 2 < expect π2' r2)

```

### `O26` — O38 (`O-7` | Level-2 Frontier): Fisher-Rao Natural Gradient Invariance, Gauss-Newton vs. Hessian PSD Gap & K-FAC
*File*: `TheoryLab/NNSubRiemannian/O26NaturalGradGaussNewtonAndKFAC.lean` (272 lines | 4 theorems, 0 lemmas, 3 defs)

```lean
theorem fisher_natural_gradient_reparam_invariance
    {n : ℕ} (J Jinv Gθ GθInv : Matrix (Fin n) (Fin n) ℝ)
    (hJL : Jinv * J = 1) (hJR : J * Jinv = 1)
    (hGL : GθInv * Gθ = 1) (hGR : Gθ * GθInv = 1)
    (hGsym : Gθᵀ = Gθ)
    (hGpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (Gθ *ᵥ v)) :
    let Gη := pullbackMetric J Gθ
    let GηInv := Jinv * GθInv * Jinvᵀ
    Gηᵀ = Gη ∧
    (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (Gη *ᵥ v)) ∧
    GηInv * Gη = 1 ∧
    Gη * GηInv = 1 ∧
    (∀ gθ : Fin n → ℝ,
      -(GηInv *ᵥ (Jᵀ *ᵥ gθ)) = Jinv *ᵥ (-(GθInv *ᵥ gθ)) ∧
      J *ᵥ (-(GηInv *ᵥ (Jᵀ *ᵥ gθ))) = -(GθInv *ᵥ gθ)) ∧
    (∀ (θ θStar : Fin n → ℝ),
      θ - GθInv *ᵥ (Gθ *ᵥ (θ - θStar)) = θStar)

theorem gauss_newton_vs_full_hessian_psd_gap
    {k n : ℕ} (J : Matrix (Fin k) (Fin n) ℝ) (Hf : Matrix (Fin k) (Fin k) ℝ)
    (r : Fin k → ℝ) (Hfk : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    let GN := gaussNewton J Hf
    let R := resCurvature r Hfk
    let H := GN + R
    (∀ v : Fin n → ℝ,
      dotProduct v (H *ᵥ v) = dotProduct (J *ᵥ v) (Hf *ᵥ (J *ᵥ v)) +
        ∑ j : Fin k, r j * dotProduct v (Hfk j *ᵥ v)) ∧
    ((∀ u : Fin k → ℝ, 0 ≤ dotProduct u (Hf *ᵥ u)) →
      ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (GN *ᵥ v)) ∧
    (r = 0 → H = GN) ∧
    (∀ v : Fin n → ℝ,
      dotProduct (J *ᵥ v) (Hf *ᵥ (J *ᵥ v)) + ∑ j : Fin k, r j * dotProduct v (Hfk j *ᵥ v) < 0 →
      dotProduct v (H *ᵥ v) < 0)

theorem kfac_kronecker_inverse
    {m n : ℕ} (A Ainv : Matrix (Fin m) (Fin m) ℝ) (B Binv : Matrix (Fin n) (Fin n) ℝ)
    (hAL : Ainv * A = 1) (hAR : A * Ainv = 1)
    (hBL : Binv * B = 1) (hBR : B * Binv = 1) :
    (Ainv ⊗ₖ Binv) * (A ⊗ₖ B) = 1 ∧
    (A ⊗ₖ B) * (Ainv ⊗ₖ Binv) = 1

theorem natural_grad_kfac_o38_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
    let Jinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 2]
    let Gθ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let gθ : Fin 2 → ℝ := ![1, 1]
    (J *ᵥ -((Jinv * Gθ * Jinvᵀ) *ᵥ (Jᵀ *ᵥ gθ)) = ![-1, -1] ∧
     -(J *ᵥ (Jᵀ *ᵥ gθ)) = ![-4, -(1 / 4)]) ∧
    (let Jf : Matrix (Fin 1) (Fin 2) ℝ := 0
     let Hf : Matrix (Fin 1) (Fin 1) ℝ := 1
     let r : Fin 1 → ℝ := ![-2]
     let Hfk : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => ![![0, 1], ![1, 0]]
     let v : Fin 2 → ℝ := ![1, 1]
     dotProduct v (gaussNewton Jf Hf *ᵥ v) = 0 ∧
     dotProduct v ((gaussNewton Jf Hf + resCurvature r Hfk) *ᵥ v) = -4) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
     let Ainv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 1]
     let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 10]
     let Binv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 10]
     (Ainv ⊗ₖ Binv) * (A ⊗ₖ B) = 1 ∧ (A ⊗ₖ B) * (Ainv ⊗ₖ Binv) = 1)

```

### `O27` — O39 (`O-6` | Level-2 Frontier: SDE / Fokker-Planck & Continuous-vs-Discrete Stochastic Dynamics): — Anisotropic Discrete-SGD Stationary Covariance, Continuous OU Fokker-Planck PDE 
*File*: `TheoryLab/NNSubRiemannian/O27AnisotropicSGDDiffusion.lean` (1512 lines | 7 theorems, 0 lemmas, 18 defs)

```lean
theorem discrete_sgd_lyapunov_exact_and_convergence {n : ℕ}
    (H Q SigmaM : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (η : ℝ)
    (hEig : IsOrthEigen H Q lam) (hSigmaM : IsSymmMat SigmaM) (hη : 0 < η)
    (hpos : ∀ i, 0 < lam i) (hstab : ∀ i, η * lam i < 2) :
    let Cinf := discreteCovFromBasis Q lam SigmaM η
    IsSymmMat Cinf ∧
    IsDiscreteLyapSol H SigmaM η Cinf ∧
    (∀ C, IsDiscreteLyapSol H SigmaM η C → C = Cinf) ∧
    (∀ i, (Qᵀ * Cinf * Q) i i = discModeCov η (lam i) ((Qᵀ * SigmaM * Q) i i)) ∧
    (∀ C₀ t i j,
      (Qᵀ * (discreteLyapSeq H SigmaM η C₀ t - Cinf) * Q) i j =
        ((1 - η * lam i) * (1 - η * lam j)) ^ t * (Qᵀ * (C₀ - Cinf) * Q) i j) ∧
    (∀ C₀ i j, Filter.Tendsto (fun t => discreteLyapSeq H SigmaM η C₀ t i j) atTop (nhds (Cinf i j))) ∧
    (IsPSDMat SigmaM → IsPSDMat Cinf) ∧
    (IsSPDMat SigmaM → IsSPDMat Cinf)

theorem exists_unique_discrete_sgd_stationary_cov {n : ℕ}
    (H SigmaM : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (hH_spd : IsSPDMat H) (hH_upper : ∀ v : Fin n → ℝ, v ≠ 0 → η * dotProduct v (H *ᵥ v) < 2 * dotProduct v v)
    (hSigmaM : IsPSDMat SigmaM) (hη : 0 < η) :
    ∃! C : Matrix (Fin n) (Fin n) ℝ, IsDiscreteLyapSol H SigmaM η C ∧ IsPSDMat C

theorem gaussian_fokker_planck_pde_identity {n : ℕ}
    (H SigmaM P : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (hP : IsSymmMat P) (θ : Fin n → ℝ) :
    let p := gaussianDensity P
    let e := fun (k : Fin n) (s : ℝ) => θ + s • (Pi.single k (1 : ℝ) : Fin n → ℝ)
    let d1 := fun (k : Fin n) (x : Fin n → ℝ) => -(P *ᵥ x) k * p x
    (∀ k, HasDerivAt (fun s => p (e k s)) (d1 k θ) 0) ∧
    (∀ i, HasDerivAt (fun s => (H *ᵥ e i s) i * p (e i s))
      ((H i i - (H *ᵥ θ) i * (P *ᵥ θ) i) * p θ) 0) ∧
    (∀ i j, HasDerivAt (fun s => d1 i (e j s))
      ((-P i j + (P *ᵥ θ) i * (P *ᵥ θ) j) * p θ) 0) ∧
    (∑ i : Fin n, (H i i - (H *ᵥ θ) i * (P *ᵥ θ) i) * p θ) +
      (η / 2) * (∑ i : Fin n, ∑ j : Fin n, SigmaM i j * ((-P i j + (P *ᵥ θ) i * (P *ᵥ θ) j) * p θ)) =
      fpResidual H SigmaM P η θ * p θ

theorem continuous_ou_fokker_planck_and_detailed_balance {n : ℕ}
    (H Q SigmaM : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (η : ℝ)
    (hEig : IsOrthEigen H Q lam) (hSigmaM : IsSymmMat SigmaM) (hη : 0 < η)
    (hpos : ∀ i, 0 < lam i) :
    let Cou := contCovFromBasis Q lam SigmaM η
    IsSymmMat Cou ∧
    IsContLyapSol H SigmaM η Cou ∧
    (∀ C, IsContLyapSol H SigmaM η C → C = Cou) ∧
    (∀ i j, Filter.Tendsto (fun step => step⁻¹ * discreteCovFromBasis Q lam SigmaM step i j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (contCovFromBasis Q lam SigmaM 1 i j))) ∧
    (∀ i j, 0 < η * lam i → η * lam i < 2 → η * lam j < 2 →
      discPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) =
        ((lam i + lam j) / (lam i + lam j - η * lam i * lam j)) *
          contPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) ∧
      (0 < (Qᵀ * SigmaM * Q) i j →
        contPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) <
          discPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j))) ∧
    (∀ C P, IsSymmMat C → IsSymmMat P → P * C = 1 → C * P = 1 →
      ((∀ θ, fpResidual H SigmaM P η θ = 0) ↔ IsContLyapSol H SigmaM η C) ∧
      (IsContLyapSol H SigmaM η C →
        (fpSkewCurrent H SigmaM C η)ᵀ = -fpSkewCurrent H SigmaM C η ∧
        (∀ θ, dotProduct (P *ᵥ θ) (fpFlux H SigmaM P η θ) = 0) ∧
        (fpSkewCurrent H SigmaM C η = 0 ↔ H * SigmaM = SigmaM * H)))

theorem non_gibbs_effective_temperature_and_fisher_noise {n : ℕ}
    (H Q SigmaM : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (η σSq c : ℝ)
    (hEig : IsOrthEigen H Q lam) (hη : 0 < η) (hpos : ∀ i, 0 < lam i) :
    (let Cgibbs := contCovFromBasis Q lam (σSq • 1) η
     (∀ i, lam i * (Qᵀ * Cgibbs * Q) i i = η * σSq / 2) ∧
     (∀ i j, i ≠ j → (Qᵀ * Cgibbs * Q) i j = 0) ∧
     fpSkewCurrent H (σSq • 1) Cgibbs η = 0) ∧
    (∀ i j,
      lam i * (Qᵀ * contCovFromBasis Q lam SigmaM η * Q) i i =
        lam j * (Qᵀ * contCovFromBasis Q lam SigmaM η * Q) j j ↔
      (Qᵀ * SigmaM * Q) i i = (Qᵀ * SigmaM * Q) j j) ∧
    (0 < σSq → ∀ i j, η * lam i < 2 → η * lam j < 2 →
      (lam i * discModeCov η (lam i) σSq = lam j * discModeCov η (lam j) σSq ↔
        lam i = lam j) ∧
      (lam i < lam j →
        lam i * discModeCov η (lam i) σSq < lam j * discModeCov η (lam j) σSq ∧
        (lam j * discModeCov η (lam j) σSq) / (lam i * discModeCov η (lam i) σSq) =
          (2 - η * lam i) / (2 - η * lam j))) ∧
    (contCovFromBasis Q lam (c • H) η = (η * c / 2) • 1 ∧
     (∀ i, lam i * (Qᵀ * contCovFromBasis Q lam (c • H) η * Q) i i = (η * c / 2) * lam i) ∧
     (∀ i, η * lam i < 2 →
       (Qᵀ * discreteCovFromBasis Q lam (c • H) η * Q) i i = η * c / (2 - η * lam i)))

theorem linear_scaling_rule_and_finite_batch_breakdown {n : ℕ}
    (H Q SigmaM : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (κ : ℝ)
    (hEig : IsOrthEigen H Q lam) (hκ : 0 < κ) (hpos : ∀ i, 0 < lam i) :
    (∀ B : ℝ, 0 < B →
      contCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B) = contCovFromBasis Q lam SigmaM κ) ∧
    (∀ B : ℝ, 0 < B → (∀ i, κ * B * lam i < 2) →
      (∀ i, (Qᵀ * discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B) * Q) i i =
        κ * (Qᵀ * SigmaM * Q) i i / (lam i * (2 - κ * B * lam i))) ∧
      expectedExcessLoss H (discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B)) =
        (1 / 2 : ℝ) * ∑ i : Fin n, κ * (Qᵀ * SigmaM * Q) i i / (2 - κ * B * lam i)) ∧
    (∀ i B₁ B₂, 0 < B₁ → B₁ < B₂ → κ * B₂ * lam i < 2 → 0 < (Qᵀ * SigmaM * Q) i i →
      discModeCov (κ * B₁) (lam i) (B₁⁻¹ * (Qᵀ * SigmaM * Q) i i) <
        discModeCov (κ * B₂) (lam i) (B₂⁻¹ * (Qᵀ * SigmaM * Q) i i)) ∧
    (∀ i, 0 < (Qᵀ * SigmaM * Q) i i →
      Filter.Tendsto
        (fun B : ℝ => discModeCov (κ * B) (lam i) (B⁻¹ * (Qᵀ * SigmaM * Q) i i))
        (nhdsWithin (2 / (κ * lam i)) (Set.Iio (2 / (κ * lam i)))) atTop ∧
      (∀ B : ℝ, 2 / (κ * lam i) ≤ B → 1 ≤ |1 - κ * B * lam i|))

theorem anisotropic_sgd_diffusion_o39_witness :
    let lam : Fin 2 → ℝ := ![1, 10]
    let H1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal lam
    let SigmaM1 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Cou1 := contCovFromBasis 1 lam SigmaM1 (1 / 10)
    let Cdisc1 := discreteCovFromBasis 1 lam SigmaM1 (1 / 10)
    (Cou1 0 0 = 1 / 20 ∧ Cou1 1 1 = 1 / 200 ∧
     lam 0 * Cou1 0 0 = 1 / 20 ∧ lam 1 * Cou1 1 1 = 1 / 20 ∧
     fpSkewCurrent H1 SigmaM1 Cou1 (1 / 10) = 0 ∧
     expectedExcessLoss H1 Cou1 = 1 / 20) ∧
    (Cdisc1 0 0 = 1 / 19 ∧ Cdisc1 1 1 = 1 / 100 ∧
     lam 0 * Cdisc1 0 0 = 1 / 19 ∧ lam 1 * Cdisc1 1 1 = 1 / 10 ∧
     (lam 1 * Cdisc1 1 1) / (lam 0 * Cdisc1 0 0) = 19 / 10 ∧
     expectedExcessLoss H1 Cdisc1 = 29 / 380 ∧
     expectedExcessLoss H1 Cdisc1 / expectedExcessLoss H1 Cou1 = 29 / 19) ∧
    (discModeCov ((1 / 100 : ℝ) * 1) 10 (1⁻¹ * 1) = 1 / 1900 ∧
     discModeCov ((1 / 100 : ℝ) * 10) 10 (10⁻¹ * 1) = 1 / 1000 ∧
     discModeCov ((1 / 100 : ℝ) * 10) 10 (10⁻¹ * 1) /
       discModeCov ((1 / 100 : ℝ) * 1) 10 (1⁻¹ * 1) = 19 / 10 ∧
     (2 : ℝ) / ((1 / 100 : ℝ) * 10) = 20) ∧
    (let H2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
     let SigmaM2 : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
     let Cou2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1 / 3], ![1 / 3, 1 / 2]]
     let P2 : Matrix (Fin 2) (Fin 2) ℝ := ![![9 / 7, -6 / 7], ![-6 / 7, 18 / 7]]
     H2 * SigmaM2 ≠ SigmaM2 * H2 ∧
     IsContLyapSol H2 SigmaM2 1 Cou2 ∧
     P2 * Cou2 = 1 ∧ Cou2 * P2 = 1 ∧
     (∀ θ : Fin 2 → ℝ, fpResidual H2 SigmaM2 P2 1 θ = 0) ∧
     fpSkewCurrent H2 SigmaM2 Cou2 1 = ![![0, 1 / 6], ![-1 / 6, 0]] ∧
     fpSkewCurrent H2 SigmaM2 Cou2 1 ≠ 0)

```

### `O28` — O40 (`O-9` | Level-2 Frontier: Non-Convex Saddle Escape, Perturbed GD & Distributed Optimization): — Strict-Saddle Perturbed-GD Escape, Local-SGD / DiLoCo Client-Drift Tradeoff, — 
*File*: `TheoryLab/NNSubRiemannian/O28SaddleEscapeDiLoCoAndAsyncSGD.lean` (1425 lines | 6 theorems, 0 lemmas, 14 defs)

```lean
theorem strict_saddle_trap_and_pgd_escape {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hU : U.transpose * U = 1)
    (γ L η r R : ℝ) (hγ : 0 < γ) (hL : 0 < L) (hη : 0 < η) (hηL : η * L < 2)
    (hlam0 : lam 0 = -γ) (hlam_pos : ∀ i : Fin (n + 1), i ≠ 0 → 0 ≤ lam i ∧ lam i ≤ L)
    (hr : 0 < r) (hrR : r ≤ R) :
    (∀ x₀ : Fin (n + 1) → ℝ, (U.transpose.mulVec x₀) 0 = 0 →
      ∀ t : ℕ,
        (U.transpose.mulVec ((orthSaddleStep η lam U)^[t] x₀)) 0 = 0 ∧
        0 ≤ orthSaddleLoss lam U ((orthSaddleStep η lam U)^[t] x₀)) ∧
    (let T : ℕ := Nat.ceil (Real.log (R / r) / Real.log (1 + η * γ))
     (T : ℝ) < Real.log (R / r) / Real.log (1 + η * γ) + 1 ∧
     (η * γ ≤ 1 → (T : ℝ) ≤ (2 / (η * γ)) * Real.log (R / r) + 1) ∧
     (1 ≤ T → (1 + η * γ) ^ (T - 1) < R / r) ∧
     ∀ x₀ : Fin (n + 1) → ℝ, r ≤ |(U.transpose.mulVec x₀) 0| →
       R ≤ |(U.transpose.mulVec ((orthSaddleStep η lam U)^[T] x₀)) 0| ∧
       orthSaddleLoss lam U ((orthSaddleStep η lam U)^[T] x₀) ≤
         orthSaddleLoss lam U x₀ - (γ / 2) * (R ^ 2 - r ^ 2))

theorem diloco_local_sgd_drift_tradeoff {M : ℕ} (hM : 0 < M)
    (lam η : ℝ) (hlam : 0 < lam) (hη : 0 < η) (hηlam : η * lam < 1)
    (xStar : Fin M → E) (x₀ : E) :
    let q : ℝ := 1 - η * lam
    let xBar : E := workerMean xStar
    let ζ2 : ℝ := workerDisp xStar
    let w : ℕ → Fin M → E := fun h m => (localQuadStep η lam (xStar m))^[h] x₀
    let wBar : ℕ → E := fun h => workerMean (w h)
    let D : ℕ → ℝ := fun h => workerDisp (w h)
    (∀ h m, w h m = q ^ h • x₀ + (1 - q ^ h) • xStar m) ∧
    (∀ h, wBar h = q ^ h • x₀ + (1 - q ^ h) • xBar) ∧
    (∀ h, D h = (1 - q ^ h) ^ 2 * ζ2) ∧
    (0 < ζ2 → ∀ h₁ h₂ : ℕ, h₁ < h₂ → D h₁ < D h₂) ∧
    Tendsto D atTop (nhds ζ2) ∧
    (∀ H : ℕ, (1 / (M : ℝ)) * ∑ m : Fin M, globalQuadLoss lam xStar (w H m) =
      globalQuadLoss lam xStar (wBar H) + (lam / 2) * D H) ∧
    (∀ H : ℕ, 1 ≤ H →
      let sH : ℝ := 1 - q ^ H
      let outerStep : ℝ → E → E := fun α x =>
        x + α • (workerMean (fun m => (localQuadStep η lam (xStar m))^[H] x) - x)
      (∀ α x, outerStep α x - xBar = (1 - α * sH) • (x - xBar)) ∧
      (∀ α : ℝ, ∀ R : ℕ,
        ‖(outerStep α)^[R] x₀ - xBar‖ = |1 - α * sH| ^ R * ‖x₀ - xBar‖) ∧
      (∀ α : ℝ, |1 - α * sH| < 1 ↔ 0 < α ∧ α < 2 / sH) ∧
      (outerStep (1 / sH) x₀ = xBar))

theorem async_sgd_tau0_and_tau1_iff (s : ℝ) :
    ((∀ x₀ : ℝ, Tendsto (fun t : ℕ => (1 - s) ^ t * x₀) atTop (nhds 0)) ↔ 0 < s ∧ s < 2) ∧
    (s = 2 → ∀ t : ℕ, (1 - s) ^ t = (-1 : ℝ) ^ t) ∧
    (2 < s → ∀ x₀ : ℝ, x₀ ≠ 0 → Tendsto (fun t : ℕ => |(1 - s) ^ t * x₀|) atTop atTop) ∧
    (∀ x₀ x₁ : ℝ, ∀ t : ℕ,
      stale1Quad s (stale1Rec s x₀ x₁ (t + 1)) (stale1Rec s x₀ x₁ t) =
        s ^ t * stale1Quad s x₁ x₀) ∧
    ((∀ x₀ x₁ : ℝ, Tendsto (stale1Rec s x₀ x₁) atTop (nhds 0)) ↔ 0 < s ∧ s < 1) ∧
    (s = 1 → ∀ x₀ x₁ : ℝ, ∀ t : ℕ,
      stale1Rec s x₀ x₁ (t + 3) = -stale1Rec s x₀ x₁ t ∧
      stale1Rec s x₀ x₁ (t + 6) = stale1Rec s x₀ x₁ t) ∧
    (1 < s → ∀ x₀ x₁ : ℝ, (x₀ ≠ 0 ∨ x₁ ≠ 0) →
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ,
        c * s ^ t ≤ (stale1Rec s x₀ x₁ t) ^ 2 + (stale1Rec s x₀ x₁ (t + 1)) ^ 2)

theorem async_sgd_tau2_golden_ratio_iff (s : ℝ) :
    (∀ r : ℝ, r ^ 3 - r ^ 2 + goldenCrit =
      (r + goldenCrit) * (r ^ 2 - (1 + goldenCrit) * r + 1)) ∧
    ((∀ x₀ x₁ x₂ : ℝ, Tendsto (stale2Rec s x₀ x₁ x₂) atTop (nhds 0)) ↔
      0 < s ∧ s < goldenCrit) ∧
    (let x : ℕ → ℝ := fun t => Real.cos ((t : ℝ) * Real.pi / 5)
     (∀ t : ℕ, x (t + 3) = x (t + 2) - goldenCrit * x t) ∧
     (∀ t : ℕ, x (t + 5) = -x t ∧ x (t + 10) = x t) ∧
     (∀ k : ℕ, 1 ≤ k → k < 10 → x k ≠ x 0)) ∧
    (goldenCrit < s → ∃ x₀ x₁ x₂ : ℝ, ¬ Tendsto (stale2Rec s x₀ x₁ x₂) atTop (nhds 0)) ∧
    (goldenCrit < 1 ∧ (1 : ℝ) < 2)

theorem quartic_strict_saddle_nonconvex_bonus (γ L η : ℝ)
    (hγ : 0 < γ) (hL : 0 < L) (hη : 0 < η) (hηL : η * L < 2) (hηγ : η * γ ≤ 1 / 3) :
    (∀ x y : ℝ, -γ ^ 2 / 4 ≤ quarticSaddleLoss γ L x y) ∧
    quarticSaddleLoss γ L (Real.sqrt γ) 0 = -γ ^ 2 / 4 ∧
    quarticSaddleLoss γ L (-Real.sqrt γ) 0 = -γ ^ 2 / 4 ∧
    (∀ y₀ : ℝ, ∀ t : ℕ,
      ((quarticSaddleStep η γ L)^[t] (0, y₀)).1 = 0 ∧
      0 ≤ quarticSaddleLoss γ L ((quarticSaddleStep η γ L)^[t] (0, y₀)).1
        ((quarticSaddleStep η γ L)^[t] (0, y₀)).2) ∧
    (∀ x₀ y₀ : ℝ, 0 < |x₀| → |x₀| < Real.sqrt γ →
      let p₁ := quarticSaddleStep η γ L (x₀, y₀)
      |x₀| < |p₁.1| ∧ p₁.1 ^ 2 < 2 * γ ∧
      (y₀ = 0 → quarticSaddleLoss γ L p₁.1 p₁.2 < 0))

theorem saddle_diloco_async_o40_witness :
    (let lam : Fin 2 → ℝ := ![-1, 2]
     let x₀ : Fin 2 → ℝ := ![1 / 10, 1]
     orthSaddleLoss lam 1 ((orthSaddleStep (1 / 2) lam 1)^[6] x₀) ≤
       orthSaddleLoss lam 1 x₀ - 99 / 200 ∧
     1 ≤ |(1 + (1 / 2 : ℝ) * 1) ^ 6 * (1 / 10 : ℝ)|) ∧
    (let xStar : Fin 2 → ℝ := ![2, -2]
     workerDisp (fun m => (localQuadStep (1 / 2) 1 (xStar m))^[1] (0 : ℝ)) = 1 ∧
     workerDisp (fun m => (localQuadStep (1 / 2) 1 (xStar m))^[2] (0 : ℝ)) = 9 / 4 ∧
     workerDisp (fun m => (localQuadStep (1 / 2) 1 (xStar m))^[3] (0 : ℝ)) = 49 / 16 ∧
     (1 / (1 - (1 - (1 / 2 : ℝ) * 1) ^ 2) : ℝ) = 4 / 3) ∧
    (stale1Rec 1 1 0 0 = 1 ∧ stale1Rec 1 1 0 1 = 0 ∧ stale1Rec 1 1 0 2 = -1 ∧
     stale1Rec 1 1 0 3 = -1 ∧ stale1Rec 1 1 0 4 = 0 ∧ stale1Rec 1 1 0 5 = 1 ∧
     stale1Rec 1 1 0 6 = 1) ∧
    (1 / 2 < goldenCrit ∧ goldenCrit < 1 ∧ (1 : ℝ) < 2 ∧
     ∀ r : ℝ, r ^ 3 - r ^ 2 + goldenCrit =
       (r + goldenCrit) * (r ^ 2 - (1 + goldenCrit) * r + 1))

```

### `O29` — O41 (`O-8` | Level-2 Deepening toward `SOLID`: RL, Post-Training & Preference Optimization Geometry): — Off-Policy Importance-Sampling `χ²` / ESS Horizon Blowup, PPO Clipped Surrog
*File*: `TheoryLab/NNSubRiemannian/O29OffPolicyISPPOPolicyGradAndRLOO.lean` (691 lines | 4 theorems, 5 lemmas, 9 defs)

```lean
theorem is_variance_chi2_ess_and_horizon_blowup :
    (∀ {n : ℕ} {π μ : Fin n → ℝ} (f : Fin n → ℝ), IsSimplex π → IsPosSimplex μ →
      (∑ i, μ i * ((π i / μ i) * f i) = ∑ i, π i * f i) ∧
      (∑ i, μ i * (π i / μ i - 1) ^ 2 = chi2Div π μ) ∧
      (0 ≤ chi2Div π μ ∧ (chi2Div π μ = 0 ↔ π = μ)) ∧
      (∀ N : ℝ, 0 < N → ess N π μ ≤ N ∧ (ess N π μ = N ↔ π = μ))) ∧
    (∀ {n : ℕ} {π μ : Fin n → ℝ} (hπ : IsSimplex π) (hμ : IsPosSimplex μ) (H : ℕ),
      (∑ seq : Fin H → Fin n, prodDist μ H seq * (prodDist π H seq / prodDist μ H seq) ^ 2) =
        (1 + chi2Div π μ) ^ H) ∧
    (∀ {n : ℕ} {π μ : Fin n → ℝ} (hπ : IsSimplex π) (hμ : IsPosSimplex μ), π ≠ μ →
      Tendsto (fun H : ℕ => (1 + chi2Div π μ) ^ H) atTop atTop ∧
      (∀ N : ℝ, Tendsto (fun H : ℕ => N / (1 + chi2Div π μ) ^ H) atTop (nhds 0))) ∧
    (∀ {n : ℕ} {π μ : Fin n → ℝ}, IsSimplex π → IsPosSimplex μ →
      2 * (tvDist π μ) ^ 2 ≤ chi2Div π μ ∧
      klDiv π μ ≤ Real.log (1 + chi2Div π μ) ∧
      Real.log (1 + chi2Div π μ) ≤ chi2Div π μ)

theorem ppo_clipped_surrogate_and_trust_region :
    (∀ ε r A : ℝ, ppoClip ε r A ≤ r * A) ∧
    (∀ ε r A : ℝ, 0 < ε →
      ((1 - ε < r ∧ r < 1 + ε) →
        ppoClip ε r A = r * A ∧ HasDerivAt (fun x => ppoClip ε x A) A r) ∧
      ((0 < A ∧ 1 + ε < r) →
        ppoClip ε r A = (1 + ε) * A ∧ HasDerivAt (fun x => ppoClip ε x A) 0 r) ∧
      ((A < 0 ∧ r < 1 - ε) →
        ppoClip ε r A = (1 - ε) * A ∧ HasDerivAt (fun x => ppoClip ε x A) 0 r) ∧
      ((0 < A ∧ r < 1 - ε) →
        ppoClip ε r A = r * A ∧ HasDerivAt (fun x => ppoClip ε x A) A r) ∧
      ((A < 0 ∧ 1 + ε < r) →
        ppoClip ε r A = r * A ∧ HasDerivAt (fun x => ppoClip ε x A) A r)) ∧
    (∀ {n : ℕ} {π' π : Fin n → ℝ} (ε : ℝ),
      0 ≤ ε → IsSimplex π' → IsPosSimplex π → (∀ i, |π' i / π i - 1| ≤ ε) →
      tvDist π' π ≤ ε / 2 ∧ chi2Div π' π ≤ ε ^ 2 ∧
      klDiv π' π ≤ Real.log (1 + ε ^ 2) ∧ Real.log (1 + ε ^ 2) ≤ ε ^ 2) ∧
    (∀ {S A : ℕ} (P : Fin S → Fin A → Fin S → ℝ) (μ : Fin S → ℝ)
      (π π' : Fin S → Fin A → ℝ) (dπ dπ' : Fin S → ℝ) (Aπ : Fin S → Fin A → ℝ)
      (γ δ M : ℝ),
      0 ≤ γ → γ < 1 → 0 ≤ M →
      (∀ s a s', 0 ≤ P s a s') → (∀ s a, ∑ s', P s a s' = 1) →
      (∀ s, IsSimplex (π s) ∧ IsSimplex (π' s)) →
      IsSimplex dπ → IsSimplex dπ' →
      (∀ s', dπ s' = (1 - γ) * μ s' + γ * ∑ s, dπ s * ∑ a, π s a * P s a s') →
      (∀ s', dπ' s' = (1 - γ) * μ s' + γ * ∑ s, dπ' s * ∑ a, π' s a * P s a s') →
      (∀ s, tvDist (π' s) (π s) ≤ δ) →
      (∀ s a, |Aπ s a| ≤ M) →
      (∑ s, |dπ' s - dπ s| ≤ 2 * γ * δ / (1 - γ)) ∧
      ((∑ s, dπ' s * ∑ a, π' s a * Aπ s a) / (1 - γ) -
       (∑ s, dπ s * ∑ a, π' s a * Aπ s a) / (1 - γ) ≥ -(2 * M * γ * δ / (1 - γ) ^ 2)))

theorem reinforce_optimal_baseline_and_rloo :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
      (p : Fin n → ℝ) (g : Fin n → E) (R : Fin n → ℝ),
      ∑ i, p i • g i = 0 →
      (∀ b : ℝ, ∑ i, p i • ((R i - b) • g i) = ∑ i, p i • (R i • g i)) ∧
      (0 < ∑ i, p i * ‖g i‖ ^ 2 →
        let bStar := (∑ i, p i * (R i * ‖g i‖ ^ 2)) / (∑ i, p i * ‖g i‖ ^ 2)
        ∀ b : ℝ,
          ∑ i, p i * ‖(R i - b) • g i‖ ^ 2 =
            ∑ i, p i * ‖(R i - bStar) • g i‖ ^ 2 + (b - bStar) ^ 2 * ∑ i, p i * ‖g i‖ ^ 2 ∧
          ∑ i, p i * ‖(R i - bStar) • g i‖ ^ 2 ≤ ∑ i, p i * ‖(R i - b) • g i‖ ^ 2 ∧
          (∑ i, p i * ‖(R i - b) • g i‖ ^ 2 = ∑ i, p i * ‖(R i - bStar) • g i‖ ^ 2 ↔ b = bStar))) ∧
    (∀ {K : ℕ} (hK : 2 ≤ K) (i : Fin K) (cross : Fin K → Fin K → ℝ) (G : ℝ),
      cross i i = G → (∀ j, j ≠ i → cross j i = 0) →
      let rloo := ∑ j, if j = i then cross j i else -(((K : ℝ) - 1)⁻¹) * cross j i
      let meanBase := ∑ j, (if j = i then (1 : ℝ) else 0) * cross j i - (K : ℝ)⁻¹ * ∑ j, cross j i
      rloo = G ∧ meanBase = (((K : ℝ) - 1) / (K : ℝ)) * G ∧ (G ≠ 0 → meanBase ≠ G))

theorem rl_is_ppo_rloo_o41_witness :
    (let μ : Fin 2 → ℝ := ![9 / 10, 1 / 10];
      let π : Fin 2 → ℝ := ![1 / 2, 1 / 2];
      chi2Div π μ = 16 / 9 ∧
      (∀ N : ℝ, ess N π μ = (9 / 25) * N) ∧
      (1 + chi2Div π μ) ^ 5 = (25 / 9 : ℝ) ^ 5 ∧ (160 : ℝ) < (1 + chi2Div π μ) ^ 5) ∧
    (ppoClip (1 / 5) 2 1 = 6 / 5 ∧ HasDerivAt (fun x => ppoClip (1 / 5) x 1) 0 2 ∧
      ppoClip (1 / 5) 2 (-1) = -2 ∧ HasDerivAt (fun x => ppoClip (1 / 5) x (-1)) (-1) 2 ∧
      (∀ {n : ℕ} {π' π : Fin n → ℝ}, IsSimplex π' → IsPosSimplex π →
        (∀ i, |π' i / π i - 1| ≤ 1 / 5) →
        tvDist π' π ≤ 1 / 10 ∧ chi2Div π' π ≤ 1 / 25 ∧ klDiv π' π ≤ 1 / 25)) ∧
    (let p : Fin 2 → ℝ := ![3 / 4, 1 / 4];
      let g : Fin 2 → ℝ := ![1, -3];
      let R : Fin 2 → ℝ := ![0, 4];
      ∑ i, p i • g i = 0 ∧
      (∑ i, p i * (R i * ‖g i‖ ^ 2)) / (∑ i, p i * ‖g i‖ ^ 2) = 3 ∧
      ∑ i, p i * ‖(R i - 3) • g i‖ ^ 2 = 9 ∧
      ∑ i, p i * ‖(R i - 1) • g i‖ ^ 2 = 21 ∧
      ∑ i, p i * ‖(R i - 0) • g i‖ ^ 2 = 36) ∧
    (let cross : Fin 4 → Fin 4 → ℝ := fun j i => if j = i then 1 else 0;
      (∑ j, if j = (0 : Fin 4) then cross j 0 else -(((4 : ℝ) - 1)⁻¹) * cross j 0) = 1 ∧
      (∑ j, (if j = (0 : Fin 4) then (1 : ℝ) else 0) * cross j 0) -
        (4 : ℝ)⁻¹ * ∑ j, cross j 0 = 3 / 4)

```

### `O30` — O42 (`O-7` | Level-2 Deepening toward `SOLID`: Second-Order, Natural Gradient, K-FAC & Spectral — Preconditioning): — Empirical K-FAC Kronecker-Expectation Error & Van Loan–Pitsian
*File*: `TheoryLab/NNSubRiemannian/O30KFACNewtonSOAPAndRankCollapse.lean` (1026 lines | 4 theorems, 1 lemmas, 10 defs)

```lean
theorem kfac_kronecker_expectation_error_and_nkp :
    (∀ {S₁ S₂ m n : ℕ} (pA : Fin S₁ → ℝ) (pG : Fin S₂ → ℝ)
      (a : Fin S₁ → Fin m → ℝ) (g : Fin S₂ → Fin n → ℝ),
      ∑ s₁ : Fin S₁, pA s₁ = 1 → ∑ s₂ : Fin S₂, pG s₂ = 1 →
      (∑ s₁ : Fin S₁, ∑ s₂ : Fin S₂, (pA s₁ * pG s₂) • (outer (a s₁) ⊗ₖ outer (g s₂))) =
        (∑ s₁ : Fin S₁, pA s₁ • outer (a s₁)) ⊗ₖ (∑ s₂ : Fin S₂, pG s₂ • outer (g s₂)) ∧
      (∑ s₁ : Fin S₁, ∑ s₂ : Fin S₂, (pA s₁ * pG s₂) • outer (a s₁)) =
        ∑ s₁ : Fin S₁, pA s₁ • outer (a s₁) ∧
      (∑ s₁ : Fin S₁, ∑ s₂ : Fin S₂, (pA s₁ * pG s₂) • outer (g s₂)) =
        ∑ s₂ : Fin S₂, pG s₂ • outer (g s₂)) ∧
    (∀ {S m n : ℕ} (p : Fin S → ℝ) (a : Fin S → Fin m → ℝ) (g : Fin S → Fin n → ℝ),
      (kfacEmp p a g - kfacFact p a g).trace =
        (∑ s : Fin S, p s * (dotProduct (a s) (a s) * dotProduct (g s) (g s))) -
        (∑ s : Fin S, p s * dotProduct (a s) (a s)) *
          (∑ s : Fin S, p s * dotProduct (g s) (g s))) ∧
    (∀ {m n : ℕ} (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
      (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      frobSqP (M - A ⊗ₖ B) =
        frobSqP (rearrange M - Matrix.of fun (p : Fin m × Fin m) (q : Fin n × Fin n) => A p.1 p.2 * B q.1 q.2)) ∧
    (∀ {α β : Type*} [Fintype α] [Fintype β] (F K : Matrix α β ℝ),
      0 < frobSqP K →
      let cStar := frobInnerP F K / frobSqP K
      ∀ c : ℝ,
        frobSqP (F - c • K) = frobSqP (F - cStar • K) + (c - cStar) ^ 2 * frobSqP K ∧
        frobSqP (F - cStar • K) ≤ frobSqP (F - c • K))

theorem newton_quadratic_convergence_and_damping_interpolator :
    (∀ {n : ℕ} (J Jinv H Hinv : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ),
      J * Jinv = 1 → Hᵀ = H → H * Hinv = 1 →
      (∀ w : Fin n → ℝ, 0 ≤ dotProduct w (H *ᵥ w)) →
      let gη := Jᵀ *ᵥ g
      let Hηinv := Jinv * Hinv * Jinvᵀ
      dotProduct gη (Hηinv *ᵥ gη) = dotProduct g (Hinv *ᵥ g) ∧
      Real.sqrt (dotProduct gη (Hηinv *ᵥ gη)) = Real.sqrt (dotProduct g (Hinv *ᵥ g)) ∧
      (∀ v : Fin n → ℝ,
        dotProduct g v + (1 / 2 : ℝ) * dotProduct v (H *ᵥ v) =
          -(1 / 2 : ℝ) * dotProduct g (Hinv *ᵥ g) +
          (1 / 2 : ℝ) * dotProduct (v + Hinv *ᵥ g) (H *ᵥ (v + Hinv *ᵥ g)) ∧
        -(1 / 2 : ℝ) * dotProduct g (Hinv *ᵥ g) ≤
          dotProduct g v + (1 / 2 : ℝ) * dotProduct v (H *ᵥ v)) ∧
      dotProduct g (-(Hinv *ᵥ g)) + (1 / 2 : ℝ) * dotProduct (-(Hinv *ᵥ g)) (H *ᵥ (-(Hinv *ᵥ g))) =
        -(1 / 2 : ℝ) * dotProduct g (Hinv *ᵥ g)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (x g step : ℕ → E) (H Hinv : ℕ → E →ₗ[ℝ] E) (xStar : E) {μ M : ℝ},
      0 < μ → 0 < M →
      (∀ k : ℕ, x (k + 1) = x k - step k) →
      (∀ k : ℕ, step k = Hinv k (g k)) →
      (∀ k : ℕ, ∀ v : E, Hinv k (H k v) = v) →
      (∀ k : ℕ, ∀ v : E, ‖Hinv k v‖ ≤ μ⁻¹ * ‖v‖) →
      (∀ k : ℕ, ‖g k - H k (x k - xStar)‖ ≤ (M / 2) * ‖x k - xStar‖ ^ 2) →
      let q := (M / (2 * μ)) * ‖x 0 - xStar‖
      (∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ (M / (2 * μ)) * ‖x k - xStar‖ ^ 2) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤ (2 * μ / M) * q ^ (2 ^ k)) ∧
      (q < 1 → Tendsto (fun k => ‖x k - xStar‖) atTop (𝓝 0))) ∧
    (∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (γ : ℝ),
      Qᵀ * Q = 1 → Q * Qᵀ = 1 → (∀ i : Fin n, 0 < lam i) → 0 < γ →
      let H := Q * Matrix.diagonal lam * Qᵀ
      let Dinv := dampedInv Q lam γ
      (H + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Dinv = 1 ∧
      Dinv * (H + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 ∧
      (∀ (g v : Fin n → ℝ),
        dotProduct g (-(Dinv *ᵥ g)) + (1 / 2 : ℝ) * dotProduct (-(Dinv *ᵥ g)) ((H + γ • 1) *ᵥ (-(Dinv *ᵥ g))) ≤
        dotProduct g v + (1 / 2 : ℝ) * dotProduct v ((H + γ • 1) *ᵥ v)) ∧
      (∀ (lamMin : ℝ), 0 < lamMin → (∀ i : Fin n, lamMin ≤ lam i) → ∀ (dx : Fin n → ℝ),
        let dx1 := dx - Dinv *ᵥ (H *ᵥ dx)
        dotProduct dx1 dx1 ≤ (γ / (lamMin + γ)) ^ 2 * dotProduct dx dx) ∧
      (∀ (γ₂ : ℝ), γ < γ₂ → ∀ (g : Fin n → ℝ), g ≠ 0 →
        dotProduct (dampedInv Q lam γ₂ *ᵥ g) (dampedInv Q lam γ₂ *ᵥ g) <
        dotProduct (Dinv *ᵥ g) (Dinv *ᵥ g)))

theorem shampoo_soap_polar_equivalence_and_adam_rank_collapse :
    (∀ {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
      (σ : Fin r → ℝ),
      Uᵀ * U = 1 → Vᵀ * V = 1 → (∀ i : Fin r, 0 < σ i) →
      let G := U * Matrix.diagonal σ * Vᵀ
      let L := G * Gᵀ
      let R := Gᵀ * G
      let Linv4 := U * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * Uᵀ
      let Rinv4 := V * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * Vᵀ
      (Linv4 * Linv4) * (Linv4 * Linv4) * L = U * Uᵀ ∧
      (Rinv4 * Rinv4) * (Rinv4 * Rinv4) * R = V * Vᵀ ∧
      Linv4 * G * Rinv4 = U * Vᵀ) ∧
    (∀ {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
      (G : Matrix (Fin m) (Fin n) ℝ),
      Uᵀ * U = 1 → U * Uᵀ = 1 → Vᵀ * V = 1 → V * Vᵀ = 1 →
      frobSqP (Uᵀ * G * V) = frobSqP G ∧
      (∀ c : ℝ, 0 < c → U * signMat (Uᵀ * (c • G) * V) * Vᵀ = U * signMat (Uᵀ * G * V) * Vᵀ)) ∧
    (∀ {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ),
      Uᵀ * U = 1 → Vᵀ * V = 1 → (∀ i : Fin d, 0 < σ i) →
      U * signMat (Uᵀ * (U * Matrix.diagonal σ * Vᵀ) * V) * Vᵀ = U * Vᵀ) ∧
    (rot45ᵀ * rot45 = 1 ∧ rot45 * rot45ᵀ = 1 ∧
      gradRot45 = rot45 * Matrix.diagonal ![(10 : ℝ), 1] * rot45ᵀ ∧
      gradRot45.det = 10 ∧ gradRot45.rank = 2 ∧
      signMat gradRot45 = !![1, 1; 1, 1] ∧
      (signMat gradRot45).det = 0 ∧ (signMat gradRot45).rank = 1 ∧
      signMat gradRot45 *ᵥ ![-1, (1 : ℝ)] = 0 ∧
      let Linv4 := rot45 * Matrix.diagonal (fun i => (Real.sqrt (![(10 : ℝ), 1] i))⁻¹) * rot45ᵀ
      Linv4 * gradRot45 * Linv4 = 1 ∧
      rot45 * signMat (rot45ᵀ * gradRot45 * rot45) * rot45ᵀ = 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2)

theorem kfac_newton_soap_o42_witness :
    (let p : Fin 4 → ℝ := fun _ => 1 / 4
     let a : Fin 4 → Fin 2 → ℝ := ![![2, 0], ![-2, 0], ![0, 1], ![0, -1]]
     let g : Fin 4 → Fin 2 → ℝ := ![![2, 0], ![-2, 0], ![0, 1], ![0, -1]]
     (∑ s : Fin 4, p s = 1) ∧
     (∑ s : Fin 4, p s • a s = 0) ∧
     (∑ s : Fin 4, p s • g s = 0) ∧
     (kfacEmp p a g - kfacFact p a g).trace = 9 / 4 ∧
     0 < frobSqP (kfacEmp p a g - kfacFact p a g)) ∧
    ((let f' : ℝ → ℝ := fun x => x + x ^ 2 / 2
      let f'' : ℝ → ℝ := fun x => 1 + x
      let x1 : ℝ := (1 / 4 : ℝ) - f' (1 / 4) / f'' (1 / 4)
      (∀ t : ℝ, HasDerivAt f' (f'' t) t) ∧
      x1 = 1 / 40 ∧ |x1| ≤ 1 * (1 / 4 : ℝ) ^ 2)) ∧
    (let Hinv1 := dampedInv (1 : Matrix (Fin 2) (Fin 2) ℝ) ![(10 : ℝ), 1] 1
     let Hinv4 := dampedInv (1 : Matrix (Fin 2) (Fin 2) ℝ) ![(10 : ℝ), 1] 4
     dotProduct (Hinv4 *ᵥ ![1, 1]) (Hinv4 *ᵥ ![1, 1]) <
     dotProduct (Hinv1 *ᵥ ![1, 1]) (Hinv1 *ᵥ ![1, 1])) ∧
    (gradRot45.rank = 2 ∧ (signMat gradRot45).rank = 1 ∧
      rot45 * signMat (rot45ᵀ * gradRot45 * rot45) * rot45ᵀ = 1)

```

### `O31` — O43 (`O-6` | Level-2 Deepening): Euler–Maruyama OU Variance Bias, Double-Well Kramers/Metropolis — Detailed-Balance Barrier Bounds & Heavy-Tailed Gradient Clipping Stabilization
*File*: `TheoryLab/NNSubRiemannian/O31EulerMaruyamaKramersHeavyTail.lean` (1575 lines | 4 theorems, 0 lemmas, 26 defs)

```lean
theorem euler_maruyama_ou_exact_moments_and_bias
    {lam σ v0 m0 : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) :
    (∀ η, emMean lam η m0 0 = m0 ∧
        ∀ k, emMean lam η m0 (k + 1) = (1 - η * lam) * emMean lam η m0 k) ∧
    (∀ t, HasDerivAt (ouMean lam m0) (-lam * ouMean lam m0 t) t) ∧
    (∀ t, HasDerivAt (ouVar lam σ v0) (-2 * lam * ouVar lam σ v0 t + σ ^ 2) t) ∧
    (∀ η, η * lam ≠ 2 →
        (1 - η * lam) ^ 2 * vInfEM lam σ η + η * σ ^ 2 = vInfEM lam σ η ∧
        ∀ k, emVar lam σ η v0 k =
          vInfEM lam σ η + ((1 - η * lam) ^ 2) ^ k * (v0 - vInfEM lam σ η)) ∧
    (∀ η, 0 < η →
        (|(1 - η * lam) ^ 2| < 1 ↔ η * lam < 2) ∧
        ((∀ w0, Tendsto (emVar lam σ η w0) atTop (𝓝 (vInfEM lam σ η))) ↔ η * lam < 2)) ∧
    (∀ η, 0 < η → η * lam = 2 →
        (∀ k, emVar lam σ η v0 k = v0 + (k : ℝ) * (η * σ ^ 2)) ∧
        Tendsto (emVar lam σ η v0) atTop atTop) ∧
    (∀ η, 2 < η * lam → 0 ≤ v0 → Tendsto (emVar lam σ η v0) atTop atTop) ∧
    (∀ η, 0 < η → η * lam < 2 →
        vInfEM lam σ η - vGibbs lam σ = σ ^ 2 * η / (2 * (2 - η * lam)) ∧
        0 < vInfEM lam σ η - vGibbs lam σ ∧
        (vInfEM lam σ η - vGibbs lam σ) / vGibbs lam σ = emRelBias lam η ∧
        (1 ≤ emRelBias lam η ↔ 1 ≤ η * lam)) ∧
    Tendsto (emRelBias lam) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (vInfEM lam σ) (𝓝[>] 0) (𝓝 (vGibbs lam σ)) ∧
    Tendsto (emRelBias lam) (𝓝[<] (2 / lam)) atTop ∧
    Tendsto (vInfEM lam σ) (𝓝[<] (2 / lam)) atTop ∧
    (∀ η, 0 < η → η * lam ≤ 1 →
        emRelBias lam η ≤ η * lam ∧
        vInfEM lam σ η - vGibbs lam σ ≤ (σ ^ 2 / 2) * η ∧
        ∀ k : ℕ,
          |emMean lam η m0 k - ouMean lam m0 (k * η)| ≤
            |m0| * (lam ^ 2 * (k * η) / 2) * η ∧
          |emVar lam σ η v0 k - ouVar lam σ v0 (k * η)| ≤
            (σ ^ 2 / 2 + |v0 - vGibbs lam σ| * lam ^ 2 * (k * η)) * η)

theorem kramers_double_well_gibbs_and_detailed_balance
    {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T)
    (hQ_nn : ∀ x y, 0 ≤ Q x y)
    (hQ_row : ∀ x, ∑ y : Fin n, Q x y = 1)
    (S : Finset (Fin n)) (x0 : Fin n) (hx0 : x0 ∈ S)
    {Emin Eb : ℝ} (hEmin : E x0 ≤ Emin) :
    (∀ x : ℝ, HasDerivAt doubleWell (x ^ 3 - x) x) ∧
    (∀ x : ℝ, HasDerivAt (fun u : ℝ => u ^ 3 - u) (3 * x ^ 2 - 1) x) ∧
    (∀ x : ℝ, x ^ 3 - x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1) ∧
    (∀ x, 0 ≤ doubleWell x ∧ (doubleWell x = 0 ↔ x = 1 ∨ x = -1)) ∧
    doubleWell 0 = 1 / 4 ∧
    (3 * (1 : ℝ) ^ 2 - 1 = 2 ∧ 3 * (-1 : ℝ) ^ 2 - 1 = 2 ∧ 3 * (0 : ℝ) ^ 2 - 1 = -1) ∧
    gibbsUnnorm doubleWell T 1 / gibbsUnnorm doubleWell T 0 = Real.exp (1 / (4 * T)) ∧
    gibbsUnnorm doubleWell T (-1) / gibbsUnnorm doubleWell T 0 = Real.exp (1 / (4 * T)) ∧
    (let π := boltzmannDist E T
     let P := mhStep π Q
     (∀ x, 0 < π x) ∧
     ∑ x : Fin n, π x = 1 ∧
     (∀ x y, 0 ≤ P x y) ∧
     (∀ x, ∑ y : Fin n, P x y = 1) ∧
     (∀ x y, π x * P x y = π y * P y x) ∧
     (∀ y, ∑ x : Fin n, π x * P x y = π y) ∧
     (∀ (hQ_sym : ∀ x y, Q x y = Q y x),
       (∀ x y, x ≠ y → Q x y ≠ 0 →
         P x y = Q x y * min 1 (Real.exp (-(E y - E x) / T))) ∧
       (∀ (hBar : ∀ x ∈ S, ∀ y ∈ Sᶜ, 0 < Q x y → Eb ≤ max (E x) (E y)),
         let Qcross := ∑ x ∈ S, ∑ y ∈ Sᶜ, Q x y
         cutFlux π P S = cutFlux π P Sᶜ ∧
         0 ≤ conductance π P S ∧
         conductance π P S ≤ 1 ∧
         conductance π P S ≤ Qcross * Real.exp (-(Eb - Emin) / T) ∧
         stayProb π P S 0 = 1 ∧
         (∀ t : ℕ, 1 - (t : ℝ) * conductance π P S ≤ stayProb π P S t) ∧
         (∀ t η, η ≤ 1 - stayProb π P S t → 0 < Qcross →
           η * Real.exp ((Eb - Emin) / T) / Qcross ≤ (t : ℝ)) ∧
         (0 < conductance π P S → 0 < Qcross →
           let K := Nat.floor (conductance π P S)⁻¹
           Real.exp ((Eb - Emin) / T) / (2 * Qcross) ≤
             ∑ t ∈ Finset.range K, stayProb π P S t))))

theorem heavy_tail_clipping_bias_variance_stabilization
    {n : ℕ} (p g : Fin n → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin n, p i = 1)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    {α : ℝ} (hα : 0 < α) :
    (∀ x : ℝ, |scalarClip C0 x| ≤ min |x| C0 ∧
        |scalarClip C0 x - x| ≤ if C0 < |x| then |x| else 0) ∧
    (∑ i : Fin n, p i * (scalarClip C0 (g i)) ^ 2) -
        (∑ i : Fin n, p i * scalarClip C0 (g i)) ^ 2 ≤ C0 ^ 2 ∧
    |(∑ i : Fin n, p i * scalarClip C0 (g i)) - (∑ i : Fin n, p i * g i)| ≤
        (∑ i : Fin n, if C0 < |g i| then p i * |g i| else 0) ∧
    (∀ R : ℝ, 1 ≤ R → ∫ x in (1 : ℝ)..R, paretoPdf α x = 1 - R ^ (-α)) ∧
    Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, paretoPdf α x) atTop (𝓝 1) ∧
    (∀ q R : ℝ, 1 ≤ R →
        paretoTruncMom α q R =
          if q = α then α * Real.log R else (α / (α - q)) * (1 - R ^ (q - α))) ∧
    (∀ q : ℝ, (∃ L : ℝ, Tendsto (paretoTruncMom α q) atTop (𝓝 L)) ↔ q < α) ∧
    (∀ q : ℝ, q < α → Tendsto (paretoTruncMom α q) atTop (𝓝 (α / (α - q)))) ∧
    (∀ q : ℝ, α ≤ q → Tendsto (paretoTruncMom α q) atTop atTop) ∧
    (1 < α → α ≤ 2 →
        Tendsto (paretoTruncMom α 1) atTop (𝓝 (paretoMean α)) ∧
        Tendsto (fun R : ℝ => paretoTruncMom α 2 R - (paretoTruncMom α 1 R) ^ 2) atTop atTop) ∧
    (1 < α →
        (∀ C : ℝ, 1 ≤ C →
          (∫ x in (1 : ℝ)..C, x * paretoPdf α x) + C * C ^ (-α) = paretoClipMean α C ∧
          paretoMean α - paretoClipMean α C = paretoBias α C ∧
          0 < paretoBias α C ∧
          paretoBias α C ≤ paretoMean α * C ^ (1 - α) ∧
          (∫ x in (1 : ℝ)..C, x ^ 2 * paretoPdf α x) + C ^ 2 * C ^ (-α) = paretoClipM2 α C ∧
          paretoClipM2 α C ≤ C ^ 2 ∧
          paretoClipM2 α C - (paretoClipMean α C) ^ 2 ≤ C ^ 2) ∧
        (1 < paretoMean α ∧
          ∀ C : ℝ, 1 ≤ C → C ≠ paretoMean α →
            (paretoClipM2 α (paretoMean α) - 2 * paretoMean α * paretoClipMean α (paretoMean α) +
              (paretoMean α) ^ 2) <
            (paretoClipM2 α C - 2 * paretoMean α * paretoClipMean α C + (paretoMean α) ^ 2)) ∧
        (α < 2 → ∀ N : ℝ, 1 ≤ N →
          (∀ C : ℝ, 1 ≤ C → paretoClipM2 α C ≤ (2 / (2 - α)) * C ^ (2 - α)) ∧
          (∀ C : ℝ, 0 < C →
            HasDerivAt (paretoBatchMSEProxy α N)
              (2 * C ^ (1 - 2 * α) * (C ^ α / N - 1 / (α - 1))) C) ∧
          1 < paretoOptClip α N ∧
          (∀ C : ℝ, 1 ≤ C → C ≠ paretoOptClip α N →
            paretoBatchMSEProxy α N (paretoOptClip α N) < paretoBatchMSEProxy α N C) ∧
          (∀ c : ℝ, 0 < c → paretoOptClip α (c * N) = c ^ (1 / α) * paretoOptClip α N) ∧
          Tendsto (paretoBatchMSEProxy α N) atTop atTop))

theorem sde_kramers_heavytail_o43_witness :
    vGibbs 2 2 = 1 ∧
    vInfEM 2 2 (1 / 2) = 2 ∧
    emRelBias 2 (1 / 2) = 1 ∧
    vInfEM 2 2 (1 / 4) = 4 / 3 ∧
    emVar 2 2 (1 / 2) 0 1 = 2 ∧
    Tendsto (emVar 2 2 1 0) atTop atTop ∧
    gibbsUnnorm doubleWell (1 / 8) 1 / gibbsUnnorm doubleWell (1 / 8) 0 = Real.exp 2 ∧
    (7 : ℝ) < Real.exp 2 ∧
    (let E : Fin 3 → ℝ := ![0, 1 / 4, 0]
     let Q : Matrix (Fin 3) (Fin 3) ℝ := ![![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2]]
     let π := boltzmannDist E (1 / 8)
     let P := mhStep π Q
     let S : Finset (Fin 3) := {0}
     (∀ x y, π x * P x y = π y * P y x) ∧
     (∀ y, ∑ x : Fin 3, π x * P x y = π y) ∧
     conductance π P S = (1 / 2) * Real.exp (-2) ∧
     (7 : ℝ) < ∑ t ∈ Finset.range (Nat.floor (conductance π P S)⁻¹), stayProb π P S t) ∧
    paretoMean (3 / 2) = 3 ∧
    paretoClipMean (3 / 2) 4 = 2 ∧
    paretoBias (3 / 2) 4 = 1 ∧
    paretoClipM2 (3 / 2) 4 = 5 ∧
    paretoBatchMSEProxy (3 / 2) 1 1 = 5 ∧
    paretoBatchMSEProxy (3 / 2) 1 4 = 6 ∧
    paretoBatchMSEProxy (3 / 2) 1 (paretoOptClip (3 / 2) 1) < 5 ∧
    paretoOptClip (3 / 2) 8 = 4 * paretoOptClip (3 / 2) 1

```

### `O32` — O44 (`O-9` | Level-2 Deepening toward `✅ SOLID`): Hessian-Lipschitz Coupled Saddle Escape, — Heterogeneous Non-Scalar Matrix Local-SGD Bias & Random-Delay Async-SGD Moment Separati
*File*: `TheoryLab/NNSubRiemannian/O32HessianLipEscapeHeteroLocalSGDAndRandomDelay.lean` (790 lines | 4 theorems, 0 lemmas, 9 defs)

```lean
theorem pgd_hessian_lipschitz_coupling_escape :
    (∀ (n : ℕ) (η γ ρ S r0 : ℝ) (lam : Fin n → ℝ)
      (x x' δ : ℕ → Fin (n + 1) → ℝ),
      0 < η → 0 < γ → 0 ≤ ρ → 0 < S → 0 < r0 →
      ρ * S ≤ γ / 4 →
      (∀ j : Fin n, 0 ≤ lam j ∧ η * lam j ≤ 1) →
      (x' 0 0 - x 0 0 = r0) →
      (∀ j : Fin n, x' 0 j.succ - x 0 j.succ = 0) →
      (∀ t : ℕ, x' (t + 1) 0 - x (t + 1) 0 =
        (1 + η * γ) * (x' t 0 - x t 0) - η * δ t 0) →
      (∀ t : ℕ, ∀ j : Fin n, x' (t + 1) j.succ - x (t + 1) j.succ =
        (1 - η * lam j) * (x' t j.succ - x t j.succ) - η * δ t j.succ) →
      (∀ t : ℕ,
        supNormVec (Nat.succ_pos n) (fun i => x t i - x 0 i) ≤ S →
        supNormVec (Nat.succ_pos n) (fun i => x' t i - x 0 i) ≤ S →
        supNormVec (Nat.succ_pos n) (δ t) ≤
          ρ * S * supNormVec (Nat.succ_pos n) (fun i => x' t i - x t i)) →
      ∀ T : ℕ, 2 * S < (1 + η * γ / 2) ^ T * r0 →
        (∃ t ≤ T, S < supNormVec (Nat.succ_pos n) (fun i => x t i - x 0 i) ∨
          S < supNormVec (Nat.succ_pos n) (fun i => x' t i - x 0 i))) ∧
    (∀ (η γ S r0 : ℝ), 0 < η → 0 < γ → 0 < S → 0 < r0 →
      let T : ℕ := Nat.ceil (Real.log (2 * S / r0) / Real.log (1 + η * γ / 2)) + 1
      2 * S < (1 + η * γ / 2) ^ T * r0) ∧
    (∀ (m : ℕ) (η S : ℝ) (f : ℕ → ℝ) (g : ℕ → Fin m → ℝ) (x : ℕ → Fin m → ℝ) (T : ℕ),
      0 < η → 0 < S → 0 < T →
      (∀ t < T, ∀ i : Fin m, x (t + 1) i = x t i - η * g t i) →
      (∀ t < T, f (t + 1) ≤ f t - (η / 2) * ∑ i : Fin m, (g t i) ^ 2) →
      S ^ 2 < ∑ i : Fin m, (x T i - x 0 i) ^ 2 →
      S ^ 2 / (2 * η * (T : ℝ)) < f 0 - f T) ∧
    (∀ (γ lam ρ : ℝ), 0 ≤ ρ →
      let δ := fun (z z' : Fin 2 → ℝ) (i : Fin 2) =>
        match i with
        | ⟨0, _⟩ => (ρ / 2) * ((z' 0 ^ 2 + z' 1 ^ 2) - (z 0 ^ 2 + z 1 ^ 2))
        | ⟨1, _⟩ => ρ * (z' 0 * z' 1 - z 0 * z 1)
      ∀ (z z' : Fin 2 → ℝ) (S : ℝ),
        supNormVec (by norm_num) z ≤ S → supNormVec (by norm_num) z' ≤ S →
        ∀ i : Fin 2, |δ z z' i| ≤ 2 * ρ * S * supNormVec (by norm_num) (fun k => z' k - z k))

theorem heterogeneous_matrix_local_sgd_exact_bias {M n : ℕ} (hM : 0 < M)
    (η : ℝ) (Hmat : Fin M → Matrix (Fin n) (Fin n) ℝ) (xOpt : Fin M → Fin n → ℝ) :
    let Hsum : Matrix (Fin n) (Fin n) ℝ := ∑ m : Fin M, Hmat m
    let rhsSum : Fin n → ℝ := ∑ m : Fin M, Matrix.mulVec (Hmat m) (xOpt m)
    (∀ (m : Fin M) (H : ℕ) (x0 : Fin n → ℝ),
      (localStep η (Hmat m) (xOpt m))^[H] x0 - xOpt m =
        Matrix.mulVec ((1 - η • Hmat m) ^ H) (x0 - xOpt m)) ∧
    (∀ (H : ℕ) (x0 : Fin n → ℝ),
      ((M : ℝ)⁻¹ • ∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[H] x0 = x0) ↔
        Matrix.mulVec (effOp η Hmat H) x0 =
          ∑ m : Fin M, Matrix.mulVec (1 - (1 - η • Hmat m) ^ H) (xOpt m)) ∧
    (η ≠ 0 → ∀ x0 : Fin n → ℝ,
      ((M : ℝ)⁻¹ • ∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[1] x0 = x0) ↔
        Matrix.mulVec Hsum x0 = rhsSum) ∧
    (η ≠ 0 → ∀ (x0 xStar : Fin n → ℝ),
      Matrix.mulVec Hsum xStar = rhsSum →
      ((M : ℝ)⁻¹ • ∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[2] x0 = x0) →
      Matrix.mulVec Hsum (x0 - xStar) =
        (η / 2) • ∑ m : Fin M, Matrix.mulVec (Hmat m * Hmat m) (x0 - xOpt m)) ∧
    (∀ (m : Fin M) (i j : Fin n),
      Tendsto (fun H : ℕ => ((1 - η • Hmat m) ^ H) i j) atTop (𝓝 0) →
      Tendsto (fun H : ℕ => (1 - (1 - η • Hmat m) ^ H) i j) atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j))) ∧
    ((∀ (m : Fin M) (i j : Fin n),
        Tendsto (fun H : ℕ => ((1 - η • Hmat m) ^ H) i j) atTop (𝓝 0)) →
      ∀ (x0 : Fin n → ℝ) (i : Fin n),
        Tendsto (fun H : ℕ => (∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[H] x0 i) / (M : ℝ))
          atTop (𝓝 ((∑ m : Fin M, xOpt m i) / (M : ℝ))))

theorem random_delay_async_sgd_moment_stability :
    (∀ (a q noiseVar S C : ℝ), 0 < a → 0 ≤ q → q ≤ 1 → 0 < noiseVar →
      S = asyncVarStep a q noiseVar S S C →
      C = asyncCovStep a q S C →
      (S * (a * (2 - a - q * a ^ 2) / (1 + q * a)) = noiseVar) ∧
      (0 ≤ S → q * a ^ 2 + a < 2 ∧ S = asyncSteadyVar a q noiseVar)) ∧
    (∀ q : ℝ, 0 < q → q ≤ 1 →
      let aStar := asyncMSThresh q
      q * aStar ^ 2 + aStar = 2 ∧ 1 ≤ aStar ∧ aStar < 2 ∧
      (∀ a : ℝ, 0 < a → (q * a ^ 2 + a < 2 ↔ a < aStar))) ∧
    (asyncMSThresh 1 = 1 ∧
      ∀ q₁ q₂ : ℝ, 0 < q₁ → q₁ < q₂ → q₂ ≤ 1 → asyncMSThresh q₂ < asyncMSThresh q₁) ∧
    (∀ (a q₁ q₂ noiseVar : ℝ), 0 < a → 0 < noiseVar →
      0 ≤ q₁ → q₁ < q₂ → q₂ ≤ 1 → q₂ * a ^ 2 + a < 2 →
      asyncSteadyVar a q₁ noiseVar < asyncSteadyVar a q₂ noiseVar) ∧
    (∀ (a q noiseVar : ℝ) (S d : ℕ → ℝ),
      0 < a → a < 1 → 0 ≤ q → q ≤ 1 → q * a ^ 2 + a < 1 → 0 ≤ noiseVar →
      (∀ t : ℕ, 0 ≤ S t) → (∀ t : ℕ, 0 ≤ d t) →
      (∀ t : ℕ, S (t + 2) = (1 - a * (2 - a - q + q * a)) * S (t + 1) -
        q * a * (1 - a) * S t + q * a * d (t + 1) + noiseVar) →
      (∀ t : ℕ, d (t + 2) = (1 - q) * a ^ 2 * S (t + 1) + q * a ^ 2 * S t + noiseVar) →
      let c := (1 - a) / a
      let ρ := max (1 - a) (q * a ^ 2 / (1 - a))
      let V := fun t => S t + c * d t
      0 < ρ ∧ ρ < 1 ∧
      (∀ t : ℕ, V (t + 2) ≤ ρ * V (t + 1) + noiseVar / a) ∧
      (∀ t : ℕ, V (t + 1) ≤ ρ ^ t * V 1 + noiseVar / (a * (1 - ρ)))) ∧
    (let M := asyncMeanMat (8 / 5) (1 / 2)
     let Vm := fun v : Fin 2 → ℝ => 25 * v 0 ^ 2 - 4 * v 0 * v 1 + 20 * v 1 ^ 2
     (∀ v : Fin 2 → ℝ, 0 ≤ Vm v ∧ (Vm v = 0 ↔ v = 0)) ∧
     (∀ v : Fin 2 → ℝ, Vm (Matrix.mulVec M v) ≤ (9 / 10) * Vm v) ∧
     (2 - (8 / 5 : ℝ) - (1 / 2) * (8 / 5) ^ 2 < 0) ∧
     (∀ (noiseVar S C : ℝ), 0 < noiseVar → 0 ≤ S →
       ¬(S = asyncVarStep (8 / 5) (1 / 2) noiseVar S S C ∧
         C = asyncCovStep (8 / 5) (1 / 2) S C)))

theorem saddle_localsgd_async_o44_witness :
    ((1 : ℝ) * (1 / 4) ≤ 1 / 4 ∧ 2 * (1 / 4 : ℝ) < (1 + (1 / 4) * 1 / 2) ^ 18 * (1 / 16)) ∧
    (let Hmat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
       ![Matrix.diagonal ![2, 1], Matrix.diagonal ![1, 2]]
     let xOpt : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
     Matrix.mulVec (∑ m : Fin 2, Hmat m) ![2 / 3, 0] =
       ∑ m : Fin 2, Matrix.mulVec (Hmat m) (xOpt m) ∧
     ((2 : ℝ)⁻¹ • ∑ m : Fin 2, (localStep (1 / 2) (Hmat m) (xOpt m))^[1] ![2 / 3, 0] = ![2 / 3, 0]) ∧
     ((2 : ℝ)⁻¹ • ∑ m : Fin 2, (localStep (1 / 2) (Hmat m) (xOpt m))^[2] ![4 / 7, 0] = ![4 / 7, 0]) ∧
     (4 / 7 : ℝ) ≠ 2 / 3 ∧
     (1 / 2 : ℝ) ≠ 2 / 3) ∧
    (asyncMSThresh (1 / 2) = Real.sqrt 5 - 1 ∧
     asyncSteadyVar (1 / 2) (1 / 2) 1 = 20 / 11 ∧
     asyncSteadyVar (1 / 2) 0 1 = 4 / 3 ∧
     (4 / 3 : ℝ) < 20 / 11)

```

### `O33` — O45 (`O-10` | New Level-2 Frontier: Online Convex Optimization, FTRL & Universal Regret): — BTL/FTRL Master Lemma, `O(√T)` vs. `O(log T)` Dichotomy, — Data-Adaptive AdaGrad-Norm & 
*File*: `TheoryLab/NNSubRiemannian/O33OnlineConvexOptFTRLAndAdaGrad.lean` (1354 lines | 4 theorems, 1 lemmas, 5 defs)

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

### `O34` — O46 (`O-11` | NEW Level-2 Frontier: Acceleration, Composite FISTA & Black-Box Complexity Lower Bounds)
*File*: `TheoryLab/NNSubRiemannian/O34NesterovAccelerationFISTAAndLowerBound.lean` (1486 lines | 4 theorems, 9 lemmas, 8 defs)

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

### `O35` — O47 (`O-12` | NEW Level-2 Frontier: Monotone Operators, Splitting, ADMM & Primal–Dual Optimization)
*File*: `TheoryLab/NNSubRiemannian/O35MonotoneOperatorsSplittingAndADMM.lean` (1402 lines | 5 theorems, 1 lemmas, 20 defs)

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

### `O36` — O48 (`O-13` | NEW Level-2 Frontier: Constrained Optimization, KKT, Self-Concordant Barriers & Frank–Wolfe)
*File*: `TheoryLab/NNSubRiemannian/O36KKTSelfConcordanceAndFrankWolfe.lean` (1296 lines | 4 theorems, 7 lemmas, 6 defs)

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

### `O37` — O37 (P0 Flagship #2, Stage 1): Anisotropic Label-Noise Fiber Drift & Holonomy Activation
*File*: `TheoryLab/NNSubRiemannian/O37AnisotropicFiberDrift.lean` (9041 lines | 16 theorems, 106 lemmas, 32 defs)

```lean
theorem lyap_sol_unique_of_spd {N : ℕ} {K SigmaM Q₁ Q₂ : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K)
    (h₁ : K * Q₁ + Q₁ * K = SigmaM)
    (h₂ : K * Q₂ + Q₂ * K = SigmaM) :
    Q₁ = Q₂

theorem lyap_sol_symm_of_spd {N : ℕ} {K SigmaM Q : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K) (hSigmaM : O39.IsSymmMat SigmaM)
    (hQ : K * Q + Q * K = SigmaM) :
    O39.IsSymmMat Q

theorem lyap_commutator_eq_zero_iff {N : ℕ} {K SigmaM Q : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K) (hQ : K * Q + Q * K = SigmaM) :
    K * Q - Q * K = 0 ↔ K * SigmaM - SigmaM * K = 0

theorem anisotropic_fiber_drift_decomp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (z : E)
    {K SigmaM Q : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K) (hSigmaM : O39.IsSymmMat SigmaM)
    (hQ : K * Q + Q * K = SigmaM) :
    O39.IsSymmMat Q ∧
    anisoDrift Φ z K Q = symmDrift Φ z SigmaM + skewDrift Φ z K Q

theorem vertProj_gradient_trace_ntkMatrix
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {z : E}
    (hΦ : ContDiffAt ℝ 2 Φ z) :
    vertProj Φ z (gradient (fun x => Matrix.trace (ntkMatrix Φ x)) z) =
      (2 : ℝ) • ∑ i : Fin N, vertCouplingPlus Φ z (basisVec i) (basisVec i)

theorem isotropic_fiber_drift_eq_neg_quarter_trace_grad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (z : E) (σSq : ℝ)
    (hΦ : ContDiffAt ℝ 2 Φ z)
    (hsurj : Function.Surjective (fderiv ℝ Φ z))
    {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : ntkMatrix Φ z * Q + Q * ntkMatrix Φ z = σSq • (1 : Matrix (Fin N) (Fin N) ℝ)) :
    let K := ntkMatrix Φ z
    Q = (σSq / 2) • K⁻¹ ∧
    K * Q - Q * K = 0 ∧
    anisoDrift Φ z K Q =
      -(σSq / 4) • vertProj Φ z (gradient (fun x => Matrix.trace (ntkMatrix Φ x)) z)

theorem anisotropic_skew_activation_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := basisVec 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := basisVec 1
    let b₂ : EuclideanSpace ℝ (Fin 3) := basisVec 2
    let θ₀ : EuclideanSpace ℝ (Fin 3) := 0
    let K := ntkMatrix gatedWitnessPhi θ₀
    let SigmaM : Matrix (Fin 2) (Fin 2) ℝ := ![![8, 5], ![5, 4]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![1, 2]]
    let SigmaIso : Matrix (Fin 2) (Fin 2) ℝ := (6 : ℝ) • 1
    let Qiso : Matrix (Fin 2) (Fin 2) ℝ := ![![3 / 4, 0], ![0, 3]]
    ContDiff ℝ 2 gatedWitnessPhi ∧
    Function.Surjective (fderiv ℝ gatedWitnessPhi θ₀) ∧
    O39.IsSPDMat K ∧
    K = ![![4, 0], ![0, 1]] ∧
    O39.IsSPDMat SigmaM ∧
    K * Q + Q * K = SigmaM ∧
    K * Q - Q * K = ![![0, 3], ![-3, 0]] ∧
    vertCouplingMinus gatedWitnessPhi θ₀ e₀ e₁ = (2⁻¹ : ℝ) • b₂ ∧
    skewDrift gatedWitnessPhi θ₀ K Q = (-(3 / 2 : ℝ)) • b₂ ∧
    symmDrift gatedWitnessPhi θ₀ SigmaM = (-(21 / 2 : ℝ)) • b₂ ∧
    anisoDrift gatedWitnessPhi θ₀ K Q = (-(12 : ℝ)) • b₂ ∧
    vertProj gatedWitnessPhi θ₀ (gradient (fun x => Matrix.trace (ntkMatrix gatedWitnessPhi x)) θ₀) =
      (4 : ℝ) • b₂ ∧
    K * Qiso + Qiso * K = SigmaIso ∧
    anisoDrift gatedWitnessPhi θ₀ K Qiso = (-(6 : ℝ)) • b₂ ∧
    anisoDrift gatedWitnessPhi θ₀ K Q ≠ anisoDrift gatedWitnessPhi θ₀ K Qiso ∧
    anisoDrift gatedWitnessPhi θ₀ K Q ≠ symmDrift gatedWitnessPhi θ₀ SigmaM

theorem shadowParam_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ m g : E) (η β : ℝ) (hβ : β ≠ 1) :
    let m' := β • m + (1 - β) • g
    let θ' := θ - η • m'
    shadowParam θ' m' η β = shadowParam θ m η β - η • g

theorem lyapInv_solves {N : ℕ} {K Y : Matrix (Fin N) (Fin N) ℝ} (hK : O39.IsSPDMat K) :
    K * lyapInv K Y + lyapInv K Y * K = Y

theorem lyapInv_frobNorm_le {N : ℕ} {K Y : Matrix (Fin N) (Fin N) ℝ} {κ : ℝ}
    (hK : O39.IsSPDMat K) (hκ_pos : 0 < κ)
    (hκ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K *ᵥ v)) :
    frobNorm (lyapInv K Y) ≤ (2 * κ)⁻¹ * frobNorm Y

theorem lyapInv_sub_frobNorm_le {N : ℕ} {K₁ K₂ Y : Matrix (Fin N) (Fin N) ℝ} {κ : ℝ}
    (hK₁ : O39.IsSPDMat K₁) (hK₂ : O39.IsSPDMat K₂) (hκ_pos : 0 < κ)
    (hκ₁ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K₁ *ᵥ v))
    (hκ₂ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K₂ *ᵥ v)) :
    frobNorm (lyapInv K₁ Y - lyapInv K₂ Y) ≤
      (2 * κ ^ 2)⁻¹ * frobNorm (K₁ - K₂) * frobNorm Y

theorem norm_matVec_one_sub_eta_K_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} {κ L η : ℝ}
    (hK : O39.IsSPDMat K) (hκ_pos : 0 < κ) (hη0 : 0 ≤ η) (hηL : η * L ≤ 1)
    (hκ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K *ᵥ v))
    (hL : ∀ v : Fin N → ℝ, dotProduct v (K *ᵥ v) ≤ L * dotProduct v v)
    (v : EuclideanSpace ℝ (Fin N)) :
    ‖matVec (1 - η • K) v‖ ≤ (1 - η * κ) * ‖v‖

theorem vertProj_formula_of_spd
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {p : E}
    (hΦ : DifferentiableAt ℝ Φ p) (hK : O39.IsSPDMat (ntkMatrix Φ p)) (v : E) :
    vertProj Φ p v = v - horizField Φ (matVec (ntkMatrix Φ p)⁻¹ (fderiv ℝ Φ p v)) p

theorem fderiv_proj_eq_vertProj_and_fderiv2_horiz_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {projP : E → E} {y : EuclideanSpace ℝ (Fin N)} {z : E}
    (hΦ : ContDiffAt ℝ 2 Φ z) (hsurj : Function.Surjective (fderiv ℝ Φ z))
    (hprojP : ContDiffAt ℝ 2 projP z) (hprojPz : projP z = z)
    (hfiber : ∀ᶠ θ in nhds z, Φ (projP θ) = y)
    (horth : ∀ᶠ θ in nhds z, ∀ v ∈ vertSpace Φ (projP θ), inner ℝ (projP θ - θ) v = 0) :
    (∀ u : E, fderiv ℝ projP z u = vertProj Φ z u) ∧
    (∀ u w : E, u ∈ (vertSpace Φ z)ᗮ → w ∈ (vertSpace Φ z)ᗮ →
      fderiv ℝ (fderiv ℝ projP) z w u = 0)

theorem momentum_sgd_fiber_tracking {P N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : MeasureTheory.Measure Ω₀}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ}
    {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ CB Cξ β : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    (sh : ShockSpec ν SigmaM CB Cξ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ CT : ℝ, 0 < CT ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      (MeasureTheory.Measure.pi fun _ : Fin ⌊T / η ^ 2⌋₊ => ν)
        {ω | ∃ k : ℕ, ∃ hk : k ≤ ⌊T / η ^ 2⌋₊,
          ‖(momTraj Φ y sh.B sh.ξ η β (z 0) 0 k (TheoryLab.Support.pref k hk ω)).1 -
            z ((k : ℝ) * η ^ 2)‖ > CT * Real.sqrt (η * Real.log η⁻¹)} ≤
        ENNReal.ofReal η

theorem rope_holonomy_tracking_witness :
    let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    (∀ z : ℝ, ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]) = ![![4, 0], ![0, 1]]) ∧
    (∀ (z : ℝ) (i j : Fin 2),
      vertCouplingPlus ropePhi (WithLp.toLp 2 ![0, 0, z]) (basisVec i) (basisVec j) = 0) ∧
    (∀ z : ℝ,
      vertCouplingMinus ropePhi (WithLp.toLp 2 ![0, 0, z]) (basisVec 0) (basisVec 1) = (-2 : ℝ) • e2) ∧
    (∀ z : ℝ,
      anisoDrift ropePhi (WithLp.toLp 2 ![0, 0, z])
        (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]))
        (lyapInv (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z])) ropeSigma) = (24 / 5 : ℝ) • e2) ∧
    (∀ z : ℝ,
      anisoDrift ropePhi (WithLp.toLp 2 ![0, 0, z])
        (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]))
        (lyapInv (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z])) ropeIsoSigma) = 0) ∧
    (∃ CT : ℝ, 0 < CT ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      (MeasureTheory.Measure.pi fun _ : Fin ⌊(1 : ℝ) / η ^ 2⌋₊ => ropeNu)
        {ω | ∃ k : ℕ, ∃ hk : k ≤ ⌊(1 : ℝ) / η ^ 2⌋₊,
          ‖(momTraj ropePhi 0 (fun _ => 1) ropeXi η (1 / 2) (ropeZ 0) 0 k
              (TheoryLab.Support.pref k hk ω)).1 -
            ropeZ ((k : ℝ) * η ^ 2)‖ > CT * Real.sqrt (η * Real.log η⁻¹)} ≤
        ENNReal.ofReal η)

```

### `O38` — O38 (`O-3` | `O01 × O05 × E08`): — Non-Commuting Curvature Under Stateful Adaptive Preconditioning (`RMSProp` / `Adam`)
*File*: `TheoryLab/NNSubRiemannian/O38NonCommutingAdam.lean` (846 lines | 6 theorems, 1 lemmas, 4 defs)

```lean
theorem flat_eigenmode_diag_precond_lower {d : ℕ} (hd : 0 < d)
    (H : Matrix (Fin d) (Fin d) ℝ) (D : Fin d → ℝ) (hD : ∀ i, 0 < D i)
    (uMax uMin : Fin d → ℝ) {lamMax lamMin c : ℝ}
    (hc : 0 < c) (hlamMin : 0 < lamMin)
    (hMax_eig : H.mulVec uMax = lamMax • uMax)
    (hMin_eig : H.mulVec uMin = lamMin • uMin)
    (hMax_flat : ∀ i, uMax i ^ 2 = c)
    (hMin_flat : ∀ i, uMin i ^ 2 = c) :
    let S := diagPrecond D H
    let wMax : Fin d → ℝ := fun i => Real.sqrt (D i) * uMax i
    let wMin : Fin d → ℝ := fun i => Real.sqrt (D i) * uMin i
    0 < dotProduct wMax wMax ∧
    0 < dotProduct wMin wMin ∧
    dotProduct wMax (S.mulVec wMax) / dotProduct wMax wMax =
      lamMax * ((d : ℝ) * c) / (c * ∑ i : Fin d, D i) ∧
    dotProduct wMin (S.mulVec wMin) / dotProduct wMin wMin =
      lamMin * ((d : ℝ) * c) / (c * ∑ i : Fin d, D i) ∧
    (dotProduct wMax (S.mulVec wMax) / dotProduct wMax wMax) /
      (dotProduct wMin (S.mulVec wMin) / dotProduct wMin wMin) = lamMax / lamMin

theorem rotated_2d_jacobi_cond_exact (θ : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) :
    let H := rot2Hess θ κ
    let h00 := H 0 0
    let h11 := H 1 1
    let ρ := H 0 1 / Real.sqrt (h00 * h11)
    let S := diagPrecond ![h00, h11] H
    let κEff := (1 + |ρ|) / (1 - |ρ|)
    0 < h00 ∧ 0 < h11 ∧
    S = ![![1, ρ], ![ρ, 1]] ∧
    |ρ| < 1 ∧
    S.mulVec ![1, 1] = (1 + ρ) • ![1, 1] ∧
    S.mulVec ![1, -1] = (1 - ρ) • ![1, -1] ∧
    1 + ((κ - 1) ^ 2 / (4 * κ)) * Real.sin (2 * θ) ^ 2 ≤ κEff ∧
    κEff ≤ κ

theorem rmsprop_noncommuting_global_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L η β₂ ε VMax : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η) (hη : η ≤ ε / L)
    (hβ0 : 0 ≤ β₂) (hβ1 : β₂ < 1) (hε : 0 < ε)
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ v₀ : Fin d → ℝ) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hVMax_v : ∀ i, v₀ i ≤ VMax)
    (hVMax_g : L * dotProduct x₀ (H.mulVec x₀) ≤ VMax) :
    let f : (Fin d → ℝ) → ℝ := fun x => (1 / 2 : ℝ) * dotProduct x (H.mulVec x)
    let traj : ℕ → (Fin d → ℝ) × (Fin d → ℝ) := fun t => (rmspropStep H η β₂ ε)^[t] (x₀, v₀)
    (∀ t i, 0 ≤ (traj t).2 i ∧ (traj t).2 i ≤ VMax) ∧
    (∀ t, f (traj (t + 1)).1 ≤ f (traj t).1) ∧
    (∀ t, f (traj t).1 ≤ (1 - η * μ / (Real.sqrt VMax + ε)) ^ t * f x₀)

theorem adam_ema_step_bound {β₁ β₂ ε : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hγ : β₁ ^ 2 < β₂) (hε : 0 < ε) (g : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    let mHat := adamEma β₁ g t / (1 - β₁ ^ t)
    let vHat := adamEma β₂ (fun s => g s ^ 2) t / (1 - β₂ ^ t)
    0 ≤ vHat ∧
    |mHat| / (Real.sqrt vHat + ε) ≤
      ((1 - β₁) / (1 - β₁ ^ t)) *
        Real.sqrt ((1 - β₂ ^ t) / ((1 - β₂) * (1 - β₁ ^ 2 / β₂)))

theorem rmsprop_rotated_flat_mode_stall {κ η β₂ ε c w vStar : ℝ}
    (hη : 0 ≤ η) (hβ0 : 0 ≤ β₂) (hβ1 : β₂ < 1) (hε : 0 < ε)
    (hw : 0 < w) (hgap : w < κ * c) (hv : 0 ≤ vStar) :
    let H := rot2Hess (Real.pi / 4) κ
    let st' := rmspropStep H η β₂ ε (![c + w, c - w], ![vStar, vStar])
    let w' := (st'.1 0 - st'.1 1) / 2
    w * (1 - η / (Real.sqrt (1 - β₂) * (κ * c - w) + ε)) ≤ w'

theorem o38_noncommuting_adam_witness :
    let H100 := rot2Hess (Real.pi / 4) 100
    (∀ D : Fin 2 → ℝ, (∀ i, 0 < D i) →
      let S := diagPrecond D H100
      let wMax : Fin 2 → ℝ := fun i => Real.sqrt (D i) * ![1, 1] i
      let wMin : Fin 2 → ℝ := fun i => Real.sqrt (D i) * ![1, -1] i
      (dotProduct wMax (S.mulVec wMax) / dotProduct wMax wMax) /
        (dotProduct wMin (S.mulVec wMin) / dotProduct wMin wMin) = 100) ∧
    (98 / 100 : ℝ) <
      ((rmspropStep H100 (1 / 2) (3 / 4) (1 / 100) (![2, 0], ![0, 0])).1 0 -
        (rmspropStep H100 (1 / 2) (3 / 4) (1 / 100) (![2, 0], ![0, 0])).1 1) / 2 ∧
    (rmspropStep ![![100, 0], ![0, 1]] (1 / 2) (3 / 4) (1 / 100) (![1, 1], ![0, 0])).1 1 <
      1 / 10 ∧
    (let H5 := rot2Hess (Real.pi / 4) 5
     ∀ t : ℕ,
       (1 / 2 : ℝ) * dotProduct ((rmspropStep H5 (1 / 500) (3 / 4) (1 / 100))^[t] (![1, 0], ![0, 0])).1
         (H5.mulVec ((rmspropStep H5 (1 / 500) (3 / 4) (1 / 100))^[t] (![1, 0], ![0, 0])).1) ≤
       (1 - (1 / 500 : ℝ) / (Real.sqrt 25 + 1 / 100)) ^ t * ((1 / 2 : ℝ) * dotProduct ![1, 0] (H5.mulVec ![1, 0])))

```

### `O39` — O39 (`O-2` | `O03 × E08`): — High-Dimensional Edge of Stability: Rotating Eigenspaces, Re-Stabilization Islands & Matrix Curvature
*File*: `TheoryLab/NNSubRiemannian/O39HighDimEoSRotatingCurvature.lean` (823 lines | 12 theorems, 4 lemmas, 9 defs)

```lean
theorem hasDerivAt_highDimEosLoss_x {d : ℕ} (x : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : Sᵀ = S) (i : Fin d) :
    HasDerivAt (fun t : ℝ => highDimEosLoss (Function.update x i (x i + t)) S)
      (S.mulVec x i) 0

theorem hasDerivAt_highDimEosLoss_S {d : ℕ} (x : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    HasDerivAt (fun t : ℝ => highDimEosLoss x (S + t • outer (fun k => if k = i then 1 else 0)
        (fun k => if k = j then 1 else 0)))
      ((1 / 2 : ℝ) * x i * x j) 0

theorem highDim_eos_sym_trace_and_energy_bounds {d : ℕ} {η : ℝ} (hη : 0 < η)
    (x₀ : Fin d → ℝ) (S₀ : Matrix (Fin d) (Fin d) ℝ) (hS₀ : S₀ᵀ = S₀) :
    let p : ℕ → (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ := fun t => (highDimEosStep η)^[t] (x₀, S₀)
    (∀ t, (p t).2ᵀ = (p t).2) ∧
    (∀ t, Matrix.trace (p (t + 1)).2 = Matrix.trace (p t).2 - (η / 2) * dotProduct (p t).1 (p t).1) ∧
    (∀ t, (p t).2 * (p (t + 1)).2 - (p (t + 1)).2 * (p t).2 =
      -(η / 2) • ((p t).2 * outer (p t).1 (p t).1 - outer (p t).1 (p t).1 * (p t).2)) ∧
    (∀ t, frobNorm ((p (t + 1)).2 - (p t).2) = (η / 2) * dotProduct (p t).1 (p t).1) ∧
    (∀ T : ℕ, (∀ v : Fin d → ℝ, 0 ≤ dotProduct v ((p T).2.mulVec v)) →
      (∑ t ∈ Finset.range T, dotProduct (p t).1 (p t).1 ≤ (2 / η) * Matrix.trace S₀) ∧
      (∑ t ∈ Finset.range T, frobNorm ((p (t + 1)).2 - (p t).2) ≤ Matrix.trace S₀))

theorem highDim_eos_rayleigh_and_crossing {d : ℕ} (_hd : 0 < d) {η : ℝ} (hη : 0 < η)
    (x₀ : Fin d → ℝ) (hx₀ : 0 < dotProduct x₀ x₀)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (hS₀ : S₀ᵀ = S₀) :
    let p : ℕ → (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ := fun t => (highDimEosStep η)^[t] (x₀, S₀)
    (∀ (x : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ), Sᵀ = S →
      dotProduct (x - η • S.mulVec x) (x - η • S.mulVec x) - dotProduct x x =
        η * (η * dotProduct (S.mulVec x) (S.mulVec x) - 2 * dotProduct x (S.mulVec x))) ∧
    (∀ (x : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ), Sᵀ = S →
      (∀ v : Fin d → ℝ, (2 / η) * dotProduct v v ≤ dotProduct v (S.mulVec v)) →
      dotProduct x x ≤ dotProduct (x - η • S.mulVec x) (x - η • S.mulVec x)) ∧
    (∃ N : ℕ, (∃ v : Fin d → ℝ, dotProduct v ((p N).2.mulVec v) < (2 / η) * dotProduct v v) ∧
      (∀ t : ℕ, (∀ s ≤ t, ∀ v : Fin d → ℝ, (2 / η) * dotProduct v v ≤ dotProduct v ((p s).2.mulVec v)) →
        Matrix.trace (p t).2 ≤ Matrix.trace S₀ - (t : ℝ) * ((η / 2) * dotProduct x₀ x₀)))

theorem rotating_gd_corotating_reduction (ω η lam₁ lam₂ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℕ) :
    let x := rotGDIter ω η lam₁ lam₂ x₀
    let M := monoMat ω η lam₁ lam₂
    (rot2 ((t : ℝ) * ω))ᵀ.mulVec (x t) = (M ^ t).mulVec x₀ ∧
    dotProduct (x t) (x t) = dotProduct ((M ^ t).mulVec x₀) ((M ^ t).mulVec x₀)

theorem rotating_eos_quarter_turn_iff (η lam₁ lam₂ : ℝ) :
    let M := monoMat (Real.pi / 2) η lam₁ lam₂
    let μ := |(1 - η * lam₁) * (1 - η * lam₂)|
    let x := fun x₀ => rotGDIter (Real.pi / 2) η lam₁ lam₂ x₀
    M ^ 2 = -((1 - η * lam₁) * (1 - η * lam₂)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (∀ x₀ k, dotProduct (x x₀ (2 * k)) (x x₀ (2 * k)) = μ ^ (2 * k) * dotProduct x₀ x₀) ∧
    (μ < 1 → ∀ x₀, Tendsto (fun t => dotProduct (x x₀ t) (x x₀ t)) atTop (𝓝 0)) ∧
    (μ = 1 → ∀ x₀ k, dotProduct (x x₀ (2 * k)) (x x₀ (2 * k)) = dotProduct x₀ x₀ ∧
      x x₀ (4 * k) = x₀) ∧
    (1 < μ → ∀ x₀, 0 < dotProduct x₀ x₀ →
      Tendsto (fun k => dotProduct (x x₀ (2 * k)) (x x₀ (2 * k))) atTop atTop)

theorem rotating_eos_isotropic_invariant (ω η lam : ℝ) (x₀ : Fin 2 → ℝ) (t : ℕ) :
    dotProduct (rotGDIter ω η lam lam x₀ t) (rotGDIter ω η lam lam x₀ t) =
      (1 - η * lam) ^ (2 * t) * dotProduct x₀ x₀

theorem rotating_eos_kappa2_uniform_expansion {η : ℝ} (hη0 : 0 < η) (hη_lt : η < 3 / 2) :
    |(1 - η * 2) * (1 - η * 1)| < 1 ∧
    (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t =>
      dotProduct (rotGDIter (Real.pi / 2) η 2 1 x₀ t) (rotGDIter (Real.pi / 2) η 2 1 x₀ t))
      atTop (𝓝 0)) ∧
    (1 < η → Tendsto (fun t => |quadGDIter η 2 1 t|) atTop atTop)

theorem hasDerivAt_bilinearLoss_a {d r : ℕ} (y : Fin d → ℝ) (a : Fin r → ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) :
    HasDerivAt (fun t : ℝ => bilinearLoss y (Function.update a j (a j + t)) B)
      (Bᵀ.mulVec (B.mulVec a - y) j) 0

theorem hasDerivAt_bilinearLoss_B {d r : ℕ} (y : Fin d → ℝ) (a : Fin r → ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (i : Fin d) (j : Fin r) :
    HasDerivAt (fun t : ℝ => bilinearLoss y a
        (B + t • outer (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)))
      ((B.mulVec a - y) i * a j) 0

theorem bilinear_highd_imbalance_cancellation {d r : ℕ} (η : ℝ) (y : Fin d → ℝ)
    (a : Fin r → ℝ) (B : Matrix (Fin d) (Fin r) ℝ) :
    let e := B.mulVec a - y
    let g := Bᵀ.mulVec e
    let a' := a - η • g
    let B' := B - η • outer e a
    B'ᵀ * B' - outer a' a' =
      (Bᵀ * B - outer a a) + η ^ 2 • (dotProduct e e • outer a a - outer g g)

theorem o39_highdim_eos_witness :
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![4, 1], ![1, 2]]
    let p := fun t => (highDimEosStep 1)^[t] (![1, 0], S₀)
    (S₀ * (p 1).2 - (p 1).2 * S₀ ≠ 0 ∧
      Matrix.trace (p 1).2 = 11 / 2 ∧
      ∃ N : ℕ, ∃ v : Fin 2 → ℝ, dotProduct v ((p N).2.mulVec v) < 2 * dotProduct v v) ∧
    (dotProduct (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] 2)
        (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] 2) = (3 / 8 : ℝ) ^ 2 ∧
      Tendsto (fun t => dotProduct (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] t)
        (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] t)) atTop (𝓝 0) ∧
      Tendsto (fun t => |quadGDIter (5 / 4) 2 1 t|) atTop atTop) ∧
    (dotProduct (rotGDIter (Real.pi / 2) (1 / 2) 10 1 ![1, 0] 2)
        (rotGDIter (Real.pi / 2) (1 / 2) 10 1 ![1, 0] 2) = 4 ∧
      (∀ x₀ : Fin 2 → ℝ, rotGDIter (Real.pi / 2) 1 10 1 x₀ 2 = 0) ∧
      dotProduct (rotGDIter (Real.pi / 2) (21 / 20) 10 1 ![1, 0] 2)
        (rotGDIter (Real.pi / 2) (21 / 20) 10 1 ![1, 0] 2) = (19 / 40 : ℝ) ^ 2) ∧
    (∀ ω η : ℝ, ∀ t : ℕ,
      dotProduct (rotGDIter ω η 2 2 ![1, 0] t) (rotGDIter ω η 2 2 ![1, 0] t) =
        (1 - 2 * η) ^ (2 * t))

```

### `O40` — O40 (`O-5` | `E04 × E07 × O08`): — Self-Consistent `ε > 0` RMSNorm Leakage, Weight-Decay Bifurcation & Coupled `AdamW` Dynamics
*File*: `TheoryLab/NNSubRiemannian/O40SelfConsistentEpsRMSNormWD.lean` (1588 lines | 15 theorems, 0 lemmas, 4 defs)

```lean
theorem rmsNormEps_fderiv_exact {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (rmsNormEps (d := d) ε) v h = rmsNormEpsDeriv ε v h

theorem rmsNormEps_fderiv_selfAdjoint {d : ℕ} (ε : ℝ)
    (v h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (rmsNormEpsDeriv ε v h₁) h₂ = inner ℝ h₁ (rmsNormEpsDeriv ε v h₂)

theorem rmsNormEps_pullback_split {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (h : EuclideanSpace ℝ (Fin d)) :
    let r := ‖v‖
    let γ := (d : ℝ) * ε
    let s := r ^ 2 + γ
    let α := rmsNormEpsLeakage ε v
    let vHat := r⁻¹ • v
    let a := inner ℝ vHat h
    let hPerp := h - a • vHat
    let g := rmsNormEpsDeriv ε v h
    (inner ℝ v g = α * (Real.sqrt (d : ℝ) / Real.sqrt s) * r * a) ∧
    (‖g‖ ^ 2 = ((d : ℝ) / s) * (‖hPerp‖ ^ 2 + α ^ 2 * a ^ 2)) ∧
    (|inner ℝ v g| ≤ (|a| / Real.sqrt ε) * r) ∧
    (|inner ℝ v g| ≤ (γ * Real.sqrt (d : ℝ) * |a|) / r ^ 2)

theorem rmsnormEps_sgdw_tangential_step {d : ℕ} {ε η lam b : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (W h : EuclideanSpace ℝ (Fin d)) (horth : inner ℝ W h = 0) (hb : ‖h‖ = b) :
    let g := rmsNormEpsDeriv ε W h
    let W' := (1 - η * lam) • W + η • g
    ‖W'‖ ^ 2 = epsSgdwMap ((1 - η * lam) ^ 2) (η ^ 2 * (d : ℝ) * b ^ 2) ((d : ℝ) * ε) (‖W‖ ^ 2)

theorem rmsnormEps_sgdw_unique_eq_and_scaling {d : ℕ} {η lam b ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hb : 0 < b) (hε : 0 < ε) :
    let γ := (d : ℝ) * ε
    let q := (1 - η * lam) ^ 2
    let K := η ^ 2 * (d : ℝ) * b ^ 2
    let u₀ := rotEqRadius η lam ((d : ℝ) * b ^ 2) ^ 2
    let uStar := epsSgdwEqSq γ u₀
    (0 < uStar ∧ uStar * (uStar + γ) = u₀ ^ 2) ∧
    (∃! u : ℝ, 0 < u ∧ epsSgdwMap q K γ u = u) ∧
    (uStar < u₀ ∧ uStar < u₀ ^ 2 / γ ∧
      η * Real.sqrt (d : ℝ) / Real.sqrt (uStar + γ) < η / Real.sqrt ε) ∧
    (γ ≤ u₀ → u₀ / 2 ≤ uStar) ∧
    (u₀ ≤ γ → u₀ ^ 2 / (2 * γ) ≤ uStar)

theorem rmsnormEps_sgdw_global_contraction_and_chaos_cure {q K γ uStar : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hK : 0 < K) (hγ : 0 < γ)
    (huStar_pos : 0 < uStar) (hfix : epsSgdwMap q K γ uStar = uStar) :
    let ρ := max q ((1 - q) * uStar / γ - q)
    (∀ u : ℝ, 0 ≤ u →
      epsSgdwMap q K γ u - uStar = (u - uStar) * (q - (1 - q) * uStar / (u + γ))) ∧
    ((1 - q) * uStar < (1 + q) * γ →
      0 ≤ ρ ∧ ρ < 1 ∧
      (∀ u₀ : ℝ, 0 ≤ u₀ → ∀ n : ℕ,
        |(epsSgdwMap q K γ)^[n] u₀ - uStar| ≤ ρ ^ n * |u₀ - uStar|)) ∧
    (HasDerivAt (epsSgdwMap q K γ) (q - (1 - q) * uStar / (uStar + γ)) uStar ∧
      |q - (1 - q) * uStar / (uStar + γ)| < 1)

theorem rmsnormEps_radial_step_exact {d : ℕ} {η lam a₀ ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (h1m : 0 ≤ 1 - η * lam) (hη : 0 ≤ η) (ha₀ : 0 ≤ a₀)
    (W : EuclideanSpace ℝ (Fin d)) :
    let h := a₀ • W
    let W' := (1 - η * lam) • W + η • rmsNormEpsDeriv ε W h
    ‖W'‖ = epsRadialMap d η lam a₀ ε ‖W‖

theorem rmsnormEps_origin_collapse_subcritical {d : ℕ} {η lam a₀ ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (ha₀ : 0 < a₀) (hε_gt : (a₀ / lam) ^ 2 < ε) :
    let μ := (1 - η * lam) + η * a₀ / Real.sqrt ε
    (0 < μ ∧ μ < 1) ∧
    (∀ r₀ : ℝ, 0 ≤ r₀ →
      (∀ n : ℕ, (epsRadialMap d η lam a₀ ε)^[n] r₀ ≤ μ ^ n * r₀) ∧
      Tendsto (fun n : ℕ => (epsRadialMap d η lam a₀ ε)^[n] r₀) atTop (nhds 0))

theorem rmsnormEps_origin_collapse_critical {d : ℕ} {η lam a₀ ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (ha₀ : 0 < a₀) (hε_eq : ε = (a₀ / lam) ^ 2) :
    ∀ r₀ : ℝ, 0 < r₀ →
      (∀ n : ℕ, epsRadialMap d η lam a₀ ε ((epsRadialMap d η lam a₀ ε)^[n] r₀) <
        (epsRadialMap d η lam a₀ ε)^[n] r₀) ∧
      Tendsto (fun n : ℕ => (epsRadialMap d η lam a₀ ε)^[n] r₀) atTop (nhds 0)

theorem rmsnormEps_radial_supercritical_convergence {d : ℕ} {η lam a₀ ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (ha₀ : 0 < a₀) (hε_pos : 0 < ε)
    (hε_lt : ε < (a₀ / lam) ^ 2) (hstep_ok : η * (lam + 2 * a₀ / Real.sqrt ε) ≤ 1) :
    let rStar := Real.sqrt ((d : ℝ) * ((ε * a₀ / lam) ^ ((2 : ℝ) / 3) - ε))
    (0 < rStar ∧ epsRadialMap d η lam a₀ ε rStar = rStar) ∧
    (∀ r₀ : ℝ, 0 < r₀ →
      Tendsto (fun n : ℕ => (epsRadialMap d η lam a₀ ε)^[n] r₀) atTop (nhds rStar))

theorem rmsnormEps_sgdw_self_consistent_annulus {d : ℕ} {η lam ε b₀ B A : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1) (hε : 0 < ε)
    (hb₀ : 0 < b₀) (hB : b₀ ≤ B) (hA : 0 ≤ A)
    (W h : ℕ → EuclideanSpace ℝ (Fin d))
    (hstep : ∀ n, W (n + 1) = (1 - η * lam) • W n + η • rmsNormEpsDeriv ε (W n) (h n))
    (hrad : ∀ n, W n ≠ 0 → |inner ℝ (‖W n‖⁻¹ • W n) (h n)| ≤ A)
    (hperp_lo : ∀ n, W n ≠ 0 → b₀ ≤ ‖h n - inner ℝ (‖W n‖⁻¹ • W n) (h n) • (‖W n‖⁻¹ • W n)‖)
    (hperp_hi : ∀ n, ‖h n‖ ≤ Real.sqrt (B ^ 2 + A ^ 2)) :
    let αMax := Real.sqrt ((B ^ 2 + A ^ 2) / ε)
    let δMax := A / Real.sqrt ε
    let rHi := leakageAbsorbRadius η lam αMax δMax
    let rLo := η * b₀ * Real.sqrt (d : ℝ) / Real.sqrt (rHi ^ 2 + (d : ℝ) * ε)
    let ρ := (1 + (1 - η * lam) ^ 2) / 2
    0 < rLo ∧ rLo ≤ rHi ∧
    (∀ n, max (‖W n‖ ^ 2 - rHi ^ 2) 0 ≤ ρ ^ n * max (‖W 0‖ ^ 2 - rHi ^ 2) 0) ∧
    (∀ n, rLo ≤ ‖W n‖ → ‖W n‖ ≤ rHi →
      rLo ≤ ‖W (n + 1)‖ ∧ ‖W (n + 1)‖ ≤ rHi ∧
      rmsNormEpsLeakage ε (W n) ≤ (d : ℝ) * ε / (rLo ^ 2 + (d : ℝ) * ε) ∧
      η * Real.sqrt (d : ℝ) / Real.sqrt (rHi ^ 2 + (d : ℝ) * ε) ≤
        η * Real.sqrt (d : ℝ) / Real.sqrt (‖W n‖ ^ 2 + (d : ℝ) * ε) ∧
      η * Real.sqrt (d : ℝ) / Real.sqrt (‖W n‖ ^ 2 + (d : ℝ) * ε) ≤
        η * Real.sqrt (d : ℝ) / Real.sqrt (rLo ^ 2 + (d : ℝ) * ε))

theorem adamw_rmsnormEps_double_eps_equilibrium {d : ℕ} {η lam b εn εa : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hb : 0 < b) (hεn : 0 < εn) (hεa : 0 < εa) :
    let uAdam := normEqRadius η lam 1 ^ 2
    let vOf := fun u : ℝ => (d : ℝ) * b ^ 2 / (u + (d : ℝ) * εn)
    (∃! u : ℝ, 0 < u ∧ u = uAdam * (vOf u / (Real.sqrt (vOf u) + εa) ^ 2)) ∧
    (∀ u : ℝ, 0 < u → u = uAdam * (vOf u / (Real.sqrt (vOf u) + εa) ^ 2) →
      vOf u < b ^ 2 / εn ∧ u < uAdam ∧
      (b ≤ εa * Real.sqrt εn →
        Real.sqrt (vOf u) < εa ∧ u < uAdam * b ^ 2 / (εn * εa ^ 2))) ∧
    (∀ u : ℝ, 0 < u →
      (u = uAdam * (vOf u / (Real.sqrt (vOf u) + 0) ^ 2) ↔ u = uAdam))

theorem adamw_rmsnormEps_coupled_invariant_trap {d : ℕ} {η lam β₂ εn εa B : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hεn : 0 < εn) (hεa : 0 < εa) (hB : 0 ≤ B)
    (W h : ℕ → EuclideanSpace ℝ (Fin d)) (v : ℕ → ℝ)
    (hv0 : 0 ≤ v 0) (hh : ∀ n, ‖h n‖ ≤ B)
    (hvstep : ∀ n, v (n + 1) = β₂ * v n + (1 - β₂) * ‖rmsNormEpsDeriv εn (W n) (h n)‖ ^ 2)
    (hWstep : ∀ n, W (n + 1) = (1 - η * lam) • W n +
      (η / (Real.sqrt (v (n + 1)) + εa)) • rmsNormEpsDeriv εn (W n) (h n)) :
    let vCap := max (v 0) (B ^ 2 / εn)
    let rCap := max ‖W 0‖ (B / (lam * Real.sqrt εn * εa))
    ∀ n : ℕ, 0 ≤ v n ∧ v n ≤ vCap ∧ ‖W n‖ ≤ rCap

theorem rmsprop_zero_eps_adam_step1_cancel {d : ℕ} {η lam β₂ εn b : ℝ}
    (hd : 0 < d) (hεn : 0 < εn) (hβ₂1 : β₂ < 1) (hb : 0 < b)
    (W₀ h₀ : EuclideanSpace ℝ (Fin d)) (horth : inner ℝ W₀ h₀ = 0) (hnorm : ‖h₀‖ = b) :
    let g₀ := rmsNormEpsDeriv εn W₀ h₀
    let v₁ := (1 - β₂) * ‖g₀‖ ^ 2
    let W₁ := (1 - η * lam) • W₀ + (η / Real.sqrt v₁) • g₀
    ‖W₁‖ ^ 2 = (1 - η * lam) ^ 2 * ‖W₀‖ ^ 2 + η ^ 2 / (1 - β₂)

theorem o40_self_consistent_eps_witness :
    (let uStar := epsSgdwEqSq 1 1
     uStar = (Real.sqrt 5 - 1) / 2 ∧
     ∀ u₀ : ℝ, 0 ≤ u₀ → ∀ n : ℕ,
       |(epsSgdwMap 0 1 1)^[n] u₀ - uStar| ≤ uStar ^ n * |u₀ - uStar|) ∧
    (∀ r₀ : ℝ, 0 ≤ r₀ →
      (∀ n : ℕ, (epsRadialMap 1 (1 / 2) 1 1 4)^[n] r₀ ≤ (3 / 4) ^ n * r₀) ∧
      Tendsto (fun n : ℕ => (epsRadialMap 1 (1 / 2) 1 1 4)^[n] r₀) atTop (nhds 0)) ∧
    (∀ r₀ : ℝ, 0 < r₀ →
      Tendsto (fun n : ℕ => (epsRadialMap 1 (1 / 8) 1 1 (1 / 8))^[n] r₀) atTop
        (nhds (Real.sqrt (1 / 8)))) ∧
    (∃! u : ℝ, 0 < u ∧
      u = normEqRadius (1 / 2) 1 1 ^ 2 *
        ((1 * 1 ^ 2 / (u + 1 * (1 / 4))) / (Real.sqrt (1 * 1 ^ 2 / (u + 1 * (1 / 4))) + 3) ^ 2) ∧
      Real.sqrt (1 * 1 ^ 2 / (u + 1 * (1 / 4))) < 3) ∧
    (let u₀ := rotEqRadius (1 / 4) 1 (1 * 1 ^ 2) ^ 2
     u₀ / 2 ≤ epsSgdwEqSq (1 / 100) u₀ ∧
     u₀ ^ 2 / 20 ≤ epsSgdwEqSq 10 u₀ ∧ epsSgdwEqSq 10 u₀ < u₀ ^ 2 / 10)

```

### `O41` — O41 (`O-1` | `O02 × O07 × E08`): — Coupled Multi-Step `Muon` Trajectories: Spectral Stationarity, `O(m) × O(n)` Equivariance, — `κ`-Free Rates, Period-2 Limit Cycles & `√r` Speedup
*File*: `TheoryLab/NNSubRiemannian/O41MuonMultiStepTrajectories.lean` (655 lines | 11 theorems, 1 lemmas, 1 defs)

```lean
theorem spec_smooth_muon_descent_step {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {W G P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {η L_spec : ℝ} (hη : 0 ≤ η) (hpol : IsRectPolar G P S)
    (hsmooth : f (W - η • P) ≤ f W - η * frobInner G P + (L_spec / 2) * η ^ 2) :
    f (W - η • P) ≤ f W - η * Matrix.trace S + (L_spec / 2) * η ^ 2 ∧
    (∀ V : Matrix (Fin m) (Fin n) ℝ, SpecLe V 1 → frobInner G V ≤ Matrix.trace S) ∧
    (0 ≤ Matrix.trace S) ∧
    (0 ≤ η * Matrix.trace S)

theorem muon_nonconvex_stationarity_rate {T : ℕ} (hT : 0 < T)
    (fVal gNuc : ℕ → ℝ) {fStar η L_spec : ℝ}
    (hη : 0 < η) (hL : 0 < L_spec)
    (hf_lo : fStar ≤ fVal T)
    (hstep : ∀ t < T, fVal (t + 1) ≤ fVal t - η * gNuc t + (L_spec / 2) * η ^ 2) :
    (∑ t ∈ Finset.range T, gNuc t ≤ (fVal 0 - fStar) / η + (L_spec / 2) * η * (T : ℝ)) ∧
    (∃ t < T, gNuc t ≤ (fVal 0 - fStar) / (η * (T : ℝ)) + (L_spec / 2) * η) ∧
    (∀ Δ : ℝ, fVal 0 - fStar ≤ Δ → 0 < Δ →
      η = Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) →
      ∃ t < T, gNuc t ≤ Real.sqrt (2 * L_spec * Δ / (T : ℝ)))

theorem isRectPolar_orth_conj {m n : ℕ}
    {G P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (_hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hV1 : V * Vᵀ = 1) (hV2 : Vᵀ * V = 1)
    (hpol : IsRectPolar G P S) :
    IsRectPolar (U * G * Vᵀ) (U * P * Vᵀ) (V * S * Vᵀ) ∧
    Matrix.trace (V * S * Vᵀ) = Matrix.trace S

theorem muonIter_orth_equivariant {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hV1 : V * Vᵀ = 1) (hV2 : Vᵀ * V = 1)
    (η : ℕ → ℝ) (W P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hg_eq : ∀ X, g (U * X * Vᵀ) = U * g X * Vᵀ)
    (hstep : ∀ t, W (t + 1) = W t - η t • P t ∧ IsRectPolar (g (W t)) (P t) (S t)) :
    let Wt : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => U * W t * Vᵀ
    let Pt : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => U * P t * Vᵀ
    let St : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => V * S t * Vᵀ
    ∀ t : ℕ, Wt (t + 1) = Wt t - η t • Pt t ∧ IsRectPolar (g (Wt t)) (Pt t) (St t) ∧
      Matrix.trace (St t) = Matrix.trace (S t)

theorem muon_aniso_const_hit_and_exp_decay {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (a r₀ : Fin n → ℝ) (ha : ∀ i, 0 < a i) {B : ℝ} (hB : 0 ≤ B)
    (hr₀ : ∀ i, |r₀ i| ≤ B) :
    let A : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal a * Uᵀ
    let traj (η : ℕ → ℝ) (t : ℕ) (i : Fin n) : ℝ :=
      Nat.rec (r₀ i) (fun k x => x - η k * realSign x) t
    let R (η : ℕ → ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
      U * Matrix.diagonal (traj η t) * Uᵀ
    let P (η : ℕ → ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
      U * Matrix.diagonal (fun i => realSign (traj η t i)) * Uᵀ
    let S (η : ℕ → ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
      U * Matrix.diagonal (fun i => a i * |traj η t i|) * Uᵀ
    (∀ η t, R η (t + 1) = R η t - η t • P η t ∧ IsRectPolar (A * R η t) (P η t) (S η t)) ∧
    (∀ η : ℝ, 0 < η → ∀ T : ℕ, B ≤ (T : ℝ) * η → SpecLe (R (fun _ => η) T) η) ∧
    (∀ t : ℕ, SpecLe (R (fun k => B * ((1 / 2 : ℝ) ^ (k + 1))) t) (B * (1 / 2 : ℝ) ^ t))

theorem gd_aniso_stability_lower {κ η rMin : ℝ} (hκ : 2 ≤ κ) (_hη0 : 0 ≤ η)
    (hstab : |1 - η * κ| ≤ 1) (T : ℕ) :
    (1 - 2 / κ) ^ T * |rMin| ≤ |(1 - η) ^ T * rMin|

theorem muon_const_step_period2_cycle {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℝ} (hPP : Pᵀ * P = 1) {c η : ℝ}
    (hc0 : 0 < c) (hcη : c < η) :
    let R : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t =>
      if Even t then c • P else (-(η - c)) • P
    let dir : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t =>
      if Even t then P else -P
    let S : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t =>
      (if Even t then c else (η - c)) • (1 : Matrix (Fin n) (Fin n) ℝ)
    (∀ t : ℕ, R (t + 1) = R t - η • dir t ∧ IsRectPolar (R t) (dir t) (S t)) ∧
    (∀ t : ℕ, η / 2 ≤ max c (η - c) ∧
      (R (t + 2) = R t))

theorem muonW_finite_time_spec_envelope {m n : ℕ} {η lam R₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1) (_hR₀ : 0 ≤ R₀)
    (W P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hW₀ : SpecLe (W 0) R₀)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t - η • P t)
    (hP : ∀ t, SpecLe (P t) 1) :
    ∀ t : ℕ, SpecLe (W t) ((1 - η * lam) ^ t * R₀ + (1 - (1 - η * lam) ^ t) / lam)

theorem muon_vs_normFrob_rank_speedup {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℝ} {r : ℕ} (hr : 0 < r)
    (hP_frob : frobInner P P = (r : ℝ))
    (hP_norm1 : ∃ v : Fin n → ℝ, dotProduct v v = 1 ∧ dotProduct (P.mulVec v) (P.mulVec v) = 1)
    {B η ε : ℝ} (_hB : 0 < B) (hη : 0 < η) (hε0 : 0 ≤ ε) :
    let W_nf (t : ℕ) : Matrix (Fin m) (Fin n) ℝ := ((t : ℝ) * (η / frobNorm P)) • P
    frobNorm P = Real.sqrt (r : ℝ) ∧
    (∀ T : ℕ, SpecLe (W_nf T - B • P) ε → Real.sqrt (r : ℝ) * (B - ε) / η ≤ (T : ℝ))

theorem muon_spiked_tail_amplification {n : ℕ} (hn : 2 ≤ n) {ε η : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) :
    let g : Fin n → ℝ := fun i => if i.val = 0 then 1 else ε
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal g
    IsRectPolar G 1 G ∧
    (∀ i : Fin n, i.val ≠ 0 →
      (η • (1 : Matrix (Fin n) (Fin n) ℝ)) i i = η ∧
      (η • ((frobNorm G)⁻¹ • G)) i i ≤ η * ε ∧
      1 / ε ≤ (η • (1 : Matrix (Fin n) (Fin n) ℝ)) i i / (η • ((frobNorm G)⁻¹ • G)) i i)

theorem o41_muon_multistep_witness :
    let q : ℝ := (Real.sqrt 2)⁻¹
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![q, -q], ![q, q]]
    let a : Fin 2 → ℝ := ![100, 1]
    let r₀ : Fin 2 → ℝ := ![1, 1]
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i : Fin 2 => if i.val = 0 then 1 else 1 / 100)
    (∀ η : ℝ, 0 ≤ η → |1 - η * 100| ≤ 1 → (4 / 5 : ℝ) ≤ |(1 - η) ^ 10 * 1|) ∧
    (SpecLe (U * Matrix.diagonal
      (fun i => Nat.rec (r₀ i) (fun k x => x - (1 / 2 : ℝ) ^ (k + 1) * realSign x) 10) * Uᵀ)
      (1 / 1024 : ℝ)) ∧
    (∀ t : ℕ, max (1 / 3 : ℝ) (1 - 1 / 3) = 2 / 3 ∧
      (if Even (t + 2) then (1 / 3 : ℝ) else -(1 - 1 / 3)) =
      (if Even t then (1 / 3 : ℝ) else -(1 - 1 / 3))) ∧
    (∀ T : ℕ, SpecLe (((T : ℝ) * ((1 / 4 : ℝ) / frobNorm (1 : Matrix (Fin 4) (Fin 4) ℝ))) •
        (1 : Matrix (Fin 4) (Fin 4) ℝ) - (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) (1 / 4) →
      (6 : ℝ) ≤ (T : ℝ)) ∧
    ((100 : ℝ) ≤ ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 /
      ((1 : ℝ) • ((frobNorm G)⁻¹ • G)) 1 1)

```

### `O42` — O42 (`O-3` | `O01 × O05 × E08 × O38`): — Coupled Stateful `(x_t, m_t, v_t)` Adam Global Linear Convergence, — Bias-Corrected Kingma–Ba Lyapunov, Warmup Boost & Cold-Start Instabili
*File*: `TheoryLab/NNSubRiemannian/O42NonCommutingAdamGlobal.lean` (1580 lines | 12 theorems, 8 lemmas, 9 defs)

```lean
theorem symm_grad_sq_le_and_pl {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x) :
    (∀ x : Fin d → ℝ, dotProduct (H.mulVec x) (H.mulVec x) ≤ L * dotProduct x (H.mulVec x)) ∧
    (∀ x : Fin d → ℝ, μ * dotProduct x (H.mulVec x) ≤ dotProduct (H.mulVec x) (H.mulVec x))

theorem adam_single_step_lyapunov {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H) {L β₁ ε ηPrev ηCur α pCap : ℝ}
    (hL : 0 < L) (hHhi : ∀ y : Fin d → ℝ, dotProduct y (H.mulVec y) ≤ L * dotProduct y y)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hε : 0 < ε)
    (hηP : 0 < ηPrev) (hηC : 0 < ηCur)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hpCap : 0 < pCap)
    (x m v v' : Fin d → ℝ)
    (hv_nn : ∀ i, 0 ≤ v i)
    (hvv' : ∀ i, α * v i ≤ v' i)
    (hp_le : ∀ i, adamPrecond ε v' i ≤ pCap) :
    let g := H.mulVec x
    let m' : Fin d → ℝ := fun i => β₁ * m i + (1 - β₁) * g i
    let x' : Fin d → ℝ := fun i => x i - ηCur * adamPrecond ε v' i * m' i
    adamLyapunov H β₁ ε ηCur x' m' v' - adamLyapunov H β₁ ε ηPrev x m v ≤
      -(ηCur * (1 - β₁) / 2) * (1 - ηCur * L * pCap) *
          (∑ i : Fin d, adamPrecond ε v' i * g i ^ 2) -
        (ηPrev / (2 * (1 - β₁))) *
          (1 - (ηCur / ηPrev) * (Real.sqrt α)⁻¹ *
            (β₁ ^ 2 + ηCur * (1 - β₁) * β₁ * L * pCap)) *
          adamMomEnergy ε m v

theorem adamRawStep_zero_beta1_eq_rmsprop {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η β₂ ε : ℝ) (x m v : Fin d → ℝ) :
    let st' := adamRawStep H η 0 β₂ ε (x, m, v)
    (st'.1, st'.2.2) = O38.rmspropStep H η β₂ ε (x, v)

theorem adam_noncommuting_schedule_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L β₁ β₂ ε r VMax ηMin : ℝ} (ηSched : ℕ → ℝ)
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hr1 : 1 ≤ r) (hγr : r * β₁ ^ 2 < Real.sqrt β₂)
    (hη_pos : ∀ t : ℕ, 0 < ηSched t)
    (hη_ramp : ∀ t : ℕ, ηSched (t + 1) ≤ r * ηSched t)
    (hη_cap : ∀ t : ℕ, ηSched (t + 1) ≤ ε * (Real.sqrt β₂ - r * β₁ ^ 2) / (2 * r * L))
    (hη_min : ∀ t : ℕ, ηMin ≤ ηSched t) (hηMin_pos : 0 < ηMin)
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ m₀ v₀ : Fin d → ℝ) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hVMax_v : ∀ i, v₀ i ≤ VMax)
    (hVMax_E : 2 * L * adamLyapunov H β₁ ε (ηSched 0) x₀ m₀ v₀ ≤ VMax) :
    let traj := adamRawTraj H ηSched β₁ β₂ ε (x₀, m₀, v₀)
    let E : ℕ → ℝ := fun t => adamLyapunov H β₁ ε (ηSched t) (traj t).1 (traj t).2.1 (traj t).2.2
    let ρ : ℝ := min (ηMin * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε)))
      ((Real.sqrt β₂ - r * β₁ ^ 2) / (2 * Real.sqrt β₂))
    0 < ρ ∧ ρ ≤ 1 / 2 ∧
    (∀ t i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ VMax) ∧
    (∀ t, E (t + 1) ≤ E t) ∧
    (∀ t, E t ≤ (1 - ρ) ^ t * E 0) ∧
    (∀ t, quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * E 0) ∧
    (∀ t, dotProduct (traj t).1 (traj t).1 ≤ (2 / μ) * (1 - ρ) ^ t * E 0) ∧
    (∀ t, dotProduct (traj t).2.1 (traj t).2.1 ≤
      (2 * (1 - β₁) * (Real.sqrt VMax + ε) / ηMin) * (1 - ρ) ^ t * E 0)

theorem adam_noncommuting_global_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L η β₁ β₂ ε VMax : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hγ : β₁ ^ 2 < Real.sqrt β₂)
    (hη : η ≤ ε * (Real.sqrt β₂ - β₁ ^ 2) / (2 * L))
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ m₀ v₀ : Fin d → ℝ) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hVMax_v : ∀ i, v₀ i ≤ VMax)
    (hVMax_E : 2 * L * adamLyapunov H β₁ ε η x₀ m₀ v₀ ≤ VMax) :
    let traj := adamRawTraj H (fun _ => η) β₁ β₂ ε (x₀, m₀, v₀)
    let E : ℕ → ℝ := fun t => adamLyapunov H β₁ ε η (traj t).1 (traj t).2.1 (traj t).2.2
    let ρ : ℝ := min (η * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε)))
      ((Real.sqrt β₂ - β₁ ^ 2) / (2 * Real.sqrt β₂))
    0 < ρ ∧ ρ ≤ 1 / 2 ∧
    (∀ t i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ VMax) ∧
    (∀ t, E (t + 1) ≤ E t) ∧
    (∀ t, E t ≤ (1 - ρ) ^ t * E 0) ∧
    (∀ t, quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * E 0)

theorem adamBC_ema_bridge {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η β₁ β₂ ε : ℝ) (x₀ : Fin d → ℝ) :
    ∀ t i,
      let traj := adamBCTraj H η β₁ β₂ ε x₀
      (traj t).2.1 i = O38.adamEma β₁ (fun s => (H.mulVec (traj s).1) i) t ∧
      (traj t).2.2 i = O38.adamEma β₂ (fun s => (H.mulVec (traj s).1) i ^ 2) t

theorem adam_bias_corrected_noncommuting_global_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L η β₁ β₂ ε : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hγ : β₁ ^ 2 < β₂) (hε : 0 < ε)
    (hη : η ≤ ε * (1 - β₁) * (Real.sqrt β₂ - β₁) / (2 * L))
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ : Fin d → ℝ) :
    let traj := adamBCTraj H η β₁ β₂ ε x₀
    let EBC := adamBCLyapunov H η β₁ β₂ ε x₀
    let VMax := 2 * L * quadLoss H x₀
    let ρ := min (η * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε)))
      ((Real.sqrt β₂ - β₁) / (2 * Real.sqrt β₂))
    0 < ρ ∧ ρ ≤ 1 / 2 ∧
    (∀ t i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ (1 - β₂ ^ t) * VMax) ∧
    (∀ t, EBC (t + 1) ≤ EBC t) ∧
    (∀ t, EBC t ≤ (1 - ρ) ^ t * quadLoss H x₀) ∧
    (∀ t, quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * quadLoss H x₀) ∧
    (∀ t, dotProduct (traj t).1 (traj t).1 ≤ (2 / μ) * (1 - ρ) ^ t * quadLoss H x₀) ∧
    (∀ t i, |(traj (t + 1)).1 i - (traj t).1 i| ≤
      η * ((1 - β₁) / (1 - β₁ ^ (t + 1))) *
        Real.sqrt ((1 - β₂ ^ (t + 1)) / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))))

theorem adam_warmed_large_eta_descent {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {L η β₁ β₂ ε vLo : ℝ}
    (hL : 0 < L) (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (hη0 : 0 < η) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (_hvLo : 0 ≤ vLo) (hγ : β₁ ^ 2 < Real.sqrt β₂)
    (hη : η ≤ (Real.sqrt vLo + ε) * (Real.sqrt β₂ - β₁ ^ 2) / (2 * L))
    (x m v : Fin d → ℝ) (hv_nn : ∀ i, 0 ≤ v i)
    (hv_warm : ∀ i, vLo ≤ β₂ * v i + (1 - β₂) * (H.mulVec x i) ^ 2) :
    let st' := adamRawStep H η β₁ β₂ ε (x, m, v)
    let g := H.mulVec x
    adamLyapunov H β₁ ε η st'.1 st'.2.1 st'.2.2 ≤
      adamLyapunov H β₁ ε η x m v -
        (η * (1 - β₁) / 4) * (∑ i : Fin d, adamPrecond ε st'.2.2 i * g i ^ 2) -
        ((Real.sqrt β₂ - β₁ ^ 2) / (2 * Real.sqrt β₂)) *
          ((η / (2 * (1 - β₁))) * adamMomEnergy ε m v)

theorem adam_linear_warmup_ratio_bound {ηMax r : ℝ} {Tw t₀ : ℕ}
    (hηMax : 0 < ηMax) (hTw : 0 < Tw) (hr : 1 < r)
    (ht₀ : 1 ≤ (r - 1) * ((t₀ : ℝ) + 1)) :
    let ηLin : ℕ → ℝ := fun t => min ηMax (ηMax * ((t : ℝ) + 1) / (Tw : ℝ))
    ∀ t : ℕ, t₀ ≤ t → ηLin (t + 1) ≤ r * ηLin t

theorem adam_bias_corrected_step1_exact_and_overshoot_iff {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {η β₁ β₂ ε : ℝ} (hη : 0 < η) (hβ₁ : β₁ ≠ 1) (hβ₂ : β₂ ≠ 1)
    (x₀ : Fin d → ℝ) :
    let g0 := H.mulVec x₀
    let d0 : Fin d → ℝ := fun i => g0 i / (|g0 i| + ε)
    let x1 := (adamBCStep H η β₁ β₂ ε 0 (x₀, 0, 0)).1
    (∀ i, x1 i = x₀ i - η * d0 i) ∧
    (quadLoss H x₀ < quadLoss H x1 ↔
      2 * dotProduct g0 d0 < η * dotProduct d0 (H.mulVec d0))

theorem adam_cold_start_heavyball_jury {β₁ α : ℝ} (_hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) :
    let b := 1 + β₁ - α * (1 - β₁)
    let P : ℝ → ℝ := fun z => z ^ 2 - b * z + β₁
    (2 * (1 + β₁) / (1 - β₁) < α → ∃ z : ℝ, z < -1 ∧ P z = 0) ∧
    (0 < α → α < 2 * (1 + β₁) / (1 - β₁) →
      (∀ z : ℝ, P z = 0 → |z| < 1) ∧ (b ^ 2 - 4 * β₁ < 0 → β₁ < 1))

theorem o42_noncommuting_adam_global_witness :
    let H5 := O38.rot2Hess (Real.pi / 4) 5
    let x0 : Fin 2 → ℝ := ![1, 0]
    (H5 = ![![3, 2], ![2, 3]]) ∧
    (let traj := adamRawTraj H5 (fun _ => 1 / 200) (1 / 2) (3 / 4) (1 / 10) (x0, ![1, -1], ![0, 0])
     let E0 := adamLyapunov H5 (1 / 2) (1 / 10) (1 / 200) x0 ![1, -1] ![0, 0]
     let ρ := min ((1 / 200 : ℝ) * (1 - 1 / 2) * 1 / (2 * (Real.sqrt 16 + 1 / 10)))
       ((Real.sqrt (3 / 4) - (1 / 2) ^ 2) / (2 * Real.sqrt (3 / 4)))
     0 < ρ ∧ ∀ t : ℕ, quadLoss H5 (traj t).1 ≤ (1 - ρ) ^ t * E0) ∧
    (let traj := adamBCTraj H5 (1 / 800) (1 / 2) (3 / 4) (1 / 10) x0
     let ρ := min ((1 / 800 : ℝ) * (1 - 1 / 2) * 1 / (2 * (Real.sqrt 15 + 1 / 10)))
       ((Real.sqrt (3 / 4) - 1 / 2) / (2 * Real.sqrt (3 / 4)))
     0 < ρ ∧ ∀ t : ℕ, quadLoss H5 (traj t).1 ≤ (1 - ρ) ^ t * (3 / 2)) ∧
    (let st' := adamRawStep H5 (1 / 20) (1 / 2) (3 / 4) (1 / 100) (x0, ![0, 0], ![4 / 3, 4 / 3])
     adamLyapunov H5 (1 / 2) (1 / 100) (1 / 20) st'.1 st'.2.1 st'.2.2 <
       adamLyapunov H5 (1 / 2) (1 / 100) (1 / 20) x0 ![0, 0] ![4 / 3, 4 / 3]) ∧
    (quadLoss H5 ![1 / 10, 0] <
      quadLoss H5 (adamBCStep H5 1 (1 / 2) (3 / 4) (1 / 100) 0 (![1 / 10, 0], 0, 0)).1) ∧
    (∃ z : ℝ, z < -1 ∧ z ^ 2 - (1 + (1 / 2 : ℝ) - 125 * (1 - 1 / 2)) * z + 1 / 2 = 0)

```

## === Pillar `D` (40 modules) ===

### `D01` — D01: Long-Time Dynamics — Saddle Escape Timescales & Zero-Loss Fiber Drift (Grokking)
*File*: `TheoryLab/NNSubRiemannian/D01LongTimeDynamics.lean` (647 lines | 8 theorems, 3 lemmas, 2 defs)

```lean
theorem depth1_exponential_no_plateau {y_star ε : ℝ} (hε : 0 < ε) (hε_half : ε < y_star / 2) :
    let y : ℝ → ℝ := fun t => y_star - (y_star - ε) * Real.exp (-t)
    let T₁ : ℝ := Real.log (2 * (y_star - ε) / y_star)
    (y 0 = ε) ∧
    (∀ t : ℝ, HasDerivAt y (y_star - y t) t) ∧
    (0 < T₁ ∧ T₁ < Real.log 2) ∧
    (y T₁ = y_star / 2)

theorem depth2_logistic_exact_timescale {y_star ε : ℝ} (hε : 0 < ε) (hε_lt : ε < y_star) :
    (logisticFlow y_star ε 0 = ε) ∧
    (∀ t : ℝ, 0 < logisticFlow y_star ε t ∧ logisticFlow y_star ε t < y_star) ∧
    (∀ t : ℝ, HasDerivAt (logisticFlow y_star ε)
      (2 * logisticFlow y_star ε t * (y_star - logisticFlow y_star ε t)) t) ∧
    (ε < y_star / 2 →
      let T₂ := Real.log ((y_star - ε) / ε) / (2 * y_star)
      0 < T₂ ∧ logisticFlow y_star ε T₂ = y_star / 2)

theorem depth2_staircase_mode_separation {y₂ ε : ℝ} (hε : 0 < ε) (hε_small : ε < y₂ / 2) :
    let y₁ : ℝ := 2 * y₂
    let T₁ : ℝ := Real.log ((y₁ - ε) / ε) / (2 * y₁)
    logisticFlow y₁ ε T₁ = y₁ / 2 ∧
    logisticFlow y₂ ε T₁ / y₂ < Real.sqrt (ε * (y₁ - ε)) / (y₂ - ε)

theorem depthGe3_powerlaw_escape_bounds {L : ℕ} (hL : 3 ≤ L) {y_star ε T : ℝ}
    (hε : 0 < ε) (hε_half : ε < y_star / 2) (hT : 0 < T)
    {y : ℝ → ℝ}
    (hcont : ContinuousOn y (Set.Icc 0 T))
    (hode : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt y ((L : ℝ) * (y t) ^ (2 - 2 / (L : ℝ)) * (y_star - y t)) t)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, 0 < y t)
    (hy_lt : ∀ t ∈ Set.Ioo 0 T, y t < y_star / 2)
    (hy0 : y 0 = ε) (hyT : y T = y_star / 2) :
    let α : ℝ := 1 - 2 / (L : ℝ)
    let gap : ℝ := ε ^ (-α) - (y_star / 2) ^ (-α)
    gap / (((L : ℝ) - 2) * y_star) < T ∧
    T < 2 * (gap / (((L : ℝ) - 2) * y_star))

theorem variational_nuclear_norm_balance_bound {n : Type*} [Fintype n] [DecidableEq n]
    {W₁ W₂ Q S : Matrix n n ℝ}
    (hpol : IsPolarDecomp (W₂ * W₁) Q S) :
    (frobNormSq W₁ + frobNormSq W₂ = 2 * Matrix.trace S + frobNormSq (W₁ - W₂ᵀ * Q)) ∧
    (2 * Matrix.trace S ≤ frobNormSq W₁ + frobNormSq W₂) ∧
    (frobNormSq W₁ + frobNormSq W₂ = 2 * Matrix.trace S ↔ W₁ = W₂ᵀ * Q) ∧
    (W₁ = W₂ᵀ * Q → imbalance W₁ W₂ = 0)

theorem fiber_projected_wd_conservation_and_lyapunov
    {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    [DecidableEq m] [DecidableEq r] [DecidableEq n]
    {W₁ : ℝ → Matrix r n ℝ} {W₂ : ℝ → Matrix m r ℝ} {lam t : ℝ}
    (hW₁ : ∀ i j, HasDerivAt (fun s => W₁ s i j)
      (((-lam) • (imbalance (W₁ t) (W₂ t) * W₁ t)) i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun s => W₂ s i j)
      ((lam • (W₂ t * imbalance (W₁ t) (W₂ t))) i j) t) :
    (∀ i j, HasDerivAt (fun s => (W₂ s * W₁ s) i j) 0 t) ∧
    HasDerivAt (fun s => (1 / 2 : ℝ) * (frobNormSq (W₁ s) + frobNormSq (W₂ s)))
      (-lam * frobNormSq (imbalance (W₁ t) (W₂ t))) t

theorem scalar_grokking_fiber_drift_exact {p lam s₀ : ℝ}
    (hp : 0 < p) (hlam : 0 < lam) (hs₀ : 2 * p ≤ s₀) :
    let r₀ : ℝ := (s₀ - 2 * p) / (s₀ + 2 * p)
    let s : ℝ → ℝ := fun t =>
      2 * p * (1 + r₀ * Real.exp (-(8 * lam * p * t))) /
        (1 - r₀ * Real.exp (-(8 * lam * p * t)))
    (0 ≤ r₀ ∧ r₀ < 1) ∧
    (s 0 = s₀) ∧
    (∀ t : ℝ, 0 ≤ t → 2 * p ≤ s t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt s (-2 * lam * (s t ^ 2 - 4 * p ^ 2)) t) ∧
    (Tendsto s atTop (𝓝 (2 * p))) ∧
    (Tendsto (fun t => s t ^ 2 - 4 * p ^ 2) atTop (𝓝 0))

theorem longTime_d01_witnesses :
    ((1 / 1000 : ℝ) ^ (-(1 / 3 : ℝ)) - 1 = 9) ∧
    (let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
     let W₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 2]
     W₂ * W₁ = 1 ∧
     frobNormSq W₁ + frobNormSq W₂ = 17 / 2 ∧
     frobNormSq (W₁ - W₂ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 9 / 2) ∧
    (((17 / 4 : ℝ) - 2) / ((17 / 4 : ℝ) + 2) = 9 / 25)

```

### `D02` — D02 (Pillar 5.2): Global Lazy-vs-Rich Phase Transition & Uniform NTK Trajectory Bounds
*File*: `TheoryLab/NNSubRiemannian/D02LazyRichPhaseTransition.lean` (440 lines | 5 theorems, 1 lemmas, 1 defs)

```lean
theorem lazyRich_global_ntk_drift_bounds {α y_star : ℝ} (hα : 0 < α) (hy : 0 < y_star) :
    let K0 := scalarImbalNTK α 0
    let Kstar := scalarImbalNTK α y_star
    let relDrift := (Kstar - K0) / K0
    (K0 = α ^ 2) ∧
    (relDrift = Real.sqrt (1 + 4 * y_star ^ 2 / α ^ 4) - 1) ∧
    (0 < relDrift ∧ relDrift < 2 * y_star ^ 2 / α ^ 4) ∧
    (2 * y_star / α ^ 2 - 1 < relDrift)

theorem lazyRich_universal_arsinh_escape_bounds {α y_star T : ℝ}
    (hα : 0 < α) (hy : 0 < y_star) (hT : 0 < T)
    {y : ℝ → ℝ}
    (hcont : ContinuousOn y (Set.Icc 0 T))
    (hode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt y (scalarImbalNTK α (y t) * (y_star - y t)) t)
    (hy_pos : ∀ t ∈ Set.Ioo 0 T, 0 < y t)
    (hy_lt : ∀ t ∈ Set.Ioo 0 T, y t < y_star / 2)
    (hy0 : y 0 = 0) (hyT : y T = y_star / 2) :
    Real.arsinh (y_star / α ^ 2) / (2 * y_star) < T ∧
    T < Real.arsinh (y_star / α ^ 2) / y_star

theorem lazyRich_global_trajectory_sandwich_and_error {α y_star : ℝ}
    (hα : 0 < α) (hy : 0 < y_star)
    {y : ℝ → ℝ}
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (scalarImbalNTK α (y t) * (y_star - y t)) t)
    (hy_bounds : ∀ t : ℝ, 0 ≤ t → 0 ≤ y t ∧ y t ≤ y_star)
    (hy0 : y 0 = 0) :
    ∀ t : ℝ, 0 ≤ t →
      (y_star * (1 - Real.exp (-(α ^ 2) * t)) ≤ y t) ∧
      (y t ≤ y_star * (1 - Real.exp (-(scalarImbalNTK α y_star) * t))) ∧
      (y t - y_star * (1 - Real.exp (-(α ^ 2) * t)) ≤ 2 * y_star ^ 3 / α ^ 4)

theorem lazyRich_global_parameter_travel_dichotomy {α y_star : ℝ}
    (hα : 0 < α) (hy : 0 < y_star) :
    let Kstar := scalarImbalNTK α y_star
    let w1 := Real.sqrt ((Kstar + α ^ 2) / 2)
    let w2 := Real.sqrt ((Kstar - α ^ 2) / 2)
    let travel := (w1 - α) ^ 2 + w2 ^ 2
    (w1 ^ 2 - w2 ^ 2 = α ^ 2) ∧
    (w1 ^ 2 + w2 ^ 2 = Kstar) ∧
    (w1 * w2 = y_star) ∧
    (travel = 2 * w1 * w2 ^ 2 / (w1 + α)) ∧
    (travel < 2 * y_star ^ 2 / α ^ 2) ∧
    (2 * y_star < w1 ^ 2 + w2 ^ 2 ∧ w1 ^ 2 + w2 ^ 2 < 2 * y_star + α ^ 2)

theorem lazyRich_d02_witnesses :
    (let K0 := scalarImbalNTK 10 0
     let Kstar := scalarImbalNTK 10 1
     (Kstar - K0) / K0 < 1 / 5000 ∧
     2 * (1 : ℝ) ^ 3 / (10 : ℝ) ^ 4 = 1 / 5000 ∧
     2 * (1 : ℝ) ^ 2 / (10 : ℝ) ^ 2 = 1 / 50) ∧
    (let K0 := scalarImbalNTK (1 / 10) 0
     let Kstar := scalarImbalNTK (1 / 10) 1
     199 < (Kstar - K0) / K0 ∧
     2 < Kstar ∧ Kstar < 2 + 1 / 100)

```

### `D03` — D03 (Pillar 5.3): Spherical Feature Alignment (Rayleigh-Oja) & Attention Rank Collapse
*File*: `TheoryLab/NNSubRiemannian/D03SphericalAlignmentAndCollapse.lean` (531 lines | 6 theorems, 1 lemmas, 5 defs)

```lean
theorem oja_spherical_flow_exact_solution {n : ℕ} (lam w₀ : Fin n → ℝ)
    (hw : ∑ j : Fin n, (w₀ j) ^ 2 = 1) :
    (∀ i : Fin n, ojaFlow lam w₀ 0 i = w₀ i) ∧
    (∀ t : ℝ, ∑ i : Fin n, (ojaFlow lam w₀ t i) ^ 2 = 1) ∧
    (∀ t : ℝ, ∀ i : Fin n,
      HasDerivAt (fun s => ojaFlow lam w₀ s i)
        ((lam i - rayleighQ lam (ojaFlow lam w₀ t)) * ojaFlow lam w₀ t i) t) ∧
    (∀ t : ℝ,
      HasDerivAt (fun s => rayleighQ lam (ojaFlow lam w₀ s))
        (2 * ∑ i : Fin n,
          (lam i - rayleighQ lam (ojaFlow lam w₀ t)) ^ 2 * (ojaFlow lam w₀ t i) ^ 2) t)

theorem oja_global_exponential_alignment {n : ℕ} {lam w₀ : Fin n → ℝ}
    (hw : ∑ j : Fin n, (w₀ j) ^ 2 = 1) {i₀ : Fin n} (hi₀ : w₀ i₀ ≠ 0)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ i : Fin n, i ≠ i₀ → lam i + Δ ≤ lam i₀) :
    (∀ t : ℝ, 0 ≤ t →
      1 - (ojaFlow lam w₀ t i₀) ^ 2 ≤
        ((1 - (w₀ i₀) ^ 2) / (w₀ i₀) ^ 2) * Real.exp (-(2 * Δ) * t)) ∧
    Tendsto (fun t => (ojaFlow lam w₀ t i₀) ^ 2) atTop (𝓝 1)

theorem pairwise_sq_norm_sum_eq_four_T_var {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Fin T → E) :
    ∑ i : Fin T, ∑ j : Fin T, ‖x i - x j‖ ^ 2 = 4 * (T : ℝ) * tokenVar x

theorem token_consensus_mean_and_variance_ode {T : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → Fin T → E} {A : ℝ → Fin T → Fin T → ℝ} {t : ℝ}
    (hsym : ∀ i j : Fin T, A t i j = A t j i)
    (hode : ∀ i : Fin T,
      HasDerivAt (fun s => x s i) (∑ j : Fin T, A t i j • (x t j - x t i)) t) :
    HasDerivAt (fun s => tokenMean (x s)) 0 t ∧
    HasDerivAt (fun s => tokenVar (x s))
      (-(1 / 2 : ℝ) * ∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2) t

theorem attention_rank_collapse_exponential_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → Fin T → E} {A : ℝ → Fin T → Fin T → ℝ} {m : ℝ} (hm : 0 < m)
    (hsym : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin T, A t i j = A t j i)
    (hfloor : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin T, i ≠ j → m ≤ A t i j)
    (hode : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin T,
      HasDerivAt (fun s => x s i) (∑ j : Fin T, A t i j • (x t j - x t i)) t) :
    (∀ t : ℝ, 0 ≤ t → tokenVar (x t) ≤ tokenVar (x 0) * Real.exp (-(2 * (T : ℝ) * m) * t)) ∧
    Tendsto (fun t => tokenVar (x t)) atTop (𝓝 0)

theorem spherical_collapse_d03_witnesses :
    (let lam : Fin 2 → ℝ := ![3, 1]
     let w₀ : Fin 2 → ℝ := ![3 / 5, 4 / 5]
     (∑ j : Fin 2, (w₀ j) ^ 2 = 1) ∧
     ∀ t : ℝ, 0 ≤ t → 1 - (ojaFlow lam w₀ t 0) ^ 2 ≤ (16 / 9 : ℝ) * Real.exp (-4 * t)) ∧
    (let x₀ : Fin 2 → ℝ := ![1, -1]
     tokenMean x₀ = 0 ∧ tokenVar x₀ = 1 ∧
     ∑ i : Fin 2, ∑ j : Fin 2, ‖x₀ i - x₀ j‖ ^ 2 = 8)

```

### `D04` — D04 (Pillar 5.4): Long-Time Learning-Rate Schedules, PL Convergence & WSD Noise Floor
*File*: `TheoryLab/NNSubRiemannian/D04LearningRateSchedulesAndStability.lean` (388 lines | 5 theorems, 1 lemmas, 3 defs)

```lean
theorem pl_global_exponential_convergence {L L' : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hL_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ L t)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt L (L' t) t)
    (hPL : ∀ t : ℝ, 0 ≤ t → L' t ≤ -(2 * μ) * L t) :
    (∀ t : ℝ, 0 ≤ t → L t ≤ L 0 * Real.exp (-(2 * μ) * t)) ∧
    Tendsto L atTop (𝓝 0)

theorem lr_schedule_convergence_vs_stagnation {η : ℕ → ℝ} {lam x₀ : ℝ}
    (hlam : 0 < lam)
    (hη0 : ∀ k, 0 ≤ η k * lam) (hη1 : ∀ k, η k * lam ≤ 1) :
    (∀ N : ℕ, |lrGDIter η lam x₀ N| ≤
      |x₀| * Real.exp (-lam * ∑ k ∈ Finset.range N, η k)) ∧
    (Tendsto (fun N => ∑ k ∈ Finset.range N, η k) atTop atTop →
      Tendsto (lrGDIter η lam x₀) atTop (𝓝 0)) ∧
    (∀ B : ℝ, 0 < x₀ → (∀ N, ∑ k ∈ Finset.range N, η k * lam ≤ B) →
      ∀ N : ℕ, (1 - B) * x₀ ≤ lrGDIter η lam x₀ N)

theorem wsd_stable_noise_floor_and_decay_drop {η lam σsq v₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hσ : 0 < σsq) :
    (0 < stableNoiseFloor η lam σsq) ∧
    (∀ n : ℕ, noisyVarIter (fun _ => η) lam σsq v₀ n =
      stableNoiseFloor η lam σsq + (1 - η * lam) ^ (2 * n) * (v₀ - stableNoiseFloor η lam σsq)) ∧
    Tendsto (noisyVarIter (fun _ => η) lam σsq v₀) atTop (𝓝 (stableNoiseFloor η lam σsq)) ∧
    (∀ η_low : ℝ, 0 < η_low → η_low < η →
      stableNoiseFloor η_low lam σsq < stableNoiseFloor η lam σsq)

theorem wsd_inverse_decay_exact_telescoping {lam σsq v₀ : ℝ} (hlam : 0 < lam)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    let η : ℕ → ℝ := fun k => 1 / (lam * ((k + k₀ : ℕ) : ℝ))
    (∀ n : ℕ, (((n + k₀ - 1 : ℕ) : ℝ) ^ 2) * noisyVarIter η lam σsq v₀ n =
      (((k₀ - 1 : ℕ) : ℝ) ^ 2) * v₀ + (n : ℝ) * (σsq / lam ^ 2)) ∧
    Tendsto (noisyVarIter η lam σsq v₀) atTop (𝓝 0)

theorem lrSchedule_d04_witnesses :
    (stableNoiseFloor (1 / 2) 1 1 = 1 / 3 ∧
     stableNoiseFloor (1 / 10) 1 1 = 1 / 19 ∧
     stableNoiseFloor (1 / 10) 1 1 < stableNoiseFloor (1 / 2) 1 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      noisyVarIter (fun k => 1 / (1 * ((k + 1 : ℕ) : ℝ))) 1 1 5 n = 1 / (n : ℝ))

```

### `D05` — D05 (`D × M04` | Fills `D-4` Generalization + Upgrades `M-4` Scaling Laws): — Minimum-Norm Interpolation, Benign Overfitting & Chinchilla Compute-Optimal Frontier
*File*: `TheoryLab/NNSubRiemannian/D05GeneralizationAndChinchilla.lean` (1493 lines | 9 theorems, 8 lemmas, 4 defs)

```lean
theorem minNormInterp_exact_and_optimal {ι_n ι_p : Type*} [Fintype ι_n] [Fintype ι_p]
    [DecidableEq ι_n]
    (X : Matrix ι_n ι_p ℝ) (G : Matrix ι_n ι_n ℝ) (y : ι_n → ℝ)
    (hXG : (X * Xᵀ) * G = 1) :
    let wHat := minNormInterp X G y
    X *ᵥ wHat = y ∧
    (∀ w : ι_p → ℝ, X *ᵥ w = y →
      w ⬝ᵥ w = wHat ⬝ᵥ wHat + (w - wHat) ⬝ᵥ (w - wHat)) ∧
    (∀ w : ι_p → ℝ, X *ᵥ w = y → wHat ⬝ᵥ wHat ≤ w ⬝ᵥ w) ∧
    (∀ w : ι_p → ℝ, X *ᵥ w = y → (w ⬝ᵥ w = wHat ⬝ᵥ wHat ↔ w = wHat))

theorem excess_risk_bias_variance_decomp {ι_n ι_p S : Type*}
    [Fintype ι_n] [Fintype ι_p] [Fintype S] [DecidableEq ι_n] [DecidableEq ι_p]
    (SigmaM : Matrix ι_p ι_p ℝ) (hSigmaM : SigmaMᵀ = SigmaM)
    (X : Matrix ι_n ι_p ℝ) (G : Matrix ι_n ι_n ℝ)
    (hXG : (X * Xᵀ) * G = 1) (hGX : G * (X * Xᵀ) = 1)
    (wStar : ι_p → ℝ) (σ : ℝ)
    (wt : S → ℝ) (ε : S → ι_n → ℝ)
    (hsum : ∑ s : S, wt s = 1)
    (hmean : ∀ i : ι_n, ∑ s : S, wt s * ε s i = 0)
    (hcov : ∀ i j : ι_n, ∑ s : S, wt s * (ε s i * ε s j) = if i = j then σ ^ 2 else 0) :
    let B := Xᵀ * G
    let bias := ((1 - rowProj X G) *ᵥ wStar) ⬝ᵥ (SigmaM *ᵥ ((1 - rowProj X G) *ᵥ wStar))
    let varTerm := σ ^ 2 * Matrix.trace (G * X * SigmaM * Xᵀ * G)
    (∑ s : S, wt s * excessRisk SigmaM (minNormInterp X G (X *ᵥ wStar + ε s)) wStar =
      bias + varTerm) ∧
    ((∀ v : ι_p → ℝ, 0 ≤ v ⬝ᵥ (SigmaM *ᵥ v)) → 0 ≤ bias ∧ 0 ≤ varTerm)

theorem exists_isotropic_noise_ensemble {n : ℕ} (hn : 0 < n) (σ : ℝ) :
    ∃ (wt : Fin n × Bool → ℝ) (ε : Fin n × Bool → Fin n → ℝ),
      (∑ s, wt s = 1) ∧
      (∀ i, ∑ s, wt s * ε s i = 0) ∧
      (∀ i j, ∑ s, wt s * (ε s i * ε s j) = if i = j then σ ^ 2 else 0)

theorem isotropic_varTrace_bounds {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hXG : (X * Xᵀ) * G = 1) (hGX : G * (X * Xᵀ) = 1) (σ : ℝ) :
    (σ ^ 2 * Matrix.trace (G * X * (1 : Matrix (Fin p) (Fin p) ℝ) * Xᵀ * G) =
      σ ^ 2 * Matrix.trace G) ∧
    (∀ (s_min : ℝ) (u : Fin n → ℝ), 0 < s_min → u ⬝ᵥ u = 1 →
      (X * Xᵀ) *ᵥ u = (s_min ^ 2) • u →
      σ ^ 2 / s_min ^ 2 ≤ σ ^ 2 * Matrix.trace G) ∧
    (∀ (c₁ : ℝ), 0 < c₁ → 0 < p →
      (∀ v : Fin n → ℝ, c₁ * (p : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((X * Xᵀ) *ᵥ v)) →
      σ ^ 2 * Matrix.trace G ≤ σ ^ 2 * ((n : ℝ) / (c₁ * (p : ℝ))))

theorem bartlett_benign_overfitting_variance_bound {n k q : ℕ}
    (Z_head : Matrix (Fin n) (Fin k) ℝ) (lam_head : Fin k → ℝ)
    (Z_tail : Matrix (Fin n) (Fin q) ℝ) (lam_tail : Fin q → ℝ)
    (hlam_head : ∀ j : Fin k, 0 < lam_head j)
    (hlam_tail : ∀ j : Fin q, 0 ≤ lam_tail j)
    {μ_min μ_max c_z C_z c_μ : ℝ}
    (hμ_min : 0 < μ_min) (hμ_max : μ_min ≤ μ_max)
    (hc_z : 0 < c_z) (hC_z : 0 ≤ C_z) (hc_μ : 0 < c_μ) (hn : 0 < n)
    (hA_tail_lo : ∀ v : Fin n → ℝ,
      μ_min * (v ⬝ᵥ v) ≤
        v ⬝ᵥ ((Z_tail * Matrix.diagonal lam_tail * Z_tailᵀ) *ᵥ v))
    (hA_tail_hi : ∀ v : Fin n → ℝ,
      v ⬝ᵥ ((Z_tail * Matrix.diagonal lam_tail * Z_tailᵀ) *ᵥ v) ≤
        μ_max * (v ⬝ᵥ v))
    (hZ_head_lo : ∀ v : Fin k → ℝ,
      c_z * (n : ℝ) * (v ⬝ᵥ v) ≤ (Z_head *ᵥ v) ⬝ᵥ (Z_head *ᵥ v))
    (hz_tail_hi : ∀ j : Fin q,
      (fun i => Z_tail i j) ⬝ᵥ (fun i => Z_tail i j) ≤ C_z * (n : ℝ))
    (hμ_tail : c_μ * (∑ j : Fin q, lam_tail j) ≤ μ_min)
    (σ : ℝ) :
    let X : Matrix (Fin n) (Fin k ⊕ Fin q) ℝ :=
      fun i j => Sum.elim (fun r => Z_head i r * Real.sqrt (lam_head r))
                          (fun s => Z_tail i s * Real.sqrt (lam_tail s)) j
    let SigmaM : Matrix (Fin k ⊕ Fin q) (Fin k ⊕ Fin q) ℝ :=
      Matrix.diagonal (Sum.elim lam_head lam_tail)
    let S1 : ℝ := ∑ j : Fin q, lam_tail j
    let S2 : ℝ := ∑ j : Fin q, (lam_tail j) ^ 2
    ∃ G : Matrix (Fin n) (Fin n) ℝ,
      (X * Xᵀ) * G = 1 ∧ G * (X * Xᵀ) = 1 ∧
      σ ^ 2 * Matrix.trace (G * X * SigmaM * Xᵀ * G) ≤
        σ ^ 2 * ((μ_max / (μ_min * c_z)) * ((k : ℝ) / (n : ℝ)) +
                 (C_z / c_μ ^ 2) * ((n : ℝ) * S2 / S1 ^ 2))

theorem chinchilla_scaling_law {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    let γ : ℝ := (b - 1) / a
    let p : ℕ := Nat.ceil (b / a)
    let c_cap_lo : ℝ := (2 : ℝ) ^ (-b)
    let c_cap_hi : ℝ := 1 + 1 / (b - 1)
    let c_opt_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_opt_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (0 < b - 1 ∧ 0 < γ ∧ 0 < c_cap_lo ∧ 0 < c_cap_hi ∧ 0 < c_opt_lo ∧ 0 < c_opt_hi) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ T : ℝ, 1 ≤ T → ∀ M : ℕ,
      capTimeLoss a b N M T ≤
        c_cap_hi * (N : ℝ) ^ (-(b - 1)) + c_opt_hi * T ^ (-γ)) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ T : ℝ, 1 ≤ T → ∀ M : ℕ,
      max (2 * N) (2 * Nat.ceil (T ^ (1 / a))) ≤ M →
      (1 / 2) * (c_cap_lo * (N : ℝ) ^ (-(b - 1)) + c_opt_lo * T ^ (-γ)) ≤
        capTimeLoss a b N M T)

theorem chinchilla_compute_optimal_allocation {A B a b C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 1 < b) (hC : 0 < C) :
    let α : ℝ := b - 1
    let β : ℝ := (b - 1) / a
    let r : ℝ := (a * A / B) ^ (1 / (α + β))
    let Nstar : ℝ := r * C ^ (1 / (a + 1))
    let Tstar : ℝ := r⁻¹ * C ^ (a / (a + 1))
    let fstar : ℝ := (a + 1) * a ^ (-a / (a + 1)) * A ^ (1 / (a + 1)) *
        B ^ (a / (a + 1)) * C ^ (-(b - 1) / (a + 1))
    (0 < Nstar ∧ 0 < Tstar ∧ Nstar * Tstar = C) ∧
    (a * A * Nstar ^ (-α) = B * Tstar ^ (-β)) ∧
    (A * Nstar ^ (-α) + B * Tstar ^ (-β) = fstar) ∧
    (∀ N T : ℝ, 0 < N → 0 < T → N * T = C →
      fstar ≤ A * N ^ (-α) + B * T ^ (-β) ∧
      (A * N ^ (-α) + B * T ^ (-β) = fstar ↔ N = Nstar ∧ T = Tstar)) ∧
    (a = 1 → Nstar / Tstar = (A / B) ^ (1 / (b - 1)))

theorem spiked_benign_overfitting_family {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {M : ℝ} (hM : 0 < M) (σ : ℝ) :
    let Z_head : Matrix (Fin n) (Fin 1) ℝ :=
      fun i _ => if i.1 = 0 then Real.sqrt (n : ℝ) else 0
    let Z_tail : Matrix (Fin n) (Fin (n * m)) ℝ :=
      fun i j => if i = (finProdFinEquiv.symm j).1 then Real.sqrt (n : ℝ) else 0
    let X : Matrix (Fin n) (Fin 1 ⊕ Fin (n * m)) ℝ :=
      fun i j => Sum.elim (fun _ => Z_head i 0 * Real.sqrt M)
                          (fun s => Z_tail i s * Real.sqrt (1 / (m : ℝ))) j
    let SigmaM : Matrix (Fin 1 ⊕ Fin (n * m)) (Fin 1 ⊕ Fin (n * m)) ℝ :=
      Matrix.diagonal (Sum.elim (fun _ => M) (fun _ => 1 / (m : ℝ)))
    ∃ G : Matrix (Fin n) (Fin n) ℝ,
      (X * Xᵀ) * G = 1 ∧ G * (X * Xᵀ) = 1 ∧
      σ ^ 2 * Matrix.trace (G * X * SigmaM * Xᵀ * G) ≤
        σ ^ 2 * (1 / (n : ℝ) + 1 / (m : ℝ))

theorem generalizationScaling_d05_witnesses (σ y : ℝ) :
    (let X2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 10 : ℝ)]
     let G2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (100 : ℝ)]
     (X2 * X2ᵀ) * G2 = 1 ∧ G2 * (X2 * X2ᵀ) = 1 ∧
     σ ^ 2 * Matrix.trace (G2 * X2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * X2ᵀ * G2) = 101 * σ ^ 2) ∧
    (let X1 : Matrix (Fin 1) (Fin 100) ℝ := fun _ _ => 1
     let G1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![(1 / 100 : ℝ)]
     (X1 * X1ᵀ) * G1 = 1 ∧
     X1 *ᵥ minNormInterp X1 G1 ![y] = ![y] ∧
     σ ^ 2 * Matrix.trace (G1 * X1 * (1 : Matrix (Fin 100) (Fin 100) ℝ) * X1ᵀ * G1) = σ ^ 2 / 100) ∧
    (∃ (X : Matrix (Fin 10) (Fin 1 ⊕ Fin (10 * 100)) ℝ)
       (SigmaM : Matrix (Fin 1 ⊕ Fin (10 * 100)) (Fin 1 ⊕ Fin (10 * 100)) ℝ)
       (G : Matrix (Fin 10) (Fin 10) ℝ),
      (X * Xᵀ) * G = 1 ∧ G * (X * Xᵀ) = 1 ∧
      σ ^ 2 * Matrix.trace (G * X * SigmaM * Xᵀ * G) ≤ (11 / 100 : ℝ) * σ ^ 2) ∧
    ((1 : ℝ) * (10 : ℝ) ^ (-(1 : ℝ)) + (1 : ℝ) * (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 ∧
     (1 / 5 : ℝ) < (1 : ℝ) * (1 : ℝ) ^ (-(1 : ℝ)) + (1 : ℝ) * (100 : ℝ) ^ (-(1 : ℝ)))

```

### `D06` — D06 (`D01 × D02` | Upgrades `D-1 → ✅`): Multi-Mode Staircase Learning, Sequential Plateaus & Multi-Mode Rich-vs-Lazy Phase Separation
*File*: `TheoryLab/NNSubRiemannian/D06MultiModeStaircaseAndRichLazy.lean` (329 lines | 4 theorems, 0 lemmas, 1 defs)

```lean
theorem multimode_logistic_loss_global {r : ℕ} (σ ε : Fin r → ℝ)
    (hε : ∀ k, 0 < ε k) (hε_lt : ∀ k, ε k < σ k) :
    (∀ k t, 0 < logisticFlow (σ k) (ε k) t ∧ logisticFlow (σ k) (ε k) t < σ k) ∧
    (∀ t : ℝ, HasDerivAt (multiModeLoss σ ε)
      (-2 * ∑ k : Fin r, logisticFlow (σ k) (ε k) t *
        (σ k - logisticFlow (σ k) (ε k) t) ^ 2) t) ∧
    Tendsto (multiModeLoss σ ε) atTop (𝓝 0)

theorem multimode_staircase_plateau_separation {σ_i σ_j ε : ℝ}
    (hε : 0 < ε) (hσ_j : 0 < σ_j) (hε_half : ε < σ_j / 2)
    (hgap : 4 * σ_j ≤ σ_i) (hε_small : ε ≤ σ_j ^ 2 / (σ_i + 2 * σ_j)) :
    let t_mid := Real.log ((σ_i - ε) / ε) / σ_i
    (logisticFlow σ_i ε t_mid = σ_i - ε) ∧
    (logisticFlow σ_j ε t_mid < σ_j / 2)

theorem multimode_lazyRich_separation {r : ℕ} (hr : 0 < r)
    (σ α : Fin r → ℝ) (hσ : ∀ k, 0 < σ k) (hα : ∀ k, 0 < α k) :
    (∀ {α_min : ℝ}, 0 < α_min → (∀ k, α_min ≤ α k) →
      (∑ k : Fin r, (scalarImbalNTK (α k) (σ k) - scalarImbalNTK (α k) 0)) /
          (∑ k : Fin r, scalarImbalNTK (α k) 0) <
        2 * (∑ k : Fin r, (σ k) ^ 2) / α_min ^ 4 ∧
      (∑ k : Fin r,
        ((Real.sqrt ((scalarImbalNTK (α k) (σ k) + (α k) ^ 2) / 2) - α k) ^ 2 +
         (Real.sqrt ((scalarImbalNTK (α k) (σ k) - (α k) ^ 2) / 2)) ^ 2)) <
        (2 / α_min ^ 2) * ∑ k : Fin r, (σ k) ^ 2) ∧
    (∀ {α_max : ℝ}, (∀ k, α k ≤ α_max) →
      2 * (∑ k : Fin r, σ k) - (r : ℝ) * α_max ^ 2 <
        ∑ k : Fin r, (scalarImbalNTK (α k) (σ k) - scalarImbalNTK (α k) 0) ∧
      2 * (∑ k : Fin r, σ k) <
        ∑ k : Fin r,
          (Real.sqrt ((scalarImbalNTK (α k) (σ k) + (α k) ^ 2) / 2) ^ 2 +
           Real.sqrt ((scalarImbalNTK (α k) (σ k) - (α k) ^ 2) / 2) ^ 2) ∧
      ∑ k : Fin r,
          (Real.sqrt ((scalarImbalNTK (α k) (σ k) + (α k) ^ 2) / 2) ^ 2 +
           Real.sqrt ((scalarImbalNTK (α k) (σ k) - (α k) ^ 2) / 2) ^ 2) <
        2 * (∑ k : Fin r, σ k) + (r : ℝ) * α_max ^ 2)

theorem multimode_staircase_d06_witness :
    (let t_mid := Real.log ((4 - (1 / 100 : ℝ)) / (1 / 100 : ℝ)) / 4
     logisticFlow 4 (1 / 100) t_mid = 399 / 100 ∧
     logisticFlow 1 (1 / 100) t_mid < 1 / 2) ∧
    (let σ : Fin 2 → ℝ := ![4, 1]
     let αL : Fin 2 → ℝ := ![10, 10]
     let αR : Fin 2 → ℝ := ![1 / 10, 1 / 10]
     (∑ k : Fin 2, (scalarImbalNTK (αL k) (σ k) - scalarImbalNTK (αL k) 0)) /
         (∑ k : Fin 2, scalarImbalNTK (αL k) 0) < 34 / 10000 ∧
     (998 / 100 : ℝ) <
       ∑ k : Fin 2, (scalarImbalNTK (αR k) (σ k) - scalarImbalNTK (αR k) 0))

```

### `D07` — D07 (`D01 × D02 × D05 × O08` | Deepens `D-1`, `D-4`, `D-5`): — Multi-Mode Uniform-in-Time NTK Trajectory Error & Quantitative Grokking Generalization-Delay Separation
*File*: `TheoryLab/NNSubRiemannian/D07MultiModeNTKErrorAndGrokking.lean` (451 lines | 4 theorems, 1 lemmas, 3 defs)

```lean
theorem multimode_ntk_uniform_trajectory_error {r : ℕ}
    (σ α : Fin r → ℝ) (α_min : ℝ) (y : Fin r → ℝ → ℝ)
    (hα_min : 0 < α_min) (hα : ∀ k, α_min ≤ α k) (hσ : ∀ k, 0 < σ k)
    (hode : ∀ k t, 0 ≤ t → HasDerivAt (y k) (scalarImbalNTK (α k) (y k t) * (σ k - y k t)) t)
    (hy_bounds : ∀ k t, 0 ≤ t → 0 ≤ y k t ∧ y k t ≤ σ k)
    (hy0 : ∀ k, y k 0 = 0) :
    ∀ t : ℝ, 0 ≤ t →
      (∀ k, modeNTKFlow (α k) (σ k) t ≤ y k t ∧
        y k t ≤ σ k * (1 - Real.exp (-(scalarImbalNTK (α k) (σ k)) * t))) ∧
      (0 ≤ ∑ k : Fin r, (y k t - modeNTKFlow (α k) (σ k) t)) ∧
      (∑ k : Fin r, (y k t - modeNTKFlow (α k) (σ k) t) ≤
        2 * (∑ k : Fin r, (σ k) ^ 3) / α_min ^ 4) ∧
      (∑ k : Fin r, (y k t - modeNTKFlow (α k) (σ k) t) ^ 2 ≤
        4 * (∑ k : Fin r, (σ k) ^ 6) / α_min ^ 8)

theorem grokking_continuous_two_timescale_window {d_s d_n : ℕ}
    (w_s0 w_s_star : Fin d_s → ℝ) (w_n0 : Fin d_n → ℝ)
    {σ_s σ_n μ lam δ ε_test : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hδ : 0 < δ) (hε : 0 < ε_test)
    (hL0_gt : δ < (1 / 2 : ℝ) * vecSqNorm (fun i => w_s0 i - w_s_star i))
    (hV0_gt : ε_test < σ_n ^ 2 * vecSqNorm w_n0) :
    let L₀ := (1 / 2 : ℝ) * vecSqNorm (fun i => w_s0 i - w_s_star i)
    let V₀ := σ_n ^ 2 * vecSqNorm w_n0
    let w : ℝ → Fin d_s ⊕ Fin d_n → ℝ := fun t =>
      Sum.elim (fun i => w_s_star i + Real.exp (-μ * t) * (w_s0 i - w_s_star i))
               (fun j => Real.exp (-lam * t) * w_n0 j)
    let trainLoss : ℝ → ℝ := fun t =>
      (1 / 2 : ℝ) * vecSqNorm (fun i => w t (Sum.inl i) - w_s_star i)
    let Rtest : ℝ → ℝ := fun t =>
      excessRisk (splitDiagCov σ_s σ_n) (w t) (Sum.elim w_s_star (fun _ => 0))
    let t_mem := Real.log (L₀ / δ) / (2 * μ)
    let t_gen := Real.log (V₀ / ε_test) / (2 * lam)
    0 < t_mem ∧ 0 < t_gen ∧
    (∀ t : ℝ, Rtest t = 2 * σ_s ^ 2 * L₀ * Real.exp (-2 * μ * t) + V₀ * Real.exp (-2 * lam * t)) ∧
    (∀ t : ℝ, t_mem ≤ t → trainLoss t ≤ δ) ∧
    (∀ t : ℝ, max t_mem t_gen ≤ t → Rtest t ≤ 2 * σ_s ^ 2 * δ + ε_test) ∧
    (∀ t : ℝ, t_mem ≤ t → t < t_gen → trainLoss t ≤ δ ∧ ε_test < Rtest t) ∧
    (t_gen / t_mem = (μ / lam) * (Real.log (V₀ / ε_test) / Real.log (L₀ / δ)))

theorem grokking_discrete_adamw_separation
    {η μ lam L₀ V₀ δ ε_test σ_s : ℝ}
    (hη : 0 < η) (hμ : 0 < μ) (hlam : 0 < lam)
    (hημ : η * μ < 1) (hηlam : η * lam < 1)
    (hδ : 0 < δ) (hε : 0 < ε_test) (hL0 : δ < L₀) (hV0 : ε_test < V₀) :
    let L : ℕ → ℝ := fun n => (1 - η * μ) ^ (2 * n) * L₀
    let V : ℕ → ℝ := fun n => (1 - η * lam) ^ (2 * n) * V₀
    let n_mem := Real.log (L₀ / δ) / (2 * η * μ)
    let n_gen_hi := Real.log (V₀ / ε_test) / (2 * η * lam)
    let n_gen_lo := (1 - η * lam) * Real.log (V₀ / ε_test) / (2 * η * lam)
    (∀ n : ℕ, n_mem ≤ (n : ℝ) → L n ≤ δ) ∧
    (∀ n : ℕ, n_gen_hi ≤ (n : ℝ) → V n ≤ ε_test) ∧
    (∀ n : ℕ, (n : ℝ) < n_gen_lo → ε_test < 2 * σ_s ^ 2 * L n + V n) ∧
    (n_gen_lo / n_mem = (1 - η * lam) * (μ / lam) * (Real.log (V₀ / ε_test) / Real.log (L₀ / δ)))

theorem grokking_ntk_d07_witness :
    (let σ : Fin 2 → ℝ := fun i => match i with | 0 => 2 | 1 => 1
     2 * (∑ k : Fin 2, (σ k) ^ 3) / (10 : ℝ) ^ 4 = 9 / 5000 ∧
     4 * (∑ k : Fin 2, (σ k) ^ 6) / (10 : ℝ) ^ 8 = 13 / 5000000) ∧
    (let t_mem := Real.log ((1 / 2 : ℝ) / (1 / 100)) / (2 * 1)
     let t_gen := Real.log ((10 : ℝ) / 1) / (2 * (1 / 100))
     t_mem < 2 ∧ 100 < t_gen ∧ 50 < t_gen / t_mem ∧
     (1 / 2 : ℝ) * Real.exp (-2 * 1 * 2) ≤ 1 / 100 ∧
     1 < (10 : ℝ) * Real.exp (-2 * (1 / 100) * 2)) ∧
    ((1 - (1 / 10 : ℝ) * 1) ^ (2 * 20) * (1 / 2 : ℝ) < 1 / 100 ∧
     9 < (1 - (1 / 10 : ℝ) * (1 / 100)) ^ (2 * 20) * (10 : ℝ))

```

### `D08` — D08 (`D01 × D04 × M04 × D05` | Deepens `D-1`, `D-3`, `D-5`): — Multi-Mode Depth-`L` Power-Law Staircase Hierarchy & Spectral-Bias Optimal Early Stopping
*File*: `TheoryLab/NNSubRiemannian/D08PowerLawStaircaseAndSpectralBias.lean` (424 lines | 5 theorems, 1 lemmas, 5 defs)

```lean
theorem multimode_depthGe3_powerlaw_staircase {L r : ℕ} (hL : 3 ≤ L)
    {σ T : Fin r → ℝ} {ε : ℝ} {y : Fin r → ℝ → ℝ}
    (hε : 0 < ε) (hε_half : ∀ k, ε < σ k / 2) (hT : ∀ k, 0 < T k)
    (hcont : ∀ k, ContinuousOn (y k) (Set.Icc 0 (T k)))
    (hode : ∀ k, ∀ t ∈ Set.Ioo 0 (T k),
      HasDerivAt (y k) ((L : ℝ) * (y k t) ^ (2 - 2 / (L : ℝ)) * (σ k - y k t)) t)
    (hy_pos : ∀ k, ∀ t ∈ Set.Icc 0 (T k), 0 < y k t)
    (hy_lt : ∀ k, ∀ t ∈ Set.Ioo 0 (T k), y k t < σ k / 2)
    (hy0 : ∀ k, y k 0 = ε) (hyT : ∀ k, y k (T k) = σ k / 2) :
    (∀ k, powerLawTLow L (σ k) ε < T k ∧ T k < powerLawTHigh L (σ k) ε) ∧
    (∀ i j : Fin r, 4 * σ j < σ i →
      2 * (σ j / 2) ^ (-(1 - 2 / (L : ℝ))) ≤ ε ^ (-(1 - 2 / (L : ℝ))) →
      powerLawTHigh L (σ i) ε < powerLawTLow L (σ j) ε ∧ T i < T j)

theorem spectralRisk_endpoints_and_halflife {ι : Type*} [Fintype ι]
    {lam cSq : ι → ℝ} {σSq : ℝ} (hlam : ∀ k, 0 < lam k) :
    spectralRisk lam cSq σSq 0 = ∑ k, cSq k ∧
    Tendsto (spectralRisk lam cSq σSq) atTop (𝓝 ((Fintype.card ι : ℝ) * σSq)) ∧
    (∀ k, 1 - Real.exp (-lam k * modeHalfLife (lam k)) = 1 / 2) ∧
    (∀ i j, lam j < lam i → modeHalfLife (lam i) < modeHalfLife (lam j))

theorem spectralRisk_deriv_and_ushape {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam cSq : ι → ℝ} {σSq : ℝ}
    (hlam : ∀ k, 0 < lam k) (hc : ∀ k, 0 ≤ cSq k) (hσ : 0 < σSq) :
    (∀ t : ℝ, HasDerivAt (spectralRisk lam cSq σSq) (spectralRiskDeriv lam cSq σSq t) t) ∧
    ((∃ k₀, 0 < cSq k₀) → spectralRiskDeriv lam cSq σSq 0 < 0) ∧
    (∀ t : ℝ, spectralRiskDeriv lam cSq σSq t = 0 ↔
      ∑ k, (cSq k + σSq) * lam k * Real.exp (-2 * lam k * t) =
      σSq * ∑ k, lam k * Real.exp (-lam k * t)) ∧
    (∃ T_over : ℝ, 0 < T_over ∧ ∀ t ≥ T_over, 0 < spectralRiskDeriv lam cSq σSq t)

theorem spectralRisk_isotropic_global_opt {ι : Type*} [Fintype ι] [Nonempty ι]
    {l c s : ℝ} (hl : 0 < l) (hc : 0 < c) (hs : 0 < s) :
    let t_star := Real.log ((c + s) / s) / l
    let R_star := (Fintype.card ι : ℝ) * (c * s / (c + s))
    0 < t_star ∧
    spectralRisk (fun _ : ι => l) (fun _ : ι => c) s t_star = R_star ∧
    (∀ t : ℝ, R_star ≤ spectralRisk (fun _ : ι => l) (fun _ : ι => c) s t) ∧
    (∀ t : ℝ, spectralRisk (fun _ : ι => l) (fun _ : ι => c) s t = R_star ↔ t = t_star) ∧
    R_star < (Fintype.card ι : ℝ) * c ∧
    R_star < (Fintype.card ι : ℝ) * s

theorem staircase_spectralBias_d08_witness :
    powerLawTHigh 3 10 (1 / 8) < powerLawTLow 3 2 (1 / 8) ∧
    spectralRisk (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (2 : ℝ)) 1 0 = 4 ∧
    spectralRisk (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (2 : ℝ)) 1 (Real.log 3) = 4 / 3 ∧
    spectralRiskDeriv (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (2 : ℝ)) 1 0 = -8 ∧
    0 < spectralRiskDeriv (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (2 : ℝ)) 1 (Real.log 4)

```

### `D09` — D09 (`D04 × D05 × O01 × M04` | Deepens `D-3`, `D-4`, `D-5`): — `SWA` vs. `EMA` Variance-Reduction Crossover & Exact Optimal Ridge Double-Descent Suppression
*File*: `TheoryLab/NNSubRiemannian/D09SWARidgeDoubleDescent.lean` (472 lines | 6 theorems, 1 lemmas, 7 defs)

```lean
theorem uncorrelated_linear_var {S : Type*} [Fintype S] (p : S → ℝ)
    (ξ : ℕ → S → ℝ) (σsq : ℝ) (K : ℕ) (w : ℕ → ℝ)
    (hvar : ∀ k, k < K → ensVar p (ξ k) = σsq)
    (hcov : ∀ i j, i < K → j < K → i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) :
    ensVar p (fun ω => ∑ k ∈ Finset.range K, w k * ξ k ω) =
      (∑ k ∈ Finset.range K, (w k) ^ 2) * σsq

theorem swa_vs_ema_variance_crossover {S : Type*} [Fintype S] (p : S → ℝ)
    (ξ : ℕ → S → ℝ) {β σsq : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hσ : 0 ≤ σsq)
    (hvar : ∀ k, ensVar p (ξ k) = σsq)
    (hcov : ∀ i j, i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) :
    (∀ K : ℕ, 1 ≤ K →
      ensVar p (fun ω => swaAvg (fun k => ξ k ω) K) = σsq / (K : ℝ)) ∧
    (∀ K : ℕ,
      ensVar p (fun ω => emaIter β 0 (fun k => ξ k ω) K) = emaVarFactorFinite β K * σsq ∧
      emaVarFactorFinite β K * σsq ≤ emaVarFactor β * σsq ∧
      (0 < β → 0 < σsq → emaVarFactorFinite β K * σsq < emaVarFactor β * σsq)) ∧
    Tendsto (fun K : ℕ => emaVarFactorFinite β K * σsq) atTop (nhds (emaVarFactor β * σsq)) ∧
    (0 < σsq → ∀ K : ℕ, 1 ≤ K →
      (σsq / (K : ℝ) < emaVarFactor β * σsq ↔ (1 + β) / (1 - β) < (K : ℝ)))

theorem ar1_bias_variance_exact {S : Type*} [Fintype S] (p : S → ℝ)
    (ξ : ℕ → S → ℝ) {α σsq : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (wstar w₀ : ℝ)
    (hpsum : ∑ ω : S, p ω = 1)
    (hmean : ∀ k, ∑ ω : S, p ω * ξ k ω = 0)
    (hvar : ∀ k, ensVar p (ξ k) = σsq)
    (hcov : ∀ i j, i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) :
    ∀ K : ℕ,
      (∀ ω, ar1Iter α wstar (fun k => ξ k ω) w₀ K - wstar =
        (1 - α) ^ K * (w₀ - wstar) + emaIter (1 - α) 0 (fun k => ξ k ω) K) ∧
      ensVar p (fun ω => ar1Iter α wstar (fun k => ξ k ω) w₀ K - wstar) =
        (1 - α) ^ (2 * K) * (w₀ - wstar) ^ 2 +
          (α / (2 - α)) * (1 - (1 - α) ^ (2 * K)) * σsq

theorem modeRidgeRisk_deriv_and_opt_gap {s bsq σsq lam : ℝ}
    (hs : 0 < s) (hden : s + lam ≠ 0) :
    HasDerivAt (modeRidgeRisk s bsq σsq) (2 * s * (lam * bsq - σsq) / (s + lam) ^ 3) lam ∧
    (0 < s * bsq + σsq →
      modeRidgeRisk s bsq σsq lam - (σsq * bsq) / (s * bsq + σsq) =
        s * (lam * bsq - σsq) ^ 2 / ((s + lam) ^ 2 * (s * bsq + σsq)))

theorem ridgeRisk_opt_and_double_descent_suppression {d : ℕ} (hd : 0 < d)
    (s bsq : Fin d → ℝ) {σsq : ℝ} (hs : ∀ k, 0 < s k) (hσ : 0 ≤ σsq) :
    (HasDerivAt (ridgeRisk s bsq σsq)
      (-2 * σsq * ∑ k : Fin d, (s k)⁻¹ ^ 2) 0 ∧
      (0 < σsq → -2 * σsq * ∑ k : Fin d, (s k)⁻¹ ^ 2 < 0)) ∧
    (∀ lam : ℝ, 0 ≤ lam → (∀ k, 0 < s k * bsq k + σsq) →
      ∑ k : Fin d, (σsq * bsq k) / (s k * bsq k + σsq) ≤ ridgeRisk s bsq σsq lam) ∧
    (∀ b : ℝ, 0 < b → 0 < σsq →
      let R := ridgeRisk s (fun _ => b) σsq
      let lamStar := σsq / b
      (R lamStar = ∑ k : Fin d, (σsq * b) / (s k * b + σsq)) ∧
      (∀ lam : ℝ, 0 ≤ lam → R lamStar ≤ R lam ∧ (lam ≠ lamStar → R lamStar < R lam)) ∧
      (R lamStar < R 0) ∧
      (R lamStar < ∑ _k : Fin d, b))

theorem swa_ridge_d09_witness :
    ((1 + (99 / 100 : ℝ)) / (1 - 99 / 100) = 199 ∧
     emaVarFactor (99 / 100) < (1 / 100 : ℝ) ∧
     (1 / 200 : ℝ) < emaVarFactor (99 / 100)) ∧
    (let s : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 1 / 100
     let R := ridgeRisk s (fun _ => 1) (1 / 4)
     R 0 = 101 / 4 ∧
     R (1 / 4) = 151 / 130 ∧
     R (1 / 4) < 2 ∧
     20 * R (1 / 4) < R 0)

```

### `D10` — D10 (`D04 × D09 × O03 × O06` | Deepens `D-1`, `D-3`, `D-5`): — Discrete Ornstein–Uhlenbeck (`OU`) Fluctuation–Dissipation Law, Finite-Step Sharpness Repulsion & Basin-Stability Dic
*File*: `TheoryLab/NNSubRiemannian/D10OUFluctuationDissipation.lean` (274 lines | 4 theorems, 1 lemmas, 2 defs)

```lean
theorem ou_mse_and_stationary_energy {S : Type*} [Fintype S] (p : S → ℝ)
    (ξ : ℕ → S → ℝ) {η lam σsq : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (heos : η * lam < 2) (x₀ : ℝ)
    (hpsum : ∑ ω : S, p ω = 1)
    (hmean : ∀ j, ∑ ω : S, p ω * ξ j ω = 0)
    (hvar : ∀ j, ensVar p (ξ j) = σsq)
    (hcov : ∀ i j, i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) :
    (∀ k : ℕ,
      ensVar p (fun ω => ouIter η lam (fun j => ξ j ω) x₀ k) =
        (1 - η * lam) ^ (2 * k) * x₀ ^ 2 +
          (η * σsq / (lam * (2 - η * lam))) * (1 - (1 - η * lam) ^ (2 * k))) ∧
    Tendsto (fun k : ℕ => (1 / 2 : ℝ) * lam *
      ensVar p (fun ω => ouIter η lam (fun j => ξ j ω) x₀ k))
      atTop (𝓝 (ouStatEnergy η lam σsq))

theorem ou_gibbs_equipartition_limit (lam σsq : ℝ) :
    Tendsto (fun η : ℝ => ouStatEnergy η lam σsq / η) (𝓝[>] 0) (𝓝 (σsq / 4))

theorem ou_sharpness_repulsion_and_basin_dichotomy {η σsq : ℝ} (hη : 0 < η) (hσ : 0 < σsq) :
    (∀ lam₁ lam₂ : ℝ, lam₁ < lam₂ → η * lam₂ < 2 →
      ouStatEnergy η lam₁ σsq < ouStatEnergy η lam₂ σsq) ∧
    Tendsto (fun lam : ℝ => ouStatEnergy η lam σsq) (𝓝[<] (2 / η)) atTop ∧
    (∀ lam_flat lam_sharp : ℝ, 0 < lam_flat → η * lam_flat < 2 → 2 ≤ η * lam_sharp →
      |1 - η * lam_flat| < 1 ∧ 1 ≤ |1 - η * lam_sharp| ∧
      (2 < η * lam_sharp → Tendsto (fun k : ℕ => |1 - η * lam_sharp| ^ k) atTop atTop)) ∧
    (∀ lam_min lam_max : ℝ, 0 < lam_min → lam_min < lam_max → η * lam_max ≤ 1 →
      ∀ k : ℕ, 1 ≤ k → (1 - η * lam_max) ^ (2 * k) < (1 - η * lam_min) ^ (2 * k))

theorem ou_sharpness_d10_witness :
    (ouStatEnergy (1 / 10) 1 2 = 1 / 19 ∧
     ouStatEnergy (1 / 10) 15 2 = 1 / 5 ∧
     ouStatEnergy (1 / 10) 15 2 / ouStatEnergy (1 / 10) 1 2 = 19 / 5) ∧
    (|(1 - (1 / 5 : ℝ) * 1)| = 4 / 5 ∧
     |(1 - (1 / 5 : ℝ) * 15)| = 2 ∧
     Tendsto (fun k : ℕ => |(1 - (1 / 5 : ℝ) * 15)| ^ k) atTop atTop)

```

### `D11` — D11 (`D03 × D04 × D09 × O12` | Deepens `D-2`, `D-3`, `D-5`): — Neural Collapse Simplex `ETF`, Cosine Schedule Reflection Symmetry & `EMA` Drift-Lag vs. Variance Pareto
*File*: `TheoryLab/NNSubRiemannian/D11NeuralCollapseCosineEMA.lean` (316 lines | 4 theorems, 0 lemmas, 1 defs)

```lean
theorem neural_collapse_etf_bound_and_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hK : 2 ≤ K) (μ : Fin K → E)
    (hsum : ∑ c : Fin K, μ c = 0) (hunit : ∀ c : Fin K, ‖μ c‖ = 1) :
    (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, inner ℝ (μ i) (μ j) = -(K : ℝ)) ∧
    (∃ i j : Fin K, i ≠ j ∧ -1 / ((K : ℝ) - 1) ≤ inner ℝ (μ i) (μ j)) ∧
    ((∀ i j : Fin K, i ≠ j → inner ℝ (μ i) (μ j) = -1 / ((K : ℝ) - 1)) →
      ∀ i j : Fin K, i ≠ j → ‖μ i - μ j‖ ^ 2 = 2 * (K : ℝ) / ((K : ℝ) - 1))

theorem cosineLR_reflection_symmetry_and_avg {η_min η_max T : ℝ} (hT : 0 < T) :
    (∀ t : ℝ, cosineLR η_min η_max T t + cosineLR η_min η_max T (T - t) = η_max + η_min) ∧
    (∀ N : ℕ, 1 ≤ N →
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        cosineLR η_min η_max T (T * (2 * (k : ℝ) + 1) / (2 * (N : ℝ))) =
        (η_max + η_min) / 2)

theorem ema_linear_drift_lag_and_pareto {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (v m₀ : ℝ) :
    let lagInf : ℝ := (β / (1 - β)) * v
    (∀ k : ℕ, v * (k : ℝ) - emaDrift β v m₀ k = lagInf + β ^ k * (-m₀ - lagInf)) ∧
    ((β / (1 - β)) * ((1 - β) / (1 + β)) = β / (1 + β) ∧ β / (1 + β) < 1 / 2)

theorem neural_collapse_cosine_ema_d11_witness :
    ((∀ i j : Fin 3, i ≠ j →
        inner ℝ (canonETF 3 i) (canonETF 3 j) = -1 / 2 ∧
        ‖canonETF 3 i - canonETF 3 j‖ ^ 2 = 3) ∧
     (∀ i j : Fin 4, i ≠ j →
        inner ℝ (canonETF 4 i) (canonETF 4 j) = -1 / 3 ∧
        ‖canonETF 4 i - canonETF 4 j‖ ^ 2 = 8 / 3)) ∧
    (cosineLR (1 / 10) 1 100 25 + cosineLR (1 / 10) 1 100 75 = 11 / 10) ∧
    (((9 / 10 : ℝ) / (1 - 9 / 10)) * 1 = 9 ∧
     (1 - (9 / 10 : ℝ)) / (1 + 9 / 10) = 1 / 19 ∧
     ((9 / 10 : ℝ) / (1 - 9 / 10)) * ((1 - 9 / 10) / (1 + 9 / 10)) < 1 / 2)

```

### `D12` — D12 (`D01 × D05 × A04 × M02` | Deepens `D-1`, `D-4`, `D-5`): — Catastrophic Forgetting Exact Law, `EWC` Fisher Pareto & Logistic Max-Margin Dominance
*File*: `TheoryLab/NNSubRiemannian/D12ForgettingEWCAndMaxMargin.lean` (448 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem catastrophic_forgetting_exact_law {n₁ n₂ d : ℕ}
    (X₁ : Matrix (Fin n₁) (Fin d) ℝ) (X₂ : Matrix (Fin n₂) (Fin d) ℝ)
    (w₁ : Fin d → ℝ) (y₁ : Fin n₁ → ℝ) :
    (∀ α : Fin n₂ → ℝ,
      let w₂ := w₁ + X₂ᵀ.mulVec α
      X₁.mulVec w₂ - X₁.mulVec w₁ = (X₁ * X₂ᵀ).mulVec α ∧
      taskForgettingSq X₁ w₁ w₂ = ∑ i : Fin n₁, ((X₁ * X₂ᵀ).mulVec α i) ^ 2) ∧
    ((∀ α : Fin n₂ → ℝ, X₁.mulVec (w₁ + X₂ᵀ.mulVec α) = X₁.mulVec w₁) ↔ X₁ * X₂ᵀ = 0) ∧
    (X₁.mulVec w₁ = y₁ → ∀ α : Fin n₂ → ℝ,
      let w₂ := w₁ + X₂ᵀ.mulVec α
      ∑ i : Fin n₁, (X₁.mulVec w₂ i - y₁ i) ^ 2 =
        ∑ i : Fin n₁, ((X₁ * X₂ᵀ).mulVec α i) ^ 2)

theorem ewc_forgetting_plasticity_pareto {d : ℕ}
    (F w₁ w₂ : Fin d → ℝ) (hF : ∀ i, 0 < F i) {lam : ℝ} (hlam : 0 ≤ lam) :
    let wstar := ewcOpt F w₁ w₂ lam
    (∀ w : Fin d → ℝ,
      ewcLoss F w₁ w₂ lam w = ewcLoss F w₁ w₂ lam wstar +
        (1 / 2) * ∑ i : Fin d, (1 + lam * F i) * (w i - wstar i) ^ 2) ∧
    (∀ w : Fin d → ℝ, ewcLoss F w₁ w₂ lam wstar ≤ ewcLoss F w₁ w₂ lam w ∧
      (ewcLoss F w₁ w₂ lam w = ewcLoss F w₁ w₂ lam wstar → w = wstar)) ∧
    (∀ i : Fin d,
      F i * (wstar i - w₁ i) ^ 2 = F i * (w₂ i - w₁ i) ^ 2 / (1 + lam * F i) ^ 2 ∧
      (wstar i - w₂ i) ^ 2 = (lam * F i) ^ 2 * (w₂ i - w₁ i) ^ 2 / (1 + lam * F i) ^ 2 ∧
      |wstar i - w₁ i| + |wstar i - w₂ i| = |w₂ i - w₁ i| ∧
      (0 < lam → F i * |wstar i - w₁ i| = lam⁻¹ * |wstar i - w₂ i|)) ∧
    (∀ (lam₁ lam₂ : ℝ) (i : Fin d), 0 ≤ lam₁ → lam₁ < lam₂ → w₁ i ≠ w₂ i →
      F i * (ewcOpt F w₁ w₂ lam₂ i - w₁ i) ^ 2 < F i * (ewcOpt F w₁ w₂ lam₁ i - w₁ i) ^ 2 ∧
      (ewcOpt F w₁ w₂ lam₁ i - w₂ i) ^ 2 < (ewcOpt F w₁ w₂ lam₂ i - w₂ i) ^ 2)

theorem logistic_max_margin_dominance {N d : ℕ} (hN : 0 < N)
    (z : Fin N → Fin d → ℝ) :
    (∀ w : Fin d → ℝ,
      Real.log (1 + Real.exp (-datasetMargin hN z w)) ≤ logisticLoss z w ∧
      logisticLoss z w ≤ (N : ℝ) * Real.log (1 + Real.exp (-datasetMargin hN z w))) ∧
    (∀ (uStar u : Fin d → ℝ) (R : ℝ),
      0 ≤ datasetMargin hN z u →
      datasetMargin hN z u < datasetMargin hN z uStar →
      Real.log (2 * (N : ℝ)) / (datasetMargin hN z uStar - datasetMargin hN z u) < R →
      logisticLoss z (fun j => R * uStar j) < logisticLoss z (fun j => R * u j))

theorem forgetting_ewc_margin_d12_witness :
    (let X₁ : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 0]]
      let X₂_orth : Matrix (Fin 1) (Fin 2) ℝ := ![![0, 1]]
      let X₂_corr : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
      (∀ α : Fin 1 → ℝ, taskForgettingSq X₁ 0 (0 + X₂_orthᵀ.mulVec α) = 0) ∧
      taskForgettingSq X₁ 0 (0 + X₂_corrᵀ.mulVec ![2]) = 4) ∧
    (let F : Fin 2 → ℝ := ![9, 1]
      let wstar := ewcOpt F 0 (fun _ => 1) 1
      wstar ⟨0, by norm_num⟩ = 1 / 10 ∧
      wstar ⟨1, by norm_num⟩ = 1 / 2 ∧
      F ⟨0, by norm_num⟩ * (wstar ⟨0, by norm_num⟩ - 0) ^ 2 = 9 / 100 ∧
      F ⟨1, by norm_num⟩ * (wstar ⟨1, by norm_num⟩ - 0) ^ 2 = 1 / 4) ∧
    (let z : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, -1]]
      let u1 : Fin 2 → ℝ := ![1, 0]
      let u2 : Fin 2 → ℝ := ![1 / 2, 0]
      logisticLoss z (fun j => 3 * u1 j) < logisticLoss z (fun j => 3 * u2 j))

```

### `D13` — D13 (`D01 × D04 × A01 × A04 × M13` | Deepens `D-2`, `D-3`, `D-4`): — `DPO` Optimal Gibbs Policy & `Z`-Cancellation, Softmax Temperature Limits & Bregman Three-Point Identity
*File*: `TheoryLab/NNSubRiemannian/D13DPOBregmanAndTemperature.lean` (336 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem dpo_optimal_policy_and_loss {K : ℕ} (hK : 0 < K)
    (piRef r : Fin K → ℝ) (hRef : ∀ i, 0 < piRef i) {β : ℝ} (hβ : 0 < β) :
    let Z := dpoZ piRef r β
    let piStar := dpoOptPolicy piRef r β
    (0 < Z ∧ (∀ i, 0 < piStar i) ∧ ∑ i : Fin K, piStar i = 1) ∧
    (rlhfObj piRef r β piStar = β * Real.log Z) ∧
    (∀ pi : Fin K → ℝ, (∀ i, 0 < pi i) → ∑ i : Fin K, pi i = 1 →
      rlhfObj piRef r β piStar - rlhfObj piRef r β pi =
        β * ∑ i : Fin K, pi i * Real.log (pi i / piStar i) ∧
      rlhfObj piRef r β pi ≤ rlhfObj piRef r β piStar ∧
      (rlhfObj piRef r β pi = rlhfObj piRef r β piStar → pi = piStar)) ∧
    ((∀ i, r i = β * Real.log (piStar i / piRef i) + β * Real.log Z) ∧
      (∀ w l, r w - r l = β * (Real.log (piStar w / piRef w) - Real.log (piStar l / piRef l))))

theorem softmax_temperature_bounds {K : ℕ} (hK : 0 < K) (z : Fin K → ℝ) :
    (∀ τ : ℝ, (∀ i, 0 < tempSoftmax z τ i) ∧ ∑ i : Fin K, tempSoftmax z τ i = 1) ∧
    (∀ τ : ℝ, 0 < τ → ∀ i j : Fin K, z i < z j ↔ tempSoftmax z τ i < tempSoftmax z τ j) ∧
    (∀ i j : Fin K, z j < z i →
      Tendsto (fun τ : ℝ => tempSoftmax z τ j / tempSoftmax z τ i) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i : Fin K, Tendsto (fun τ : ℝ => tempSoftmax z τ i) atTop (𝓝 (1 / (K : ℝ))))

theorem bregman_three_point_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (g : E → E) (x y z : E) :
    (bregmanDiv ψ g x y + bregmanDiv ψ g y z - bregmanDiv ψ g x z =
      inner ℝ (g z - g y) (x - y)) ∧
    (let ψq : E → ℝ := fun u => ‖u‖ ^ 2 / 2;
      bregmanDiv ψq id x y = ‖x - y‖ ^ 2 / 2 ∧
      ‖x - y‖ ^ 2 + ‖y - z‖ ^ 2 - ‖x - z‖ ^ 2 = 2 * inner ℝ (z - y) (x - y))

theorem dpo_temp_bregman_d13_witness :
    (let piRef : Fin 2 → ℝ := fun _ => 1 / 2
      let r : Fin 2 → ℝ := ![Real.log 3, 0]
      dpoZ piRef r 1 = 2 ∧
      dpoOptPolicy piRef r 1 ⟨0, by norm_num⟩ = 3 / 4 ∧
      dpoOptPolicy piRef r 1 ⟨1, by norm_num⟩ = 1 / 4 ∧
      rlhfObj piRef r 1 piRef < rlhfObj piRef r 1 (dpoOptPolicy piRef r 1)) ∧
    (let z : Fin 2 → ℝ := ![2, 0];
      tempSoftmax z 1 ⟨1, by norm_num⟩ / tempSoftmax z 1 ⟨0, by norm_num⟩ = Real.exp (-2) ∧
      tempSoftmax z 2 ⟨1, by norm_num⟩ / tempSoftmax z 2 ⟨0, by norm_num⟩ = Real.exp (-1)) ∧
    (bregmanDiv (fun u : ℝ => u ^ 2 / 2) id 3 1 = 2 ∧
      bregmanDiv (fun u : ℝ => u ^ 2 / 2) id 3 1 + bregmanDiv (fun u : ℝ => u ^ 2 / 2) id 1 0 -
        bregmanDiv (fun u : ℝ => u ^ 2 / 2) id 3 0 = -2)

```

### `D14` — D14 (`D01 × D04 × D06 × D11 × O14` | Deepens `D-1`, `D-3`, `D-4`, `D-5`): — Linear Cooldown Variance Law, Spectral-Bias Time Ratio & Model-Soup Diversity Gain
*File*: `TheoryLab/NNSubRiemannian/D14CooldownSpectralSoup.lean` (326 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem linear_cooldown_variance_law {η0 : ℝ} (hη0 : 0 < η0) {T : ℕ} (hT : 1 ≤ T) :
    let S1 := ∑ t ∈ Finset.range T, linCooldown η0 T t
    let S2 := ∑ t ∈ Finset.range T, linCooldown η0 T t ^ 2
    S1 = η0 * ((T : ℝ) + 1) / 2 ∧
    S2 = η0 ^ 2 * (((T : ℝ) + 1) * (2 * (T : ℝ) + 1)) / (6 * (T : ℝ)) ∧
    S2 / S1 ^ 2 = 2 * (2 * (T : ℝ) + 1) / (3 * (T : ℝ) * ((T : ℝ) + 1)) ∧
    S2 / S1 ^ 2 < 4 / (3 * (T : ℝ)) ∧
    (2 ≤ T → 1 / (T : ℝ) < S2 / S1 ^ 2) ∧
    linCooldown η0 T (T - 1) ^ 2 = η0 ^ 2 / (T : ℝ) ^ 2

theorem spectral_bias_time_ratio {r0 ε lamJ lamK : ℝ}
    (hε : 0 < ε) (hr : ε < r0) (hlamJ : 0 < lamJ) (hlam : lamJ < lamK) :
    let tK := Real.log (r0 / ε) / lamK
    let tJ := Real.log (r0 / ε) / lamJ
    (0 < tK ∧ tK < tJ) ∧
    (modeResidual r0 lamK tK = ε ∧ modeResidual r0 lamJ tJ = ε) ∧
    (∀ t : ℝ, tK < t → modeResidual r0 lamK t < ε) ∧
    (tJ / tK = lamK / lamJ ∧ 1 < lamK / lamJ) ∧
    (∀ t : ℝ, 0 < t → modeResidual r0 lamK t < modeResidual r0 lamJ t)

theorem model_soup_diversity_gain {E F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {M : ℕ} (A : E →ₗ[ℝ] F) (b : F) (p : Fin M → ℝ) (w : Fin M → E)
    (hp_nn : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin M, p m = 1) :
    let wBar : E := ∑ m : Fin M, p m • w m
    (∑ m : Fin M, p m * ‖A (w m) - b‖ ^ 2 - ‖A wBar - b‖ ^ 2 =
      ∑ m : Fin M, p m * ‖A (w m) - A wBar‖ ^ 2) ∧
    (‖A wBar - b‖ ^ 2 ≤ ∑ m : Fin M, p m * ‖A (w m) - b‖ ^ 2) ∧
    ((∃ m : Fin M, 0 < p m ∧ A (w m) ≠ A wBar) →
      ‖A wBar - b‖ ^ 2 < ∑ m : Fin M, p m * ‖A (w m) - b‖ ^ 2)

theorem cooldown_spectral_soup_d14_witness :
    (let S1 := ∑ t ∈ Finset.range 10, linCooldown 1 10 t
     let S2 := ∑ t ∈ Finset.range 10, linCooldown 1 10 t ^ 2
     S1 = 11 / 2 ∧ S2 = 77 / 20 ∧ S2 / S1 ^ 2 = 7 / 55 ∧
     1 / 10 < S2 / S1 ^ 2 ∧ S2 / S1 ^ 2 < 2 / 15 ∧
     linCooldown 1 10 9 ^ 2 = 1 / 100) ∧
    (let tK := Real.log (Real.exp 2 / 1) / 4
     let tJ := Real.log (Real.exp 2 / 1) / 1
     tK = 1 / 2 ∧ tJ = 2 ∧ tJ / tK = 4 ∧
     modeResidual (Real.exp 2) 4 tK = 1 ∧ modeResidual (Real.exp 2) 1 tJ = 1) ∧
    (let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
     let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
     let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0, e1]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let wBar := ∑ m : Fin 2, p m • w m
     ∑ m : Fin 2, p m * ‖w m‖ ^ 2 = 1 ∧ ‖wBar‖ ^ 2 = 1 / 2 ∧
     ‖wBar‖ ^ 2 < ∑ m : Fin 2, p m * ‖w m‖ ^ 2)

```

### `D15` — D15 (`D04 × D13 × A01 × A04 × M14 × M15` | Deepens `D-2`, `D-3`, `D-4`): — Discrete KL Data Processing Inequality, `InfoNCE` Contrastive Margin & Robbins–Monro Harmonic Schedule
*File*: `TheoryLab/NNSubRiemannian/D15KLDPIInfoNCEAndRobbinsMonro.lean` (542 lines | 5 theorems, 0 lemmas, 6 defs)

```lean
theorem log_sum_ineq {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i)
    (hA : 0 < ∑ i ∈ s, a i) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) ∧
    ((∃ i₀ ∈ s, 0 < a i₀ ∧ a i₀ / b i₀ ≠ (∑ i ∈ s, a i) / (∑ i ∈ s, b i)) →
      (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) <
        ∑ i ∈ s, a i * Real.log (a i / b i))

theorem kl_data_processing_ineq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : ι → κ → ℝ) (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hT_nn : ∀ i j, 0 ≤ T i j)
    (hT_row : ∀ i, ∑ j : κ, T i j = 1)
    (hTp : ∀ j, 0 < markovPush T p j)
    (hTq : ∀ j, 0 < markovPush T q j) :
    klDiv p p = 0 ∧
    (∑ i : ι, p i = ∑ i : ι, q i → 0 ≤ klDiv p q) ∧
    klDiv (markovPush T p) (markovPush T q) ≤ klDiv p q

theorem infonce_margin_and_mi_bound {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ)
    (s : Fin K → ℝ) (i₀ : Fin K) :
    (0 < infoNCEProb τ s i₀ ∧ infoNCEProb τ s i₀ ≤ 1 ∧ 0 ≤ infoNCELoss τ s i₀ ∧
      (2 ≤ K → 0 < infoNCELoss τ s i₀)) ∧
    (∀ c : ℝ, infoNCELoss τ (fun j => s j + c) i₀ = infoNCELoss τ s i₀) ∧
    ((∀ j : Fin K, s j = s i₀) →
      infoNCEProb τ s i₀ = 1 / (K : ℝ) ∧ infoNCELoss τ s i₀ = Real.log (K : ℝ)) ∧
    (∀ m : ℝ, (∀ j : Fin K, j ≠ i₀ → m ≤ s i₀ - s j) →
      infoNCELoss τ s i₀ ≤ Real.log (1 + ((K : ℝ) - 1) * Real.exp (-m / τ))) ∧
    Tendsto (fun x : ℝ => Real.log (1 + ((K : ℝ) - 1) * Real.exp (-x))) atTop (nhds 0) ∧
    (Real.log (K : ℝ) - infoNCELoss τ s i₀ = Real.log ((K : ℝ) * infoNCEProb τ s i₀) ∧
      Real.log (K : ℝ) - infoNCELoss τ s i₀ ≤ Real.log (K : ℝ) ∧
      (0 ≤ Real.log (K : ℝ) - infoNCELoss τ s i₀ ↔ 1 / (K : ℝ) ≤ infoNCEProb τ s i₀))

theorem robbins_monro_harmonic_bounds :
    (∀ m : ℕ, 1 + (m : ℝ) / 2 ≤ harmonicSum (2 ^ m)) ∧
    (∀ T : ℕ, 1 ≤ T → invSqSum T ≤ 2 - 1 / (T : ℝ) ∧ invSqSum T < 2) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ T : ℕ,
      ∑ k ∈ Finset.range T, γ ^ k = (1 - γ ^ T) / (1 - γ) ∧
      ∑ k ∈ Finset.range T, γ ^ k ≤ 1 / (1 - γ) ∧
      (0 < γ ∨ T = 0 → ∑ k ∈ Finset.range T, γ ^ k < 1 / (1 - γ)))

theorem kl_infonce_rm_d15_witness :
    (let T : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
     let p : Fin 2 → ℝ := ![4 / 5, 1 / 5]
     let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     markovPush T p 0 = 13 / 20 ∧ markovPush T p 1 = 7 / 20 ∧
     klDiv (markovPush T p) (markovPush T q) < klDiv p q) ∧
    (let s : Fin 4 → ℝ := ![Real.log 3, 0, 0, 0]
     infoNCEProb 1 s 0 = 1 / 2 ∧
     infoNCELoss 1 s 0 = Real.log 2 ∧
     Real.log (1 + ((4 : ℝ) - 1) * Real.exp (-Real.log 3 / 1)) = Real.log 2 ∧
     Real.log (4 : ℝ) - infoNCELoss 1 s 0 = Real.log 2) ∧
    (3 ≤ harmonicSum 16 ∧ invSqSum 16 ≤ 31 / 16 ∧ invSqSum 16 < 2)

```

### `D16` — D16 (`D04 × D13 × D15 × A01 × O17` | Deepens `D-1`, `D-3`, `D-4`, `D-5`): — Hilbert Strong-Convexity ⇒ `PL` Linear Rate & `κ log(1/ε)` Complexity, and Arbitrary-`K` `Hedge` `O(√T l
*File*: `TheoryLab/NNSubRiemannian/D16StrongConvPLAndHedge.lean` (347 lines | 3 theorems, 1 lemmas, 3 defs)

```lean
theorem hilbert_strong_convex_implies_pl_and_linear_rate :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (x y g : E) (fx fy μ : ℝ),
      0 < μ → fx + inner ℝ g (y - x) + (μ / 2) * ‖y - x‖ ^ 2 ≤ fy →
      2 * μ * (fx - fy) ≤ ‖g‖ ^ 2) ∧
    (∀ (fVal gNormSq : ℕ → ℝ) (fStar μ L : ℝ),
      0 < μ → μ ≤ L →
      fStar ≤ fVal 0 →
      (∀ t : ℕ, fVal (t + 1) ≤ fVal t - (1 / (2 * L)) * gNormSq t) →
      (∀ t : ℕ, 2 * μ * (fVal t - fStar) ≤ gNormSq t) →
      ∀ T : ℕ,
        fVal T - fStar ≤ (1 - μ / L) ^ T * (fVal 0 - fStar) ∧
        fVal T - fStar ≤ Real.exp (-(T : ℝ) / (L / μ)) * (fVal 0 - fStar) ∧
        (∀ ε : ℝ, 0 < ε → 0 < fVal 0 - fStar →
          (L / μ) * Real.log ((fVal 0 - fStar) / ε) ≤ (T : ℝ) →
          fVal T - fStar ≤ ε))

theorem hedge_online_regret_bound {K : ℕ} (hK : 1 ≤ K) (ℓ : ℕ → Fin K → ℝ)
    (hℓ0 : ∀ t i, 0 ≤ ℓ t i) (hℓ1 : ∀ t i, ℓ t i ≤ 1) :
    (∀ (η : ℝ) (T : ℕ) (iStar : Fin K), 0 < η →
      (∑ t ∈ Finset.range T, ∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) -
        (∑ t ∈ Finset.range T, ℓ t iStar) ≤
        Real.log (K : ℝ) / η + η * (T : ℝ) / 2) ∧
    (2 ≤ K → ∀ T : ℕ, 1 ≤ T → ∀ iStar : Fin K,
      let ηStar := Real.sqrt (2 * Real.log (K : ℝ) / (T : ℝ))
      (∑ t ∈ Finset.range T, ∑ i : Fin K, hedgeP ηStar ℓ t i * ℓ t i) -
        (∑ t ∈ Finset.range T, ℓ t iStar) ≤
        Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ)))

theorem sc_pl_hedge_d16_witness :
    ((∀ T : ℕ, (1 - (1 : ℝ) / 10) ^ T ≤ Real.exp (-(T : ℝ) / 10)) ∧
     (9 / 10 : ℝ) ^ 23 < 1 / 10) ∧
    (∀ (ℓ : ℕ → Fin 4 → ℝ), (∀ t i, 0 ≤ ℓ t i) → (∀ t i, ℓ t i ≤ 1) →
      ∀ iStar : Fin 4,
        (∑ t ∈ Finset.range 16, ∑ i : Fin 4, hedgeP (1 / 2) ℓ t i * ℓ t i) -
          (∑ t ∈ Finset.range 16, ℓ t iStar) ≤ 2 * Real.log 4 + 4 ∧
        (∑ t ∈ Finset.range 8, ∑ i : Fin 4, hedgeP (Real.sqrt (2 * Real.log 4 / 8)) ℓ t i * ℓ t i) -
          (∑ t ∈ Finset.range 8, ℓ t iStar) ≤ 4 * Real.sqrt (Real.log 4))

```

### `D17` — D17 (`D04 × D05 × D13 × D15 × A04 × O18` | Deepens `D-1`, `D-3`, `D-4`, `D-5`): — Strictly Proper Cross-Entropy Scoring Rule, `Bousquet–Elisseeff` Uniform Stability & `Θ(√T)` Inver
*File*: `TheoryLab/NNSubRiemannian/D17ProperStabilityAndSqrtLR.lean` (249 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem cross_entropy_strictly_proper {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : ι, p i = 1) (hsq : ∑ i : ι, q i = 1) :
    crossEnt p q - crossEnt p p = klDiv p q ∧
    crossEnt p p ≤ crossEnt p q ∧
    (crossEnt p q = crossEnt p p ↔ q = p)

theorem uniform_stability_and_contraction :
    (∀ {n : ℕ}, 1 ≤ n → ∀ (ℓRepl ℓEmp : Fin n → ℝ) (β : ℝ),
      (∀ i, |ℓRepl i - ℓEmp i| ≤ β) →
      |(1 / (n : ℝ)) * ∑ i : Fin n, (ℓRepl i - ℓEmp i)| ≤ β) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) (η μ : ℝ),
      ‖(x - (η * μ) • x) - (y - (η * μ) • y)‖ = |1 - η * μ| * ‖x - y‖ ∧
      (0 ≤ η * μ → η * μ ≤ 2 → ‖(x - (η * μ) • x) - (y - (η * μ) • y)‖ ≤ ‖x - y‖) ∧
      (0 < η * μ → η * μ < 2 → x ≠ y → ‖(x - (η * μ) • x) - (y - (η * μ) • y)‖ < ‖x - y‖))

theorem inv_sqrt_schedule_sandwich (T : ℕ) :
    Real.sqrt (T : ℝ) ≤ invSqrtSum T ∧
    invSqrtSum T ≤ 2 * Real.sqrt (T : ℝ) ∧
    (∀ ε : ℝ, 0 < ε →
      ∑ t ∈ Finset.range T, (1 : ℝ) / Real.sqrt (ε + cumEnergy (fun _ => (1 : ℝ)) (t + 1)) ≤
        2 * Real.sqrt (T : ℝ))

theorem proper_stab_sqrt_d17_witness :
    (let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     let q : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
     crossEnt p q - crossEnt p p = (1 / 4) * Real.log 2 ∧
     crossEnt p p < crossEnt p q) ∧
    (∀ ℓRepl ℓEmp : Fin 100 → ℝ, (∀ i, |ℓRepl i - ℓEmp i| ≤ 1 / 50) →
      |(1 / (100 : ℝ)) * ∑ i : Fin 100, (ℓRepl i - ℓEmp i)| ≤ 1 / 50) ∧
    (4 ≤ invSqrtSum 16 ∧ invSqrtSum 16 ≤ 8)

```

### `D18` — D18 (`D01 × D04 × D15 × D16 × D17 × O19 × M16 × M17` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — Strictly Proper `Brier` Scoring Rule & `Gini–TV–KL` Calibration Chain, and Hilb
*File*: `TheoryLab/NNSubRiemannian/D18BrierAndPolyakRuppert.lean` (297 lines | 3 theorems, 0 lemmas, 2 defs)

```lean
theorem brier_strictly_proper_and_kl_bound {K : ℕ} (hK : 1 ≤ K) (p q : Fin K → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i)
    (hsp : ∑ i : Fin K, p i = 1) (hsq : ∑ i : Fin K, q i = 1) :
    (brierLoss p q - brierLoss p p = ∑ i : Fin K, (p i - q i) ^ 2) ∧
    (brierLoss p p ≤ brierLoss p q ∧ (brierLoss p q = brierLoss p p ↔ q = p)) ∧
    (brierLoss p p = 1 - collProb p ∧ 0 ≤ brierLoss p p ∧ brierLoss p p ≤ 1 - 1 / (K : ℝ)) ∧
    (∑ i : Fin K, (p i - q i) ^ 2 ≤ 2 * tvDist p q ∧
      ∑ i : Fin K, (p i - q i) ^ 2 ≤ 4 * (tvDist p q) ^ 2) ∧
    ((∀ i, 0 < p i) → (∀ i, 0 < q i) → brierLoss p q - brierLoss p p ≤ 4 * klDiv p q)

theorem hilbert_polyak_ruppert_and_psgd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (xStar : E) {T : ℕ} (hT : 1 ≤ T) :
    ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t - xStar‖ ^ 2 =
      ‖avgIter x T - xStar‖ ^ 2 +
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t - avgIter x T‖ ^ 2) ∧
    (‖avgIter x T - xStar‖ ^ 2 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t - xStar‖ ^ 2) ∧
    (∀ (f : E → ℝ) (g : ℕ → E) {C D G : ℝ},
      0 < C → ‖xStar‖ ≤ C → 0 < D → 0 < G →
      let η := D / (G * Real.sqrt T)
      ‖x 0 - xStar‖ ≤ D →
      (∀ t < T, ‖g t‖ ≤ G) →
      (∀ t < T, x (t + 1) = gradClip C (x t - η • g t)) →
      f (avgIter x T) ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f (x t) →
      (∀ t < T, f (x t) - f xStar ≤ inner ℝ (g t) (x t - xStar)) →
      f (avgIter x T) - f xStar ≤ D * G / Real.sqrt T)

theorem brier_pr_d18_witness :
    (let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     let q : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
     brierLoss p p = 5 / 8 ∧ brierLoss p q = 2 / 3 ∧
     brierLoss p q - brierLoss p p = 1 / 24 ∧
     tvDist p q = 1 / 6 ∧
     (1 / 24 : ℝ) ≤ 4 * (tvDist p q) ^ 2) ∧
    (let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t =>
       if t = 0 then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 3]
       else (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 1]
     (1 / 2 : ℝ) * ∑ t ∈ Finset.range 2, ‖x t‖ ^ 2 = 10 ∧
     ‖avgIter x 2‖ ^ 2 = 8 ∧
     (1 / 2 : ℝ) * ∑ t ∈ Finset.range 2, ‖x t - avgIter x 2‖ ^ 2 = 2)

```

### `D19` — D19 (`D15 × D16 × D17 × D18 × M16 × M17 × M18` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — Joint Convexity of Discrete `KL`, `Jensen–Shannon` Divergence `[0, log 2]` & `TV` San
*File*: `TheoryLab/NNSubRiemannian/D19KLConvJSDAndMurphy.lean` (431 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem kl_jointly_convex {ι : Type*} [Fintype ι]
    (p₁ p₂ q₁ q₂ : ι → ℝ) {lam : ℝ}
    (hp₁ : ∀ i, 0 < p₁ i) (hp₂ : ∀ i, 0 < p₂ i)
    (hq₁ : ∀ i, 0 < q₁ i) (hq₂ : ∀ i, 0 < q₂ i)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    klDiv (fun i => lam * p₁ i + (1 - lam) * p₂ i)
          (fun i => lam * q₁ i + (1 - lam) * q₂ i) ≤
      lam * klDiv p₁ q₁ + (1 - lam) * klDiv p₂ q₂

theorem jsd_identity_and_bounds {K : ℕ} (hK : 1 ≤ K) (p q : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : Fin K, p i = 1) (hsq : ∑ i : Fin K, q i = 1) :
    jsd p q = shannonEnt (mixDist p q) - (shannonEnt p + shannonEnt q) / 2 ∧
    jsd p q = jsd q p ∧
    (0 ≤ jsd p q ∧ jsd p q ≤ Real.log 2) ∧
    (1 / 4 : ℝ) * (tvDist p q) ^ 2 ≤ jsd p q

theorem brier_murphy_decomp {N B : ℕ} (hN : 1 ≤ N)
    (bin : Fin N → Fin B) (y : Fin N → ℝ) (f : Fin B → ℝ)
    (hbin_y : ∀ i : Fin N, y i = 0 ∨ y i = 1) :
    let yBar : ℝ := (∑ i : Fin N, y i) / (N : ℝ)
    let REL : ℝ := (1 / (N : ℝ)) * ∑ b : Fin B, binCount bin b * (f b - binMean bin y b) ^ 2
    let RES : ℝ := (1 / (N : ℝ)) * ∑ b : Fin B, binCount bin b * (binMean bin y b - yBar) ^ 2
    let UNC : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, (y i - yBar) ^ 2
    (∀ y₀ f₀ : ℝ, brierLoss ![y₀, 1 - y₀] ![f₀, 1 - f₀] =
      2 * (f₀ - y₀) ^ 2 + 2 * y₀ * (1 - y₀)) ∧
    ((1 / (N : ℝ)) * ∑ i : Fin N, (f (bin i) - y i) ^ 2 = REL - RES + UNC) ∧
    (0 ≤ REL ∧ 0 ≤ RES ∧ UNC = yBar * (1 - yBar) ∧ 0 ≤ UNC ∧ UNC ≤ 1 / 4)

theorem kl_jsd_murphy_d19_witness :
    (let p₁ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     let p₂ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
     let q₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let q₂ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     klDiv (fun i => (1 / 2 : ℝ) * p₁ i + (1 - 1 / 2) * p₂ i)
           (fun i => (1 / 2 : ℝ) * q₁ i + (1 - 1 / 2) * q₂ i) ≤
       (1 / 2 : ℝ) * klDiv p₁ q₁ + (1 - 1 / 2) * klDiv p₂ q₂) ∧
    (let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     let q : Fin 2 → ℝ := ![3 / 4, 1 / 4]
     tvDist p q = 1 / 2 ∧ (1 / 16 : ℝ) ≤ jsd p q ∧ jsd p q ≤ Real.log 2) ∧
    (let bin : Fin 4 → Fin 2 := ![0, 0, 1, 1]
     let y : Fin 4 → ℝ := ![1, 0, 1, 1]
     let f : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     (1 / 4 : ℝ) * ∑ i : Fin 4, (f (bin i) - y i) ^ 2 = 3 / 16 ∧
     (1 / 4 : ℝ) * ∑ b : Fin 2, binCount bin b * (f b - binMean bin y b) ^ 2 = 1 / 16 ∧
     (1 / 4 : ℝ) * ∑ b : Fin 2, binCount bin b * (binMean bin y b - 3 / 4) ^ 2 = 1 / 16 ∧
     (1 / 4 : ℝ) * ∑ i : Fin 4, (y i - 3 / 4) ^ 2 = 3 / 16)

```

### `D20` — D20 (`D15 × D16 × D17 × D18 × D19 × M17 × M20 × O21` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **20th `D` Milestone**): — Shannon `Entropy Chain Rule` & Conditional Entropy, `J
*File*: `TheoryLab/NNSubRiemannian/D20ChainRuleJSDAndProxIter.lean` (317 lines | 4 theorems, 0 lemmas, 1 defs)

```lean
theorem entropy_chain_rule_and_cond {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Fin m × Fin n → ℝ) (hp : ∀ ij, 0 < p ij) (hsp : ∑ ij : Fin m × Fin n, p ij = 1) :
    finEnt p = finEnt (margX p) + condEnt p ∧
    klDiv p (prodDist p) = finEnt (margY p) - condEnt p ∧
    (0 ≤ condEnt p ∧ condEnt p ≤ finEnt (margY p)) ∧
    (condEnt p = finEnt (margY p) ↔ ∀ i j, p (i, j) = margX p i * margY p j)

theorem jsd_kl_upper_and_pinning {K : ℕ} (hK : 1 ≤ K) (p q : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : Fin K, p i = 1) (hsq : ∑ i : Fin K, q i = 1) :
    jsd p q ≤ (klDiv p q + klDiv q p) / 4 ∧
    (jsd p q = 0 ↔ p = q)

theorem hilbert_prox_iter_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E → E) (x : ℕ → E) (xStar : E) {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (hzero : T xStar = 0) (steps : ℕ)
    (hstep : ∀ t < steps, x (t + 1) + η • T (x (t + 1)) = x t)
    (hsm : ∀ u : E, μ * ‖u - xStar‖ ^ 2 ≤ inner ℝ (T u - T xStar) (u - xStar)) :
    ‖x steps - xStar‖ ≤ (1 / (1 + η * μ)) ^ steps * ‖x 0 - xStar‖ ∧
    ‖x steps - xStar‖ ≤
      Real.exp (-(steps : ℝ) * (η * μ / (1 + η * μ))) * ‖x 0 - xStar‖

theorem chain_jsd_prox_d20_witness :
    (let p_corr : Fin 2 × Fin 2 → ℝ := fun ij => if ij.1 = ij.2 then 3 / 8 else 1 / 8
     finEnt p_corr = finEnt (margX p_corr) + condEnt p_corr ∧
     condEnt p_corr < finEnt (margY p_corr)) ∧
    (let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     let q : Fin 2 → ℝ := ![3 / 4, 1 / 4]
     0 < jsd p q ∧ jsd p q ≤ (klDiv p q + klDiv q p) / 4) ∧
    (let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t =>
       if t = 0 then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![9, 18]
       else if t = 1 then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 6]
       else (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 2]
     ‖x 2‖ ≤ (1 / (1 + (1 : ℝ) * 2)) ^ 2 * ‖x 0‖ ∧
     ‖x 2‖ ^ 2 = (1 / 3 : ℝ) ^ 4 * ‖x 0‖ ^ 2)

```

### `D21` — D21 (`D15 × D18 × D19 × D20 × O20 × O21 × O22 × M20` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — `KL` Mirror-Descent Telescoping Regret (`log K / η`), Exact `Brier` Ensemble Di
*File*: `TheoryLab/NNSubRiemannian/D21KLMirrorBrierSoupAndDamped.lean` (303 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem kl_mirror_descent_regret {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η)
    (ℓ : ℕ → Fin K → ℝ) (p : ℕ → Fin K → ℝ) (u : Fin K → ℝ) (T : ℕ)
    (hp0_pos : ∀ i, 0 < p 0 i) (hsp0 : ∑ i : Fin K, p 0 i = 1)
    (hu_pos : ∀ i, 0 < u i) (hsu : ∑ i : Fin K, u i = 1)
    (hstep : ∀ t < T, p (t + 1) = klProxDist (p t) (ℓ t) η) :
    (∀ t < T, η * ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i =
      klDiv u (p t) - klDiv u (p (t + 1)) - klDiv (p (t + 1)) (p t)) ∧
    (∑ t ∈ Finset.range T, ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i ≤ klDiv u (p 0) / η) ∧
    ((p 0 = fun _ => 1 / (K : ℝ)) →
      ∑ t ∈ Finset.range T, ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i ≤ Real.log K / η)

theorem brier_ensemble_jensen_gain {M K : ℕ}
    (w : Fin M → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hsw : ∑ s : Fin M, w s = 1)
    (p : Fin K → ℝ) (hsp : ∑ i : Fin K, p i = 1)
    (q : Fin M → Fin K → ℝ) :
    let qBar : Fin K → ℝ := fun i => ∑ s : Fin M, w s * q s i
    ((∑ s : Fin M, w s * brierLoss p (q s)) - brierLoss p qBar =
      ∑ s : Fin M, w s * ∑ i : Fin K, (q s i - qBar i) ^ 2) ∧
    brierLoss p qBar ≤ ∑ s : Fin M, w s * brierLoss p (q s)

theorem damped_prox_linear_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E → E) (xStar x u : E) {lam η μ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hη : 0 < η) (hμ : 0 < μ)
    (hzero : T xStar = 0) (hu : u + η • T u = x)
    (hsm : μ * ‖u - xStar‖ ^ 2 ≤ inner ℝ (T u - T xStar) (u - xStar)) :
    let x' := (1 - lam) • x + lam • u
    let ρ := 1 - lam + lam / (1 + η * μ)
    ‖x' - xStar‖ ≤ ρ * ‖x - xStar‖ ∧ 0 < ρ ∧ ρ < 1

theorem mirror_brier_damped_d21_witness :
    (let p0 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ℓ : ℕ → Fin 2 → ℝ := fun _ => ![0, 1]
     let p : ℕ → Fin 2 → ℝ := fun t => if t = 0 then p0 else klProxDist p0 (ℓ 0) (Real.log 2)
     ∑ t ∈ Finset.range 1, ∑ i : Fin 2, (p (t + 1) i - p0 i) * ℓ t i ≤ 1) ∧
    (let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let q : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
     ∀ p : Fin 2 → ℝ, ∑ i : Fin 2, p i = 1 →
       (∑ s : Fin 2, w s * brierLoss p (q s)) -
         brierLoss p (fun i => ∑ s : Fin 2, w s * q s i) = 1 / 2) ∧
    (let ρ := 1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) / (1 + (1 : ℝ) * 2)
     ρ = 2 / 3 ∧ ρ < 1)

```

### `D22` — D22 (`D15 × D18 × D20 × D21 × O20 × O22 × O23 × A22 × M22` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — Perturbed `Boltzmann` `KL`-Drift Stability, `Mann`-Averaged `gradClip ∘ c
*File*: `TheoryLab/NNSubRiemannian/D22BoltzmannDriftMannAndMaxGap.lean` (279 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem perturbed_klprox_kl_drift {K : ℕ} (hK : 1 ≤ K) (q g g' : Fin K → ℝ) (η δ : ℝ)
    (hq : ∀ i, 0 < q i) (hη : 0 < η) (hdiff : ∀ i, |g i - g' i| ≤ δ) :
    let p := klProxDist q g η
    let p' := klProxDist q g' η
    0 ≤ klDiv p p' ∧ klDiv p p' ≤ 2 * η * δ

theorem mann_clip_center_iteration {d : ℕ} (hd : 1 ≤ d) {C lam : ℝ} (hC : 0 < C)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x => (1 - lam) • x + lam • gradClip C (centerVec x)
    (∀ x y : EuclideanSpace ℝ (Fin d), ‖T x - T y‖ ≤ ‖x - y‖) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin d), ‖xStar‖ ≤ C → vecMean xStar = 0 → T xStar = xStar) ∧
    (∀ x xStar : EuclideanSpace ℝ (Fin d), ‖xStar‖ ≤ C → vecMean xStar = 0 →
      ‖T x - xStar‖ ≤ ‖x - xStar‖) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), vecMean (T x) = (1 - lam) * vecMean x) ∧
    (∀ (t : ℕ) (x : EuclideanSpace ℝ (Fin d)), vecMean (T^[t] x) = (1 - lam) ^ t * vecMean x)

theorem boltzmann_entropy_and_max_gap {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℝ) (zMax : ℝ)
    {β : ℝ} (hβ : 0 < β) (hle : ∀ i : Fin K, z i ≤ zMax) (heq : ∃ i₀ : Fin K, z i₀ = zMax) :
    let pStar := smaxVec (fun i => β * z i)
    (0 ≤ finEnt pStar ∧ finEnt pStar ≤ Real.log K) ∧
    (0 ≤ zMax - ∑ i : Fin K, pStar i * z i ∧
      zMax - ∑ i : Fin K, pStar i * z i ≤ Real.log K / β)

theorem boltzmann_drift_mann_maxgap_d22_witness :
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let g : Fin 2 → ℝ := ![0, 0]
     let g' : Fin 2 → ℝ := ![2, 2]
     0 ≤ klDiv (klProxDist q g (1 / 2)) (klProxDist q g' (1 / 2)) ∧
     klDiv (klProxDist q g (1 / 2)) (klProxDist q g' (1 / 2)) ≤ 2) ∧
    (let e := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 3) := e ![1, 4, 7]
     let xStar : EuclideanSpace ℝ (Fin 3) := e ![-3, 0, 3]
     let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
       fun u => (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • gradClip 5 (centerVec u)
     vecMean x = 4 ∧ vecMean (T x) = 2 ∧ vecMean (T^[2] x) = 1 ∧
     ‖T x - xStar‖ ≤ ‖x - xStar‖) ∧
    (let z : Fin 4 → ℝ := ![1, 2, 3, 5]
     let pStar := smaxVec (fun i => (10 : ℝ) * z i)
     (0 ≤ finEnt pStar ∧ finEnt pStar ≤ Real.log 4) ∧
     (0 ≤ 5 - ∑ i : Fin 4, pStar i * z i ∧
       5 - ∑ i : Fin 4, pStar i * z i ≤ Real.log 4 / 10))

```

### `D23` — D23 (`D13 × D15 × D21 × D22 × A23 × O24 × M22 × M23` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — Exact Discrete `Hoeffding` Lemma (via `A23` Softmax Exponential Tilting), `n`-S
*File*: `TheoryLab/NNSubRiemannian/D23HoeffdingChernoffAndGibbs.lean` (522 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem discrete_hoeffding_lemma {K : ℕ} (hK : 1 ≤ K) (p v : Fin K → ℝ) (a b : ℝ)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hv : ∀ i : Fin K, a ≤ v i ∧ v i ≤ b) :
    (∀ t : ℝ, HasDerivAt (cgfVec p v) (∑ i : Fin K, tiltVec p v t i * v i) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s => ∑ i : Fin K, tiltVec p v s i * v i)
      (discVar (tiltVec p v t) v) t ∧ discVar (tiltVec p v t) v ≤ (b - a) ^ 2 / 4) ∧
    (∀ t : ℝ, cgfVec p v t - t * ∑ i : Fin K, p i * v i ≤ t ^ 2 * (b - a) ^ 2 / 8)

theorem hoeffding_chernoff_tail_and_iid_mgf {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    (p v : Fin K → ℝ) (a b ε : ℝ)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hab : a < b) (hv : ∀ i : Fin K, a ≤ v i ∧ v i ≤ b) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * v i
    (∑ i ∈ Finset.univ.filter (fun i : Fin K => μ + ε ≤ v i), p i ≤
      Real.exp (-2 * ε ^ 2 / (b - a) ^ 2)) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin K => ε ≤ |v i - μ|), p i ≤
      2 * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2)) ∧
    (∀ t : ℝ, ∑ x : Fin n → Fin K, (∏ j : Fin n, p (x j)) *
        Real.exp (t * ((∑ j : Fin n, v (x j)) / (n : ℝ) - μ)) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ)))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |(∑ j : Fin n, v (x j)) / (n : ℝ) - μ|),
        ∏ j : Fin n, p (x j) ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2))

theorem boltzmann_gibbs_free_energy_hoeffding {K : ℕ} (hK : 1 ≤ K) (q r : Fin K → ℝ)
    (a b β : ℝ) (hq : ∀ i, 0 < q i) (hsq : ∑ i : Fin K, q i = 1)
    (hr : ∀ i : Fin K, a ≤ r i ∧ r i ≤ b) (hβ : 0 < β) :
    0 ≤ cgfVec q r β / β - ∑ i : Fin K, q i * r i ∧
    cgfVec q r β / β - ∑ i : Fin K, q i * r i ≤ β * (b - a) ^ 2 / 8

theorem hoeffding_chernoff_gibbs_d23_witness :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let v : Fin 2 → ℝ := ![-1, 1]
    (cgfVec p v 1 = Real.log ((Real.exp 1 + Real.exp (-1)) / 2) ∧ cgfVec p v 1 ≤ 1 / 2) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => (1 / 2 : ℝ) ≤ |v i - 0|), p i ≤
      2 * Real.exp (-(1 / 8))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin 16 → Fin 2 =>
        (1 / 2 : ℝ) ≤ |(∑ j : Fin 16, v (x j)) / 16 - 0|), ∏ j : Fin 16, p (x j) ≤
      2 * Real.exp (-2)) ∧
    (0 ≤ cgfVec p v 1 ∧ cgfVec p v 1 ≤ 1 / 2)

```

### `D24` — D36 (`D-8` | Level-2 Frontier: Self-Supervised / Contrastive Learning & BYOL Anti-Collapse): — Hyperspherical InfoNCE Alignment-Uniformity, Simplex ETF Optimality, Dimensional-Coll
*File*: `TheoryLab/NNSubRiemannian/D24ContrastiveETFAndBYOL.lean` (718 lines | 5 theorems, 4 lemmas, 4 defs)

```lean
theorem infonce_alignment_uniformity_and_simplex_etf {K : ℕ} (hK : 2 ≤ K) {τ : ℝ} (hτ : 0 < τ) :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : Fin K → E),
      (∀ i, ‖u i‖ = 1) → (∀ i, ‖v i‖ = 1) →
      infoNCE u v τ =
        (1 / (2 * (K : ℝ) * τ)) * (∑ i : Fin K, ‖u i - v i‖ ^ 2) - 1 / τ +
        (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (∑ j : Fin K, Real.exp (⟪u j, v i⟫ / τ))) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (u : Fin K → E), (∀ i, ‖u i‖ = 1) →
      let lb := (K : ℝ) * ((K : ℝ) - 1) * Real.exp (-(1 / (((K : ℝ) - 1) * τ)))
      lb ≤ uniformity u τ ∧
      (uniformity u τ = lb ↔ ∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1))) ∧
      ((∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1))) →
        (∑ i : Fin K, u i = 0) ∧
        LinearIndependent ℝ (fun i : Fin (K - 1) => u ⟨i.val, by omega⟩)) ∧
      (Module.finrank ℝ E < K - 1 → lb < uniformity u τ)) ∧
    (∃ u : Fin K → EuclideanSpace ℝ (Fin K),
      (∀ i, ‖u i‖ = 1) ∧
      (∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1))) ∧
      uniformity u τ = (K : ℝ) * ((K : ℝ) - 1) * Real.exp (-(1 / (((K : ℝ) - 1) * τ))))

theorem symmetric_no_stopgrad_collapse {m d : ℕ}
    (W₁ W₂ : ℝ → Matrix (Fin m) (Fin d) ℝ) (SigmaM : Matrix (Fin d) (Fin d) ℝ)
    {σMin lam : ℝ}
    (hpsd : ∀ x : Fin d → ℝ, σMin * (∑ j : Fin d, x j ^ 2) ≤ ∑ j : Fin d, ∑ k : Fin d, x j * SigmaM j k * x k)
    (hW₁ : ∀ t i j, HasDerivAt (fun s => W₁ s i j) (-((W₁ t - W₂ t) * SigmaM) i j - lam * W₁ t i j) t)
    (hW₂ : ∀ t i j, HasDerivAt (fun s => W₂ s i j) (((W₁ t - W₂ t) * SigmaM) i j - lam * W₂ t i j) t) :
    (∀ t ≥ 0, frobSq (W₁ t - W₂ t) ≤ Real.exp (-2 * (2 * σMin + lam) * t) * frobSq (W₁ 0 - W₂ 0)) ∧
    (∀ t, W₁ = W₂ →
      frobSq (W₁ t) = Real.exp (-2 * lam * t) * frobSq (W₁ 0))

theorem byol_stopgrad_noether_and_anticollapse {m d : ℕ}
    (W : ℝ → Matrix (Fin m) (Fin d) ℝ) (P : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (SigmaM : Matrix (Fin d) (Fin d) ℝ) (hSigmaMsym : SigmaMᵀ = SigmaM)
    (hW : ∀ (t : ℝ) (i : Fin m) (j : Fin d),
      HasDerivAt (fun s => W s i j) (((((P t)ᵀ - (1 : Matrix (Fin m) (Fin m) ℝ)) * W t) * SigmaM) i j) t)
    (hP : ∀ (t : ℝ) (i j : Fin m),
      HasDerivAt (fun s => P s i j) ((((1 : Matrix (Fin m) (Fin m) ℝ) - P t) * (W t * SigmaM * (W t)ᵀ)) i j) t) :
    (∀ t, HasDerivAt (fun s => frobSq (W s))
      (2 * Matrix.trace (((P t)ᵀ - 1) * (W t * SigmaM * (W t)ᵀ))) t) ∧
    (∀ t, HasDerivAt (fun s => frobSq (W s) + 2 * Matrix.trace (P s)) 0 t) ∧
    (∀ t, frobSq (W t) + 2 * Matrix.trace (P t) = frobSq (W 0) + 2 * Matrix.trace (P 0)) ∧
    (∀ (t : ℝ) (lamP : ℝ) {r : ℕ} (B : Matrix (Fin d) (Fin r) ℝ),
      SigmaM = B * Bᵀ →
      (∀ x : Fin m → ℝ, (lamP - 1) * (∑ i : Fin m, x i ^ 2) ≤
        ∑ i : Fin m, ∑ j : Fin m, x i * (((P t)ᵀ - 1) i j) * x j) →
      2 * (lamP - 1) * Matrix.trace (W t * SigmaM * (W t)ᵀ) ≤
        2 * Matrix.trace (((P t)ᵀ - 1) * (W t * SigmaM * (W t)ᵀ)))

theorem byol_eigenmode_anticollapse (w p : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hw : ∀ t, HasDerivAt w ((p t - 1) * σ * w t) t)
    (hp : ∀ t, HasDerivAt p ((1 - p t) * σ * w t ^ 2) t) :
    (∀ t, p t + w t ^ 2 / 2 = p 0 + w 0 ^ 2 / 2) ∧
    (∀ t, HasDerivAt (fun s => w s ^ 2) (2 * (p t - 1) * σ * w t ^ 2) t) ∧
    (∀ t, 1 < p t → w t ≠ 0 → 0 < 2 * (p t - 1) * σ * w t ^ 2) ∧
    (∀ t, 1 < p 0 + w 0 ^ 2 / 2 → p t < 1 → 2 * (p 0 + w 0 ^ 2 / 2 - 1) < w t ^ 2)

theorem contrastive_etf_byol_d36_witness :
    let e2 : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]
    let uETF : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![e2 (1, 0), e2 (-1 / 2, Real.sqrt 3 / 2), e2 (-1 / 2, -(Real.sqrt 3 / 2))]
    let uCol : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![(WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1],
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![-1],
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]]
    let SigmaM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
    let P0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 2, 1 / 2]
    let W0 : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∀ i, ‖uETF i‖ = 1) ∧
    (∀ τ : ℝ, 0 < τ → uniformity uETF τ = 6 * Real.exp (-(1 / (2 * τ)))) ∧
    (∀ τ : ℝ, 0 < τ → 6 * Real.exp (-(1 / (2 * τ))) < uniformity uCol τ) ∧
    frobSq W0 + 2 * Matrix.trace P0 = 6 ∧
    2 * Matrix.trace ((P0ᵀ - 1) * (W0 * SigmaM * W0ᵀ)) = 3 / 2 ∧
    (2 * (P0 0 0 - 1) * SigmaM 0 0 * (W0 0 0) ^ 2 = 2) ∧
    (2 * (P0 1 1 - 1) * SigmaM 1 1 * (W0 1 1) ^ 2 = -(1 / 2))

```

### `D25` — D37 (`D-9` | Level-2 Frontier: Multi-Agent, Self-Play & Game-Theoretic Training Dynamics): — Bilinear Min-Max Games — Simultaneous-GDA Blowup, Continuous Hamiltonian Conservation, 
*File*: `TheoryLab/NNSubRiemannian/D25BilinearMinMaxAndExtragradient.lean` (869 lines | 8 theorems, 11 lemmas, 8 defs)

```lean
theorem simGDA_energy_blowup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (∀ z : (Fin m → ℝ) × (Fin n → ℝ),
      totalEnergy (simStep A η z) =
        totalEnergy z + η ^ 2 * (sqNorm (A *ᵥ z.2) + sqNorm (Aᵀ *ᵥ z.1))) ∧
    (0 < η → ∀ z : (Fin m → ℝ) × (Fin n → ℝ), (A *ᵥ z.2 ≠ 0 ∨ Aᵀ *ᵥ z.1 ≠ 0) →
      totalEnergy z < totalEnergy (simStep A η z)) ∧
    (∀ σ : ℝ,
      (∀ y, σ ^ 2 * sqNorm y ≤ sqNorm (A *ᵥ y)) →
      (∀ x, σ ^ 2 * sqNorm x ≤ sqNorm (Aᵀ *ᵥ x)) →
      ∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
        (1 + η ^ 2 * σ ^ 2) ^ t * totalEnergy z₀ ≤
          totalEnergy ((simStep A η)^[t] z₀)) ∧
    (0 < η → ∀ σ : ℝ, 0 < σ →
      (∀ y, σ ^ 2 * sqNorm y ≤ sqNorm (A *ᵥ y)) →
      (∀ x, σ ^ 2 * sqNorm x ≤ sqNorm (Aᵀ *ᵥ x)) →
      ∀ z₀ : (Fin m → ℝ) × (Fin n → ℝ), 0 < totalEnergy z₀ →
        Tendsto (fun t : ℕ => totalEnergy ((simStep A η)^[t] z₀)) atTop atTop)

theorem simGDA_orth_exact {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsOrthMatrix A)
    (η : ℝ) (z₀ : (Fin n → ℝ) × (Fin n → ℝ)) (t : ℕ) :
    totalEnergy ((simStep A η)^[t] z₀) = (1 + η ^ 2) ^ t * totalEnergy z₀

theorem continuousGDA_hamiltonian_and_nash {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ (x : ℝ → Fin m → ℝ) (y : ℝ → Fin n → ℝ),
      (∀ t i, HasDerivAt (fun s => x s i) (-(A *ᵥ y t) i) t) →
      (∀ t j, HasDerivAt (fun s => y s j) ((Aᵀ *ᵥ x t) j) t) →
      (∀ t, HasDerivAt (fun s => (1 / 2 : ℝ) * (sqNorm (x s) + sqNorm (y s))) 0 t) ∧
      (∀ t, totalEnergy (x t, y t) = totalEnergy (x 0, y 0)) ∧
      (0 < totalEnergy (x 0, y 0) →
        ¬ Tendsto (fun t : ℝ => totalEnergy (x t, y t)) atTop (nhds 0))) ∧
    (∀ (xs : Fin m → ℝ) (ys : Fin n → ℝ),
      ((∀ x y, bilinear A xs y ≤ bilinear A xs ys ∧ bilinear A xs ys ≤ bilinear A x ys) ↔
        (A *ᵥ ys = 0 ∧ Aᵀ *ᵥ xs = 0)) ∧
      (A *ᵥ ys = 0 ∧ Aᵀ *ᵥ xs = 0 → bilinear A xs ys = 0))

theorem altGDA_shadow_hamiltonian_conservation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (∀ z : (Fin m → ℝ) × (Fin n → ℝ), altHam A η (altStep A η z) = altHam A η z) ∧
    (∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
      altHam A η ((altStep A η)^[t] z₀) = altHam A η z₀) ∧
    (0 ≤ η → ∀ L : ℝ, 0 ≤ L → η * L < 2 →
      (∀ x y, |bilinear A x y| ≤ L * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y)) →
      ∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        (1 - η * L / 2) * totalEnergy z ≤ altHam A η z ∧
        altHam A η z ≤ (1 + η * L / 2) * totalEnergy z) ∧
    (0 ≤ η → ∀ L : ℝ, 0 ≤ L → η * L < 2 →
      (∀ x y, |bilinear A x y| ≤ L * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y)) →
      ∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
        (2 - η * L) / (2 + η * L) * totalEnergy z₀ ≤ totalEnergy ((altStep A η)^[t] z₀) ∧
        totalEnergy ((altStep A η)^[t] z₀) ≤ (2 + η * L) / (2 - η * L) * totalEnergy z₀)

theorem extragradient_exact_energy_and_phase_transition {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (∀ z : (Fin m → ℝ) × (Fin n → ℝ),
      totalEnergy (egStep A η z) =
        totalEnergy z
          - η ^ 2 * (sqNorm (Aᵀ *ᵥ z.1) + sqNorm (A *ᵥ z.2))
          + η ^ 4 * (sqNorm (A *ᵥ (Aᵀ *ᵥ z.1)) + sqNorm (Aᵀ *ᵥ (A *ᵥ z.2)))) ∧
    (∀ L : ℝ, 0 ≤ L →
      (∀ v, sqNorm (A *ᵥ v) ≤ L ^ 2 * sqNorm v) →
      (∀ u, sqNorm (Aᵀ *ᵥ u) ≤ L ^ 2 * sqNorm u) →
      ∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        totalEnergy (egStep A η z) ≤
          totalEnergy z - η ^ 2 * (1 - η ^ 2 * L ^ 2) *
            (sqNorm (Aᵀ *ᵥ z.1) + sqNorm (A *ᵥ z.2))) ∧
    (∀ L σ : ℝ, 0 < L → 0 ≤ σ → (0 < m ∨ 0 < n) → 0 < η → η < 1 / L →
      (∀ v, sqNorm (A *ᵥ v) ≤ L ^ 2 * sqNorm v) →
      (∀ u, sqNorm (Aᵀ *ᵥ u) ≤ L ^ 2 * sqNorm u) →
      (∀ v, σ ^ 2 * sqNorm v ≤ sqNorm (A *ᵥ v)) →
      (∀ u, σ ^ 2 * sqNorm u ≤ sqNorm (Aᵀ *ᵥ u)) →
      let ρ := 1 - η ^ 2 * (1 - η ^ 2 * L ^ 2) * σ ^ 2
      (∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        totalEnergy (egStep A η z) ≤ ρ * totalEnergy z ∧
        ρ ≤ 1 - η ^ 2 * σ ^ 2 + η ^ 4 * L ^ 4) ∧
      (∀ z₀ t, totalEnergy ((egStep A η)^[t] z₀) ≤ ρ ^ t * totalEnergy z₀) ∧
      (0 < σ → ∀ z₀, Tendsto (fun t : ℕ => totalEnergy ((egStep A η)^[t] z₀)) atTop (nhds 0))) ∧
    (∀ L : ℝ, 0 < L →
      η ^ 2 * (1 - η ^ 2 * L ^ 2) ≤ 1 / (4 * L ^ 2) ∧
      (η ^ 2 * (1 - η ^ 2 * L ^ 2) = 1 / (4 * L ^ 2) ↔ η ^ 2 = 1 / (2 * L ^ 2)))

theorem extragradient_orth_phase_transition {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsOrthMatrix A) (η : ℝ) (z₀ : (Fin n → ℝ) × (Fin n → ℝ)) :
    (∀ t : ℕ, totalEnergy ((egStep A η)^[t] z₀) = (1 - η ^ 2 + η ^ 4) ^ t * totalEnergy z₀) ∧
    (0 < η → η < 1 →
      Tendsto (fun t : ℕ => totalEnergy ((egStep A η)^[t] z₀)) atTop (nhds 0)) ∧
    ((egStep A 1)^[4] z₀ = z₀ ∧
      ∀ t : ℕ, totalEnergy ((egStep A 1)^[t] z₀) = totalEnergy z₀) ∧
    (1 < η → 0 < totalEnergy z₀ →
      Tendsto (fun t : ℕ => totalEnergy ((egStep A η)^[t] z₀)) atTop atTop)

theorem proximal_point_unconditional_contraction {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (x x' : Fin m → ℝ) (y y' : Fin n → ℝ)
    (hx : x' = x - η • (A *ᵥ y')) (hy : y' = y + η • (Aᵀ *ᵥ x')) :
    totalEnergy (x', y') + η ^ 2 * (sqNorm (A *ᵥ y') + sqNorm (Aᵀ *ᵥ x')) = totalEnergy (x, y) ∧
    (0 < η → (A *ᵥ y' ≠ 0 ∨ Aᵀ *ᵥ x' ≠ 0) → totalEnergy (x', y') < totalEnergy (x, y)) ∧
    (∀ σ : ℝ,
      (∀ v, σ ^ 2 * sqNorm v ≤ sqNorm (A *ᵥ v)) →
      (∀ u, σ ^ 2 * sqNorm u ≤ sqNorm (Aᵀ *ᵥ u)) →
      totalEnergy (x', y') ≤ (1 / (1 + η ^ 2 * σ ^ 2)) * totalEnergy (x, y))

theorem minmax_five_way_d37_witness :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let z0 : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 0], ![0, 0])
    let MP : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![-1, 1]]
    let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ((∀ t, totalEnergy ((simStep I2 (1 / 2))^[t] z0) = (5 / 4 : ℝ) ^ t) ∧
     2 < totalEnergy ((simStep I2 (1 / 2))^[4] z0)) ∧
    (∀ t : ℝ, totalEnergy (![Real.cos t, 0], ![Real.sin t, 0]) = 1) ∧
    (altStep I2 (1 / 2) z0 = (![1, 0], ![1 / 2, 0]) ∧
     totalEnergy (altStep I2 (1 / 2) z0) = 5 / 4 ∧
     ∀ t : ℕ, (3 / 5 : ℝ) ≤ totalEnergy ((altStep I2 (1 / 2))^[t] z0) ∧
              totalEnergy ((altStep I2 (1 / 2))^[t] z0) ≤ 5 / 3) ∧
    ((∀ t, totalEnergy ((egStep I2 (1 / 2))^[t] z0) = (13 / 16 : ℝ) ^ t) ∧
     totalEnergy ((egStep I2 (1 / 2))^[4] z0) < 1 / 2 ∧
     (egStep I2 1)^[4] z0 = z0 ∧
     (∀ t, totalEnergy ((egStep I2 2)^[t] z0) = (13 : ℝ) ^ t)) ∧
    ((![4 / 5, 0] : Fin 2 → ℝ) = z0.1 - (1 / 2 : ℝ) • (I2 *ᵥ ![2 / 5, 0]) ∧
     (![2 / 5, 0] : Fin 2 → ℝ) = z0.2 + (1 / 2 : ℝ) • (I2ᵀ *ᵥ ![4 / 5, 0]) ∧
     totalEnergy ((![4 / 5, 0] : Fin 2 → ℝ), (![2 / 5, 0] : Fin 2 → ℝ)) = 4 / 5) ∧
    (bilinear MP pStar pStar = 0 ∧
     (∀ p : Fin 2 → ℝ, p 0 + p 1 = 1 → bilinear MP p pStar = 0) ∧
     (∀ q : Fin 2 → ℝ, q 0 + q 1 = 1 → bilinear MP pStar q = 0) ∧
     (∀ p : Fin 2 → ℝ, p 0 + p 1 = 1 → p ≠ pStar →
       ∃ q : Fin 2 → ℝ, ((q 0 = 1 ∧ q 1 = 0) ∨ (q 0 = 0 ∧ q 1 = 1)) ∧
         bilinear MP p q = |p 0 - p 1| ∧ 0 < bilinear MP p q) ∧
     (∀ p : Fin 2 → ℝ, p 0 + p 1 = 1 →
       (∀ q : Fin 2 → ℝ, q 0 + q 1 = 1 → bilinear MP p q ≤ 0) → p = pStar) ∧
     totalEnergy (egStep MP (1 / 4) (![1, -1], ![0, 0])) = (13 / 16 : ℝ) * 2 ∧
     totalEnergy (egStep MP (1 / 2) (![1, -1], ![0, 0])) = 2 ∧
     totalEnergy (egStep MP 1 (![1, -1], ![0, 0])) = 13 * 2)

```

### `D26` — D38 (`D-6` | Level-2 Frontier: True Multi-Step Nonlinear Feature Learning & Circuit Formation): — 2-Layer Quadratic XOR Phase-Transition ODE, `k`-Sparse Parity Orthonormality, — 4-
*File*: `TheoryLab/NNSubRiemannian/D26NonlinearCircuitsXORParityAndFourier.lean` (829 lines | 5 theorems, 0 lemmas, 14 defs)

```lean
theorem quadratic_xor_loss_noether_and_escape :
    (∀ {m : ℕ} (a u v : Fin m → ℝ),
      xorPopLoss (quadNet a u v) =
        (1 / 2 : ℝ) * (quadBias a u v ^ 2 + (quadXorCoeff a u v - 1) ^ 2)) ∧
    (∀ {m : ℕ} (a u v : Fin m → ℝ) (j : Fin m),
      let c0 := quadBias a u v
      let c2 := quadXorCoeff a u v
      HasDerivAt (fun s => xorPopLoss (quadNet (Function.update a j s) u v))
        (c0 * ((u j) ^ 2 + (v j) ^ 2) + 2 * (c2 - 1) * u j * v j) (a j) ∧
      HasDerivAt (fun s => xorPopLoss (quadNet a (Function.update u j s) v))
        (2 * a j * (c0 * u j + (c2 - 1) * v j)) (u j) ∧
      HasDerivAt (fun s => xorPopLoss (quadNet a u (Function.update v j s)))
        (2 * a j * (c0 * v j + (c2 - 1) * u j)) (v j)) ∧
    (∀ {m : ℕ} (a u v : ℝ → Fin m → ℝ) (j : Fin m),
      (∀ t,
        let c0 := quadBias (a t) (u t) (v t)
        let c2 := quadXorCoeff (a t) (u t) (v t)
        HasDerivAt (fun s => a s j) (-(c0 * ((u t j) ^ 2 + (v t j) ^ 2) + 2 * (c2 - 1) * u t j * v t j)) t ∧
        HasDerivAt (fun s => u s j) (-(2 * a t j * (c0 * u t j + (c2 - 1) * v t j))) t ∧
        HasDerivAt (fun s => v s j) (-(2 * a t j * (c0 * v t j + (c2 - 1) * u t j))) t) →
      (∀ t, 2 * (a t j) ^ 2 - ((u t j) ^ 2 + (v t j) ^ 2) =
        2 * (a 0 j) ^ 2 - ((u 0 j) ^ 2 + (v 0 j) ^ 2)) ∧
      ((∀ t, quadBias (a t) (u t) (v t) = 0) →
        ∀ t, (u t j) ^ 2 - (v t j) ^ 2 = (u 0 j) ^ 2 - (v 0 j) ^ 2)) ∧
    (∀ α r : ℝ,
      let a := symXorA α
      let u := symXorU r
      let v := symXorV r
      let g := 4 * α * r ^ 2 - 1
      quadBias a u v = 0 ∧
      quadXorCoeff a u v = 4 * α * r ^ 2 ∧
      xorPopLoss (quadNet a u v) = (1 / 2 : ℝ) * g ^ 2 ∧
      let ga : Fin 2 → ℝ := fun j =>
        quadBias a u v * ((u j) ^ 2 + (v j) ^ 2) + 2 * (quadXorCoeff a u v - 1) * u j * v j
      let gu : Fin 2 → ℝ := fun j =>
        2 * a j * (quadBias a u v * u j + (quadXorCoeff a u v - 1) * v j)
      let gv : Fin 2 → ℝ := fun j =>
        2 * a j * (quadBias a u v * v j + (quadXorCoeff a u v - 1) * u j)
      ga 1 = -ga 0 ∧ gu 0 = gv 0 ∧ gu 1 = gu 0 ∧ gv 1 = -gu 0) ∧
    (∀ (r : ℝ → ℝ) (r0 T : ℝ),
      0 < r0 → r0 ≤ 1 / 2 → 0 ≤ T → r 0 = r0 → r T = 1 / 2 →
      (∀ t ∈ Set.Icc 0 T, 0 < r t ∧ r t ≤ 1 / 2 ∧
        HasDerivAt r (2 * (r t) ^ 2 * (1 - 4 * (r t) ^ 3)) t) →
      1 / (2 * r0) - 1 ≤ T ∧ T ≤ 1 / r0 - 2) ∧
    (∀ (s : ℝ → ℝ) (r0 T : ℝ),
      0 < r0 → r0 ≤ 1 / 2 → 0 ≤ T → s 0 = r0 → s T = 1 / 2 →
      (∀ t ∈ Set.Icc 0 T, 0 < s t ∧ s t ≤ 1 / 2 ∧
        HasDerivAt s (2 * s t * (1 - s t)) t) →
      (1 / 2 : ℝ) * Real.log (1 / (2 * r0)) ≤ T ∧ T ≤ Real.log (1 / (2 * r0))) ∧
    (∀ (r : ℝ → ℝ) (T t : ℝ),
      T ≤ t → 4 * (r T) ^ 3 = 1 / 2 →
      (∀ τ ∈ Set.Icc T t, 1 / 2 ≤ r τ ∧ 4 * (r τ) ^ 3 ≤ 1 ∧
        HasDerivAt r (2 * (r τ) ^ 2 * (1 - 4 * (r τ) ^ 3)) τ) →
      1 - 4 * (r t) ^ 3 ≤ (1 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * (t - T)))

theorem k_sparse_parity_orthonormality_and_blindness {d : ℕ} :
    (∀ (S T : Finset (Fin d)) (x : Fin d → Bool),
      parityChar S x * parityChar T x = parityChar (symmDiffSet S T) x) ∧
    (∀ S T : Finset (Fin d),
      ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, parityChar S x * parityChar T x =
        if S = T then 1 else 0) ∧
    (∀ (S : Finset (Fin d)) (F : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ),
      S ∉ F →
      let g := fun x => ∑ T ∈ F, c T * parityChar T x
      ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x - parityChar S x) ^ 2 =
        ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x) ^ 2 + 1 ∧
      1 ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x - parityChar S x) ^ 2) ∧
    (∀ k : ℕ, (Finset.powersetCard k (Finset.univ : Finset (Fin d))).card = Nat.choose d k)

theorem relu_xor_four_neuron_exact_circuit :
    (∀ x₁ x₂ : ℝ, (x₁ = 1 ∨ x₁ = -1) → (x₂ = 1 ∨ x₂ = -1) → reluXor x₁ x₂ = x₁ * x₂) ∧
    (∀ w₀ w₁ w₂ : ℝ,
      xorPopLoss (fun x₁ x₂ => w₀ + w₁ * x₁ + w₂ * x₂) =
        (1 / 2 : ℝ) * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 + 1) ∧
      (1 / 2 : ℝ) ≤ xorPopLoss (fun x₁ x₂ => w₀ + w₁ * x₁ + w₂ * x₂))

theorem zp_modular_addition_fourier_circuit {p : ℕ} (hp : 3 ≤ p) :
    (∀ a b c : Fin p,
      ∑ k : Fin p, Real.cos (2 * Real.pi * (k.val : ℝ) * ((a.val : ℝ) + b.val - c.val) / p) =
        if (a.val + b.val) % p = c.val then (p : ℝ) else 0) ∧
    (∀ α β : ℝ,
      ∑ r : Fin 3,
        (Real.cos (α + 2 * Real.pi * (r.val : ℝ) / 3) +
         Real.cos (β - 2 * Real.pi * (r.val : ℝ) / 3)) ^ 2 =
        3 + 3 * Real.cos (α + β)) ∧
    (∀ a b c : Fin p,
      fourierQuadModAdd p a b c =
        (if (a.val + b.val) % p = c.val then (p : ℝ) else 0) - 1) ∧
    3 * (p - 1) < p * p

theorem nonlinear_circuits_d38_witness :
    (1 / (2 * (1 / 100 : ℝ)) - 1 = 49 ∧
     1 / (1 / 100 : ℝ) - 2 = 98 ∧
     Real.log (1 / (2 * (1 / 100 : ℝ))) < 4) ∧
    ((∀ w₀ w₁ w₂ : ℝ, (1 / 2 : ℝ) ≤ xorPopLoss (fun x₁ x₂ => w₀ + w₁ * x₁ + w₂ * x₂)) ∧
     reluXor 1 1 = 1 ∧ reluXor 1 (-1) = -1 ∧ reluXor (-1) 1 = -1 ∧ reluXor (-1) (-1) = 1) ∧
    (Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))).card = 6 ∧
    (3 * (5 - 1) = 12 ∧ 12 < 5 * 5 ∧
     fourierQuadModAdd 5 ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨1, by omega⟩ = 4 ∧
     fourierQuadModAdd 5 ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩ = -1)

```

### `D27` — D39 (`D-7` | Level-2 Frontier: Distribution Shift, OOD Generalization, Calibration & Spurious Shortcuts): — Spurious-Shortcut ERM vs. Group-DRO Minimax Optimality, Covariate/Label-
*File*: `TheoryLab/NNSubRiemannian/D27DistributionShiftDROAndCalibration.lean` (762 lines | 5 theorems, 0 lemmas, 7 defs)

```lean
theorem spurious_shortcut_erm_vs_invariant (mc ms vc vs ρ : ℝ)
    (hmc : 0 < mc) (hms : 0 < ms) (hvc : 0 ≤ vc) (hvs : 0 < vs) (hρ : |ρ| < 1) :
    let det : ℝ := spurDet mc ms vc vs ρ
    let wcERM : ℝ := mc * (ms ^ 2 * (1 - ρ ^ 2) + vs) / det
    let wsERM : ℝ := ρ * ms * vc / det
    let wcInv : ℝ := mc / (mc ^ 2 + vc)
    0 < det ∧
    (∀ wc ws : ℝ, trainRisk mc ms vc vs ρ wcERM wsERM ≤ trainRisk mc ms vc vs ρ wc ws ∧
      (trainRisk mc ms vc vs ρ wcERM wsERM = trainRisk mc ms vc vs ρ wc ws ↔
        wc = wcERM ∧ ws = wsERM)) ∧
    (wsERM = 0 ↔ ρ = 0 ∨ vc = 0) ∧
    (0 < ρ → 0 < vc → 0 < wsERM) ∧
    (0 < wcERM ∧ |wsERM / wcERM| = |ρ| * (ms / mc) * vc / (ms ^ 2 * (1 - ρ ^ 2) + vs)) ∧
    (HasDerivAt (fun t : ℝ => trainRisk mc ms vc vs ρ t 0) (-mc) 0 ∧
     HasDerivAt (fun t : ℝ => trainRisk mc ms vc vs ρ 0 t) (-(ρ * ms)) 0 ∧
     (|-(ρ * ms)| > |-mc| ↔ |ρ| * ms > mc)) ∧
    (∀ wc ws : ℝ, grpRisk mc ms vc vs (-1) wc ws - grpRisk mc ms vc vs 1 wc ws =
      2 * ws * ms * (1 - wc * mc)) ∧
    (1 - wcERM * mc = vc * (ms ^ 2 + vs) / det) ∧
    (0 < ρ → 0 < vc → grpRisk mc ms vc vs 1 wcERM wsERM < grpRisk mc ms vc vs (-1) wcERM wsERM) ∧
    (grpRisk mc ms vc vs 1 wcInv 0 = vc / (2 * (mc ^ 2 + vc)) ∧
     grpRisk mc ms vc vs (-1) wcInv 0 = vc / (2 * (mc ^ 2 + vc))) ∧
    (∀ wc ws : ℝ,
      grpRisk mc ms vc vs 1 wcInv 0 ≤
        max (grpRisk mc ms vc vs 1 wc ws) (grpRisk mc ms vc vs (-1) wc ws) ∧
      (grpRisk mc ms vc vs 1 wcInv 0 =
        max (grpRisk mc ms vc vs 1 wc ws) (grpRisk mc ms vc vs (-1) wc ws) ↔
          wc = wcInv ∧ ws = 0)) ∧
    (ρ ≠ 0 → 0 < vc →
      max (grpRisk mc ms vc vs 1 wcInv 0) (grpRisk mc ms vc vs (-1) wcInv 0) <
        max (grpRisk mc ms vc vs 1 wcERM wsERM) (grpRisk mc ms vc vs (-1) wcERM wsERM))

theorem group_dro_simplex_duality_and_worst_group {G : ℕ} (r : Fin (G + 1) → ℝ)
    (τ : ℝ) (hτ : 0 < τ) :
    let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty r
    let Z : ℝ := ∑ g : Fin (G + 1), Real.exp (r g / τ)
    let qτ : Fin (G + 1) → ℝ := fun g => Real.exp (r g / τ) / Z
    (∀ q : Fin (G + 1) → ℝ, (∀ g, 0 ≤ q g) → ∑ g, q g = 1 →
      ∑ g, q g * r g ≤ rMax) ∧
    (∃ q : Fin (G + 1) → ℝ, (∀ g, 0 ≤ q g) ∧ ∑ g, q g = 1 ∧
      ∑ g, q g * r g = rMax) ∧
    (∀ g, 0 < qτ g) ∧
    (∑ g, qτ g = 1) ∧
    (∀ q : Fin (G + 1) → ℝ, (∀ g, 0 ≤ q g) → ∑ g, q g = 1 →
      softDROObj r τ q = τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) - τ * klFin q qτ ∧
      softDROObj r τ q ≤ softDROObj r τ qτ ∧
      (softDROObj r τ q = softDROObj r τ qτ ↔ q = qτ)) ∧
    (rMax - τ * Real.log ((G + 1 : ℕ) : ℝ) ≤ τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) ∧
     τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) ≤ rMax)

theorem covariate_vs_label_shift_invariance_and_bbse
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : X → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 ≤ q x)
    (cond : X → Y → ℝ) (loss : ℝ → Y → ℝ)
    : (∀ f : X → ℝ,
        ∑ x : X, p x * ((q x / p x) * ∑ y : Y, cond x y * loss (f x) y) =
          ∑ x : X, q x * ∑ y : Y, cond x y * loss (f x) y) ∧
      (∀ fStar f : X → ℝ,
        (∀ x a, ∑ y : Y, cond x y * loss (fStar x) y ≤ ∑ y : Y, cond x y * loss a y) →
        (∑ x : X, p x * ∑ y : Y, cond x y * loss (fStar x) y ≤
          ∑ x : X, p x * ∑ y : Y, cond x y * loss (f x) y) ∧
        (∑ x : X, q x * ∑ y : Y, cond x y * loss (fStar x) y ≤
          ∑ x : X, q x * ∑ y : Y, cond x y * loss (f x) y)) ∧
      (∀ lik1 lik0 πp πq : ℝ, 0 < lik1 → 0 < lik0 → 0 < πp → πp < 1 → 0 < πq → πq < 1 →
        let post := fun π : ℝ => π * lik1 / (π * lik1 + (1 - π) * lik0)
        Real.log (post πq / (1 - post πq)) =
          Real.log (post πp / (1 - post πp)) +
          Real.log ((πq * (1 - πp)) / ((1 - πq) * πp))) ∧
      (∀ {k : ℕ} (C Cinv : Matrix (Fin k) (Fin k) ℝ) (πq : Fin k → ℝ),
        Cinv * C = 1 → Cinv.mulVec (C.mulVec πq) = πq)

theorem proper_scoring_calibration_brier_and_logloss
    : (∀ η p : ℝ,
        (η * (p - 1) ^ 2 + (1 - η) * p ^ 2) - (η * (η - 1) ^ 2 + (1 - η) * η ^ 2) =
          (p - η) ^ 2 ∧
        0 ≤ (p - η) ^ 2 ∧ ((p - η) ^ 2 = 0 ↔ p = η)) ∧
      (∀ η p : ℝ, 0 ≤ η → η ≤ 1 → 0 < p → p < 1 →
        let reg := (-η * Real.log p - (1 - η) * Real.log (1 - p)) -
                   (-η * Real.log η - (1 - η) * Real.log (1 - η))
        reg = klFin ![η, 1 - η] ![p, 1 - p] ∧ 0 ≤ reg ∧ (reg = 0 ↔ p = η)) ∧
      (∀ {Ω : Type*} [Fintype Ω] {K : ℕ}
        (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hsw : ∑ ω, w ω = 1)
        (y f : Ω → ℝ) (hy : ∀ ω, y ω = 0 ∨ y ω = 1)
        (bin : Ω → Fin K) (hconst : ∀ ω, f ω = binAvg w bin f (bin ω)),
        let bk := binMass w bin
        let pk := binAvg w bin f
        let yk := binAvg w bin y
        let ybar := ∑ ω, w ω * y ω
        let REL := ∑ k : Fin K, bk k * (pk k - yk k) ^ 2
        let RES := ∑ k : Fin K, bk k * (yk k - ybar) ^ 2
        let UNC := ybar * (1 - ybar)
        let ECE := ∑ k : Fin K, bk k * |pk k - yk k|
        ∑ ω : Ω, w ω * (f ω - y ω) ^ 2 = REL - RES + UNC ∧
        0 ≤ REL ∧ 0 ≤ RES ∧ 0 ≤ UNC ∧
        (REL = 0 ↔ ∀ k : Fin K, 0 < bk k → pk k = yk k) ∧
        ECE ≤ Real.sqrt REL)

theorem shift_dro_calibration_d39_witness :
    (spurDet 1 1 1 (1 / 4) (4 / 5) = 93 / 50 ∧
     grpRisk 1 1 1 (1 / 4) 1 (61 / 186) (40 / 93) = 3673 / 34596 ∧
     grpRisk 1 1 1 (1 / 4) (-1) (61 / 186) (40 / 93) = 7891 / 11532 ∧
     grpRisk 1 1 1 (1 / 4) 1 (1 / 2) 0 = 1 / 4 ∧
     grpRisk 1 1 1 (1 / 4) 1 (1 / 2) 0 <
       max (grpRisk 1 1 1 (1 / 4) 1 (61 / 186) (40 / 93))
           (grpRisk 1 1 1 (1 / 4) (-1) (61 / 186) (40 / 93))) ∧
    (let r : Fin 3 → ℝ := ![1, 3, 2]
     let Z : ℝ := ∑ g : Fin 3, Real.exp (r g / 1)
     3 - Real.log 3 ≤ Real.log (Z / 3) ∧ Real.log (Z / 3) ≤ 3) ∧
    (let C : Matrix (Fin 2) (Fin 2) ℝ := ![![4 / 5, 1 / 5], ![1 / 5, 4 / 5]]
     let Cinv : Matrix (Fin 2) (Fin 2) ℝ := ![![4 / 3, -1 / 3], ![-1 / 3, 4 / 3]]
     Cinv * C = 1 ∧ C.mulVec ![3 / 4, 1 / 4] = ![13 / 20, 7 / 20] ∧
     Cinv.mulVec ![13 / 20, 7 / 20] = ![3 / 4, 1 / 4] ∧
     (((1 / 4 : ℝ) * (1 / 4 - 0) ^ 2 + (3 / 4 : ℝ) * (1 / 4 - 1) ^ 2) -
      ((1 / 4 : ℝ) * (3 / 4 - 0) ^ 2 + (3 / 4 : ℝ) * (3 / 4 - 1) ^ 2)) = 1 / 4) ∧
    (let w : Fin 4 → ℝ := ![1 / 8, 3 / 8, 3 / 8, 1 / 8]
     let y : Fin 4 → ℝ := ![1, 0, 1, 0]
     ∑ ω : Fin 4, w ω * (![1 / 4, 1 / 4, 3 / 4, 3 / 4] ω - y ω) ^ 2 = 3 / 16 ∧
     ∑ ω : Fin 4, w ω * (![0, 0, 1, 1] ω - y ω) ^ 2 = 1 / 4 ∧
     ∑ ω : Fin 4, w ω * (![1 / 2, 1 / 2, 1 / 2, 1 / 2] ω - y ω) ^ 2 = 1 / 4)

```

### `D28` — D40 (`D-9` | Level-2 Deepening toward `SOLID`: Multi-Agent & Game-Theoretic Training Dynamics): — Exact Potential Games, Hedge/MWU Hoeffding Regret & Zero-Sum Minimax Convergence, 
*File*: `TheoryLab/NNSubRiemannian/D28PotentialHedgeReplicatorAndOMWU.lean` (1822 lines | 6 theorems, 13 lemmas, 23 defs)

```lean
theorem potential_game_lyapunov_and_pure_nash :
    (∀ {M : ℕ} {S : Fin M → Type}
      (u : (i : Fin M) → (∀ j, S j) → ℝ) (Φ : (∀ j, S j) → ℝ),
      IsExactPotential u Φ →
      (∀ i s s', u i s < u i (Function.update s i s') → Φ s < Φ (Function.update s i s')) ∧
      (∀ i s s' δ, δ ≤ u i (Function.update s i s') - u i s →
        δ ≤ Φ (Function.update s i s') - Φ s)) ∧
    (∀ {M : ℕ} {S : Fin M → Type} [∀ i, Fintype (S i)]
      (Φ : (∀ j, S j) → ℝ) (seq : ℕ → ∀ j, S j) (K : ℕ) (Φmin Φmax δ : ℝ),
      0 < δ → (∀ s, Φmin ≤ Φ s ∧ Φ s ≤ Φmax) →
      (∀ k < K, δ ≤ Φ (seq (k + 1)) - Φ (seq k)) →
      (K : ℝ) ≤ (Φmax - Φmin) / δ ∧ K ≤ Nat.floor ((Φmax - Φmin) / δ)) ∧
    (∀ {M : ℕ} {S : Fin M → Type} [∀ i, Fintype (S i)]
      (Φ : (∀ j, S j) → ℝ) (seq : ℕ → ∀ j, S j) (K : ℕ),
      (∀ k < K, Φ (seq k) < Φ (seq (k + 1))) →
      K < Fintype.card (∀ j, S j)) ∧
    (∀ {M : ℕ} {S : Fin M → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
      (u : (i : Fin M) → (∀ j, S j) → ℝ) (Φ : (∀ j, S j) → ℝ),
      IsExactPotential u Φ → ∃ s, IsPureNash u s) ∧
    ((∀ s, ¬ IsPureNash matchingPenniesU s) ∧
      ¬ ∃ Φ, IsExactPotential matchingPenniesU Φ)

theorem hedge_hoeffding_kl_regret_and_minimax :
    (∀ {n : ℕ} {p u : Fin n → ℝ} (hp : IsPosSimplex p) (hu : IsSimplex u)
      (ℓ : Fin n → ℝ) (η : ℝ),
      η * (∑ i, p i * ℓ i - ∑ i, u i * ℓ i) =
        klDiv u p - klDiv u (mwuStep p ℓ η) + (Real.log (mwuZ p ℓ η) + η * ∑ i, p i * ℓ i)) ∧
    (∀ {n : ℕ} (hn : 0 < n) (ℓ : ℕ → Fin n → ℝ) (η : ℝ) (T : ℕ) {u : Fin n → ℝ},
      0 < η → IsSimplex u → (∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
      hedgeRegret ℓ η T u ≤ Real.log (n : ℝ) / η + η * (T : ℝ) / 8) ∧
    (∀ {n : ℕ} (hn : 2 ≤ n) (T : ℕ) (hT : 1 ≤ T) (ℓ : ℕ → Fin n → ℝ) {u : Fin n → ℝ},
      IsSimplex u → (∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
      let ηStar := Real.sqrt (8 * Real.log (n : ℝ) / (T : ℝ))
      hedgeRegret ℓ ηStar T u ≤ Real.sqrt ((T : ℝ) * Real.log (n : ℝ) / 2)) ∧
    (∀ n : ℕ, Tendsto (fun T : ℕ => Real.sqrt (Real.log (n : ℝ) / (2 * (T : ℝ)))) atTop (nhds 0)) ∧
    (∀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
      (pSeq : ℕ → Fin m → ℝ) (qSeq : ℕ → Fin n → ℝ) (T : ℕ) (εm εn : ℝ),
      1 ≤ T →
      (∀ p, IsSimplex p →
        (∑ t ∈ Finset.range T, bilinearVal A (pSeq t) (qSeq t)) -
        (∑ t ∈ Finset.range T, bilinearVal A p (qSeq t)) ≤ εm) →
      (∀ q, IsSimplex q →
        (∑ t ∈ Finset.range T, bilinearVal A (pSeq t) q) -
        (∑ t ∈ Finset.range T, bilinearVal A (pSeq t) (qSeq t)) ≤ εn) →
      let pBar : Fin m → ℝ := fun i => (∑ t ∈ Finset.range T, pSeq t i) / (T : ℝ)
      let qBar : Fin n → ℝ := fun j => (∑ t ∈ Finset.range T, qSeq t j) / (T : ℝ)
      ∀ p q, IsSimplex p → IsSimplex q →
        bilinearVal A pBar q - bilinearVal A p qBar ≤ (εm + εn) / (T : ℝ))

theorem finite_pinsker {n : ℕ} {a b : Fin n → ℝ} (ha : IsSimplex a) (hb : IsPosSimplex b) :
    (l1Dist a b) ^ 2 / 2 ≤ klDiv a b

theorem replicator_kl_conservation_and_mwu_vs_mirrorprox :
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
      (p : ℝ → Fin m → ℝ) (q : ℝ → Fin n → ℝ) (pStar : Fin m → ℝ) (qStar : Fin n → ℝ) (vStar : ℝ),
      IsSimplex pStar → IsSimplex qStar →
      (∀ i, rowPayoff A qStar i = vStar) → (∀ j, colPayoff A pStar j = vStar) →
      (∀ t, IsPosSimplex (p t) ∧ IsPosSimplex (q t)) →
      (∀ t i, HasDerivAt (fun s => p s i) (p t i * (rowPayoff A (q t) i - bilinearVal A (p t) (q t))) t) →
      (∀ t j, HasDerivAt (fun s => q s j) (q t j * (-colPayoff A (p t) j + bilinearVal A (p t) (q t))) t) →
      (∀ t, HasDerivAt (fun s => klDiv pStar (p s) + klDiv qStar (q s)) 0 t) ∧
      (∀ t, klDiv pStar (p t) + klDiv qStar (q t) = klDiv pStar (p 0) + klDiv qStar (q 0)) ∧
      ((p 0 ≠ pStar ∨ q 0 ≠ qStar) → ∀ t, 0 < klDiv pStar (p t) + klDiv qStar (q t))) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ → Fin n → ℝ) (pStar : Fin n → ℝ),
      (∀ i j, A j i = -A i j) → IsSimplex pStar → (∀ i, rowPayoff A pStar i = 0) →
      (∀ t, IsPosSimplex (p t)) →
      (∀ t i, HasDerivAt (fun s => p s i) (symReplicatorRHS A (p t) i) t) →
      (∀ t, klDiv pStar (p t) = klDiv pStar (p 0)) ∧
      (∀ t, HasDerivAt (fun s => ∑ i, p s i) 0 t)) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p pStar : Fin m → ℝ) (q qStar : Fin n → ℝ)
      (vStar η : ℝ),
      IsPosSimplex p → IsPosSimplex q → IsSimplex pStar → IsSimplex qStar →
      (∀ i, rowPayoff A qStar i = vStar) → (∀ j, colPayoff A pStar j = vStar) →
      let pq' := gameMWU A η p q
      (klDiv pStar pq'.1 + klDiv qStar pq'.2) - (klDiv pStar p + klDiv qStar q) =
        Real.log (∑ i, p i * Real.exp (η * (rowPayoff A q i - bilinearVal A p q))) +
        Real.log (∑ j, q j * Real.exp (η * (bilinearVal A p q - colPayoff A p j))) ∧
      0 ≤ (klDiv pStar pq'.1 + klDiv qStar pq'.2) - (klDiv pStar p + klDiv qStar q) ∧
      (η ≠ 0 → ((∃ i, rowPayoff A q i ≠ bilinearVal A p q) ∨ (∃ j, colPayoff A p j ≠ bilinearVal A p q)) →
        0 < (klDiv pStar pq'.1 + klDiv qStar pq'.2) - (klDiv pStar p + klDiv qStar q))) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p pStar : Fin m → ℝ) (q qStar : Fin n → ℝ)
      (L η : ℝ),
      (∀ i j, |A i j| ≤ L) → 0 ≤ η →
      IsPosSimplex p → IsPosSimplex q → IsSimplex pStar → IsSimplex qStar →
      (∀ p', IsSimplex p' → bilinearVal A p' qStar ≤ bilinearVal A pStar qStar) →
      (∀ q', IsSimplex q' → bilinearVal A pStar qStar ≤ bilinearVal A pStar q') →
      let mid := gameMWU A η p q
      let nxt := mirrorProxMWU A η p q
      klDiv pStar nxt.1 + klDiv qStar nxt.2 ≤
        klDiv pStar p + klDiv qStar q -
        ((1 - η * L) / 2) *
          ((l1Dist mid.1 p) ^ 2 + (l1Dist nxt.1 mid.1) ^ 2 +
           (l1Dist mid.2 q) ^ 2 + (l1Dist nxt.2 mid.2) ^ 2))

theorem omwu_matching_pennies_phase_transition :
    (∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ r : ℂ, omwuCharPoly η r = 0 →
      Complex.normSq r = (1 + Real.sqrt (1 - 4 * η ^ 2)) / 2 ∨
      Complex.normSq r = (1 - Real.sqrt (1 - 4 * η ^ 2)) / 2) ∧
    (∀ r : ℂ, omwuCharPoly (1 / 2) r = 0 ↔ r = ⟨1 / 2, -1 / 2⟩) ∧
    Complex.normSq (⟨1 / 2, -1 / 2⟩ : ℂ) = 1 / 2 ∧
    (let rB : ℂ := ⟨1 / 2, -Real.sqrt 3 / 2⟩;
      omwuCharPoly (1 / Real.sqrt 3) rB = 0 ∧ Complex.normSq rB = 1 ∧ rB ^ 6 = 1) ∧
    (∀ η : ℝ, 0 < η →
      ((∀ r : ℂ, omwuCharPoly η r = 0 → Complex.normSq r < 1) ↔ η < 1 / Real.sqrt 3))

theorem game_dynamics_d40_witness :
    (IsExactPotential coordU coordPot ∧
      IsPureNash coordU (fun _ => 0) ∧ IsPureNash coordU (fun _ => 1) ∧
      ∀ s, ¬ IsPureNash matchingPenniesU s) ∧
    (∀ (ℓ : ℕ → Fin 2 → ℝ) {u : Fin 2 → ℝ}, IsSimplex u →
      (∀ t < 8, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
      hedgeRegret ℓ (Real.sqrt (8 * Real.log 2 / 8)) 8 u ≤ 2 * Real.sqrt (Real.log 2)) ∧
    (∀ (p : ℝ → Fin 3 → ℝ), (∀ t, IsPosSimplex (p t)) →
      (∀ t i, HasDerivAt (fun s => p s i) (symReplicatorRHS rpsMat (p t) i) t) →
      ∀ t, -(1 / 3 : ℝ) * ∑ i, Real.log (p t i) = -(1 / 3 : ℝ) * ∑ i, Real.log (p 0 i) ∧
        p t 0 * p t 1 * p t 2 = p 0 0 * p 0 1 * p 0 2) ∧
    (let p0 : Fin 2 → ℝ := ![3 / 4, 1 / 4];
      let q0 : Fin 2 → ℝ := ![1 / 2, 1 / 2];
      let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2];
      (∀ η : ℝ, 0 < η →
        let pq' := gameMWU mpMat η p0 q0;
        (klDiv pStar pq'.1 + klDiv pStar pq'.2) - (klDiv pStar p0 + klDiv pStar q0) =
          Real.log ((Real.exp (-η / 2) + Real.exp (η / 2)) / 2) ∧
        0 < (klDiv pStar pq'.1 + klDiv pStar pq'.2) - (klDiv pStar p0 + klDiv pStar q0)) ∧
      (let nxt := mirrorProxMWU mpMat (1 / 2) p0 q0;
        klDiv pStar nxt.1 + klDiv pStar nxt.2 < klDiv pStar p0 + klDiv pStar q0) ∧
      ((∀ r : ℂ, omwuCharPoly (1 / 2) r = 0 ↔ r = ⟨1 / 2, -1 / 2⟩) ∧
        Complex.normSq (⟨1 / 2, -1 / 2⟩ : ℂ) = 1 / 2))

```

### `D29` — D41 (`D-8` | Level-2 Deepening toward `SOLID`: Self-Supervised, Contrastive & Predictive — Representation Dynamics): — Barlow Twins / VICReg Whitening & Cubic Anti-Collapse ODE, — 
*File*: `TheoryLab/NNSubRiemannian/D29BarlowJEPAAndInfoNCESeparation.lean` (1657 lines | 4 theorems, 11 lemmas, 10 defs)

```lean
theorem barlow_vicreg_whitening_and_effective_rank :
    (∀ (d : ℕ) {lam : ℝ}, 0 < lam → ∀ C : Matrix (Fin d) (Fin d) ℝ,
      0 ≤ barlowLoss lam C ∧
      (barlowLoss lam C = 0 ↔ C = 1) ∧
      (1 : Matrix (Fin d) (Fin d) ℝ).rank = d) ∧
    (∀ {d : ℕ}, 0 < d → ∀ {γ ε : ℝ}, 0 < γ → 0 ≤ ε →
      (∀ σ : Fin d → ℝ, 0 ≤ vicregVar γ σ ∧ (vicregVar γ σ = 0 ↔ ∀ i, γ ≤ σ i)) ∧
      vicregVar (d

theorem mae_jepa_masked_prediction_and_ema_tracking :
    (∀ {m d N : ℕ} (Y : Matrix (Fin m) (Fin N) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
      (WStar : Matrix (Fin m) (Fin d) ℝ),
      (Y - WStar * X) * Xᵀ = 0 →
      (∀ W : Matrix (Fin m) (Fin d) ℝ,
        frobSq (Y - W * X) =
          frobSq (Y - WStar * X) + ((W - WStar) * (X * Xᵀ) * (W - WStar)ᵀ).trace ∧
        frobSq (Y - WStar * X) ≤ frobSq (Y - W * X)) ∧
      (IsUnit (X * Xᵀ).det →
        WStar = (Y * Xᵀ) * (X * Xᵀ)⁻¹ ∧
        ∀ W : Matrix (Fin m) (Fin d) ℝ,
          frobSq (Y - W * X) = frobSq (Y - WStar * X) ↔ W = WStar)) ∧
    (∀ {m r : ℕ} (SigmaY : Matrix (Fin m) (Fin m) ℝ),
      SigmaY.IsHermitian → (∀ x : Fin m → ℝ, 0 ≤ dotProduct x (SigmaY *ᵥ x)) → r ≤ m →
      ∃ (Ptop : Matrix (Fin m) (Fin m) ℝ) (T : Finset (Fin m)),
        Ptopᵀ = Ptop ∧ Ptop * Ptop = Ptop ∧ Ptop.trace = r ∧ T.card = r ∧
        (∀ P : Matrix (Fin m) (Fin m) ℝ, Pᵀ = P → P * P = P → P.trace ≤ r →
          (P * SigmaY).trace ≤ (Ptop * SigmaY).trace ∧
          ((1 - Ptop) * SigmaY).trace ≤ ((1 - P) * SigmaY).trace) ∧
        (∀ S : Finset (Fin m), S.card ≤ r →
          ∑ i ∈ S, SigmaY i i ≤ (Ptop * SigmaY).trace)) ∧
    (∀ {m r : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ),
      Uᵀ * U = 1 → U * Uᵀ = 1 → Antitone lam → (∀ i, 0 ≤ lam i) →
      ∀ P : Matrix (Fin m) (Fin m) ℝ, Pᵀ = P → P * P = P → P.trace ≤ r →
        (P * (U * Matrix.diagonal lam * Uᵀ)).trace ≤
          ∑ i : Fin m, if i.val < r then lam i else 0) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt Wo : ℕ → E) {τ : ℝ}, 0 ≤ τ → τ < 1 →
      (∀ k : ℕ, Wt (k + 1) = τ • Wt k + (1 - τ) • Wo k) →
      (∀ wStar : E, (∀ k : ℕ, Wo k = wStar) → ∀ k : ℕ,
        ‖Wt k - wStar‖ = τ ^ k * ‖Wt 0 - wStar‖) ∧
      (∀ δ : ℝ, 0 ≤ δ → (∀ k : ℕ, ‖Wo (k + 1) - Wo k‖ ≤ δ) → ∀ k : ℕ,
        ‖Wt k - Wo k‖ ≤ τ ^ k * ‖Wt 0 - Wo 0‖ + δ * (1 - τ ^ k) / (1 - τ)))

theorem infonce_temperature_sharpness_and_square_vs_etf_separation :
    (∀ {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      2 ≤ K → ∀ (u : Fin K → E), (∀ i, ‖u i‖ = 1) →
      ∃ mMax : ℝ,
        (∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ ≤ mMax) ∧
        (∃ i₀ j₀ : Fin K, i₀ ≠ j₀ ∧ ⟪u i₀, u j₀⟫ = mMax) ∧
        (∀ τ : ℝ, 0 < τ →
          mMax - τ * Real.log ((K : ℝ) * ((K : ℝ) - 1)) ≤ lseUniformity u τ ∧
          lseUniformity u τ ≤ mMax) ∧
        Tendsto (lseUniformity u) (𝓝[>] 0) (𝓝 mMax) ∧
        (∀ τ : ℝ, 2 ≤ τ →
          meanPairCos u ≤ lseUniformity u τ ∧
          lseUniformity u τ ≤ meanPairCos u + 2 / τ) ∧
        Tendsto (lseUniformity u) atTop (𝓝 (meanPairCos u)) ∧
        meanPairCos u = (‖∑ i : Fin K, u i‖ ^ 2 - (K : ℝ)) / ((K : ℝ) * ((K : ℝ) - 1)) ∧
        (meanPairCos u = -(1 / ((K : ℝ) - 1)) ↔ ∑ i : Fin K, u i = 0)) ∧
    ((∀ i : Fin 4, ‖square4 i‖ = 1) ∧
      (∑ i : Fin 4, square4 i = 0) ∧
      meanPairCos square4 = -(1 / 3 : ℝ) ∧
      Tendsto (lseUniformity square4) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (lseUniformity square4) atTop (𝓝 (-(1 / 3 : ℝ))) ∧
      (∀ i : Fin 4, ‖tetra4 i‖ = 1) ∧
      (∑ i : Fin 4, tetra4 i = 0) ∧
      meanPairCos tetra4 = -(1 / 3 : ℝ) ∧
      Tendsto (lseUniformity tetra4) (𝓝[>] 0) (𝓝 (-(1 / 3 : ℝ))) ∧
      Tendsto (lseUniformity tetra4) atTop (𝓝 (-(1 / 3 : ℝ))) ∧
      (∀ τ : ℝ, 0 < τ →
        D36.uniformity square4 τ = 4 * Real.exp (-(1 / τ)) + 8 ∧
        D36.uniformity tetra4 τ = 12 * Real.exp (-(1 / (3 * τ))) ∧
        D36.uniformity tetra4 τ < D36.uniformity square4 τ ∧
        infoNCE tetra4 tetra4 τ < infoNCE square4 square4 τ))

theorem ssl_barlow_jepa_infonce_d41_witness :
    (barlowLoss 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      barlowLoss 1 (Matrix.diagonal ![1, (0 : ℝ)]) = 1 ∧
      vicregVar 1 ![(0 : ℝ), 0] = 1 ∧
      vicregVar 1 ![(1 : ℝ), 1] = 0 ∧
      effectiveRank ![(1 : ℝ), 1] = 2 ∧
      effectiveRank ![(1 : ℝ), 0] = 1 ∧
      (let s : ℝ → ℝ := fun t => 1 / Real.sqrt (1 + 3 * Real.exp (-8 * t))
       s 0 = 1 / 2 ∧
       (∀ t : ℝ, HasDerivAt s (-4 * s t * (s t ^ 2 - 1)) t) ∧
       StrictMonoOn s (Set.Ici 0) ∧
       Tendsto s atTop (𝓝 1))) ∧
    (((Matrix.diagonal ![(1 : ℝ), 1, 0]) * Matrix.diagonal ![9, 4, 1]).trace = 13 ∧
      ((Matrix.diagonal ![(0 : ℝ), 1, 1]) * Matrix.diagonal ![9, 4, 1]).trace = 5 ∧
      let Sigma2 : Matrix (Fin 2) (Fin 2) ℝ := !![5, 3; 3, 5]
      let Peig : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
      let Pcoord : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
      Peigᵀ = Peig ∧ Peig * Peig = Peig ∧ Peig.trace = 1 ∧
      (Peig * Sigma2).trace = 8 ∧ (Pcoord * Sigma2).trace = 5) ∧
    ((let Wt : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k * 4
      (∀ k : ℕ, Wt (k + 1) = (1 / 2 : ℝ) • Wt k + (1 - 1 / 2) • (0 : ℝ)) ∧
      ‖Wt 3 - 0‖ = 1 / 2)) ∧
    (D36.uniformity tetra4 1 < D36.uniformity square4 1 ∧
      infoNCE tetra4 tetra4 1 < infoNCE square4 square4 1 ∧
      meanPairCos square4 = meanPairCos tetra4)

```

### `D30` — D42 (`D-6` | Level-2 Deepening): Exact Infinite-Width ReLU `TV¹` Representer Theorem, Homogeneous ReLU Noether Balance & Positive-Cone Coupled Flow, and Single-Frequency `ℤ_p` Grok
*File*: `TheoryLab/NNSubRiemannian/D30ReLUTV1NoetherAndGrokking.lean` (1165 lines | 4 theorems, 0 lemmas, 14 defs)

```lean
theorem relu_tv1_exact_representer_theorem {N : ℕ} (hN : 2 ≤ N)
    (x y : Fin (N + 1) → ℝ) (hx : ∀ i : Fin N, x i.castSucc < x i.succ) :
    (∀ (m : ℕ) (a w b : Fin m → ℝ) (c d : ℝ),
      (∀ i : Fin (N + 1), reluNet a w b c d (x i) = y i) →
      discreteTV1 x y ≤ ∑ k : Fin m, |a k * w k| ∧
      ∑ k : Fin m, |a k * w k| ≤ (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2) ∧
      (∑ k : Fin m, |a k * w k| = (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2) ↔
        ∀ k : Fin m, |a k| = |w k|)) ∧
    (∃ (a w b : Fin (N - 1) → ℝ) (c d : ℝ),
      (∀ i : Fin (N + 1), reluNet a w b c d (x i) = y i) ∧
      (∀ j : Fin (N - 1), |a j| = |w j|) ∧
      ∑ j : Fin (N - 1), |a j * w j| = discreteTV1 x y ∧
      (1 / 2 : ℝ) * ∑ j : Fin (N - 1), (a j ^ 2 + w j ^ 2) = discreteTV1 x y)

theorem relu_homogeneous_noether_and_positive_cone_flow :
    (∀ z : ℝ, z ≠ 0 → HasDerivAt relu (reluDeriv z) z ∧ z * reluDeriv z = relu z) ∧
    (∀ {m d S : ℕ} (x : Fin S → Fin d → ℝ) (r : ℝ → Fin S → ℝ)
      (a : Fin m → ℝ → ℝ) (W : Fin m → Fin d → ℝ → ℝ) (t₀ t₁ : ℝ),
      t₀ ≤ t₁ →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ (j : Fin m) (s : Fin S), ∑ i : Fin d, W j i t * x s i ≠ 0) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ j : Fin m,
        HasDerivAt (a j) (∑ s : Fin S, r t s * relu (∑ i : Fin d, W j i t * x s i)) t) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ (j : Fin m) (i : Fin d),
        HasDerivAt (W j i) (∑ s : Fin S,
          r t s * a j t * reluDeriv (∑ i' : Fin d, W j i' t * x s i') * x s i) t) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ j : Fin m,
        HasDerivAt (fun τ => a j τ ^ 2 - ∑ i : Fin d, W j i τ ^ 2) 0 t) ∧
      (∀ j : Fin m, a j t₁ ^ 2 - ∑ i : Fin d, W j i t₁ ^ 2 =
        a j t₀ ^ 2 - ∑ i : Fin d, W j i t₀ ^ 2)) ∧
    (∀ {m d : ℕ} (hd : 0 < d) (c : Fin d → ℝ)
      (a : Fin m → ℝ → ℝ) (W : Fin m → Fin d → ℝ → ℝ) (t : ℝ),
      let f : ℝ → Fin d → ℝ := fun τ i => ∑ j : Fin m, a j τ * W j i τ
      let R : Fin d → ℝ := fun i => c i - f t i
      (∀ j : Fin m,
        HasDerivAt (a j) ((∑ i : Fin d, R i * W j i t) / (2 * (d : ℝ))) t) →
      (∀ (j : Fin m) (i : Fin d),
        HasDerivAt (W j i) ((a j t * R i) / (2 * (d : ℝ))) t) →
      (∀ j : Fin m, HasDerivAt (fun τ => a j τ ^ 2 - ∑ i : Fin d, W j i τ ^ 2) 0 t) ∧
      HasDerivAt (fun τ => (1 / 2 : ℝ) * ∑ i : Fin d, (c i - f τ i) ^ 2)
        (-(∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
          a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ))) t ∧
      (-(∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
          a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ)) ≤ 0) ∧
      (((∃ i : Fin d, R i ≠ 0) ∧ (∃ j : Fin m, a j t ≠ 0)) →
        -(∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
          a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ)) < 0))

theorem zp_grokking_fourier_vs_memorizer_norm_crossover (p : ℕ) (hp : 5 ≤ p) :
    (∀ a b c : Fin p,
      fourierGen p a b c =
        Real.cos (2 * Real.pi * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) / (p : ℝ))) ∧
    (0 < 1 - Real.cos (2 * Real.pi / (p : ℝ)) ∧
     ∀ a b c : Fin p,
       (c.val = (a.val + b.val) % p → fourierGen p a b c = 1) ∧
       (c.val ≠ (a.val + b.val) % p →
         fourierGen p a b c ≤ Real.cos (2 * Real.pi / (p : ℝ)) ∧
         1 - Real.cos (2 * Real.pi / (p : ℝ)) ≤
           fourierGen p a b ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩ - fourierGen p a b c)) ∧
    fourierGenNormSq p ≤ 13 * (p : ℝ) ∧
    (∀ (S : Finset (Fin p × Fin p)) (mem : Fin p × Fin p → Fin p → ℝ),
      (∀ z ∉ S, ∀ c : Fin p, mem z c = 0) →
      (∀ z ∈ S, 1 ≤ mem z ⟨(z.1.val + z.2.val) % p, Nat.mod_lt _ (by omega)⟩) →
      (S.card : ℝ) ≤ ∑ z : Fin p × Fin p, ∑ c : Fin p, (mem z c) ^ 2 ∧
      (∀ z ∉ S, ∀ c : Fin p, mem z c = mem z ⟨(z.1.val + z.2.val) % p, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ α : ℝ, 0 < α → α * (p : ℝ) ^ 2 ≤ (S.card : ℝ) → 13 / α < (p : ℝ) →
        fourierGenNormSq p < ∑ z : Fin p × Fin p, ∑ c : Fin p, (mem z c) ^ 2))

theorem relu_tv1_noether_grokking_d42_witness :
    let x : Fin 4 → ℝ := ![0, 1, 2, 3]
    let y : Fin 4 → ℝ := ![0, 1, 0, 3]
    let cP : Fin 2 → ℝ := ![2, 1]
    let aP : Fin 2 → ℝ → ℝ := ![fun τ => 1 + τ / 4, fun _ => 1]
    let WP : Fin 2 → Fin 2 → ℝ → ℝ :=
      ![![fun τ => 1 + τ / 4, fun _ => 0], ![fun τ => τ / 4, fun _ => 1]]
    (discreteTV1 x y = 6 ∧
     (∀ (m : ℕ) (a w b : Fin m → ℝ) (c d : ℝ),
       (∀ i : Fin 4, reluNet a w b c d (x i) = y i) →
       (6 : ℝ) ≤ (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2)) ∧
     (∃ (a w b : Fin 2 → ℝ) (c d : ℝ),
       (∀ i : Fin 4, reluNet a w b c d (x i) = y i) ∧
       (1 / 2 : ℝ) * ∑ j : Fin 2, (a j ^ 2 + w j ^ 2) = 6)) ∧
    ((∀ j : Fin 2, HasDerivAt (fun τ => aP j τ ^ 2 - ∑ i : Fin 2, WP j i τ ^ 2) 0 0) ∧
     HasDerivAt (fun τ => (1 / 2 : ℝ) * ∑ i : Fin 2, (cP i - ∑ j : Fin 2, aP j τ * WP j i τ) ^ 2)
       (-3 / 4 : ℝ) 0) ∧
    (fourierGen 5 ⟨2, by norm_num⟩ ⟨4, by norm_num⟩ ⟨1, by norm_num⟩ = 1 ∧
     fourierGen 5 ⟨2, by norm_num⟩ ⟨4, by norm_num⟩ ⟨3, by norm_num⟩ ≤ Real.cos (2 * Real.pi / 5) ∧
     Real.cos (2 * Real.pi / 5) < 1) ∧
    (∀ (S : Finset (Fin 29 × Fin 29)) (mem : Fin 29 × Fin 29 → Fin 29 → ℝ),
      (∀ z ∉ S, ∀ c : Fin 29, mem z c = 0) →
      (∀ z ∈ S, 1 ≤ mem z ⟨(z.1.val + z.2.val) % 29, Nat.mod_lt _ (by norm_num)⟩) →
      421 ≤ S.card →
      fourierGenNormSq 29 < ∑ z : Fin 29 × Fin 29, ∑ c : Fin 29, (mem z c) ^ 2)

```

### `D31` — D43 (`D-7` | Level-2 Deepening toward `✅ SOLID`): Nonlinear Logistic Spurious-Shortcut — Equilibrium & Dynamics, Multi-Class Temperature-Scaling Calibration Optimality, and — Conti
*File*: `TheoryLab/NNSubRiemannian/D31SpuriousDynamicsTempScalingAndRadonNikodym.lean` (1244 lines | 4 theorems, 0 lemmas, 19 defs)

```lean
theorem spurious_logistic_shortcut_phase_and_dro {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    0 < bAsym p ∧ bInit p = 2 * bAsym p ∧ bStar p 0 = bInit p ∧
    (∀ a : ℝ, bAsym p < bStar p a) ∧
    StrictAnti (bStar p) ∧
    (∀ a : ℝ, 0 ≤ a → bAsym p < bStar p a ∧ bStar p a ≤ bInit p) ∧
    Tendsto (bStar p) atTop (𝓝 (bAsym p)) ∧
    (∀ a b : ℝ, b ≠ bStar p a → spurLogLoss p a (bStar p a) < spurLogLoss p a b) ∧
    (HasDerivAt (fun x => spurLogLoss p x 0) (-(1 / 2)) 0 ∧
     HasDerivAt (fun y => spurLogLoss p 0 y) (-(p - 1 / 2)) 0 ∧
     (∀ a b : ℝ, (deriv (fun x => spurLogLoss p x b) a) < 0) ∧
     (∀ a b : ℝ, 0 ≤ a → b ≤ bAsym p → deriv (fun y => spurLogLoss p a y) b < 0) ∧
     (∀ a b : ℝ, 0 < a → bInit p ≤ b → 0 < deriv (fun y => spurLogLoss p a y) b)) ∧
    (0 < aFlip p ∧ bStar p (aFlip p) = aFlip p ∧
     (∀ a : ℝ, a < aFlip p → a - bStar p a < 0) ∧
     (∀ a : ℝ, aFlip p < a → 0 < a - bStar p a)) ∧
    (∀ a b : ℝ, droLogLoss a 0 = logLoss a ∧ (b ≠ 0 → droLogLoss a 0 < droLogLoss a b))

theorem temperature_scaling_multiclass_calibration {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (z y : Fin N → Fin K → ℝ) (hy_sum : ∀ i, ∑ k : Fin K, y i k = 1) :
    (∀ β : ℝ, tempNLL β z y =
      (∑ i : Fin N, -∑ k : Fin K, y i k * Real.log (tempSoftmax β (z i) k)) / (N : ℝ)) ∧
    tempNLL 0 z y = Real.log (K : ℝ) ∧
    (∀ (β : ℝ) (c : Fin N → ℝ),
      tempNLL β (fun i k => z i k + c i) y = tempNLL β z y) ∧
    (∀ (β : ℝ), 0 < β → ∀ (i : Fin N) (k₁ k₂ : Fin K),
      tempSoftmax β (z i) k₁ > tempSoftmax β (z i) k₂ ↔ z i k₁ > z i k₂) ∧
    (∀ β : ℝ, HasDerivAt (fun t => tempNLL t z y) (tempNLLGrad β z y) β) ∧
    (∀ β : ℝ, HasDerivAt (fun t => tempNLLGrad t z y) (tempNLLHess β z) β) ∧
    (∀ β : ℝ, 0 ≤ tempNLLHess β z ∧
      (0 < tempNLLHess β z ↔ ∃ i : Fin N, ∃ k₁ k₂ : Fin K, z i k₁ ≠ z i k₂)) ∧
    ((∃ i : Fin N, ∃ k₁ k₂ : Fin K, z i k₁ ≠ z i k₂) →
      StrictMono (fun β => tempNLLGrad β z y) ∧
      (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 →
        ∀ β : ℝ, β ≠ βStar → tempNLL βStar z y < tempNLL β z y) ∧
      (0 < tempNLLGrad 1 z y →
        (∀ β : ℝ, 1 < β → tempNLL 1 z y < tempNLL β z y) ∧
        (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 → βStar < 1)) ∧
      (tempNLLGrad 1 z y < 0 →
        (∀ β : ℝ, β < 1 → tempNLL 1 z y < tempNLL β z y) ∧
        (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 → 1 < βStar))) ∧
    ((∑ i : Fin N, (∑ k : Fin K, z i k) / (K : ℝ)) / (N : ℝ) <
        (∑ i : Fin N, pMeanK (y i) (z i)) / (N : ℝ) →
      (∑ i : Fin N, pMeanK (y i) (z i)) / (N : ℝ) <
        (∑ i : Fin N, Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (z i)) / (N : ℝ) →
      ∃ βStar : ℝ, 0 < βStar ∧ tempNLLGrad βStar z y = 0 ∧
        ∀ β : ℝ, β ≠ βStar → tempNLL βStar z y < tempNLL β z y)

theorem covariate_shift_radon_nikodym_and_ess {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) :
    let w := iwDensity ν μ
    (∀ ℓ : α → ℝ, (Integrable (fun x => w x * ℓ x) μ ↔ Integrable ℓ ν) ∧
      ∫ x, w x * ℓ x ∂μ = ∫ x, ℓ x ∂ν) ∧
    (Integrable w μ ∧ ∫ x, w x ∂μ = 1) ∧
    (Integrable (fun x => w x ^ 2) μ →
      0 ≤ chiSqDiv ν μ ∧
      chiSqDiv ν μ = (∫ x, w x ^ 2 ∂μ) - 1 ∧
      (chiSqDiv ν μ = 0 ↔ ν = μ) ∧
      ∫ x, |w x - 1| ∂μ ≤ Real.sqrt (chiSqDiv ν μ) ∧
      (∀ (ℓ : α → ℝ) (M : ℝ), 0 ≤ M → AEStronglyMeasurable ℓ μ →
        (∀ᵐ x ∂μ, |ℓ x| ≤ M) →
        |∫ x, ℓ x ∂ν - ∫ x, ℓ x ∂μ| ≤ M * Real.sqrt (chiSqDiv ν μ)) ∧
      (∀ (ℓ : α → ℝ) (M : ℝ) (n : ℝ), 0 ≤ M → 0 < n →
        AEStronglyMeasurable ℓ μ → (∀ᵐ x ∂μ, |ℓ x| ≤ M) →
        (∫ x, (w x * ℓ x) ^ 2 ∂μ) / n ≤ M ^ 2 / contESS n (chiSqDiv ν μ))) ∧
    (∀ B : ℝ, (∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal B) →
      1 ≤ B ∧
      (∀ ℓ : α → ℝ, Integrable ℓ μ → (∀ᵐ x ∂μ, 0 ≤ ℓ x) → ∫ x, ℓ x ∂ν ≤ B * ∫ x, ℓ x ∂μ) ∧
      Integrable (fun x => w x ^ 2) μ ∧
      chiSqDiv ν μ ≤ B - 1 ∧
      (∀ n : ℝ, 0 < n → n / B ≤ contESS n (chiSqDiv ν μ) ∧ contESS n (chiSqDiv ν μ) ≤ n)) ∧
    (∀ (C M : ℝ) (ℓ : α → ℝ), 0 < C → 0 ≤ M →
      AEStronglyMeasurable ℓ μ → (∀ᵐ x ∂μ, |ℓ x| ≤ M) →
      let wC := fun x => min (w x) C
      ∫ x, (wC x) ^ 2 ∂μ ≤ C ∧
      |∫ x, wC x * ℓ x ∂μ - ∫ x, ℓ x ∂ν| ≤ M * ∫ x, (w x - wC x) ∂μ)

theorem shift_calibration_d43_witness :
    bStar (3 / 4) 0 = Real.log 3 ∧
    bAsym (3 / 4) = (1 / 2) * Real.log 3 ∧
    aFlip (3 / 4) = (1 / 2) * Real.log 5 ∧
    bStar (3 / 4) ((1 / 2) * Real.log 5) = (1 / 2) * Real.log 5 ∧
    (1 / 2) * Real.log 3 < bStar (3 / 4) 1 ∧
    droLogLoss 1 0 < droLogLoss 1 (bStar (3 / 4) 1) ∧
    (let z : Fin 1 → Fin 3 → ℝ := ![![2, 0, 0]]
     let y : Fin 1 → Fin 3 → ℝ := ![![3 / 4, 1 / 8, 1 / 8]]
     let βStar : ℝ := (1 / 2) * Real.log 6
     0 < βStar ∧ βStar < 1 ∧ 0 < tempNLLGrad 1 z y ∧
     tempNLLGrad βStar z y = 0 ∧ tempNLL βStar z y < tempNLL 1 z y) ∧
    (let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true
     let ν : Measure Bool := μ.withDensity (fun b => if b then ENNReal.ofReal (1 / 2) else ENNReal.ofReal (3 / 2))
     chiSqDiv ν μ = 1 / 4 ∧ contESS 100 (chiSqDiv ν μ) = 80)

```

### `D32` — D44 (`D-10` | New Level-2 Frontier: Deep Signal Propagation, Edge of Chaos & Dynamical Isometry): — Edge-of-Chaos Variance & Two-Sided `Θ(1/ℓ²)` ReLU Correlation Collapse, — Dynami
*File*: `TheoryLab/NNSubRiemannian/D32EdgeOfChaosIsometryAndLyapunov.lean` (918 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem edge_of_chaos_variance_and_relu_correlation :
    (∀ (sw2 sb2 q0 : ℝ), 0 ≤ sw2 → 0 ≤ sb2 → 0 ≤ q0 →
      let q := fun ℓ : ℕ => (reluVarStep sw2 sb2)^[ℓ] q0
      (sw2 < 2 →
        let qStar := sb2 / (1 - sw2 / 2)
        reluVarStep sw2 sb2 qStar = qStar ∧
        (∀ ℓ : ℕ, q ℓ - qStar = (sw2 / 2) ^ ℓ * (q0 - qStar)) ∧
        Tendsto q atTop (𝓝 qStar)) ∧
      (sw2 = 2 →
        (∀ ℓ : ℕ, q ℓ = q0 + (ℓ : ℝ) * sb2) ∧
        (sb2 = 0 → ∀ ℓ : ℕ, q ℓ = q0)) ∧
      (2 < sw2 → ∀ ℓ : ℕ, (sw2 / 2) ^ ℓ * q0 ≤ q ℓ)) ∧
    (∀ (V : ℝ → ℝ) (sw2 M2 : ℝ),
      0 ≤ sw2 → 0 < M2 → ContinuousOn V (Set.Ici 0) → V 0 = 0 →
      (∀ q : ℝ, 0 ≤ q → 0 ≤ V q ∧ V q ≤ q ∧ V q ≤ M2) →
      (sw2 < 1 → ∀ (q0 : ℝ), 0 ≤ q0 → ∀ ℓ : ℕ,
        (fun q => sw2 * V q)^[ℓ] q0 ≤ sw2 ^ ℓ * q0) ∧
      (1 < sw2 → ∀ δ : ℝ, 0 < δ → δ / sw2 < V δ →
        ∃ qStar ∈ Set.Icc δ (sw2 * M2), sw2 * V qStar = qStar)) ∧
    (gReLU 0 = 1 ∧ gReLU (Real.pi / 2) = 1 / Real.pi ∧ gReLU Real.pi = 0 ∧
     (∀ θ : ℝ, HasDerivAt gReLU (-(Real.pi - θ) * Real.sin θ / Real.pi) θ) ∧
     (∀ θ : ℝ, 0 < θ → θ < Real.pi → Real.cos θ < gReLU θ ∧ gReLU θ < 1)) ∧
    ((∀ (r c0 : ℝ), 0 ≤ r → r ≤ 1 → ∀ ℓ : ℕ,
        1 - (fun c => (1 - r) * c + r)^[ℓ] c0 = (1 - r) ^ ℓ * (1 - c0)) ∧
     (∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
        let ε := 1 - Real.cos θ
        let ε' := 1 - gReLU θ
        ε - 2 * ε ^ ((3 : ℝ) / 2) ≤ ε' ∧ ε' ≤ ε - (1 / 5) * ε ^ ((3 : ℝ) / 2)) ∧
     (∀ (ε : ℕ → ℝ), (∀ k, 0 < ε k ∧ ε k ≤ 1 / 16) →
        (∀ k, ε k - 2 * (ε k) ^ ((3 : ℝ) / 2) ≤ ε (k + 1) ∧
              ε (k + 1) ≤ ε k - (1 / 5) * (ε k) ^ ((3 : ℝ) / 2)) →
        ∀ ℓ : ℕ,
          1 / (1 / Real.sqrt (ε 0) + 2 * (ℓ : ℝ)) ^ 2 ≤ ε ℓ ∧
          ε ℓ ≤ 1 / (1 / Real.sqrt (ε 0) + (1 / 10) * (ℓ : ℝ)) ^ 2))

theorem dynamical_isometry_orthogonal_vs_product :
    (∀ (d : ℕ) (Ws : List (Matrix (Fin d) (Fin d) ℝ)),
      (∀ W ∈ Ws, W.transpose * W = 1) →
      let J := matProd Ws
      J.transpose * J = 1 ∧
      ∀ v : Fin d → ℝ, ∑ i : Fin d, (J.mulVec v i) ^ 2 = ∑ i : Fin d, (v i) ^ 2) ∧
    (∀ (L : ℕ) (a : ℝ), 0 ≤ a →
      let J := Matrix.diagonal ![(Real.exp a) ^ L, (Real.exp (-a)) ^ L]
      J.mulVec ![1, 0] = ![Real.exp ((L : ℝ) * a), 0] ∧
      J.mulVec ![0, 1] = ![0, Real.exp (-(L : ℝ) * a)] ∧
      Real.exp ((L : ℝ) * a) / Real.exp (-(L : ℝ) * a) = Real.exp (2 * (L : ℝ) * a)) ∧
    (∀ (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (B : ℕ → E →L[ℝ] E) (α : ℕ → ℝ) (R : ℝ) (L : ℕ) (v : E),
      0 ≤ R → (∀ k < L, ‖B k‖ ≤ R) → (∀ k < L, 0 ≤ α k ∧ α k * R ≤ 1) →
      let J := (List.range L).foldl (fun T k => (ContinuousLinearMap.id ℝ E + α k • B k).comp T)
        (ContinuousLinearMap.id ℝ E)
      (∏ k ∈ Finset.range L, (1 - α k * R)) * ‖v‖ ≤ ‖J v‖ ∧
      ‖J v‖ ≤ (∏ k ∈ Finset.range L, (1 + α k * R)) * ‖v‖) ∧
    (∀ (c R : ℝ) (L : ℕ), 0 ≤ c → 0 ≤ R → 1 ≤ L →
      (1 + c * R / Real.sqrt (L : ℝ)) ^ L ≤ Real.exp (c * R * Real.sqrt (L : ℝ)) ∧
      (1 + c * R / (L : ℝ)) ^ L ≤ Real.exp (c * R) ∧
      (2 * c * R ≤ (L : ℝ) → Real.exp (-2 * c * R) ≤ (1 - c * R / (L : ℝ)) ^ L))

theorem chaotic_maps_logistic_tent_and_lyapunov :
    (∀ (r x0 : ℝ), 0 < r → r ≤ 1 → 0 ≤ x0 → x0 ≤ 1 →
      (∀ n : ℕ, 0 ≤ (logistic r)^[n] x0 ∧ (logistic r)^[n] x0 ≤ x0 / (1 + (n : ℝ) * x0)) ∧
      Tendsto (fun n : ℕ => (logistic r)^[n] x0) atTop (𝓝 0)) ∧
    (∀ r : ℝ, 1 < r →
      let xStar := (r - 1) / r
      0 < xStar ∧ xStar < 1 ∧
      logistic r xStar = xStar ∧
      HasDerivAt (logistic r) (2 - r) xStar ∧
      (|2 - r| < 1 ↔ r < 3) ∧
      (r = 3 → deriv (logistic r) xStar = -1) ∧
      (3 < r → 1 < |deriv (logistic r) xStar|)) ∧
    ((∀ (θ : ℝ) (n : ℕ),
        (logistic 4)^[n] (Real.sin (Real.pi * θ) ^ 2) = Real.sin ((2 : ℝ) ^ n * Real.pi * θ) ^ 2) ∧
     (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        logistic 4 (Real.sin (Real.pi * x / 2) ^ 2) = Real.sin (Real.pi * tent x / 2) ^ 2)) ∧
    ((∀ (f f' : ℝ → ℝ) (n : ℕ) (x0 : ℝ), 0 < n →
        (∀ x : ℝ, HasDerivAt f (f' x) x) →
        (∀ k < n, f' (f^[k] x0) ≠ 0) →
        HasDerivAt (f^[n]) (∏ k ∈ Finset.range n, f' (f^[k] x0)) x0 ∧
        Real.log |deriv (f^[n]) x0| / (n : ℝ) =
          (∑ k ∈ Finset.range n, Real.log |f' (f^[k] x0)|) / (n : ℝ)) ∧
     (∀ x : ℝ, x ≠ 1 / 2 →
        HasDerivAt tent (if x < 1 / 2 then 2 else -2) x ∧
        Real.log |deriv tent x| = Real.log 2 ∧ 0 < Real.log 2))

theorem chaos_isometry_d44_witness :
    ((reluVarStep 1 0)^[4] 1 = 1 / 16 ∧
     (reluVarStep 2 0)^[4] 1 = 1 ∧
     (reluVarStep 4 0)^[4] 1 = 16 ∧
     (reluVarStep 2 (1 / 2))^[4] 1 = 3) ∧
    (0 < gReLU (Real.pi / 2) ∧ gReLU (Real.pi / 2) = 1 / Real.pi ∧ gReLU (Real.pi / 2) < 1) ∧
    ((let R : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]
      let J := matProd [R, R, R]
      ∑ i : Fin 2, (J.mulVec ![3, 4] i) ^ 2 = 25) ∧
     (let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 ^ 3, (2⁻¹ : ℝ) ^ 3]
      D.mulVec ![1, 0] 0 / D.mulVec ![0, 1] 1 = 64)) ∧
    (deriv (logistic 2) (1 / 2) = 0 ∧
     deriv (logistic 3) (2 / 3) = -1 ∧
     (logistic 4)^[2] (Real.sin (Real.pi / 8) ^ 2) = 1)

```

### `D33` — D45 (`D-11` | New Level-2 Frontier: Reversible Markov Mixing, Cheeger's Inequality & Cutoff Phenomena): — Dirichlet-Form Spectral Gap, Full Co-Area Cheeger `Φ²/2 ≤ γ ≤ 2Φ`, Couplin
*File*: `TheoryLab/NNSubRiemannian/D33MarkovMixingCheegerAndCutoff.lean` (1751 lines | 4 theorems, 0 lemmas, 16 defs)

```lean
theorem reversible_dirichlet_and_l2_mixing :
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ)
      (_hπnn : ∀ x, 0 ≤ π x) (_hPnn : ∀ x y, 0 ≤ P x y)
      (_hrow : ∀ x, ∑ y : S, P x y = 1) (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (f g : S → ℝ),
      piInner π (markovApply P f) g = piInner π f (markovApply P g) ∧
      dirichlet P π f = piInner π f f - piInner π f (markovApply P f) ∧
      0 ≤ dirichlet P π f ∧ dirichlet P π f ≤ 2 * piInner π f f ∧
      piInner π (markovApply P f) (markovApply P f) ≤ piInner π f f) ∧
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ) (γ : ℝ)
      (_hπpos : ∀ x, 0 < π x) (_hπsum : ∑ x : S, π x = 1)
      (_hPnn : ∀ x y, 0 ≤ P x y) (_hrow : ∀ x, ∑ y : S, P x y = 1)
      (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (_hγ0 : 0 ≤ γ) (_hγ2 : γ ≤ 2)
      (_hgap : ∀ f : S → ℝ, γ * piVar π f ≤ dirichlet P π f)
      (μ₀ : S → ℝ) (_hμnn : ∀ x, 0 ≤ μ₀ x) (_hμsum : ∑ x : S, μ₀ x = 1) (t : ℕ),
      let μt := (markovPush (lazyKernel P))^[t] μ₀
      chiSq μt π ≤ (1 - γ / 2) ^ t * chiSq μ₀ π ∧
      chiSq μt π ≤ Real.exp (-γ * (t : ℝ) / 2) * chiSq μ₀ π ∧
      2 * tvDist μt π ≤ Real.sqrt (chiSq μt π)) ∧
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (lam M : ℝ) (x₀ : S)
      (_hπnn : ∀ x, 0 ≤ π x) (_hπsum : ∑ x : S, π x = 1)
      (_hPnn : ∀ x y, 0 ≤ P x y) (_hrow : ∀ x, ∑ y : S, P x y = 1)
      (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (_hlam0 : 0 ≤ lam) (_hM : 0 < M)
      (_hmean : piMean π f = 0) (_hf_bdd : ∀ x, |f x| ≤ M) (_hf_att : |f x₀| = M)
      (_heig : ∀ x, markovApply P f x = lam * f x) (t : ℕ),
      let δ₀ : S → ℝ := fun x => if x = x₀ then 1 else 0
      lam ^ t / 2 ≤ tvDist ((markovPush P)^[t] δ₀) π)

theorem cheeger_inequality_full :
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ) (Φ γ : ℝ)
      (_hπpos : ∀ x, 0 < π x) (_hπsum : ∑ x : S, π x = 1)
      (_hPnn : ∀ x y, 0 ≤ P x y) (_hrow : ∀ x, ∑ y : S, P x y = 1)
      (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (_hΦnn : 0 ≤ Φ)
      (_hcheeg : ∀ A : Finset S, 0 < setMass π A → setMass π A ≤ 1 / 2 →
        Φ * setMass π A ≤ cutFlow P π A)
      (_hgap_le : ∀ f : S → ℝ, γ * piVar π f ≤ dirichlet P π f)
      (_hgap_att : ∃ A : Finset S, 0 < setMass π A ∧ setMass π A ≤ 1 / 2),
      (∀ A : Finset S, 0 < setMass π A → setMass π A ≤ 1 / 2 →
        γ ≤ 2 * (cutFlow P π A / setMass π A)) ∧
      (∀ f : S → ℝ, (Φ ^ 2 / 2) * piVar π f ≤ dirichlet P π f)) ∧
    (∀ {S : Type u} [Fintype S] (μ ν : S → ℝ) (Γ : S → S → ℝ),
      (∀ x y, 0 ≤ Γ x y) →
      (∀ x, ∑ y : S, Γ x y = μ x) →
      (∀ y, ∑ x : S, Γ x y = ν y) →
      tvDist μ ν ≤ ∑ x : S, ∑ y : S, if x ≠ y then Γ x y else 0)

theorem hypercube_walsh_mixing_and_cutoff :
    (∀ (d : ℕ) (_hd : 1 ≤ d),
      (∀ x y : Fin d → Bool, 0 ≤ cubeLazyKernel d x y) ∧
      (∀ x y : Fin d → Bool, cubeLazyKernel d x y = cubeLazyKernel d y x) ∧
      (∀ x : Fin d → Bool, ∑ y : Fin d → Bool, cubeLazyKernel d x y = 1) ∧
      (∀ S x : Fin d → Bool,
        markovApply (cubeLazyKernel d) (walshSign S) x =
          (1 - (hammingWeight S : ℝ) / (d : ℝ)) * walshSign S x)) ∧
    (∀ (d t : ℕ) (_hd : 1 ≤ d),
      let unif : (Fin d → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ d
      (∀ x : Fin d → Bool, cubeDist d t x = (markovPush (cubeLazyKernel d))^[t]
          (fun y => if y = (fun _ => false) then 1 else 0) x) ∧
      chiSq (cubeDist d t) unif =
        ∑ k ∈ Finset.range d, (Nat.choose d (k + 1) : ℝ) *
          (1 - ((k + 1 : ℕ) : ℝ) / (d : ℝ)) ^ (2 * t)) ∧
    (∀ (d t : ℕ) (c : ℝ) (_hd : 1 ≤ d) (_hc : 0 < c),
      (d : ℝ) * (Real.log d + c) / 2 ≤ (t : ℝ) →
      let unif : (Fin d → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ d
      chiSq (cubeDist d t) unif ≤ Real.exp (Real.exp (-c)) - 1 ∧
      2 * tvDist (cubeDist d t) unif ≤ Real.sqrt (Real.exp (Real.exp (-c)) - 1)) ∧
    (∀ (d t : ℕ) (c : ℝ) (_hd : 2 ≤ d) (_hc : 0 < c),
      (t : ℝ) ≤ ((d : ℝ) - 1) * (Real.log d - c) / 2 →
      let unif : (Fin d → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ d
      1 - 8 * Real.exp (-c) ≤ tvDist (cubeDist d t) unif)

theorem markov_cheeger_cutoff_d45_witness :
    (let π : Fin 2 → ℝ := fun _ => 1 / 2
     let P : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3 / 4 else 1 / 4
     (∀ f : Fin 2 → ℝ, (1 / 2 : ℝ) * piVar π f = dirichlet P π f) ∧
     cutFlow P π {0} / setMass π {0} = 1 / 4 ∧
     (1 / 4 : ℝ) ^ 2 / 2 ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 2 * (1 / 4)) ∧
    (let π : Fin 2 → ℝ := fun _ => 1 / 2
     let P : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 99 / 100 else 1 / 100
     (∀ f : Fin 2 → ℝ, (1 / 50 : ℝ) * piVar π f = dirichlet P π f) ∧
     (1 / 100 : ℝ) ^ 2 / 2 ≤ 1 / 50) ∧
    (chiSq (cubeDist 2 4) (fun _ => 1 / 4) = 1 / 128) ∧
    (∀ x : Fin 2 → Bool,
      markovApply (cubeLazyKernel 2) (walshSign (fun _ => false)) x = walshSign (fun _ => false) x ∧
      markovApply (cubeLazyKernel 2) (walshSign ![true, false]) x = (1 / 2) * walshSign ![true, false] x ∧
      markovApply (cubeLazyKernel 2) (walshSign (fun _ => true)) x = 0)

```

### `D34` — D46 (`D-12` | NEW Level-2 Frontier: Statistical-Physics Phase Transitions, Curie–Weiss Mean-Field Ising, Landau Critical Exponents & Glauber Critical Slowing Down)
*File*: `TheoryLab/NNSubRiemannian/D34CurieWeissIsingLandauAndCriticalSlowing.lean` (1359 lines | 4 theorems, 19 lemmas, 5 defs)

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

### `D35` — D35 (P1 Flagship #3, Stage 1): Initial Tangent-Space XOR Hardness & Gated-Tanh Signal Alignment
*File*: `TheoryLab/NNSubRiemannian/D35NonlinearXORSeparation.lean` (6775 lines | 19 theorems, 58 lemmas, 31 defs)

```lean
theorem bessel_walsh_pair_projection_bound {d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d → Bool))) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s => s.card = 2),
      ‖V.starProjection (toL2 (walsh S))‖ ^ 2 ≤ (Module.finrank ℝ V : ℝ)

theorem tangent_subspace_xor_expect_bound {d m : ℕ} {σ : ℝ → ℝ}
    {μ : MeasureTheory.Measure ((Fin m → ℝ) × (Fin m → Fin d → ℝ))}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hexch : ∀ π : Equiv.Perm (Fin d), MeasureTheory.MeasurePreserving (permInit π) μ μ)
    (hmeas : ∀ S : Finset (Fin d), S.card = 2 →
      MeasureTheory.AEStronglyMeasurable
        (fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2) μ)
    {p q : Fin d} (hpq : p ≠ q) :
    ∫ ω, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh {p, q}))‖ ^ 2 ∂μ ≤
      ((1 + m * (d + 1) : ℕ) : ℝ) / ((d.choose 2 : ℕ) : ℝ)

theorem tangent_class_xor_risk_markov_bound {d m : ℕ} {σ : ℝ → ℝ}
    {μ : MeasureTheory.Measure ((Fin m → ℝ) × (Fin m → Fin d → ℝ))}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hexch : ∀ π : Equiv.Perm (Fin d), MeasureTheory.MeasurePreserving (permInit π) μ μ)
    (hmeas : ∀ S : Finset (Fin d), S.card = 2 →
      MeasureTheory.AEStronglyMeasurable
        (fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2) μ)
    {p q : Fin d} (hpq : p ≠ q) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∃ g : (Fin d → Bool) → ℝ,
        toL2 g ∈ initTangentSubspace σ ω ∧
        bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - t} ≤
      (((1 + m * (d + 1) : ℕ) : ℝ) / ((d.choose 2 : ℕ) : ℝ)) / t

theorem tangent_class_xor_risk_asymptotic {d : ℕ} (hd : 1216 ^ 4 ≤ d) {σ : ℝ → ℝ}
    {μ : MeasureTheory.Measure ((Fin ⌈8 * Real.log (d : ℝ)⌉₊ → ℝ) ×
      (Fin ⌈8 * Real.log (d : ℝ)⌉₊ → Fin d → ℝ))}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hexch : ∀ π : Equiv.Perm (Fin d), MeasureTheory.MeasurePreserving (permInit π) μ μ)
    (hmeas : ∀ S : Finset (Fin d), S.card = 2 →
      MeasureTheory.AEStronglyMeasurable
        (fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2) μ)
    {p q : Fin d} (hpq : p ≠ q) :
    μ.real {ω | ∃ g : (Fin d → Bool) → ℝ,
        toL2 g ∈ initTangentSubspace σ ω ∧
        bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - (Real.log (d : ℝ))⁻¹} ≤
      (d : ℝ) ^ (-(1 / 4 : ℝ))

theorem gatedTanh_quad_approx_bound (z : ℝ) :
    0 ≤ z ^ 2 - gatedTanh z ∧ z ^ 2 - gatedTanh z ≤ z ^ 4 / 3

theorem gatedTanh_deriv_lin_approx_bound (z : ℝ) :
    |deriv gatedTanh z - 2 * z| ≤ (4 / 3 : ℝ) * |z| ^ 3

theorem xor_readout_alignment_bound {d : ℕ} (w : Fin d → ℝ) {p q : Fin d} (hpq : p ≠ q) :
    |bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q}) - 2 * w p * w q| ≤
      3 * (∑ k : Fin d, w k ^ 2) ^ 2

theorem xor_weight_alignment_bound {d : ℕ} (w : Fin d → ℝ) (q : Fin d) :
    |bInner (fun x => deriv gatedTanh (linPre w x)) (fun x => sgnB (x q)) - 2 * w q| ≤
      4 * (Real.sqrt (∑ k : Fin d, w k ^ 2)) ^ 3

theorem xor_two_coord_alignment_pos {d : ℕ} {w : Fin d → ℝ} {p q : Fin d}
    (hpq : p ≠ q) (hsupp : ∀ k : Fin d, k ≠ p → k ≠ q → w k = 0)
    (hpos : 0 < w p * w q) :
    bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q}) =
      (gatedTanh (w p + w q) - gatedTanh (w p - w q)) / 2 ∧
    0 < bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q})

theorem d35_stage1_witness :
    ((1 + 1 * (10 + 1) : ℕ) : ℝ) / ((Nat.choose 10 2 : ℕ) : ℝ) = 4 / 15 ∧
    gatedTanh 0 = 0 ∧
    deriv gatedTanh 0 = 0 ∧
    deriv (deriv gatedTanh) 0 = 2 ∧
    gatedTanh (Real.log 2) = (2 * Real.log 2) / (1 + Real.exp (-2 * Real.log 2)) - Real.log 2 ∧
    let w : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
    bInner (fun x => gatedTanh (linPre w x)) (walsh {(0 : Fin 4), 1}) = gatedTanh 1 / 2 ∧
    0 < bInner (fun x => gatedTanh (linPre w x)) (walsh {(0 : Fin 4), 1})

theorem deriv_gatedTanh_taylor2 (z δ : ℝ) :
    |deriv gatedTanh (z + δ) - deriv gatedTanh z - deriv (deriv gatedTanh) z * δ| ≤ 5 * δ ^ 2

theorem hasDerivAt_empLoss_A {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) (r : Fin m) :
    HasDerivAt (fun t : ℝ => empLoss S p q (Function.update a r t) W)
      (empGradA S p q a W r) (a r)

theorem hasDerivAt_empLoss_W {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) (r : Fin m) (j : Fin d) :
    HasDerivAt (fun t : ℝ => empLoss S p q a (Function.update W r (Function.update (W r) j t)))
      (empGradW S p q a W r j) (W r j)

theorem targetMat_symm_perturbation_spectrum {d : ℕ} {p q : Fin d} (hpq : p ≠ q)
    {M : Matrix (Fin d) (Fin d) ℝ} (hSymm : M.IsHermitian)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 4)
    (hpert : ∀ u : Fin d → ℝ, vecNormSq ((M - targetMat p q).mulVec u) ≤ ε ^ 2 * vecNormSq u) :
    ∃ (kpos kneg : Fin d) (spos sneg : ℝ),
      kpos ≠ kneg ∧ (spos = 1 ∨ spos = -1) ∧ (sneg = 1 ∨ sneg = -1) ∧
      |hSymm.eigenvalues kpos - 1| ≤ ε ∧
      |hSymm.eigenvalues kneg + 1| ≤ ε ∧
      vecNorm (fun j => spos * hSymm.eigenvectorBasis kpos j - sigVec p q 1 j) ≤ 3 * ε ∧
      vecNorm (fun j => sneg * hSymm.eigenvectorBasis kneg j - sigVec p q (-1) j) ≤ 3 * ε ∧
      (∀ k : Fin d, k ≠ kpos → k ≠ kneg → |hSymm.eigenvalues k| ≤ ε)

theorem init_good_neuron_counts_tail {d m : ℕ} (hd : 2 ≤ d)
    (hm : 8 * Real.log (d : ℝ) ≤ (m : ℝ)) {p q : Fin d} (hpq : p ≠ q) :
    let mPos := fun z : (Fin m → Bool) × (Fin m → Fin d → Bool) =>
      (Finset.univ.filter (fun r : Fin m => z.1 r = false)).card
    let nGoodP := fun z : (Fin m → Bool) × (Fin m → Fin d → Bool) =>
      (Finset.univ.filter (fun r : Fin m => z.1 r = false ∧ z.2 r p = z.2 r q)).card
    let nGoodM := fun z : (Fin m → Bool) × (Fin m → Fin d → Bool) =>
      (Finset.univ.filter (fun r : Fin m => z.1 r = true ∧ z.2 r p ≠ z.2 r q)).card
    (d35InitCodeMeas d m).real
      {z | (mPos z : ℝ) < (m : ℝ) / 4 ∨ (3 * (m : ℝ)) / 4 < (mPos z : ℝ) ∨
           (nGoodP z : ℝ) < (m : ℝ) / 16 ∨ (nGoodM z : ℝ) < (m : ℝ) / 16} ≤
      6 * (d : ℝ) ^ (-(3 / 4 : ℝ))

theorem d35_phase1_full_gd_tracking {d m n : ℕ}
    (hd_large : Real.exp 20000 ≤ (d : ℝ)) (hm : 1 ≤ m)
    (hn : (d : ℝ) * (Real.log (d : ℝ)) ^ 2 ≤ (n : ℝ))
    {p q : Fin d} (hpq : p ≠ q)
    (S : Fin n → Fin d → Bool)
    (z : (Fin m → Bool) × (Fin m → Fin d → Bool))
    (ε : ℝ) (hε_eq : ε = 256 / Real.log (d : ℝ))
    (hSig : ∀ u : Fin d → ℝ,
      vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u) ≤
        ε ^ 2 * vecNormSq u)
    {kpos kneg : Fin d} {spos sneg : ℝ}
    (hkne : kpos ≠ kneg) (hspos : spos = 1 ∨ spos = -1) (hsneg : sneg = 1 ∨ sneg = -1)
    (hM_herm : (TheoryLab.Support.empQuadMat (walsh {p, q}) S).IsHermitian)
    (hlam_p : |hM_herm.eigenvalues kpos - 1| ≤ ε)
    (hlam_m : |hM_herm.eigenvalues kneg + 1| ≤ ε)
    (hlam_bulk : ∀ k : Fin d, k ≠ kpos → k ≠ kneg → |hM_herm.eigenvalues k| ≤ ε)
    (hvp_ip : ∀ l : Fin n,
      |dotProduct (fun j => spos * hM_herm.eigenvectorBasis kpos j) (xVec (S l))| ≤ 2)
    (hvm_ip : ∀ l : Fin n,
      |dotProduct (fun j => sneg * hM_herm.eigenvectorBasis kneg j) (xVec (S l))| ≤ 2)
    (hinit_p : ∀ r : Fin m,
      |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => spos * hM_herm.eigenvectorBasis kpos j)| ≤ 2 * d35InitWeightScale d)
    (hinit_m : ∀ r : Fin m,
      |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => sneg * hM_herm.eigenvectorBasis kneg j)| ≤ 2 * d35InitWeightScale d)
    (hinit_good_p : ∀ r : Fin m, z.1 r = false → z.2 r p = z.2 r q →
      d35InitWeightScale d ≤ |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => spos * hM_herm.eigenvectorBasis kpos j)|)
    (hinit_good_m : ∀ r : Fin m, z.1 r = true → z.2 r p ≠ z.2 r q →
      d35InitWeightScale d ≤ |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => sneg * hM_herm.eigenvectorBasis kneg j)|) :
    let T₁ := ⌈10 * Real.log (d : ℝ)⌉₊
    let a₀ := (d35InitEmbed d m z).1
    let W₀ := (d35InitEmbed d m z).2
    let W₁ := phase1Traj S p q a₀ W₀ T₁
    let vp : Fin d → ℝ := fun j => spos * hM_herm.eigenvectorBasis kpos j
    let vm : Fin d → ℝ := fun j => sneg * hM_herm.eigenvectorBasis kneg j
    (∀ r : Fin m,
      let vs := if z.1 r = false then vp else vm
      let α := dotProduct (W₁ r) vs
      |α| ≤ 3 * Real.exp 1800 / Real.sqrt (d : ℝ) ∧
      vecNorm (fun j => W₁ r j - α * vs j) ≤
        8000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ))) ∧
    (∀ r : Fin m,
      (z.1 r = false ∧ z.2 r p = z.2 r q) ∨ (z.1 r = true ∧ z.2 r p ≠ z.2 r q) →
      let vs := if z.1 r = false then vp else vm
      (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤ |dotProduct (W₁ r) vs|)

theorem d35_phase2_readout_risk {d m n T₂ : ℕ}
    (hd_large : Real.exp (Real.exp (Real.exp 10000)) ≤ (d : ℝ))
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hT₂_lo : 2 * Real.log (d : ℝ) - 1 ≤ (T₂ : ℝ))
    (hT₂_hi : (T₂ : ℝ) ≤ 2 * Real.log (d : ℝ) + 1)
    {p q : Fin d} (hpq : p ≠ q)
    (S : Fin n → Fin d → Bool)
    (a₀ : Fin m → ℝ) (ha₀ : ∀ r, |a₀ r| = ((d : ℝ) ^ 2)⁻¹)
    (signR : Fin m → Bool)
    (W₁ : Fin m → Fin d → ℝ)
    (vp vm : Fin d → ℝ)
    (ε : ℝ) (hε_eq : ε = 256 / Real.log (d : ℝ))
    (hvp_dist : vecNorm (fun j => vp j - sigVec p q 1 j) ≤ 3 * ε)
    (hvm_dist : vecNorm (fun j => vm j - sigVec p q (-1) j) ≤ 3 * ε)
    (hvp_ip : ∀ l : Fin n, |dotProduct (fun j => vp j - sigVec p q 1 j) (xVec (S l))| ≤ 1)
    (hvm_ip : ∀ l : Fin n, |dotProduct (fun j => vm j - sigVec p q (-1) j) (xVec (S l))| ≤ 1)
    (hSig : ∀ u : Fin d → ℝ,
      vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u) ≤
        ε ^ 2 * vecNormSq u)
    (hy_bal : |(n : ℝ)⁻¹ * ∑ l : Fin n, walsh {p, q} (S l)| ≤ ε)
    (hW_upper : ∀ r : Fin m,
      let vs := if signR r = false then vp else vm
      |dotProduct (W₁ r) vs| ≤ 3 * Real.exp 1800 / Real.sqrt (d : ℝ) ∧
      vecNorm (fun j => W₁ r j - dotProduct (W₁ r) vs * vs j) ≤
        8000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ)))
    (hgood_p : (m : ℝ) / 16 ≤ ((Finset.univ.filter (fun r : Fin m =>
      signR r = false ∧ (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤
        |dotProduct (W₁ r) vp|)).card : ℝ))
    (hgood_m : (m : ℝ) / 16 ≤ ((Finset.univ.filter (fun r : Fin m =>
      signR r = true ∧ (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤
        |dotProduct (W₁ r) vm|)).card : ℝ)) :
    bExp (fun x => (netEval (phase2Traj S p q W₁ a₀ T₂) W₁ x - walsh {p, q} x) ^ 2) ≤
      (Real.log (d : ℝ))⁻¹

theorem d35_stage2_xor_separation :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ (p q : Fin d), p ≠ q →
      let m := ⌈8 * Real.log (d : ℝ)⌉₊
      let n := ⌈(d : ℝ) * (Real.log (d : ℝ)) ^ 2⌉₊
      let T := ⌈12 * Real.log (d : ℝ)⌉₊
      let T₁ := ⌈10 * Real.log (d : ℝ)⌉₊
      let T₂ := T - T₁
      let Ω_S := Fin n → Fin d → Bool
      let Ω_z := (Fin m → Bool) × (Fin m → Fin d → Bool)
      let bad : Set (Ω_S × Ω_z) := {sz |
        ¬(let θ₀ := d35InitEmbed d m sz.2
          let θT := d35FullTraj sz.1 p q T₁ T₂ θ₀.1 θ₀.2
          bExp (fun x => (netEval θT.1 θT.2 x - walsh {p, q} x) ^ 2) ≤ (Real.log (d : ℝ))⁻¹ ∧
          ∀ g : (Fin d → Bool) → ℝ,
            toL2 g ∈ initTangentSubspace gatedTanh θ₀ →
            1 - (Real.log (d : ℝ))⁻¹ ≤ bExp (fun x => (g x - walsh {p, q} x) ^ 2))}
      (((Finset.univ.filter (fun sz : Ω_S × Ω_z => sz ∈ bad)).card : ℝ) /
        (Fintype.card (Ω_S × Ω_z) : ℝ)) ≤ (d : ℝ) ^ (-(1 / 4 : ℝ))

theorem d35_stage2_witness :
    TheoryLab.Support.expQuadMat (d

```

### `D36` — D36 (`D-5`, `D-4` | `D01 × D30 × E04`): — End-to-End Two-Stage Dynamical Grokking Transition Under Full-Batch GD + Weight Decay
*File*: `TheoryLab/NNSubRiemannian/D36GrokkingDynamicalTransition.lean` (1855 lines | 12 theorems, 6 lemmas, 10 defs)

```lean
theorem hasDerivAt_grokLoss_ug {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (yTr : Fin n → ℝ) (lam : ℝ) (θ : GrokParams n) :
    HasDerivAt (fun t : ℝ => grokLoss φ xTr yTr lam ⟨t, θ.vg, θ.u, θ.v⟩)
      ((2 / (n : ℝ)) * (∑ i : Fin n, (grokNet φ xTr θ (xTr i) - yTr i) * φ (xTr i)) * θ.ug +
        lam * θ.ug) θ.ug

theorem hasDerivAt_grokLoss_vg {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (yTr : Fin n → ℝ) (lam : ℝ) (θ : GrokParams n) :
    HasDerivAt (fun t : ℝ => grokLoss φ xTr yTr lam ⟨θ.ug, t, θ.u, θ.v⟩)
      (-(2 / (n : ℝ)) * (∑ i : Fin n, (grokNet φ xTr θ (xTr i) - yTr i) * φ (xTr i)) * θ.vg +
        lam * θ.vg) θ.vg

theorem hasDerivAt_grokLoss_u {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (hinj : Function.Injective xTr)
    (yTr : Fin n → ℝ) (lam : ℝ) (θ : GrokParams n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => grokLoss φ xTr yTr lam ⟨θ.ug, θ.vg, Function.update θ.u i t, θ.v⟩)
      ((2 / (n : ℝ)) * (grokNet φ xTr θ (xTr i) - yTr i) * θ.u i + lam * θ.u i) (θ.u i)

theorem hasDerivAt_grokLoss_v {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (hinj : Function.Injective xTr)
    (yTr : Fin n → ℝ) (lam : ℝ) (θ : GrokParams n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => grokLoss φ xTr yTr lam ⟨θ.ug, θ.vg, θ.u, Function.update θ.v i t⟩)
      (-(2 / (n : ℝ)) * (grokNet φ xTr θ (xTr i) - yTr i) * θ.v i + lam * θ.v i) (θ.v i)

theorem grokFullGD_sign_gauge_reduction {α : Type*} [DecidableEq α] {n : ℕ}
    (hn : 0 < n) (φ : α → ℝ) (hφ : ∀ x, φ x ^ 2 = 1)
    (xTr : Fin n → α) (hinj : Function.Injective xTr)
    (xTe : α) (hdisj : ∀ i : Fin n, xTe ≠ xTr i)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (η lam : ℝ) (st₀ : ℝ × ℝ × ℝ × ℝ) :
    let yTr : Fin n → ℝ := fun i => s * φ (xTr i)
    let yTe : ℝ := s * φ xTe
    let full := fun t : ℕ => (grokFullStep φ xTr yTr η lam)^[t] (signGauge φ xTr s st₀)
    let red := fun t : ℕ => (grokRedStep n η lam)^[t] st₀
    (∀ t : ℕ, full t = signGauge φ xTr s (red t)) ∧
    (∀ t : ℕ, grokTrainLoss φ xTr yTr (full t) =
      (1 / 2 : ℝ) * (1 - ((red t).1 ^ 2 - (red t).2.1 ^ 2) -
        ((red t).2.2.1 ^ 2 - (red t).2.2.2 ^ 2)) ^ 2) ∧
    (∀ t : ℕ, grokTestLoss φ xTr xTe yTe (full t) =
      (1 / 2 : ℝ) * (1 - ((red t).1 ^ 2 - (red t).2.1 ^ 2)) ^ 2)

theorem grok_no_wd_never_generalizes {n : ℕ} (hn : 1 ≤ n)
    {η r₀ m₀ : ℝ} (hη : 0 < η) (hr₀ : 0 < r₀) (hm₀ : 0 < m₀)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    (hsmall : r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n ≤ 1) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η 0)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    (∀ t : ℕ, 0 ≤ E t ∧ E t ≤ 1) ∧
    (∀ t : ℕ, E t ≤ (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ t) ∧
    (∀ t : ℕ, (traj t).1 ≤ r₀ * ((traj t).2.2.1 / m₀) ^ n) ∧
    (∀ t : ℕ, G t ≤ r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n) ∧
    (∀ t : ℕ, (1 / 2 : ℝ) * (1 - r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n) ^ 2 ≤
      (1 / 2 : ℝ) * (1 - G t) ^ 2)

theorem grok_wd_global_invariants {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hnlam : (n : ℝ) * lam ≤ 1 / 2)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η lam)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    ∀ t : ℕ,
      0 < (traj t).1 ∧ 0 ≤ (traj t).2.1 ∧ (traj t).2.1 ≤ (traj t).1 ∧
      (traj t).2.1 ≤ r₀ * (1 - η * lam) ^ t ∧
      0 < (traj t).2.2.1 ∧ 0 ≤ (traj t).2.2.2 ∧ (traj t).2.2.2 ≤ (traj t).2.2.1 ∧
      (traj t).2.2.2 ≤ m₀ * (1 - η * lam) ^ t ∧
      0 ≤ G t ∧ G t ≤ 1 ∧ 0 ≤ M t ∧ M t ≤ 1 ∧
      0 ≤ E t ∧ E t ≤ 1 ∧
      (traj t).1 ^ 2 ≤ 1 + r₀ ^ 2 ∧
      (traj t).2.2.1 ^ 2 ≤ 1 + m₀ ^ 2 ∧
      (traj t).2.2.1 * r₀ ≤ m₀ * (traj t).1

theorem grok_phase1_fast_memorization {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hnlam : (n : ℝ) * lam ≤ 1 / 2)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    {T_mem : ℕ} (hT_mem : (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ T_mem ≤ 2 * η * lam) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η lam)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    ∀ t : ℕ, T_mem ≤ t → E t ≤ (n : ℝ) * lam / 2 + 2 * η * lam

theorem grok_phase2_plateau {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ δ_te : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hnlam : (n : ℝ) * lam ≤ 1 / 2)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀) (hδ_le : δ_te ≤ 1)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    {T_mem T_plat : ℕ} (hT_mem : (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ T_mem ≤ 2 * η * lam)
    (hplat : r₀ ^ 2 * (1 + 2 * η) ^ (2 * T_mem) *
      (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (2 * (T_plat - T_mem)) ≤ δ_te) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η lam)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    ∀ t : ℕ, T_mem ≤ t → t ≤ T_plat →
      (1 / 2 : ℝ) * E t ^ 2 ≤ (1 / 2 : ℝ) * ((n : ℝ) * lam / 2 + 2 * η * lam) ^ 2 ∧
      G t ≤ δ_te ∧
      (1 / 2 : ℝ) * (1 - δ_te) ^ 2 ≤ (1 / 2 : ℝ) * (1 - G t) ^ 2

theorem grok_phase3_delayed_generalization {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ ε ε_M : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hnlam : (n : ℝ) * lam ≤ 1 / 2)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀) (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    (hεM0 : 0 < ε_M) (hεM_le : ε_M ≤ 1 / 4)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    {T_mem T_dec T_r T_M T_fin : ℕ}
    (hT_mem : (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ T_mem ≤ 2 * η * lam)
    (hT_dec : 4 * (r₀ ^ 2 + m₀ ^ 2 / (n : ℝ)) * (1 - η * lam) ^ (2 * T_dec) ≤ ε)
    (hT_r : (1 - η) ^ T_r ≤ 2 * ε)
    (hT_rec_le : max T_mem T_dec + T_r ≤ T_M)
    (hT_M : (1 + r₀ ^ 2) * (m₀ / r₀) ^ 2 *
      (1 - η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ))) ^ (2 * (T_M - (max T_mem T_dec + T_r))) ≤ ε_M)
    (hT_fin : (1 - η) ^ T_fin * ((n : ℝ) * lam / 2 + 2 * η * lam) ≤ lam * ε_M) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η lam)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    let T_grok := T_M + T_fin
    ∀ t : ℕ, T_grok ≤ t →
      M t ≤ ε_M ∧
      lam / 2 - 2 * lam * ε ≤ E t ∧
      E t ≤ lam / 2 + 3 * lam * ε_M ∧
      1 - lam / 2 - (1 + 3 * lam) * ε_M ≤ G t ∧
      (1 / 2 : ℝ) * E t ^ 2 ≤ (1 / 2 : ℝ) * (lam / 2 + 3 * lam * ε_M) ^ 2 ∧
      (1 / 2 : ℝ) * (1 - G t) ^ 2 ≤ (1 / 2 : ℝ) * (lam / 2 + (1 + 3 * lam) * ε_M) ^ 2

theorem d36_grokking_witness :
    let r0 : ℝ := 1 / 10 ^ 12
    let traj0 := fun t => (grokRedStep 10 (1 / 20) 0)^[t] (r0, r0, 4, 4)
    let trajW := fun t => (grokRedStep 10 (1 / 20) (1 / 50))^[t] (r0, r0, 4, 4)
    let G := fun (tr : ℕ → ℝ × ℝ × ℝ × ℝ) t => (tr t).1 ^ 2 - (tr t).2.1 ^ 2
    let M := fun (tr : ℕ → ℝ × ℝ × ℝ × ℝ) t => (tr t).2.2.1 ^ 2 - (tr t).2.2.2 ^ 2
    let E := fun (tr : ℕ → ℝ × ℝ × ℝ × ℝ) t => 1 - G tr t - M tr t
    ((1 / 2 : ℝ) * E traj0 18 ^ 2 < 1 / 1000 ∧
      ∀ t : ℕ, (49 / 100 : ℝ) < (1 / 2 : ℝ) * (1 - G traj0 t) ^ 2) ∧
    ((∀ t : ℕ, 18 ≤ t → (1 / 2 : ℝ) * E trajW t ^ 2 < 6 / 1000) ∧
      (∀ t : ℕ, 18 ≤ t → t ≤ 2000 → (49 / 100 : ℝ) < (1 / 2 : ℝ) * (1 - G trajW t) ^ 2) ∧
      (∃ T_grok : ℕ, ∀ t : ℕ, T_grok ≤ t →
        M trajW t ≤ 1 / 1000 ∧
        (1 / 2 : ℝ) * E trajW t ^ 2 < 1 / 1000 ∧
        (1 / 2 : ℝ) * (1 - G trajW t) ^ 2 < 1 / 1000))

theorem d36_zmod4_gauge_witness (t : ℕ) :
    let xTr : Fin 10 → ZMod 4 × ZMod 4 :=
      ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1)]
    let xTe : ZMod 4 × ZMod 4 := (3, 3)
    let r0 : ℝ := 1 / 10 ^ 12
    let yTr : Fin 10 → ℝ := fun i => -1 * modParityFeature 2 (xTr i)
    let init : GrokParams 10 := ⟨r0, r0, fun _ => 4, fun _ => 4⟩
    let full := (grokFullStep (modParityFeature 2) xTr yTr (1 / 20) (1 / 50))^[t] init
    let red := (grokRedStep 10 (1 / 20) (1 / 50))^[t] (r0, r0, 4, 4)
    grokTestLoss (modParityFeature 2) xTr xTe (-1 * modParityFeature 2 xTe) full =
      (1 / 2 : ℝ) * (1 - (red.1 ^ 2 - red.2.1 ^ 2)) ^ 2

```

### `D37` — D37 (`D-2` | `D03 × A06`): — Coupled Multi-Layer Attention + Residual MLP Token Rank Dynamics, Softmax Cubic Collapse & Trained Conservation
*File*: `TheoryLab/NNSubRiemannian/D37CoupledAttnMLPRankDynamics.lean` (1531 lines | 17 theorems, 16 lemmas, 9 defs)

```lean
theorem tokenStd_map_lip {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} {L_f : ℝ} (hL : 0 ≤ L_f)
    (hlip : ∀ u v : E, ‖f u - f v‖ ≤ L_f * ‖u - v‖)
    (x : Fin T → E) :
    tokenStd (fun i => f (x i)) ≤ L_f * tokenStd x

theorem tokenStd_map_antiLip {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} {μ_f : ℝ} (hμ : 0 ≤ μ_f)
    (hanti : ∀ u v : E, μ_f * ‖u - v‖ ≤ ‖f u - f v‖)
    (x : Fin T → E) :
    μ_f * tokenStd x ≤ tokenStd (fun i => f (x i))

theorem mlpSubStep_coexp_lower {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E → E} {β μ_M : ℝ} (hβ : 0 ≤ β) (hdisc : 0 ≤ 1 + 2 * β * μ_M)
    (hcoexp : ∀ u v : E, μ_M * ‖u - v‖ ^ 2 ≤ inner ℝ (u - v) (M u - M v))
    (y : Fin T → E) :
    Real.sqrt (1 + 2 * β * μ_M) * tokenStd y ≤ tokenStd (fun i => y i + β • M (y i))

theorem coupled_attn_mlp_collapse_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (V M : ℕ → E → E) (α β : ℕ → ℝ)
    {m L_V L_M r : ℝ}
    (hm : 0 ≤ m) (hLV : 0 ≤ L_V) (hLM : 0 ≤ L_M) (hr : 0 ≤ r)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcol : ∀ ℓ j, ∑ i, A ℓ i j = 1)
    (hfloor : ∀ ℓ i j, m ≤ A ℓ i j)
    (hVlip : ∀ ℓ u v, ‖V ℓ u - V ℓ v‖ ≤ L_V * ‖u - v‖)
    (hMlip : ∀ ℓ u v, ‖M ℓ u - M ℓ v‖ ≤ L_M * ‖u - v‖)
    (hα0 : ∀ ℓ, 0 ≤ α ℓ) (hα1 : ∀ ℓ, α ℓ ≤ 1)
    (hrate : ∀ ℓ, (1 + |β ℓ| * L_M) * ((1 - α ℓ) + α ℓ * (1 - (T : ℝ) * m) * L_V) ≤ r)
    (x₀ : Fin T → E) (L : ℕ) :
    tokenVar (transIter A V M α β x₀ L) ≤ r ^ (2 * L) * tokenVar x₀

theorem coupled_attn_mlp_coexp_lower_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (V M : ℕ → E → E) (α β : ℕ → ℝ)
    {C_col L_V μ_M ρ : ℝ}
    (hC : 0 ≤ C_col) (hLV : 0 ≤ L_V) (hρ : 0 ≤ ρ)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcol : ∀ ℓ j, ∑ i, A ℓ i j ≤ C_col)
    (hVlip : ∀ ℓ u v, ‖V ℓ u - V ℓ v‖ ≤ L_V * ‖u - v‖)
    (hMco : ∀ ℓ u v, μ_M * ‖u - v‖ ^ 2 ≤ inner ℝ (u - v) (M ℓ u - M ℓ v))
    (hα0 : ∀ ℓ, 0 ≤ α ℓ) (hα1 : ∀ ℓ, α ℓ ≤ 1)
    (hβ0 : ∀ ℓ, 0 ≤ β ℓ) (hdisc : ∀ ℓ, 0 ≤ 1 + 2 * β ℓ * μ_M)
    (hrate : ∀ ℓ, ρ ≤ Real.sqrt (1 + 2 * β ℓ * μ_M) * (1 - α ℓ - α ℓ * Real.sqrt C_col * L_V))
    (x₀ : Fin T → E) (L : ℕ) :
    ρ ^ (2 * L) * tokenVar x₀ ≤ tokenVar (transIter A V M α β x₀ L)

theorem mlpSubStep_lip_lower {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E → E} {β L_M : ℝ} (hβ : 0 ≤ β) (_hLM : 0 ≤ L_M) (hβLM : β * L_M ≤ 1)
    (hlip : ∀ u v : E, ‖M u - M v‖ ≤ L_M * ‖u - v‖)
    (y : Fin T → E) :
    (1 - β * L_M) * tokenStd y ≤ tokenStd (mlpSubStep M β y)

theorem coupled_attn_mlp_resnet_diversity_floor {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (V M : ℕ → E → E)
    {C_col L_V L_M : ℝ} (hC : 0 ≤ C_col) (hLV : 0 ≤ L_V) (hLM : 0 ≤ L_M)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcol : ∀ ℓ j, ∑ i, A ℓ i j ≤ C_col)
    (hVlip : ∀ ℓ u v, ‖V ℓ u - V ℓ v‖ ≤ L_V * ‖u - v‖)
    (hMlip : ∀ ℓ u v, ‖M ℓ u - M ℓ v‖ ≤ L_M * ‖u - v‖)
    {L : ℕ} (hL_big : 2 * (1 + Real.sqrt C_col * L_V + L_M) ≤ (L : ℝ))
    (x₀ : Fin T → E) :
    Real.exp (-4 * (1 + Real.sqrt C_col * L_V + L_M)) * tokenVar x₀ ≤
      tokenVar (transIter A V M (fun _ => (L : ℝ)⁻¹) (fun _ => (L : ℝ)⁻¹) x₀ L)

theorem selfAttnWeight_qkNorm_floor {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E) {B : ℝ} (hB : ∀ i j, |β * inner ℝ (x i) (x j)| ≤ B)
    (i j : Fin T) :
    ((T : ℝ) * Real.exp (2 * B))⁻¹ ≤ selfAttnWeight β x i j

theorem selfAttn_quadratic_collapse_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E) {R : ℝ} (hR : 0 ≤ R) (hnorm : ∀ i, ‖x i‖ ≤ R)
    (hsmall : 4 * |β| * R * tokenStd x ≤ 1) :
    tokenVar (selfAttnApply β x) ≤ 32 * β ^ 2 * R ^ 2 * tokenVar x ^ 2

theorem selfAttn_cubic_collapse_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E)
    (horth : ∀ i : Fin T, inner ℝ (tokenMean x) (x i - tokenMean x) = 0)
    (hsmall : 8 * |β| * tokenVar x ≤ 1) :
    tokenVar (selfAttnApply β x) ≤ (64 * β ^ 2 / (T : ℝ)) * tokenVar x ^ 3

theorem selfAttn_balanced_tokens_exact {K : ℕ} (hK : 0 < K)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β m r : ℝ) (μ δ : E) (s : Fin (2 * K) → ℝ)
    (hpm : ∀ i, s i = 1 ∨ s i = -1)
    (hbal : (Finset.univ.filter (fun i => s i = 1)).card = K)
    (hμδ : inner ℝ μ δ = 0)
    (hδ : ‖δ‖ ^ 2 = r ^ 2) :
    let x : Fin (2 * K) → E := fun i => μ + s i • δ
    (∀ i j, selfAttnWeight β x i j =
      ((2 * K : ℕ) : ℝ)⁻¹ * (1 + s i * s j * Real.tanh (β * r ^ 2))) ∧
    (∀ i, selfAttnApply β x i = μ + (Real.tanh (β * r ^ 2) * s i) • δ) ∧
    (tokenVar (selfAttnApply β x) = Real.tanh (β * r ^ 2) ^ 2 * tokenVar x) ∧
    (tokenVar (transBlockStep (selfAttnWeight β x) id id 1 m x) =
      (1 + m) ^ 2 * Real.tanh (β * r ^ 2) ^ 2 * tokenVar x)

theorem coupledDiscLoss_eq_and_grads {K : ℕ} (hK : 0 < K)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Fin (2 * K) → ℝ) (δ : E) (c r β m : ℝ)
    (hpm : ∀ i, s i = 1 ∨ s i = -1)
    (hbal : (Finset.univ.filter (fun i => s i = 1)).card = K)
    (hδ : ‖δ‖ ^ 2 = r ^ 2) :
    (coupledDiscLoss s δ c β m =
      (K : ℝ) * r ^ 2 * ((1 + m) * Real.tanh (β * r ^ 2) - c) ^ 2) ∧
    HasDerivAt (fun β' => coupledDiscLoss s δ c β' m)
      (-(2 * (K : ℝ) * r ^ 4 * (1 + m) * ((Real.cosh (β * r ^ 2)) ^ 2)⁻¹ *
        (c - (1 + m) * Real.tanh (β * r ^ 2)))) β ∧
    HasDerivAt (fun m' => coupledDiscLoss s δ c β m')
      (-(2 * (K : ℝ) * r ^ 2 * Real.tanh (β * r ^ 2) *
        (c - (1 + m) * Real.tanh (β * r ^ 2)))) m

theorem coupled_attn_mlp_hyperbolic_conservation
    {β m R : ℝ → ℝ} {r : ℝ}
    (hβ : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt β (R t * (1 + m t) * r ^ 2 * ((Real.cosh (β t * r ^ 2)) ^ 2)⁻¹) t)
    (hm : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt m (R t * Real.tanh (β t * r ^ 2)) t) :
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s => Real.sinh (β s * r ^ 2) ^ 2 - r ^ 4 * (1 + m s) ^ 2) 0 t) ∧
    (∀ t : ℝ, 0 ≤ t →
      Real.sinh (β t * r ^ 2) ^ 2 - r ^ 4 * (1 + m t) ^ 2 =
        Real.sinh (β 0 * r ^ 2) ^ 2 - r ^ 4 * (1 + m 0) ^ 2) ∧
    (r ≠ 0 → β 0 = 0 → m 0 = 0 → ∀ t : ℝ, 0 ≤ t → 1 ≤ (1 + m t) ^ 2)

theorem coupled_diversity_preservation_mlp_req {β m r V₀ : ℝ} (hV : 0 < V₀)
    (hkeep : V₀ ≤ (1 + m) ^ 2 * Real.tanh (β * r ^ 2) ^ 2 * V₀) :
    Real.tanh (β * r ^ 2) ≠ 0 ∧ 1 < |1 + m| ∧ (|Real.tanh (β * r ^ 2)|)⁻¹ ≤ |1 + m|

theorem causal_coupled_collapse_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (M : ℕ → E → E) (α β : ℕ → ℝ)
    {m L_M r : ℝ} (_hm : 0 ≤ m) (hLM : 0 ≤ L_M) (hr : 0 ≤ r)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcausal : ∀ ℓ (i j : Fin T), i.val < j.val → A ℓ i j = 0)
    (hbos : ∀ ℓ i, m ≤ A ℓ i ⟨0, hT⟩)
    (hMlip : ∀ ℓ u v, ‖M ℓ u - M ℓ v‖ ≤ L_M * ‖u - v‖)
    (hα0 : ∀ ℓ, 0 ≤ α ℓ) (hα1 : ∀ ℓ, α ℓ ≤ 1) (hβ0 : ∀ ℓ, 0 ≤ β ℓ)
    (hrate : ∀ ℓ, (1 + β ℓ * L_M) * (1 - α ℓ * m) ≤ r)
    (x₀ : Fin T → E) (L : ℕ) :
    bosMaxDist hT (transIter A (fun _ => id) M α β x₀ L) ≤ r ^ L * bosMaxDist hT x₀

theorem causal_coupled_resnet_floor {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (M : ℕ → E → E)
    {L_M : ℝ} (hLM : 0 ≤ L_M)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcausal : ∀ ℓ (i j : Fin T), i.val < j.val → A ℓ i j = 0)
    (hMlip : ∀ ℓ u v, ‖M ℓ u - M ℓ v‖ ≤ L_M * ‖u - v‖)
    {L : ℕ} (hL4 : 4 ≤ L) (hLLM : 2 * L_M ≤ (L : ℝ))
    (x₀ : Fin T → E) :
    Real.exp (-4 - 2 * L_M) * bosMaxDist hT x₀ ≤
      bosMaxDist hT (transIter A (fun _ => id) M (fun _ => (L : ℝ)⁻¹) (fun _ => (L : ℝ)⁻¹) x₀ L)

theorem d37_coupled_attn_mlp_witness :
    (let A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3 / 4 else 1 / 4
     let x₀ : Fin 2 → ℝ := ![1, -1]
     (∀ L : ℕ, tokenVar (transIter (fun _ => A) (fun _ => id) (fun _ => id)
         (fun _ => 1) (fun _ => 1 / 2) x₀ L) ≤ (3 / 4 : ℝ) ^ (2 * L) * tokenVar x₀) ∧
     (∀ L : ℕ, (5 / 4 : ℝ) ^ (2 * L) * tokenVar x₀ ≤
       tokenVar (transIter (fun _ => A) (fun _ => id) (fun _ => id)
         (fun _ => 1) (fun _ => 3 / 2) x₀ L))) ∧
    (let x : Fin 2 → ℝ := ![1 / 4, -1 / 4]
     tokenVar x = 1 / 16 ∧
     tokenVar (selfAttnApply 1 x) ≤ 1 / 4096) ∧
    (let s : Fin 4 → ℝ := fun i => if i.val < 2 then 1 else -1
     HasDerivAt (fun β' => coupledDiscLoss (K

```

### `D38` — D38 (`D-1` | `D01 × D08 × M31`): — Coupled Hierarchical Staircase Learning on `Bool^d` vs. Pure Leap-`K` Parity Saddle Trap
*File*: `TheoryLab/NNSubRiemannian/D38CoupledStaircaseLearning.lean` (1274 lines | 12 theorems, 2 lemmas, 13 defs)

```lean
theorem unifCube_stairChi_mul {d k₁ k₂ : ℕ} (hk₁ : k₁ ≤ d) (hk₂ : k₂ ≤ d) :
    unifCube d (fun x => stairChi k₁ x * stairChi k₂ x) = if k₁ = k₂ then 1 else 0

theorem staircase_pop_loss_exact {K d : ℕ} (hKd : K ≤ d) (α w : Fin K → ℝ) :
    (1 / 2 : ℝ) * unifCube d (fun x => (stairNet w x - stairTarget α x) ^ 2) =
      staircaseLoss α w

theorem leap_pop_loss_exact {K d : ℕ} (hKd : K ≤ d) (a : ℝ) (w : Fin K → ℝ) :
    (1 / 2 : ℝ) * unifCube d (fun x => (prefixProdW w (K - 1) * stairChi K x - a * stairChi K x) ^ 2) =
      leapLoss a w

theorem hasDerivAt_staircaseLoss {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) :
    HasDerivAt (fun s => staircaseLoss α (Function.update w i s)) (-(stairNegGrad α w i)) (w i)

theorem hasDerivAt_leapLoss {K : ℕ} (hK : 1 ≤ K) (a : ℝ) (w : Fin K → ℝ) (i : Fin K) :
    HasDerivAt (fun s => leapLoss a (Function.update w i s))
      (-((a - prefixProdW w (K - 1)) * prodExcept w (K - 1) i)) (w i)

theorem staircase_exact_wavefront_separation {K : ℕ} {η : ℝ} {α : Fin K → ℝ}
    (hη : 0 < η) :
    (∀ t : ℕ, ∀ i : Fin K, t ≤ i.val → (stairGD η α)^[t] 0 i = 0) ∧
    ((∀ t : ℕ, t < K → ∀ m : Fin K, prefixProdW ((stairGD η α)^[t] 0) m.val < α m) →
      ∀ t : ℕ, t ≤ K → ∀ i : Fin K,
        0 ≤ (stairGD η α)^[t] 0 i ∧ (i.val < t → 0 < (stairGD η α)^[t] 0 i))

theorem leap_zero_trap {K : ℕ} (hK : 2 ≤ K) (η a : ℝ) :
    ∀ t : ℕ, (leapGD (K := K) η a)^[t] 0 = 0

theorem leap_gd_powerlaw_saddle_lower {K : ℕ} (hK : 3 ≤ K) {η ε : ℝ}
    (hη : 0 < η) (hη_le : η ≤ 1 / (K : ℝ)) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let m := K - 2
    let step := fun u : ℝ => u + η * (1 - u ^ K) * u ^ (K - 1)
    ∀ T : ℕ, (1 / 2 : ℝ) ≤ step^[T] ε →
      ((ε ^ m)⁻¹ - (2 : ℝ) ^ m) / ((m : ℝ) * η) ≤ (T : ℝ)

theorem staircase_pl_inequality {K : ℕ} (α : Fin K → ℝ) {δ M : ℝ}
    (hδ : 0 < δ) (hδM : δ ≤ M) {w : Fin K → ℝ}
    (hw_lo : ∀ i : Fin K, δ ≤ w i) (hw_hi : ∀ i : Fin K, w i ≤ M) :
    let B := (1 + M) ^ K
    let D := max 1 δ⁻¹
    let A := D ^ K * (1 + (K : ℝ) * B)
    let C := (1 / 2 : ℝ) * ∑ j : Fin K, A ^ (2 * (K - j.val))
    staircaseLoss α w ≤ C * ∑ i : Fin K, stairNegGrad α w i ^ 2

theorem staircase_active_exp_decay {K : ℕ} (α : Fin K → ℝ) {δ M : ℝ}
    (hδ : 0 < δ) (hδM : δ ≤ M) {w : ℝ → Fin K → ℝ}
    (hflow : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin K, HasDerivAt (fun s => w s i) (stairNegGrad α (w t) i) t)
    (hw_lo : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin K, δ ≤ w t i)
    (hw_hi : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin K, w t i ≤ M)
    (hK : 1 ≤ K) :
    let B := (1 + M) ^ K
    let D := max 1 δ⁻¹
    let A := D ^ K * (1 + (K : ℝ) * B)
    let C := (1 / 2 : ℝ) * ∑ j : Fin K, A ^ (2 * (K - j.val))
    ∀ t : ℝ, 0 ≤ t → staircaseLoss α (w t) ≤ Real.exp (-(1 / C) * t) * staircaseLoss α (w 0)

theorem staircase_k2_gd_from_zero {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 8) :
    let w : ℕ → Fin 2 → ℝ := fun t => (stairGD η ![1, 1])^[t] 0
    (∀ t : ℕ, InStairTrapezoid (w t)) ∧
    (∀ t : ℕ, staircaseLoss ![1, 1] (w t) ≤ (1 - η / 12) ^ t) ∧
    Tendsto (fun t : ℕ => staircaseLoss ![1, 1] (w t)) atTop (nhds 0) ∧
    Tendsto (fun t : ℕ => w t 0) atTop (nhds 1) ∧
    Tendsto (fun t : ℕ => w t 1) atTop (nhds 1)

theorem d38_coupled_staircase_witness :
    (∀ w : Fin 3 → ℝ,
      (1 / 2 : ℝ) * unifCube 3 (fun x => (stairNet w x - stairTarget ![1, 1, 1] x) ^ 2) =
        staircaseLoss ![1, 1, 1] w) ∧
    (let w := fun t => (stairGD (1 / 4) (![1, 1, 1] : Fin 3 → ℝ))^[t] 0
     w 1 0 = 1 / 4 ∧ w 1 1 = 0 ∧ w 1 2 = 0 ∧
     0 < w 2 1 ∧ w 2 2 = 0 ∧ 0 < w 3 2) ∧
    ((∀ t : ℕ, (leapGD (1 / 3) 1 : (Fin 3 → ℝ) → Fin 3 → ℝ)^[t] 0 = 0) ∧
     (∀ T : ℕ, (1 / 2 : ℝ) ≤ (fun u : ℝ => u + (1 / 3) * (1 - u ^ 3) * u ^ 2)^[T] (1 / 100) →
       (294 : ℝ) ≤ (T : ℝ))) ∧
    (∀ t : ℕ, staircaseLoss ![1, 1] ((stairGD (1 / 8) ![1, 1])^[t] 0) ≤ (95 / 96 : ℝ) ^ t)

```

### `D39` — D39 (`D-4` | `D05 × D09 × M16` | High-Dimensional Isotropic Ridge & Ridgeless Double Descent)
*File*: `TheoryLab/NNSubRiemannian/D39HighDimDoubleDescent.lean` (974 lines | 24 theorems, 3 lemmas, 9 defs)

```lean
theorem mpCompNeg_pos {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    0 < mpCompNeg γ lam

theorem mpCompNeg_quad {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    let v := mpCompNeg γ lam
    lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0

theorem mpCompNeg_inv_eq {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    let v := mpCompNeg γ lam
    1 / v - γ / (1 + v) = lam

theorem mpCompNeg_eq_unique {γ lam v : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam)
    (hv : 0 < v) (hq : lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0) :
    v = mpCompNeg γ lam

theorem mpCompNeg_bridge_mpZ {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    M36.mpZ γ (-(mpCompNeg γ lam)) = -lam

theorem mpDenom_pos {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    0 < mpDenom γ (mpCompNeg γ lam)

theorem mpStieltjesNeg_relation {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    γ * mpStieltjesNeg γ lam = mpCompNeg γ lam - (1 - γ) / lam

theorem mpStieltjesNeg_pos {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    0 < mpStieltjesNeg γ lam

theorem mpCompNeg_hasDerivAt {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    let v := mpCompNeg γ lam
    HasDerivAt (mpCompNeg γ) (-(v ^ 2 * (1 + v) ^ 2) / mpDenom γ v) lam

theorem mpStieltjesNeg_hasDerivAt {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    let v := mpCompNeg γ lam
    let m := mpStieltjesNeg γ lam
    let D := mpDenom γ v
    HasDerivAt (mpStieltjesNeg γ) (-(1 / (lam ^ 2 * D))) lam ∧
    lam ^ 2 * (1 / (lam ^ 2 * D)) = 1 / D ∧
    m + lam * (-(1 / (lam ^ 2 * D))) = v ^ 2 / D

theorem mpCompNeg_strictAnti_lam {γ lam₁ lam₂ : ℝ} (hγ : 0 ≤ γ)
    (h1 : 0 < lam₁) (h2 : 0 < lam₂) (hlt : lam₁ < lam₂) :
    mpCompNeg γ lam₂ < mpCompNeg γ lam₁

theorem mpCompNeg_strictAnti_gamma {γ₁ γ₂ lam : ℝ} (h1 : 0 ≤ γ₁) (h2 : 0 ≤ γ₂)
    (hlam : 0 < lam) (hlt : γ₁ < γ₂) :
    mpCompNeg γ₂ lam < mpCompNeg γ₁ lam

theorem finite_empirical_ridge_eq_stieltjes_deriv {p : ℕ} (hp : 0 < p)
    (s : Fin p → ℝ) (r σ γ lam : ℝ)
    (hs : ∀ k : Fin p, 0 ≤ s k) (hlam : 0 < lam) :
    let m' := -((p : ℝ)⁻¹ * ∑ k : Fin p, (s k + lam)⁻¹ ^ 2)
    HasDerivAt (empStieltjes s) m' lam ∧
    TheoryLab.NNSubRiemannian.ridgeRisk s (fun _ => r ^ 2 / (p : ℝ)) (σ ^ 2 * γ / (p : ℝ)) lam =
      r ^ 2 * lam ^ 2 * (-m') + σ ^ 2 * γ * (empStieltjes s lam + lam * m')

theorem hdRidgeRisk_eq_stieltjes_deriv {γ lam r σ : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    ∃ m' : ℝ, HasDerivAt (mpStieltjesNeg γ) m' lam ∧
      hdRidgeBias γ lam r = r ^ 2 * lam ^ 2 * (-m') ∧
      hdRidgeVar γ lam σ = σ ^ 2 * γ * (mpStieltjesNeg γ lam + lam * m') ∧
      hdRidgeRisk γ lam r σ =
        r ^ 2 * lam ^ 2 * (-m') + σ ^ 2 * γ * (mpStieltjesNeg γ lam + lam * m')

theorem hdRidgeRisk_opt_gap {γ lam r σ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hr : 0 < r) (hσ : 0 < σ) :
    let lamStar := γ * σ ^ 2 / r ^ 2
    let v := mpCompNeg γ lam
    let vStar := mpCompNeg γ lamStar
    hdRidgeRisk γ lam r σ - hdRidgeOptRisk γ r σ =
      r ^ 2 * (v - vStar) ^ 2 / (vStar * (1 + vStar) * mpDenom γ v)

theorem hdRidgeRisk_unique_opt {γ r σ : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hσ : 0 < σ) :
    let lamStar := γ * σ ^ 2 / r ^ 2
    hdRidgeRisk γ lamStar r σ = hdRidgeOptRisk γ r σ ∧
    ∀ lam : ℝ, 0 < lam →
      hdRidgeOptRisk γ r σ ≤ hdRidgeRisk γ lam r σ ∧
      (lam ≠ lamStar → hdRidgeOptRisk γ r σ < hdRidgeRisk γ lam r σ)

theorem hdRidgeOptRisk_strictMono_gamma {γ₁ γ₂ r σ : ℝ}
    (h1 : 0 < γ₁) (h2 : 0 < γ₂) (hlt : γ₁ < γ₂) (hr : 0 < r) (hσ : 0 < σ) :
    hdRidgeOptRisk γ₁ r σ < hdRidgeOptRisk γ₂ r σ ∧
    hdRidgeOptRisk γ₂ r σ < r ^ 2

theorem hdRidgeOptRisk_lt_null {γ r σ : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hσ : 0 < σ) :
    hdRidgeOptRisk γ r σ < r ^ 2

theorem hdRidgeRisk_tendsto_under {γ r σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (mpCompNeg γ) (𝓝[>] 0) atTop ∧
    Tendsto (fun lam => hdRidgeBias γ lam r) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun lam => hdRidgeVar γ lam σ) (𝓝[>] 0) (𝓝 (σ ^ 2 * γ / (1 - γ))) ∧
    Tendsto (fun lam => hdRidgeRisk γ lam r σ) (𝓝[>] 0) (𝓝 (ridgelessRisk γ r σ))

theorem hdRidgeRisk_tendsto_over {γ r σ : ℝ} (hγ1 : 1 < γ) :
    Tendsto (mpCompNeg γ) (𝓝[>] 0) (𝓝 (γ - 1)⁻¹) ∧
    Tendsto (fun lam => hdRidgeBias γ lam r) (𝓝[>] 0) (𝓝 (r ^ 2 * (1 - 1 / γ))) ∧
    Tendsto (fun lam => hdRidgeVar γ lam σ) (𝓝[>] 0) (𝓝 (σ ^ 2 / (γ - 1))) ∧
    Tendsto (fun lam => hdRidgeRisk γ lam r σ) (𝓝[>] 0) (𝓝 (ridgelessRisk γ r σ))

theorem hdRidgeVar_tendsto_atTop_one {r σ : ℝ} (hσ : 0 < σ) :
    Tendsto (mpCompNeg 1) (𝓝[>] 0) atTop ∧
    Tendsto (fun lam => hdRidgeBias 1 lam r) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun lam => hdRidgeVar 1 lam σ) (𝓝[>] 0) atTop

theorem ridgelessRisk_over_phase_transition {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    (σ < r →
      let γStar := r / (r - σ)
      1 < γStar ∧
      ridgelessRisk γStar r σ = 2 * r * σ - σ ^ 2 ∧
      2 * r * σ - σ ^ 2 < r ^ 2 ∧
      (∀ γ : ℝ, 1 < γ →
        ridgelessRisk γStar r σ ≤ ridgelessRisk γ r σ ∧
        (γ ≠ γStar → ridgelessRisk γStar r σ < ridgelessRisk γ r σ)) ∧
      (∀ γ : ℝ, 1 < γ →
        (ridgelessRisk γ r σ < r ^ 2 ↔ r ^ 2 / (r ^ 2 - σ ^ 2) < γ))) ∧
    (r ≤ σ → ∀ γ : ℝ, 1 < γ → r ^ 2 < ridgelessRisk γ r σ)

theorem hdRidgeOpt_beats_ridgeless {γ r σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1)
    (hr : 0 < r) (hσ : 0 < σ) :
    hdRidgeOptRisk γ r σ < ridgelessRisk γ r σ

theorem d39_double_descent_witness :
    ridgelessRisk (1 / 5) 2 1 = 1 / 4 ∧
    ridgelessRisk (9 / 10) 2 1 = 9 ∧
    ridgelessRisk (10 / 9) 2 1 = 47 / 5 ∧
    ridgelessRisk 2 2 1 = 3 ∧
    (3 : ℝ) < 2 ^ 2 ∧
    hdRidgeOptRisk 1 2 1 = (Real.sqrt 17 - 1) / 2 ∧
    hdRidgeOptRisk 1 2 1 < 2

```

### `D40` — D40 (`D-1` | `D38`): — General-`K` Coupled Hierarchical Staircase Geometry: — Unique Critical Point on `[0, ∞)^K`, Prefix Ceilings & Global Sublevel-Set GD Convergence
*File*: `TheoryLab/NNSubRiemannian/D40GeneralKStaircaseGD.lean` (1044 lines | 11 theorems, 2 lemmas, 4 defs)

```lean
theorem stairNegGrad_eq_prev_mul_rem {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) :
    D38Staircase.stairNegGrad α w i = stairPrevProd w i * stairNegRem α w i

theorem stairNegRem_last {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) (hlast : i.val + 1 = K) :
    stairNegRem α w i = α i - D38Staircase.prefixProdW w i.val

theorem stairNegRem_succ {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) (hnext : i.val + 1 < K) :
    let i1 : Fin K := ⟨i.val + 1, hnext⟩
    stairNegRem α w i = (α i - D38Staircase.prefixProdW w i.val) + w i1 * stairNegRem α w i1

theorem staircase_zero_coord_strict_repulsion {K : ℕ} (α w : Fin K → ℝ)
    (hα : ∀ j, 0 < α j) (hw : ∀ j, 0 ≤ w j) (m : Fin K)
    (hm0 : w m = 0) (hprev : ∀ j : Fin K, j.val < m.val → 0 < w j) :
    α m ≤ stairNegRem α w m ∧
    0 < stairPrevProd w m ∧
    stairPrevProd w m * α m ≤ D38Staircase.stairNegGrad α w m

theorem staircase_unique_crit_pt_nonneg {K : ℕ} (α w : Fin K → ℝ)
    (hα : ∀ j, 0 < α j) (hw : ∀ j, 0 ≤ w j) :
    (∀ i : Fin K, D38Staircase.stairNegGrad α w i = 0) ↔
      (∀ m : Fin K, D38Staircase.prefixProdW w m.val = α m)

theorem staircase_unique_crit_pt_ones {K : ℕ} (w : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∀ i : Fin K, D38Staircase.stairNegGrad (fun _ => 1) w i = 0) ↔
      (∀ i : Fin K, w i = 1)

theorem staircase_first_weight_ceiling {K : ℕ} (hK : 1 ≤ K) (w : Fin K → ℝ)
    (_hw : ∀ j, 0 ≤ w j) (hw0 : (1 + Real.sqrt (K : ℝ)) / 2 ≤ w ⟨0, hK⟩) :
    D38Staircase.stairNegGrad (fun _ => 1) w ⟨0, hK⟩ ≤ 0

theorem staircase_prefix_ceiling {K : ℕ} (w : Fin K → ℝ) (i : Fin K)
    (hwi : 0 < w i) (hpi : (1 + Real.sqrt ((K - i.val : ℕ) : ℝ)) / 2 ≤ D38Staircase.prefixProdW w i.val) :
    D38Staircase.stairNegGrad (fun _ => 1) w i ≤ 0

theorem staircase_sublevel_active_box {K : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hL : D38Staircase.staircaseLoss (fun _ => 1) w ≤ δ ^ 2 / 2) :
    (∀ k : Fin K, 1 - δ ≤ D38Staircase.prefixProdW w k.val ∧ D38Staircase.prefixProdW w k.val ≤ 1 + δ) ∧
    (∀ i : Fin K, (1 - δ) / (1 + δ) ≤ w i ∧ w i ≤ (1 + δ) / (1 - δ))

theorem staircase_sublevel_global_exp_conv {K : ℕ} (hK : 1 ≤ K) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let δBox := (1 - δ) / (1 + δ)
    let M := (1 + δ) / (1 - δ)
    let C_PL := (1 / 2 : ℝ) * ∑ j : Fin K,
      ((max 1 δBox⁻¹) ^ K * (1 + (K : ℝ) * (1 + M) ^ K)) ^ (2 * (K - j.val))
    let C_R := (K : ℝ) * (M + 1) ^ K
    let C_L := (K : ℝ) * M ^ (2 * K)
    let η₀ := min ((2 * (K : ℝ) * M ^ (K + 1))⁻¹)
      ((2 * (K : ℝ) * (C_R + C_L + (K : ℝ) * C_R ^ 2))⁻¹)
    0 < C_PL ∧ 0 < η₀ ∧
    ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
    ∀ w₀ : Fin K → ℝ, (∀ i, 0 ≤ w₀ i) →
      D38Staircase.staircaseLoss (fun _ => 1) w₀ ≤ δ ^ 2 / 2 →
    let traj : ℕ → Fin K → ℝ := fun t => (stairGDStep (fun _ => 1) η)^[t] w₀
    (∀ t i, δBox ≤ traj t i ∧ traj t i ≤ M) ∧
    (∀ t, D38Staircase.staircaseLoss (fun _ => 1) (traj t) ≤ δ ^ 2 / 2) ∧
    (∀ t, D38Staircase.staircaseLoss (fun _ => 1) (traj (t + 1)) ≤
      D38Staircase.staircaseLoss (fun _ => 1) (traj t) -
        (η / 2) * ∑ i : Fin K, D38Staircase.stairNegGrad (fun _ => 1) (traj t) i ^ 2) ∧
    (∀ t, D38Staircase.staircaseLoss (fun _ => 1) (traj t) ≤
      (1 - η / (2 * C_PL)) ^ t * D38Staircase.staircaseLoss (fun _ => 1) w₀)

theorem d40_general_k_staircase_witness :
    (D38Staircase.stairNegGrad (K

```

## === Pillar `M` (34 modules) ===

### `M01` — M01 (Macroscopic Effective Theory 1): Finite-Width Intrinsic RMS-to-RMS Operator Geometry
*File*: `TheoryLab/NNSubRiemannian/M01ModularOperatorGeometry.lean` (344 lines | 6 theorems, 5 lemmas, 3 defs)

```lean
theorem rmsOpLe_iff_specLe {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (W : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} :
    RmsOpLe W c ↔ SpecLe W (c * Real.sqrt ((m : ℝ) / (n : ℝ)))

theorem euclidean_unit_isotropic_freezes {N : ℕ} (hN : 0 < N) :
    let c_frob : ℝ := 1 / Real.sqrt (N : ℝ)
    let M_frob : Matrix (Fin N) (Fin N) ℝ := c_frob • (1 : Matrix (Fin N) (Fin N) ℝ)
    let M_rms : Matrix (Fin N) (Fin N) ℝ := (1 : Matrix (Fin N) (Fin N) ℝ)
    (frobInner M_frob M_frob = 1) ∧
    (∀ x : Fin N → ℝ, rmsNormSq (M_frob.mulVec x) = (1 / (N : ℝ)) * rmsNormSq x) ∧
    (RmsOpLe M_rms 1 ∧ ∀ x : Fin N → ℝ, rmsNormSq (M_rms.mulVec x) = rmsNormSq x)

theorem twoLayer_ntk_vs_mup_exact {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    {a : Fin N → ℝ} {x : Fin d → ℝ} {η u : ℝ} (hη : 0 ≤ η)
    (ha : rmsNormSq a = 1) (hx : rmsNormSq x = 1) :
    let G : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun i j => a i * x j
    let s_ntk : ℝ := 1 / Real.sqrt (N : ℝ)
    let ΔW_ntk : Matrix (Fin N) (Fin d) ℝ := ((η / (d : ℝ)) * (s_ntk * u)) • G
    let s_mup : ℝ := 1 / (N : ℝ)
    let ΔW_mup : Matrix (Fin N) (Fin d) ℝ := (((N : ℝ) / (d : ℝ) * η) * (s_mup * u)) • G
    (rmsNormSq (ΔW_ntk.mulVec x) = η ^ 2 * u ^ 2 / (N : ℝ) ∧
     s_ntk * dotProduct a (ΔW_ntk.mulVec x) = η * u) ∧
    (rmsNormSq (ΔW_mup.mulVec x) = η ^ 2 * u ^ 2 ∧
     s_mup * dotProduct a (ΔW_mup.mulVec x) = η * u ∧
     RmsOpLe ΔW_mup (η * |u|))

theorem rmsOpLe_prod_sub {m r n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A ΔA : Matrix (Fin m) (Fin r) ℝ} {B ΔB : Matrix (Fin r) (Fin n) ℝ}
    {a δa b δb : ℝ}
    (hA : RmsOpLe A a) (hΔA : RmsOpLe ΔA δa) (hB : RmsOpLe B b) (hΔB : RmsOpLe ΔB δb) :
    RmsOpLe ((A + ΔA) * (B + ΔB) - A * B) (a * δb + δa * b + δa * δb)

theorem modular_deep_perturbation_bound {dims : ℕ → ℕ} (hdims : ∀ k, 0 < dims k)
    (W ΔW : ∀ k : ℕ, Matrix (Fin (dims (k + 1))) (Fin (dims k)) ℝ) {δ : ℝ}
    (hW : ∀ k, RmsOpLe (W k) 1) (hΔW : ∀ k, RmsOpLe (ΔW k) δ) :
    ∀ L : ℕ,
      RmsOpLe (modProd W L) 1 ∧
      RmsOpLe (modProd (fun k => W k + ΔW k) L - modProd W L) ((1 + δ) ^ L - 1) ∧
      (∀ η : ℝ, 0 ≤ η → 1 ≤ L → δ = η / (L : ℝ) →
        RmsOpLe (modProd (fun k => W k + ΔW k) L - modProd W L) (Real.exp η - 1))

theorem modular_m01_witnesses :
    (let a : Fin 100 → ℝ := fun _ => 1
     let x : Fin 4 → ℝ := fun _ => 1
     rmsNormSq a = 1 ∧ rmsNormSq x = 1) ∧
    ((1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / (100 : ℝ) = 1 / 100)

```

### `M02` — M02 (Macroscopic Effective Theory 2): Representation-Space / Gram-Matrix Order-Parameter Closure
*File*: `TheoryLab/NNSubRiemannian/M02RepresentationClosure.lean` (277 lines | 4 theorems, 1 lemmas, 3 defs)

```lean
theorem rep_gram_exact_closure_ode
    {m r d N : Type*} [Fintype m] [Fintype r] [Fintype d] [Fintype N]
    {W₁ : ℝ → Matrix r d ℝ} {W₂ : ℝ → Matrix m r ℝ} {U : Matrix m d ℝ} {X : Matrix d N ℝ} {t : ℝ}
    (hW₁ : ∀ i j, HasDerivAt (fun s => W₁ s i j) (((W₂ t)ᵀ * U) i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun s => W₂ s i j) ((U * (W₁ t)ᵀ) i j) t) :
    let P := W₂ t * W₁ t
    let M₁ := featGram (W₁ t)
    let M₂ := readoutGram (W₂ t)
    (∀ i j, HasDerivAt (fun s => (W₂ s * W₁ s) i j) ((M₂ * U + U * M₁) i j) t) ∧
    (∀ i j, HasDerivAt (fun s => featGram (W₁ s) i j) ((Uᵀ * P + Pᵀ * U) i j) t) ∧
    (∀ i j, HasDerivAt (fun s => readoutGram (W₂ s) i j) ((U * Pᵀ + P * Uᵀ) i j) t) ∧
    (∀ α β, HasDerivAt (fun s => dataRepKernel (W₁ s) X α β)
      ((Xᵀ * Uᵀ * (P * X) + (P * X)ᵀ * U * X) α β) t)

theorem nfa_agop_exact_identity
    {m r d : Type*} [Fintype m] [Fintype r] [Fintype d]
    (W₁ : Matrix r d ℝ) (W₂ : Matrix m r ℝ) :
    let P := W₂ * W₁
    let M₁ := featGram W₁
    let M₂ := readoutGram W₂
    let C := imbalance W₁ W₂
    (M₁ * M₁ - Pᵀ * P = W₁ᵀ * C * W₁) ∧
    (M₂ * M₂ - P * Pᵀ = -(W₂ * C * W₂ᵀ)) ∧
    (C = 0 → M₁ * M₁ = Pᵀ * P ∧ M₂ * M₂ = P * Pᵀ) ∧
    (Matrix.trace M₁ - Matrix.trace M₂ = Matrix.trace C)

theorem low_rank_data_subspace_invariance
    {m r d : Type*} [Fintype m] [Fintype r] [Fintype d]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {W₁ : ℝ → Matrix r d ℝ} {W₂ : ℝ → Matrix m r ℝ} {U : ℝ → Matrix m d ℝ} {v : d → ℝ}
    (hW₁ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (((W₂ t)ᵀ * U t) i j) t)
    (hUv : ∀ t ∈ s, (U t).mulVec v = 0)
    (hinit : (W₁ t₀).mulVec v = 0) :
    ∀ t ∈ s,
      (W₁ t).mulVec v = 0 ∧
      (featGram (W₁ t)).mulVec v = 0 ∧
      (W₂ t * W₁ t).mulVec v = 0

theorem repClosure_m02_witnesses :
    (let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
     featGram D * featGram D = (D * D)ᵀ * (D * D)) ∧
    (let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
     let W₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
     (featGram W₁ * featGram W₁ - (W₂ * W₁)ᵀ * (W₂ * W₁)) 0 0 = 12 ∧
     Matrix.trace (featGram W₁) - Matrix.trace (readoutGram W₂) = 3)

```

### `M03` — M03 (Macroscopic Effective Theory 3): Fast-Horizontal / Slow-Vertical Two-Timescale Fiber Dynamics
*File*: `TheoryLab/NNSubRiemannian/M03TwoTimescaleFiberDynamics.lean` (290 lines | 3 theorems, 0 lemmas, 0 defs)

```lean
theorem fast_slow_adiabatic_trapping_tube {r r' k : ℝ → ℝ} {k_min ε B : ℝ}
    (hk_min : 0 < k_min) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hk : ∀ t : ℝ, 0 ≤ t → k_min ≤ k t)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt r (r' t) t)
    (hpert : ∀ t : ℝ, 0 ≤ t → |r' t + k t * r t| ≤ ε * B) :
    let R := ε * B / k_min
    (∀ t : ℝ, 0 ≤ t → r t ^ 2 ≤ R ^ 2 + (r 0 ^ 2 - R ^ 2) * Real.exp (-k_min * t)) ∧
    (∀ t : ℝ, 0 ≤ t → r t ^ 2 ≤ r 0 ^ 2 * Real.exp (-k_min * t) + R ^ 2) ∧
    (|r 0| ≤ R → ∀ t : ℝ, 0 ≤ t → |r t| ≤ R)

theorem slow_manifold_effective_shadowing_bound {z zbar v g : ℝ → ℝ} {ε L R₀ : ℝ}
    (hε : 0 < ε) (hL : 0 < L)
    (hinit : z 0 = zbar 0)
    (hz : ∀ t : ℝ, 0 ≤ t → HasDerivAt z (ε * (v (z t) + g t)) t)
    (hzbar : ∀ t : ℝ, 0 ≤ t → HasDerivAt zbar (ε * v (zbar t)) t)
    (hlip : ∀ x y : ℝ, |v x - v y| ≤ L * |x - y|)
    (hg : ∀ t : ℝ, 0 ≤ t → |g t| ≤ R₀) :
    (∀ t : ℝ, 0 ≤ t →
      (z t - zbar t) ^ 2 ≤ (R₀ ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * ε * L * t) - 1)) ∧
    (∀ C_eff τ : ℝ, R₀ = ε * C_eff → 0 ≤ τ →
      (z (τ / ε) - zbar (τ / ε)) ^ 2 ≤
        ε ^ 2 * (C_eff ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * L * τ) - 1))

theorem twoTimescale_m03_witnesses :
    ((1 / 100 : ℝ) * 1 / 2 = 1 / 200) ∧
    ((1 / 100 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ 2 / (3 * (1 : ℝ) ^ 2)) = 1 / 120000)

```

### `M04` — M04 (Macroscopic Effective Theory 4): Structured Data Geometry — Neural Scaling Laws & Signal-vs-Noise Separation
*File*: `TheoryLab/NNSubRiemannian/M04StructuredDataScalingLaws.lean` (518 lines | 4 theorems, 1 lemmas, 1 defs)

```lean
theorem rpow_neg_tail_sum_le {b : ℝ} (hb : 1 < b) {K M : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc K M, ((k : ℝ) ^ (-b)) ≤
      (1 + 1 / (b - 1)) * ((K : ℝ) ^ (-(b - 1)))

theorem spectral_powerlaw_scaling_law {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    let γ : ℝ := (b - 1) / a
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (0 < γ ∧ 0 < c_lo ∧ 0 < c_hi) ∧
    (∀ t : ℝ, 1 ≤ t → ∀ M : ℕ, spectralLoss a b M t ≤ c_hi * t ^ (-γ)) ∧
    (∀ t : ℝ, 1 ≤ t → ∀ M : ℕ, 2 * Nat.ceil (t ^ (1 / a)) ≤ M →
      c_lo * t ^ (-γ) ≤ spectralLoss a b M t)

theorem spiked_signal_before_noise_window {lam_sig lam_noise ε δ : ℝ}
    (hsig : 0 < lam_sig) (hnoise : 0 < lam_noise)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsnr : Real.log (1 / ε) / Real.log (1 / (1 - δ)) ≤ 1 + lam_sig / lam_noise) :
    let t_star : ℝ := Real.log (1 / ε) / (2 * (lam_sig + lam_noise))
    0 < t_star ∧
    Real.exp (-2 * (lam_sig + lam_noise) * t_star) = ε ∧
    1 - Real.exp (-2 * lam_noise * t_star) ≤ δ

theorem scalingLaws_m04_witnesses :
    (((2 : ℝ) - 1) / 1 = 1) ∧
    (((2 : ℝ) - 1) / 2 = 1 / 2) ∧
    (Real.exp (-2 * ((9 : ℝ) + 1) * (1 / 20)) = Real.exp (-1) ∧
     1 - Real.exp (-2 * (1 : ℝ) * (1 / 20)) ≤ 1 / 10)

```

### `M05` — M05 (`M02 × A02`): Nonlinear Representation-Space Closure Residual & Feature-Kernel Alignment
*File*: `TheoryLab/NNSubRiemannian/M05NonlinearRepClosure.lean` (621 lines | 7 theorems, 0 lemmas, 9 defs)

```lean
theorem nonlinear_rep_gram_closure_decomp {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (a : Fin m → ℝ)
    {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : Fin N → ℝ} {t : ℝ}
    (hW : ∀ j k, HasDerivAt (fun s => W s j k) (nlHorizW σ a (W t) X u j k) t)
    (hσ : ∀ j α, DifferentiableAt ℝ σ (nlPreAct (W t) X j α)) :
    let Wt := W t
    let xdot : Fin N → Fin N → ℝ := fun γ α => ∑ k : Fin d, X k γ * X k α
    (∀ k₁ k₂, HasDerivAt (fun s => featGram (W s) k₁ k₂)
      (∑ α : Fin N, u α *
        (X k₁ α * nlInputGrad σ a Wt X α k₂ + nlInputGrad σ a Wt X α k₁ * X k₂ α)) t) ∧
    (∀ α β, HasDerivAt (fun s => nlFeatKernel σ (W s) X α β)
      (∑ γ : Fin N, u γ * (xdot γ α * nlEval σ a Wt X β + xdot γ β * nlEval σ a Wt X α) +
       ∑ γ : Fin N, u γ * (xdot γ α * nlClosureRes σ a Wt X α γ β +
         xdot γ β * nlClosureRes σ a Wt X β γ α)) t)

theorem nonlinear_closure_recovers_m02_linear {m d N : ℕ}
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (u : Fin N → ℝ) :
    let P : Matrix (Fin 1) (Fin d) ℝ := Matrix.of (fun _ => a) * W
    let U : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ k => ∑ α : Fin N, u α * X k α
    (∀ α γ β, nlClosureRes id a W X α γ β = 0) ∧
    (∀ k₁ k₂,
      (∑ α : Fin N, u α *
        (X k₁ α * nlInputGrad id a W X α k₂ + nlInputGrad id a W X α k₁ * X k₂ α)) =
      (Uᵀ * P + Pᵀ * U) k₁ k₂) ∧
    (∀ α β,
      (∑ γ : Fin N, u γ *
        ((∑ k : Fin d, X k γ * X k α) * nlEval id a W X β +
         (∑ k : Fin d, X k γ * X k β) * nlEval id a W X α)) =
      (Xᵀ * Uᵀ * (P * X) + (P * X)ᵀ * U * X) α β)

theorem closure_residual_curv_bounds :
    (∀ {m d N : ℕ} (c : ℝ) (a : Fin m → ℝ)
      (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) (α γ β : Fin N),
      let σc : ℝ → ℝ := fun z => z + (c / 2) * z ^ 2
      nlClosureRes σc a W X α γ β =
        c * ∑ j : Fin m, a j *
          (nlPreAct W X j α + nlPreAct W X j γ + c * nlPreAct W X j α * nlPreAct W X j γ) *
          σc (nlPreAct W X j β)) ∧
    (∀ {m d N : ℕ} (σ : ℝ → ℝ) (L₁ L₂ : ℝ) (a : Fin m → ℝ)
      (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) (α γ β : Fin N),
      Differentiable ℝ (deriv σ) →
      deriv σ 0 = 1 →
      (∀ ξ : ℝ, |deriv σ ξ| ≤ L₁) →
      (∀ ξ : ℝ, |deriv (deriv σ) ξ| ≤ L₂) →
      |nlClosureRes σ a W X α γ β| ≤
        L₁ * L₂ * ∑ j : Fin m, |a j| * (|nlPreAct W X j α| + |nlPreAct W X j γ|) *
          |σ (nlPreAct W X j β)|)

theorem nonlinear_nfa_agop_master_identity {m d N : ℕ} (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    featGram W * featGram W - nlAGOP σ a W X =
      Wᵀ * (nlImbalance a W +
        Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂))) * W

theorem nonlinear_nfa_exact_of_unit_deriv {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hunit : ∀ j α, deriv σ (nlPreAct W X j α) = 1) :
    featGram W * featGram W - nlAGOP σ a W X = Wᵀ * nlImbalance a W * W ∧
    (nlImbalance a W = 0 → featGram W * featGram W = nlAGOP σ a W X)

theorem single_neuron_phomog_nfa_alignment {d N : ℕ} (σ : ℝ → ℝ) (p : ℝ)
    (a : Fin 1 → ℝ) (W : Matrix (Fin 1) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    let δ : ℝ := p * a 0 ^ 2 - ∑ k : Fin d, W 0 k ^ 2
    let rank1 : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k₁ k₂ => W 0 k₁ * W 0 k₂
    featGram W * featGram W = (p * a 0 ^ 2 - δ) • rank1 ∧
    nlAGOP σ a W X = (a 0 ^ 2 * nlDerivCorr σ W X 0 0) • rank1 ∧
    featGram W * featGram W - nlAGOP σ a W X =
      (a 0 ^ 2 * (p - nlDerivCorr σ W X 0 0) - δ) • rank1

theorem nonlinearClosure_m05_witnesses :
    (let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
     let a : Fin 2 → ℝ := ![1, 0]
     let X : Matrix (Fin 2) (Fin 2) ℝ := 1
     let σ₁ : ℝ → ℝ := fun z => z + (1 / 2) * z ^ 2
     nlImbalance a W = 0 ∧
     nlClosureRes id a W X 0 0 0 = 0 ∧
     featGram W * featGram W = nlAGOP id a W X ∧
     nlClosureRes σ₁ a W X 0 0 0 = 9 / 2 ∧
     (featGram W * featGram W - nlAGOP σ₁ a W X) 0 0 = -3 / 2) ∧
    (let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![3, 4]]
     let a : Fin 1 → ℝ := ![5]
     let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![1, 1]]
     let relu : ℝ → ℝ := fun z => max z 0
     nlImbalance a W = 0 ∧
     featGram W * featGram W = nlAGOP relu a W X) ∧
    (let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
     let a : Fin 1 → ℝ := ![1]
     let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 0]]
     let sqAct : ℝ → ℝ := fun z => z ^ 2
     (2 * a 0 ^ 2 - ∑ k : Fin 2, W 0 k ^ 2 = 0) ∧
     (featGram W * featGram W) 0 0 = 2 ∧
     nlAGOP sqAct a W X 0 0 = 10 ∧
     (featGram W * featGram W - nlAGOP sqAct a W X) 0 0 = -8)

```

### `M06` — M06 (Cross-Pillar `M × D` | Fills `M-5` In-Context Learning & Compositional Hierarchy): — Linear/Softmax Attention as Implicit In-Context GD & Exponential Compositional Depth Separ
*File*: `TheoryLab/NNSubRiemannian/M06InContextAndHierarchy.lean` (1401 lines | 9 theorems, 2 lemmas, 16 defs)

```lean
theorem stacked_linear_attention_eq_k_step_precond_gd {d n : ℕ}
    (Q K : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (xq : Fin d → ℝ) (k : ℕ) :
    let w_k := (iclPrecondGD (Qᵀ * K) x y)^[k] 0
    (linAttnStep Q K)^[k] (embedPrompt x y xq 0) =
      embedPrompt x (fun i => y i - w_k ⬝ᵥ x i) xq (-(w_k ⬝ᵥ xq))

theorem softmax_attn_deriv_zero_eq_centered_icl_gd {d n : ℕ} (hn : 0 < n)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (xq : Fin d → ℝ) :
    let yBar : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, y i
    let xBar : Fin d → ℝ := fun j => (n : ℝ)⁻¹ * ∑ i : Fin n, x i j
    softmaxAttnOut 0 x y xq = yBar ∧
    HasDerivAt (fun β : ℝ => softmaxAttnOut β x y xq)
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (y i - yBar) * ((fun j => x i j - xBar j) ⬝ᵥ xq)) 0

theorem icl_optimal_preconditioner_general {d : ℕ}
    {SigmaM SigmaW M M_inv C : Matrix (Fin d) (Fin d) ℝ}
    (hSigSym : SigmaMᵀ = SigmaM) (hSigPD : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (SigmaM *ᵥ v))
    (hMSym : Mᵀ = M) (hMPD : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v))
    (hMMi : M * M_inv = 1) (hMiM : M_inv * M = 1) :
    let Pstar : Matrix (Fin d) (Fin d) ℝ := Cᵀ * M_inv
    (∀ P : Matrix (Fin d) (Fin d) ℝ,
      iclRisk SigmaM SigmaW M C P =
        iclRisk SigmaM SigmaW M C Pstar +
          (SigmaM * ((P - Pstar) * M * (P - Pstar)ᵀ)).trace) ∧
    (iclRisk SigmaM SigmaW M C Pstar = (SigmaM * (SigmaW - Cᵀ * M_inv * C)).trace) ∧
    (∀ P : Matrix (Fin d) (Fin d) ℝ, iclRisk SigmaM SigmaW M C Pstar ≤ iclRisk SigmaM SigmaW M C P) ∧
    (∀ P : Matrix (Fin d) (Fin d) ℝ,
      iclRisk SigmaM SigmaW M C P = iclRisk SigmaM SigmaW M C Pstar ↔ P = Pstar)

theorem icl_anisotropic_gaussian_preconditioner {d : ℕ}
    (lam tau : Fin d → ℝ) (σSq : ℝ)
    (hlam : ∀ j, 0 < lam j) (htau : ∀ j, 0 < tau j) (hσ : 0 ≤ σSq) :
    let SigmaM : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
    let SigmaW : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal tau
    let trSW : ℝ := ∑ k : Fin d, lam k * tau k
    let pStar : ℕ → Fin d → ℝ := fun n j =>
      (n : ℝ) * tau j / (((n : ℝ) + 1) * lam j * tau j + trSW + σSq)
    (∀ n : ℕ, 0 < n →
      let M : Matrix (Fin d) (Fin d) ℝ :=
        (((n : ℝ) + 1) / (n : ℝ)) • (SigmaM * SigmaW * SigmaM) +
          ((trSW + σSq) / (n : ℝ)) • SigmaM
      let C : Matrix (Fin d) (Fin d) ℝ := SigmaM * SigmaW
      ∀ P : Matrix (Fin d) (Fin d) ℝ,
        iclRisk SigmaM SigmaW M C (Matrix.diagonal (pStar n)) ≤ iclRisk SigmaM SigmaW M C P ∧
        (iclRisk SigmaM SigmaW M C P = iclRisk SigmaM SigmaW M C (Matrix.diagonal (pStar n)) ↔
          P = Matrix.diagonal (pStar n))) ∧
    (∀ j : Fin d, Tendsto (fun n : ℕ => pStar n j) atTop (nhds (lam j)⁻¹))

theorem walshChi_orthonormal {d : ℕ} (S T : Finset (Fin d)) :
    cubeMean (fun x => walshChi S x * walshChi T x) = if S = T then 1 else 0

theorem linear_orthogonal_to_compositional_parity {d : ℕ} {S : Finset (Fin d)}
    (hS : 2 ≤ S.card) (c : ℝ) (w : Fin d → ℝ) :
    cubeMean (fun x => (walshChi S x - (c + ∑ i : Fin d, w i * boolSign (x i))) ^ 2) =
      1 + c ^ 2 + ∑ i : Fin d, (w i) ^ 2

theorem kernel_rank_lower_bound_walsh {d r : ℕ}
    (ℐ : Finset (Finset (Fin d)))
    (φ : (Fin d → Bool) → Fin r → ℝ)
    (W : Finset (Fin d) → Fin r → ℝ) :
    (ℐ.card : ℝ) - (r : ℝ) ≤
      ∑ S ∈ ℐ, cubeMean (fun x => (walshChi S x - W S ⬝ᵥ φ x) ^ 2)

theorem two_layer_relu_exact_parity {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) :
    reluParityNet S x = walshChi S x

theorem iclAndHierarchy_m06_witnesses :
    (let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
     let K : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
     let x : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
     let y : Fin 2 → ℝ := ![1, 1]
     let xq : Fin 2 → ℝ := ![1, 1]
     let w₂ := (iclPrecondGD (Qᵀ * K) x y)^[2] 0
     ((linAttnStep Q K)^[2] (embedPrompt x y xq 0)) (Sum.inr ()) (Sum.inr ()) = -(w₂ ⬝ᵥ xq) ∧
     w₂ = ![3 / 4, 7 / 4] ∧
     ((linAttnStep Q K)^[2] (embedPrompt x y xq 0)) (Sum.inr ()) (Sum.inr ()) = -(5 / 2)) ∧
    (let SigmaM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![100, 1]
     let SigmaW : Matrix (Fin 2) (Fin 2) ℝ := 1
     let M_inf : Matrix (Fin 2) (Fin 2) ℝ := SigmaM * SigmaW * SigmaM
     let C_inf : Matrix (Fin 2) (Fin 2) ℝ := SigmaM * SigmaW
     iclRisk SigmaM SigmaW M_inf C_inf (Matrix.diagonal ![1 / 100, 1]) = 0 ∧
     ∀ η : ℝ, (980100 / 1000001 : ℝ) ≤
       iclRisk SigmaM SigmaW M_inf C_inf (η • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    ((∀ (r : ℕ), r ≤ 31 →
        ∀ (φ : (Fin 6 → Bool) → Fin r → ℝ) (W : Finset (Fin 6) → Fin r → ℝ),
          (1 / 2 : ℝ) < (64 : ℝ)⁻¹ *
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin 6))),
              cubeMean (fun x => (walshChi S x - W S ⬝ᵥ φ x) ^ 2)) ∧
     (∀ S : Finset (Fin 6),
        S.card ≤ 6 ∧ ∀ x : Fin 6 → Bool, reluParityNet S x = walshChi S x))

```

### `M07` — M07 (`M03 × D01 × C01` | Upgrades `M-3 → ✅`): High-Dimensional Hilbert/Matrix Fast-Slow Singular Perturbation & Adiabatic Fiber Reduction
*File*: `TheoryLab/NNSubRiemannian/M07HighDimTwoTimescale.lean` (292 lines | 5 theorems, 0 lemmas, 0 defs)

```lean
theorem hilbert_adiabatic_trapping_tube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r r' : ℝ → E} {F : ℝ → E → E} {k_min ε B : ℝ}
    (hk_min : 0 < k_min) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hcoerc : ∀ t : ℝ, 0 ≤ t → k_min * ‖r t‖ ^ 2 ≤ inner ℝ (r t) (F t (r t)))
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt r (r' t) t)
    (hpert : ∀ t : ℝ, 0 ≤ t → ‖r' t + F t (r t)‖ ≤ ε * B) :
    let R := ε * B / k_min
    (∀ t : ℝ, 0 ≤ t → ‖r t‖ ^ 2 ≤ R ^ 2 + (‖r 0‖ ^ 2 - R ^ 2) * Real.exp (-k_min * t)) ∧
    (∀ t : ℝ, 0 ≤ t → ‖r t‖ ^ 2 ≤ ‖r 0‖ ^ 2 * Real.exp (-k_min * t) + R ^ 2) ∧
    (‖r 0‖ ≤ R → ∀ t : ℝ, 0 ≤ t → ‖r t‖ ≤ R)

theorem hilbert_tikhonov_shadowing_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z zbar g : ℝ → E} {v : E → E} {ε L R₀ : ℝ}
    (hε : 0 < ε) (hL : 0 < L)
    (hinit : z 0 = zbar 0)
    (hz : ∀ t : ℝ, 0 ≤ t → HasDerivAt z (ε • (v (z t) + g t)) t)
    (hzbar : ∀ t : ℝ, 0 ≤ t → HasDerivAt zbar (ε • v (zbar t)) t)
    (hlip : ∀ x y : E, ‖v x - v y‖ ≤ L * ‖x - y‖)
    (hg : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ R₀) :
    (∀ t : ℝ, 0 ≤ t →
      ‖z t - zbar t‖ ^ 2 ≤ (R₀ ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * ε * L * t) - 1)) ∧
    (∀ C_eff τ : ℝ, R₀ = ε * C_eff → 0 ≤ τ →
      ‖z (τ / ε) - zbar (τ / ε)‖ ^ 2 ≤
        ε ^ 2 * (C_eff ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * L * τ) - 1))

theorem perturbed_coercive_trapping_tube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r r' : ℝ → E} {F₀ Δ : ℝ → E → E} {k_min δ ε B : ℝ}
    (hδ : δ < k_min) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hcoerc : ∀ t : ℝ, 0 ≤ t → k_min * ‖r t‖ ^ 2 ≤ inner ℝ (r t) (F₀ t (r t)))
    (hΔ : ∀ t : ℝ, 0 ≤ t → ‖Δ t (r t)‖ ≤ δ * ‖r t‖)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt r (r' t) t)
    (hpert : ∀ t : ℝ, 0 ≤ t → ‖r' t + (F₀ t (r t) + Δ t (r t))‖ ≤ ε * B) :
    let R := ε * B / (k_min - δ)
    (∀ t : ℝ, 0 ≤ t → ‖r t‖ ^ 2 ≤ R ^ 2 + (‖r 0‖ ^ 2 - R ^ 2) * Real.exp (-(k_min - δ) * t)) ∧
    (‖r 0‖ ≤ R → ∀ t : ℝ, 0 ≤ t → ‖r t‖ ≤ R)

theorem matrix_imbalance_trapping_tube {r : ℕ}
    {C C' : ℝ → EuclideanSpace ℝ (Fin r × Fin r)} {lam ε B : ℝ}
    (hlam : 0 < lam) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt C (C' t) t)
    (hpert : ∀ t : ℝ, 0 ≤ t → ‖C' t + (2 * lam) • C t‖ ≤ ε * B) :
    let R_C := ε * B / (2 * lam)
    (∀ t : ℝ, 0 ≤ t → ‖C t‖ ^ 2 ≤ R_C ^ 2 + (‖C 0‖ ^ 2 - R_C ^ 2) * Real.exp (-(2 * lam) * t)) ∧
    (‖C 0‖ ≤ R_C → ∀ t : ℝ, 0 ≤ t → ‖C t‖ ≤ R_C)

theorem twoTimescale_highdim_m07_witness :
    (let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
      WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![2 * v 0 - v 1, v 0 + 2 * v 1]
     ∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ v (K v) = 2 * ‖v‖ ^ 2) ∧
    ((1 / 100 : ℝ) * 1 / 2 = 1 / 200) ∧
    ((1 / 100 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ 2 / (3 * (1 : ℝ) ^ 2)) = 1 / 120000)

```

### `M08` — M08 (`M04 × M06 × D05 × D04` | Deepens `M-4`, `M-5`): — Multi-Epoch Data Reuse Saturation Law & Meta-GD Learnability of In-Context Linear Attention
*File*: `TheoryLab/NNSubRiemannian/M08MultiEpochAndICLMetaGD.lean` (476 lines | 6 theorems, 2 lemmas, 4 defs)

```lean
theorem multiEpoch_effData_properties {D R_d : ℝ} (hD : 0 < D) (hRd : 0 < R_d) :
    effData D R_d 1 = D ∧
    effData D R_d (1 + R_d * Real.log 2) = D * (1 + R_d / 2) ∧
    (∀ R : ℝ, HasDerivAt (effData D R_d) (D * Real.exp (-(R - 1) / R_d)) R) ∧
    (∀ R : ℝ, 1 ≤ R → D ≤ effData D R_d R ∧ effData D R_d R < (1 + R_d) * D) ∧
    Tendsto (effData D R_d) atTop (𝓝 ((1 + R_d) * D))

theorem data_constrained_chinchilla_saturation {A B a b N D R_d : ℝ}
    (_hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 1 < b)
    (_hN : 0 < N) (hD : 0 < D) (hRd : 0 < R_d) :
    let floor := A * N ^ (-(b - 1)) + B * ((1 + R_d) * D) ^ (-(b - 1) / a)
    (0 < B * ((1 + R_d) * D) ^ (-(b - 1) / a)) ∧
    (∀ R : ℝ, 1 ≤ R →
      floor < dataConstrainedLoss A B a b N D R_d R ∧
      dataConstrainedLoss A B a b N D R_d R ≤
        A * N ^ (-(b - 1)) + B * D ^ (-(b - 1) / a)) ∧
    Tendsto (dataConstrainedLoss A B a b N D R_d) atTop (𝓝 floor)

theorem iclMetaLoss_quadratic_expansion {d : ℕ}
    (M C_T P H : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M) :
    iclMetaLoss M C_T (P + H) =
      iclMetaLoss M C_T P + frobInner (iclMetaGrad M C_T P) H + (1 / 2 : ℝ) * frobNormSq (H * M)

theorem icl_meta_gd_pl_smooth_convergence {d : ℕ}
    (M C_T P₀ P_star : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian)
    {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (heig : ∀ j : Fin d, μ ≤ hM.eigenvalues j ∧ hM.eigenvalues j ≤ L)
    (hη0 : 0 < η) (hηL : η ≤ 1 / L ^ 2)
    (hPstar : P_star * M = C_T) :
    let P : ℕ → Matrix (Fin d) (Fin d) ℝ :=
      Nat.rec P₀ fun _ Pk => Pk - η • iclMetaGrad M C_T Pk
    (∀ P : Matrix (Fin d) (Fin d) ℝ,
      2 * μ ^ 2 * iclMetaLoss M C_T P ≤ frobNormSq (iclMetaGrad M C_T P) ∧
      frobNormSq (iclMetaGrad M C_T P) ≤ 2 * L ^ 2 * iclMetaLoss M C_T P) ∧
    (∀ P : Matrix (Fin d) (Fin d) ℝ,
      iclMetaLoss M C_T (P - η • iclMetaGrad M C_T P) ≤
        (1 - η * μ ^ 2) ^ 2 * iclMetaLoss M C_T P) ∧
    (∀ n : ℕ,
      iclMetaLoss M C_T (P n) ≤ (1 - η * μ ^ 2) ^ (2 * n) * iclMetaLoss M C_T P₀ ∧
      frobNormSq (P n - P_star) ≤ (2 / μ ^ 2) * (1 - η * μ ^ 2) ^ (2 * n) * iclMetaLoss M C_T P₀) ∧
    Tendsto (fun n => iclMetaLoss M C_T (P n)) atTop (𝓝 0) ∧
    Tendsto (fun n => frobNormSq (P n - P_star)) atTop (𝓝 0)

theorem icl_meta_precond_onestep_exact {d : ℕ}
    (M M_inv C_T P : Matrix (Fin d) (Fin d) ℝ) (hinv : M_inv * M = 1) :
    let P' := P - (P * M - C_T) * M_inv
    P' = C_T * M_inv ∧ iclMetaLoss M C_T P' = 0

theorem multiEpoch_iclMetaGD_m08_witness :
    (effData 1000 4 1 = 1000 ∧
     3500 < effData 1000 4 5 ∧ effData 1000 4 5 < 3600 ∧
     ∀ R : ℝ, 1 ≤ R → effData 1000 4 R < 5000 ∧
       (1 / 5000 : ℝ) < dataConstrainedLoss 1 1 1 2 1000 1000 4 R) ∧
    (let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i => match i with | 0 => 1 | 1 => 10
     let C_T : Matrix (Fin 2) (Fin 2) ℝ := 1
     let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i => match i with | 0 => 0 | 1 => 1 / 10
     iclMetaLoss M C_T P₀ = 1 / 2 ∧
     iclMetaLoss M C_T (P₀ - (1 / 100 : ℝ) • iclMetaGrad M C_T P₀) = 9801 / 20000)

```

### `M09` — M09 (`M06 × M08 × D04 × D05` | Deepens `M-4`, `M-5`): — Finite-Context `Θ(1/n)` In-Context Learning Scaling Law & Multi-Epoch Marginal Efficiency Collapse
*File*: `TheoryLab/NNSubRiemannian/M09FiniteContextICLAndEpochFrontier.lean` (328 lines | 5 theorems, 0 lemmas, 1 defs)

```lean
theorem icl_optimal_risk_exact {d : ℕ} (lam tau : Fin d → ℝ) (σSq : ℝ)
    (hlam : ∀ j, 0 < lam j) (htau : ∀ j, 0 < tau j) (hσ : 0 ≤ σSq) {n : ℕ} (hn : 0 < n) :
    let SigmaM : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
    let SigmaW : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal tau
    let trSW : ℝ := ∑ k : Fin d, lam k * tau k
    let M : Matrix (Fin d) (Fin d) ℝ :=
      (((n : ℝ) + 1) / (n : ℝ)) • (SigmaM * SigmaW * SigmaM) +
        ((trSW + σSq) / (n : ℝ)) • SigmaM
    let C : Matrix (Fin d) (Fin d) ℝ := SigmaM * SigmaW
    let pStar : Fin d → ℝ := fun j =>
      (n : ℝ) * tau j / (((n : ℝ) + 1) * lam j * tau j + trSW + σSq)
    iclRisk SigmaM SigmaW M C (Matrix.diagonal pStar) = iclOptRisk lam tau σSq n

theorem icl_optimal_risk_scaling_and_monotone {d : ℕ} (hd : 0 < d)
    (lam tau : Fin d → ℝ) (σSq : ℝ)
    (hlam : ∀ j, 0 < lam j) (htau : ∀ j, 0 < tau j) (hσ : 0 ≤ σSq) :
    let trSW : ℝ := ∑ k : Fin d, lam k * tau k
    let c_lo : ℝ := ∑ j : Fin d,
      lam j * tau j * (lam j * tau j + trSW + σSq) / (2 * lam j * tau j + trSW + σSq)
    let c_hi : ℝ := ∑ j : Fin d, (lam j * tau j + trSW + σSq)
    0 < c_lo ∧
    (∀ n : ℕ, 0 < iclOptRisk lam tau σSq n) ∧
    (∀ n₁ n₂ : ℕ, n₁ < n₂ → iclOptRisk lam tau σSq n₂ < iclOptRisk lam tau σSq n₁) ∧
    (∀ n : ℕ, 1 ≤ n → c_lo / (n : ℝ) ≤ iclOptRisk lam tau σSq n ∧
      iclOptRisk lam tau σSq n ≤ c_hi / (n : ℝ)) ∧
    Tendsto (iclOptRisk lam tau σSq) atTop (𝓝 0)

theorem icl_isotropic_closed_form {d : ℕ} (lam tau σSq : ℝ) (n : ℕ) :
    iclOptRisk (fun _ : Fin d => lam) (fun _ : Fin d => tau) σSq n =
      (d : ℝ) * lam * tau * (((d : ℝ) + 1) * lam * tau + σSq) /
        (((n : ℝ) + (d : ℝ) + 1) * lam * tau + σSq)

theorem dataConstrainedLoss_epoch_efficiency {A B a b N D R_d : ℝ}
    (_hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 1 < b)
    (_hN : 0 < N) (hD : 0 < D) (hRd : 0 < R_d) :
    let α : ℝ := (b - 1) / a
    let dLdD1 : ℝ := B * α * D ^ (-α - 1)
    (∀ R : ℝ, 1 ≤ R →
      let dLdR : ℝ := B * α * (effData D R_d R) ^ (-α - 1) * (D * Real.exp (-(R - 1) / R_d))
      HasDerivAt (dataConstrainedLoss A B a b N D R_d) (-dLdR) R ∧
      (dLdR / D) / dLdD1 ≤ Real.exp (-(R - 1) / R_d) ∧
      (1 < R → (dLdR / D) / dLdD1 < Real.exp (-(R - 1) / R_d))) ∧
    HasDerivAt (fun D' => dataConstrainedLoss A B a b N D' R_d 1) (-dLdD1) D

theorem icl_epoch_m09_witness :
    (iclOptRisk (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => (1 : ℝ)) 0 1 = 10 / 3 ∧
     iclOptRisk (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => (1 : ℝ)) 0 5 = 2 ∧
     iclOptRisk (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => (1 : ℝ)) 0 15 = 1 ∧
     iclOptRisk (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => (1 : ℝ)) 0 95 = 1 / 5) ∧
    (let α := ((2 : ℝ) - 1) / 1
     let dLdR := 1 * α * (effData 100 4 5) ^ (-α - 1) * (100 * Real.exp (-(5 - 1) / 4))
     let dLdD1 := 1 * α * (100 : ℝ) ^ (-α - 1)
     (dLdR / 100) / dLdD1 < 1 / 2)

```

### `M10` — M10 (`M04 × M08 × M09 × A07` | Deepens `M-4`, `M-5`): — Fixed-FLOP `(N(R), R)` Multi-Epoch Chinchilla Frontier & Exact 2-Layer Induction-Head Copy Mechanism
*File*: `TheoryLab/NNSubRiemannian/M10FixedFlopFrontierAndInductionHead.lean` (572 lines | 5 theorems, 1 lemmas, 8 defs)

```lean
theorem fixedFlopLoss_deriv_and_kkt {A B a b C D R_d R : ℝ}
    (ha : 0 < a) (hb : 1 < b) (hC : 0 < C) (hD : 0 < D) (hRd : 0 < R_d) (hR : 1 ≤ R) :
    HasDerivAt (fixedFlopLoss A B a b C D R_d) (fixedFlopLossDeriv A B a b C D R_d R) R ∧
    (fixedFlopLossDeriv A B a b C D R_d R = 0 ↔
      a * A * (C / (R * D)) ^ (-(b - 1)) =
        B * (effData D R_d R) ^ (-(b - 1) / a) * epochElasticity D R_d R)

theorem epochElasticity_collapse_and_highR_harm {A B a b C D R_d : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 1 < b) (hC : 0 < C) (hD : 0 < D) (hRd : 0 < R_d) :
    epochElasticity D R_d 1 = 1 ∧
    (∀ R : ℝ, 1 ≤ R →
      0 < epochElasticity D R_d R ∧
      epochElasticity D R_d R ≤ R * Real.exp (-(R - 1) / R_d)) ∧
    Tendsto (epochElasticity D R_d) atTop (𝓝 0) ∧
    (∃ R_crit : ℝ, 1 ≤ R_crit ∧ ∀ R : ℝ, R_crit ≤ R →
      0 < fixedFlopLossDeriv A B a b C D R_d R)

theorem induction_head_exact_weight_and_copy {T V : ℕ}
    (tok : Fin T → Fin V) (i j : Fin T)
    (hji : j.val + 1 < i.val)
    (hmatch : tok j = tok i)
    (huniq : ∀ k : Fin T, k.val < i.val → tok k = tok i → k = j) (β : ℝ) :
    let tstar : Fin T := ⟨j.val + 1, by omega⟩
    let S := inductionLogits tok β
    let w := causalWeight S i tstar
    w = Real.exp β / (Real.exp β + (i.val : ℝ)) ∧
    1 - (i.val : ℝ) * Real.exp (-β) ≤ w ∧
    ∑ a : Fin V, (causalSoftmaxAttn S (tokValMat tok) i a - stdBasis (tok tstar) a) ^ 2 ≤
      2 * (1 - w) ^ 2

theorem oneLayer_content_head_fails_copy {T V : ℕ}
    (tok : Fin T → Fin V) (i j : Fin T)
    (hji : j.val + 1 < i.val)
    (hmatch : tok j = tok i)
    (huniq : ∀ k : Fin T, k.val < i.val → tok k = tok i → k = j)
    (hdiff : tok ⟨j.val + 1, by omega⟩ ≠ tok i) (β : ℝ) :
    let tstar : Fin T := ⟨j.val + 1, by omega⟩
    let S1 := contentLogits tok β
    causalWeight S1 i j = Real.exp β / (2 * Real.exp β + ((i.val : ℝ) - 1)) ∧
    causalWeight S1 i i = Real.exp β / (2 * Real.exp β + ((i.val : ℝ) - 1)) ∧
    causalWeight S1 i tstar = 1 / (2 * Real.exp β + ((i.val : ℝ) - 1))

theorem fixedFlop_induction_m10_witness :
    (fixedFlopLossDeriv 1 1 1 2 1000 10 4 1 = -9 / 100 ∧
     0 < fixedFlopLossDeriv 1 1 1 2 1000 10 4 25 ∧
     ∃ Rstar : ℝ, 1 < Rstar ∧ Rstar < 25 ∧
       fixedFlopLossDeriv 1 1 1 2 1000 10 4 Rstar = 0) ∧
    (let tok : Fin 5 → Fin 4 := ![0, 1, 2, 3, 0]
     let β : ℝ := Real.log 100
     causalWeight (inductionLogits tok β) 4 1 = 100 / 104 ∧
     causalWeight (contentLogits tok β) 4 0 = 100 / 203 ∧
     causalWeight (contentLogits tok β) 4 4 = 100 / 203 ∧
     causalWeight (contentLogits tok β) 4 1 = 1 / 203)

```

### `M11` — M11 (`M01 × M02 × M05 × A10` | Deepens `M-1`, `M-2`, `M-3`): — `μP` vs. `NTK` vs. `SP` `abc`-Parametrization Law, Active-Cone `NFA`/`AGOP` Loewner Dominance & `LoRA+` Asymmetric LR
*File*: `TheoryLab/NNSubRiemannian/M11MuPActiveNFAAndLoRAPlus.lean` (333 lines | 5 theorems, 0 lemmas, 10 defs)

```lean
theorem mup_abc_classification (p : ABCParams) :
    (p.initExp = 0 ∧ p.readoutExp = 0 ∧ p.featExp = 0) ↔
      (p.b_v = 1 / 2 - p.a ∧ p.c_v = 1 - p.a ∧ p.c_w = 0 ∧ p.c_v - p.b_v = 1 / 2)

theorem mup_vs_ntk_vs_sp_limits :
    (∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) ^ muPParams.initExp = 1 ∧ (n : ℝ) ^ muPParams.readoutExp = 1 ∧
        (n : ℝ) ^ muPParams.featExp = 1) ∧
      ((n : ℝ) ^ ntkParams.initExp = 1 ∧ (n : ℝ) ^ ntkParams.readoutExp = 1 ∧
        (n : ℝ) ^ ntkParams.featExp = (Real.sqrt (n : ℝ))⁻¹) ∧
      ((n : ℝ) ^ spParams.initExp = 1 ∧ (n : ℝ) ^ spParams.readoutExp = Real.sqrt (n : ℝ) ∧
        (n : ℝ) ^ spParams.featExp = (Real.sqrt (n : ℝ))⁻¹)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ ntkParams.featExp) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ spParams.readoutExp) atTop atTop

theorem activeCone_nfa_and_loewner_dominance {k m d : ℕ}
    (W₂ : Matrix (Fin k) (Fin m) ℝ) (s : Fin m → ℝ) (W₁ : Matrix (Fin m) (Fin d) ℝ) :
    (∀ c : ℝ, (∀ i, s i = 1) → W₂ᵀ * W₂ = c • (1 : Matrix (Fin m) (Fin m) ℝ) →
      agopMat (activeJac W₂ s W₁) = c • nfmMat W₁) ∧
    (∀ L₂ : ℝ, 0 ≤ L₂ → (∀ i, |s i| ≤ 1) →
      (∀ u : Fin m → ℝ, vecL2Sq (W₂.mulVec u) ≤ L₂ * vecL2Sq u) →
      ∀ v : Fin d → ℝ,
        0 ≤ vecDot v ((agopMat (activeJac W₂ s W₁)).mulVec v) ∧
        vecDot v ((agopMat (activeJac W₂ s W₁)).mulVec v) ≤
          L₂ * vecDot v ((nfmMat W₁).mulVec v))

theorem loraplus_asymmetric_lr_ratio {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {σA σB ηB ηA : ℝ} (hσA : 0 < σA) (hσB : 0 < σB)
    (B : Matrix (Fin n) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ)
    (hB : ∀ j k, B j k = σB)
    (hA_row : ∀ k : Fin r, ∑ i : Fin n, A k i = σA)
    (j : Fin n) :
    let dB : Matrix (Fin n) (Fin r) ℝ := fun _ _ => ηB
    let dA : Matrix (Fin r) (Fin n) ℝ := fun _ _ => ηA
    let x : Fin n → ℝ := fun _ => 1
    ((dB * A).mulVec x) j = (r : ℝ) * ηB * σA ∧
    ((B * dA).mulVec x) j = (r : ℝ) * σB * (n : ℝ) * ηA ∧
    ((r : ℝ) * ηB * σA = 1 → (r : ℝ) * σB * (n : ℝ) * ηA = 1 →
      ηB = ((r : ℝ) * σA)⁻¹ ∧ ηA = ((r : ℝ) * σB * (n : ℝ))⁻¹ ∧
      ηB / ηA = (σB / σA) * (n : ℝ))

theorem mup_nfa_loraplus_m11_witness :
    (((100 : ℝ) ^ muPParams.initExp = 1 ∧ (100 : ℝ) ^ muPParams.readoutExp = 1 ∧
        (100 : ℝ) ^ muPParams.featExp = 1) ∧
     ((100 : ℝ) ^ ntkParams.featExp = 1 / 10) ∧
     ((100 : ℝ) ^ spParams.readoutExp = 10)) ∧
    (let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
     let W₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
     let s_on : Fin 2 → ℝ := fun _ => 1
     let s_part : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 0
     let e1 : Fin 2 → ℝ := fun i => match i with | 0 => 0 | 1 => 1
     agopMat (activeJac W₂ s_on W₁) = (4 : ℝ) • nfmMat W₁ ∧
     vecDot e1 ((agopMat (activeJac W₂ s_part W₁)).mulVec e1) = 0 ∧
     0 < 4 * vecDot e1 ((nfmMat W₁).mulVec e1)) ∧
    (let B : Matrix (Fin 1024) (Fin 4) ℝ := fun _ _ => 1
     let A : Matrix (Fin 4) (Fin 1024) ℝ := fun _ _ => 1 / 1024
     let dB : Matrix (Fin 1024) (Fin 4) ℝ := fun _ _ => 1 / 4
     let dA : Matrix (Fin 4) (Fin 1024) ℝ := fun _ _ => 1 / 4096
     let x : Fin 1024 → ℝ := fun _ => 1
     ((1 / 4 : ℝ) / (1 / 4096 : ℝ) = 1024) ∧
     (∀ j : Fin 1024,
       ((dB * A).mulVec x) j = 1 ∧
       ((B * dA).mulVec x) j = 1))

```

### `M12` — M12 (`M04 × M10 × A07` | Deepens `M-4`, `A-5`): — Asymmetric Chinchilla `IsoFLOP` Power Laws & Sparse `MoE` Active-Parameter FLOP Scaling
*File*: `TheoryLab/NNSubRiemannian/M12IsoFLOPAndMoEScaling.lean` (247 lines | 3 theorems, 0 lemmas, 4 defs)

```lean
theorem chinchilla_isoflop_asymmetric_exact {α β A B C : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    let Nstar := chinchillaNStar α β A B C
    let Dstar := chinchillaDStar α β A B C
    (0 < Nstar ∧ 0 < Dstar ∧ 6 * Nstar * Dstar = C) ∧
    (α * A * Nstar ^ (-α) = β * B * Dstar ^ (-β)) ∧
    (β / (α + β) + α / (α + β) = 1 ∧ (β / (α + β) = 1 / 2 ↔ α = β)) ∧
    (∀ N : ℝ, 0 < N →
      let gN := -α * A * N ^ (-α - 1) + β * B * (C / 6) ^ (-β) * N ^ (β - 1)
      HasDerivAt (isoFlopLoss α β A B C) gN N ∧
      (N < Nstar → gN < 0) ∧
      (N = Nstar → gN = 0) ∧
      (Nstar < N → 0 < gN))

theorem sparse_moe_flop_savings {E k : ℕ} (hk : 1 ≤ k) (hkE : k < E)
    {N_shared N_exp D : ℝ} (hsh : 0 ≤ N_shared) (hexp : 0 < N_exp) (hD : 0 < D) :
    ((6 * (N_shared + N_exp) * D) / (6 * (N_shared + ((k : ℝ) / (E : ℝ)) * N_exp) * D) =
      moeFlopSavings E k N_shared N_exp) ∧
    (1 < moeFlopSavings E k N_shared N_exp) ∧
    (moeFlopSavings E k N_shared N_exp ≤ (E : ℝ) / (k : ℝ)) ∧
    (moeFlopSavings E k N_shared N_exp = (E : ℝ) / (k : ℝ) ↔ N_shared = 0)

theorem isoflop_moe_m12_witness :
    (((1 / 2 : ℝ) / (1 / 2 + 1 / 2) = 1 / 2) ∧
     ((1 / 2 : ℝ) / (1 / 3 + 1 / 2) = 3 / 5 ∧ (1 / 3 : ℝ) / (1 / 3 + 1 / 2) = 2 / 5)) ∧
    (moeFlopSavings 8 2 0 100 = 4 ∧
     moeFlopSavings 8 2 20 100 = 8 / 3 ∧
     1 < moeFlopSavings 8 2 20 100 ∧
     moeFlopSavings 8 2 20 100 < 4)

```

### `M13` — M13 (`M04 × M12 × A01 × A04 × A12` | Deepens `M-4`, `M-5`, `A-1`): — Inference-Aware Overtraining Scaling (Llama-3), Best-of-`N` Exact `KL` & `pass@k`, and Quantization Outlier Amp
*File*: `TheoryLab/NNSubRiemannian/M13OvertrainingBoNAndQuant.lean` (551 lines | 4 theorems, 0 lemmas, 8 defs)

```lean
theorem inference_aware_overtraining {α β A B C_tot I : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C_tot) (hI : 0 < I) :
    (∀ N : ℝ, N ≠ 0 → 6 * N * infTokens C_tot I N + 2 * N * I = C_tot) ∧
    (∀ N : ℝ, 0 < N → N < C_tot / (2 * I) →
      0 < infTokens C_tot I N ∧
      HasDerivAt (infAwareLoss α β A B C_tot I) (infAwareLossDeriv α β A B C_tot I N) N) ∧
    (∀ N₁ N₂ : ℝ, 0 < N₁ → N₁ < N₂ → N₂ < C_tot / (2 * I) →
      N₁ * infAwareLossDeriv α β A B C_tot I N₁ <
        N₂ * infAwareLossDeriv α β A B C_tot I N₂) ∧
    (∀ Nstar : ℝ, 0 < Nstar → Nstar < C_tot / (2 * I) →
      infAwareLossDeriv α β A B C_tot I Nstar = 0 →
      let Dstar := infTokens C_tot I Nstar
      (α * A * Nstar ^ (-α) = β * B * Dstar ^ (-β) * (1 + I / (3 * Dstar))) ∧
      (β * B * Dstar ^ (-β) < α * A * Nstar ^ (-α)) ∧
      (∀ N : ℝ, 0 < N → N < Nstar → infAwareLossDeriv α β A B C_tot I N < 0) ∧
      (∀ N : ℝ, Nstar < N → N < C_tot / (2 * I) → 0 < infAwareLossDeriv α β A B C_tot I N)) ∧
    (∀ N₀ D₀ Nstar : ℝ, 0 < N₀ → 0 < D₀ → 6 * N₀ * D₀ = C_tot →
      α * A * N₀ ^ (-α) = β * B * D₀ ^ (-β) →
      N₀ < C_tot / (2 * I) →
      0 < Nstar → Nstar < C_tot / (2 * I) →
      infAwareLossDeriv α β A B C_tot I Nstar = 0 →
      0 < infAwareLossDeriv α β A B C_tot I N₀ ∧
      Nstar < N₀ ∧
      D₀ ^ β / N₀ ^ α < (infTokens C_tot I Nstar) ^ β / Nstar ^ α)

theorem bon_kl_and_pass_at_k :
    (∀ (N : ℕ), 1 ≤ N →
      bonKLAntideriv N 1 = bonKL N ∧
      (∀ u : ℝ, 0 < u →
        HasDerivAt (bonKLAntideriv N)
          ((N : ℝ) * u ^ (N - 1) * Real.log ((N : ℝ) * u ^ (N - 1))) u) ∧
      (bonKL N < bonKL (N + 1))) ∧
    (bonKL 1 = 0 ∧ ∀ N : ℕ, 2 ≤ N → 0 < bonKL N ∧ bonKL N < Real.log (N : ℝ)) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 →
      passAtK p 0 = 0 ∧
      passAtK p 1 = p ∧
      (∀ k : ℕ, 1 ≤ k → 0 < passAtK p k ∧ passAtK p k < 1) ∧
      (∀ k : ℕ, passAtK p k < passAtK p (k + 1)) ∧
      (∀ k : ℕ,
        passAtK p (k + 2) - passAtK p (k + 1) = (1 - p) * (passAtK p (k + 1) - passAtK p k) ∧
        passAtK p (k + 2) - passAtK p (k + 1) < passAtK p (k + 1) - passAtK p k) ∧
      Tendsto (passAtK p) atTop (𝓝 1))

theorem quantization_outlier_amplification {b : ℕ} (hb : 2 ≤ b) {M m κ : ℝ}
    (hM : 0 < M) (hm : 0 < m) (hκ : 1 < κ) :
    (1 ≤ symQuantMax b) ∧
    (∀ x : ℝ, |symQuant b M x - x| ≤ M / (2 * (symQuantMax b : ℝ))) ∧
    (symQuantMax (b + 1) = 2 * symQuantMax b + 1 ∧
      M / (2 * (symQuantMax (b + 1) : ℝ)) < (M / (2 * (symQuantMax b : ℝ))) / 2) ∧
    ((κ * m) / (2 * (symQuantMax b : ℝ)) = κ * (m / (2 * (symQuantMax b : ℝ))) ∧
      m / (2 * (symQuantMax b : ℝ)) < (κ * m) / (2 * (symQuantMax b : ℝ)))

theorem overtraining_bon_quant_m13_witness :
    (0 < infAwareLossDeriv (1 / 2) (1 / 2) 1 1 600 3 10 ∧
      ∀ Nstar : ℝ, 0 < Nstar → Nstar < 600 / (2 * 3) →
        infAwareLossDeriv (1 / 2) (1 / 2) 1 1 600 3 Nstar = 0 →
        Nstar < 10 ∧ 1 < (infTokens 600 3 Nstar) ^ (1 / 2 : ℝ) / Nstar ^ (1 / 2 : ℝ)) ∧
    (bonKL 1 = 0 ∧ bonKL 2 = Real.log 2 - 1 / 2 ∧ 0 < bonKL 2 ∧ bonKL 2 < Real.log 2 ∧
      passAtK (1 / 2) 4 = 15 / 16) ∧
    (symQuantMax 8 = 127 ∧
      (100 : ℝ) / (2 * (symQuantMax 8 : ℝ)) = 50 / 127 ∧
      (1 : ℝ) / 3 < (100 : ℝ) / (2 * (symQuantMax 8 : ℝ)) ∧
      (1 : ℝ) / (2 * (symQuantMax 8 : ℝ)) = 1 / 254)

```

### `M14` — M14 (`M04 × M13 × A01 × A04 × D13` | Deepens `M-4`, `M-5`, `A-1`, `D-4`): — `GRPO` Group-Relative Advantage Invariance, Max-Entropy Ceiling & Exact Bernoulli `Pinsker` Inequality
*File*: `TheoryLab/NNSubRiemannian/M14GRPOEntropyAndPinsker.lean` (453 lines | 4 theorems, 0 lemmas, 6 defs)

```lean
theorem grpo_group_advantage_law {G : ℕ} (hG : 0 < G) (r : Fin G → ℝ) :
    ((∀ c₀ : ℝ, (∀ i, r i = c₀) →
        groupVar r = 0 ∧ groupStd r = 0 ∧ ∀ i, grpoAdv r i = 0)) ∧
    (0 < groupVar r →
      (∑ i : Fin G, grpoAdv r i = 0) ∧
      ((∑ i : Fin G, (grpoAdv r i) ^ 2) / (G : ℝ) = 1) ∧
      (∀ a b : ℝ, 0 < a → grpoAdv (fun i => a * r i + b) = grpoAdv r)) ∧
    (∀ (S : Finset (Fin G)), 0 < S.card → S.card < G →
      let rb : Fin G → ℝ := fun i => if i ∈ S then 1 else 0
      let c : ℝ := (S.card : ℝ)
      (∀ i ∈ S, grpoAdv rb i = Real.sqrt (((G : ℝ) - c) / c)) ∧
      (∀ i ∉ S, grpoAdv rb i = -Real.sqrt (c / ((G : ℝ) - c))))

theorem entropy_uniform_ceiling {K : ℕ} (hK : 0 < K) (p : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin K, p i = 1) :
    (shannonEnt_m14 p = Real.log (K : ℝ) - ∑ i : Fin K, p i * Real.log (p i / (1 / (K : ℝ)))) ∧
    (0 ≤ shannonEnt_m14 p ∧ shannonEnt_m14 p ≤ Real.log (K : ℝ)) ∧
    (shannonEnt_m14 (fun _ : Fin K => 1 / (K : ℝ)) = Real.log (K : ℝ)) ∧
    (shannonEnt_m14 p = Real.log (K : ℝ) ↔ ∀ i, p i = 1 / (K : ℝ))

theorem pinsker_kl_lower_bound {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ klBern p q

theorem grpo_entropy_pinsker_m14_witness :
    (let rb : Fin 4 → ℝ := fun i => if i ∈ ({⟨0, by norm_num⟩} : Finset (Fin 4)) then 1 else 0;
      grpoAdv rb ⟨0, by norm_num⟩ = Real.sqrt 3 ∧
      grpoAdv rb ⟨1, by norm_num⟩ = -Real.sqrt (1 / 3) ∧
      ∑ i : Fin 4, grpoAdv rb i = 0 ∧
      (∑ i : Fin 4, (grpoAdv rb i) ^ 2) / 4 = 1) ∧
    (shannonEnt_m14 (fun _ : Fin 4 => (1 : ℝ) / 4) = Real.log 4 ∧
      shannonEnt_m14 ![1 / 2, 1 / 4, 1 / 8, 1 / 8] < Real.log 4) ∧
    ((1 : ℝ) / 8 ≤ klBern (3 / 4) (1 / 2))

```

### `M15` — M24 (`M13 × M16 × M22 × M23 × D23 × O24 × A23` | Deepens `M-1`, `M-4`, `M-5` — closes Round 15): — Finite-Class `PAC` Generalization Sample Complexity, Sub-Gaussian `Best-of-N` Exp
*File*: `TheoryLab/NNSubRiemannian/M15PACSubGaussianBoNAndUnified.lean` (387 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem pac_finite_class_sample_complexity {H K n : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (hn : 1 ≤ n)
    (p : Fin K → ℝ) (ℓ : Fin H → Fin K → ℝ) (a b ε δ : ℝ)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hab : a < b) (hℓ : ∀ h i, a ≤ ℓ h i ∧ ℓ h i ≤ b)
    (hε : 0 < ε) (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H : ℝ)) + Real.log (1 / δ)) / (2 * ε ^ 2) ≤ (n : ℝ)) :
    let μ : Fin H → ℝ := fun h => ∑ i : Fin K, p i * ℓ h i
    let emp : Fin H → (Fin n → Fin K) → ℝ := fun h x => (∑ j : Fin n, ℓ h (x j)) / (n : ℝ)
    let w : (Fin n → Fin K) → ℝ := fun x => ∏ j : Fin n, p (x j)
    (∑ h : Fin H, ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |emp h x - μ h|), w x ≤ δ) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ∃ h : Fin H, ε ≤ |emp h x - μ h|), w x ≤ δ)

theorem subgaussian_bon_expected_reward_ceiling {K N : ℕ} (hK : 1 ≤ K) (hN : 2 ≤ N)
    (q r : Fin K → ℝ) (a b : ℝ) (hq : ∀ i, 0 < q i) (hsq : ∑ i : Fin K, q i = 1)
    (hab : a < b) (hr : ∀ i : Fin K, a ≤ r i ∧ r i ≤ b) :
    let hNne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let μ := ∑ i : Fin K, q i * r i
    let w : (Fin N → Fin K) → ℝ := fun x => ∏ j : Fin N, q (x j)
    let M : (Fin N → Fin K) → ℝ := fun x => Finset.univ.sup' hNne (fun j => r (x j))
    μ ≤ ∑ x : Fin N → Fin K, w x * M x ∧
    ∑ x : Fin N → Fin K, w x * M x ≤ μ + (b - a) * Real.sqrt (Real.log (N : ℝ) / 2)

theorem unified_round15_rlhf_certificate {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T)
    {ε_ppo G β a b : ℝ} (hε0 : 0 < ε_ppo) (hε1 : ε_ppo < 1) (hG : 0 < G) (hβ : 0 < β)
    (z v q r : Fin K → ℝ) (vMin vMax : ℝ)
    (hv : ∀ i, vMin ≤ v i ∧ v i ≤ vMax)
    (hq : ∀ i, 0 < q i) (hsq : ∑ i : Fin K, q i = 1)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) :
    (Real.sqrt (∑ i : Fin K, (smaxJacApp (smaxVec z) v i) ^ 2) ≤
      (1 / 2) * Real.sqrt (∑ i : Fin K, (v i) ^ 2)) ∧
    (∀ ratio A : ℝ, 0 ≤ A → ppoClip ratio ε_ppo A ≤ (1 + ε_ppo) * A) ∧
    (let ηStar := Real.sqrt (8 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2))
     Real.log (K : ℝ) / ηStar + (ηStar / 8) * (T : ℝ) * G ^ 2 =
       G * Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2)) ∧
    (0 ≤ cgfVec q r β / β - ∑ i : Fin K, q i * r i ∧
      cgfVec q r β / β - ∑ i : Fin K, q i * r i ≤ β * (b - a) ^ 2 / 8)

theorem pac_bon_unified_m24_witness :
    (∀ (ℓ : Fin 8 → Fin 2 → ℝ), (∀ h i, 0 ≤ ℓ h i ∧ ℓ h i ≤ 1) →
      let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let μ : Fin 8 → ℝ := fun h => ∑ i : Fin 2, p i * ℓ h i
      let emp : Fin 8 → (Fin 12 → Fin 2) → ℝ := fun h x => (∑ j : Fin 12, ℓ h (x j)) / 12
      ∑ x ∈ Finset.univ.filter (fun x : Fin 12 → Fin 2 => ∃ h : Fin 8, (1 / 2 : ℝ) ≤ |emp h x - μ h|),
        ∏ j : Fin 12, p (x j) ≤ 1 / 10) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let r : Fin 2 → ℝ := ![-1, 1]
     let h2 : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
     let h16 : (Finset.univ : Finset (Fin 16)).Nonempty := ⟨0, Finset.mem_univ _⟩
     (0 ≤ ∑ x : Fin 2 → Fin 2, (∏ j : Fin 2, q (x j)) * Finset.univ.sup' h2 (fun j => r (x j)) ∧
       ∑ x : Fin 2 → Fin 2, (∏ j : Fin 2, q (x j)) * Finset.univ.sup' h2 (fun j => r (x j)) ≤
         Real.sqrt (2 * Real.log 2)) ∧
     (0 ≤ ∑ x : Fin 16 → Fin 2, (∏ j : Fin 16, q (x j)) * Finset.univ.sup' h16 (fun j => r (x j)) ∧
       ∑ x : Fin 16 → Fin 2, (∏ j : Fin 16, q (x j)) * Finset.univ.sup' h16 (fun j => r (x j)) ≤
         Real.sqrt (2 * Real.log 16))) ∧
    (ppoClip (3 / 2) (1 / 5) 2 ≤ 12 / 5 ∧
     (let ηStar := Real.sqrt (8 * Real.log 4 / 16)
      Real.log 4 / ηStar + (ηStar / 8) * 16 = Real.sqrt (8 * Real.log 4)) ∧
     (0 ≤ cgfVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![-1, 1] : Fin 2 → ℝ) 1 ∧
      cgfVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![-1, 1] : Fin 2 → ℝ) 1 ≤ 1 / 2))

```

### `M16` — M36 (`M-6` | Level-2 Frontier: Random Matrix Theory & Spiked Spectral Phase Transition): — Rank-1 Spiked Perturbation Secular Law, Exact BBP-Type Outlier Threshold & Eigenvector Ov
*File*: `TheoryLab/NNSubRiemannian/M16SpikedRMTAndBBP.lean` (1440 lines | 6 theorems, 29 lemmas, 15 defs)

```lean
theorem additive_rank1_secular_and_overlap {n : ℕ} (d u : Fin n → ℝ) {θ lam : ℝ}
    (hθ : 0 < θ) (havoid : ∀ i, d i ≠ lam) :
    HasDerivAt (secular d u) (-(secularNegDeriv d u lam)) lam ∧
    ((∃ v : Fin n → ℝ, v ≠ 0 ∧ (diagPlusSpike d u θ).mulVec v = lam • v) ↔
      θ * secular d u lam = 1) ∧
    (∀ v : Fin n → ℝ, v ≠ 0 → (diagPlusSpike d u θ).mulVec v = lam • v →
      dot v u ^ 2 / normSq v = 1 / (θ ^ 2 * secularNegDeriv d u lam)) ∧
    (∀ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 → Qᵀ * Q = 1 →
      let M := Q * Matrix.diagonal d * Qᵀ + θ • Matrix.vecMulVec (Q.mulVec u) (Q.mulVec u)
      ((∃ w : Fin n → ℝ, w ≠ 0 ∧ M.mulVec w = lam • w) ↔ θ * secular d u lam = 1) ∧
      (∀ w : Fin n → ℝ, w ≠ 0 → M.mulVec w = lam • w →
        dot w (Q.mulVec u) ^ 2 / normSq w = 1 / (θ ^ 2 * secularNegDeriv d u lam)))

theorem additive_rank1_outlier_threshold_and_monotonicity {n : ℕ} [NeZero n]
    (d u : Fin n → ℝ) (hu : normSq u = 1) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    let dMax := Finset.univ.sup' hne d
    let dBar := ∑ i : Fin n, u i ^ 2 * d i
    (∀ θ lam : ℝ, 0 < θ → dMax < lam → θ * secular d u lam = 1 →
      dBar + θ ≤ lam ∧ lam ≤ dMax + θ) ∧
    (∀ θ₁ θ₂ lam₁ lam₂ : ℝ, 0 < θ₁ → θ₁ < θ₂ → dMax < lam₁ → dMax < lam₂ →
      θ₁ * secular d u lam₁ = 1 → θ₂ * secular d u lam₂ = 1 → lam₁ < lam₂) ∧
    ((∀ i, d i = dMax → u i = 0) →
      0 < secular d u dMax ∧
      let θc := (secular d u dMax)⁻¹
      0 < θc ∧
      (∀ θ, 0 < θ → θ ≤ θc →
        (¬ ∃ lam > dMax, ∃ v : Fin n → ℝ, v ≠ 0 ∧ (diagPlusSpike d u θ).mulVec v = lam • v) ∧
        (∀ k, d k = dMax →
          (diagPlusSpike d u θ).mulVec (Pi.single k 1 : Fin n → ℝ) =
            dMax • (Pi.single k 1 : Fin n → ℝ) ∧
          dot (Pi.single k 1 : Fin n → ℝ) u = 0)) ∧
      (∀ θ, θc < θ →
        (∃! lam : ℝ, dMax < lam ∧ θ * secular d u lam = 1) ∧
        (∀ lam, dMax < lam → θ * secular d u lam = 1 →
          let v : Fin n → ℝ := fun i => u i / (lam - d i)
          v ≠ 0 ∧ (diagPlusSpike d u θ).mulVec v = lam • v ∧ 0 < dot v u ^ 2 / normSq v))) ∧
    ((∃ i, d i = dMax ∧ u i ≠ 0) →
      ∀ θ, 0 < θ → ∃! lam : ℝ, dMax < lam ∧ θ * secular d u lam = 1)

theorem additive_rank1_cauchy_interlacing {m : ℕ} [NeZero m] (d u : Fin m → ℝ)
    (hstrict : StrictMono d) (hu : ∀ k, u k ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    ∃ lam : Fin m → ℝ,
      (∀ k, d k < lam k) ∧
      (∀ k (hk : k.val + 1 < m), lam k < d ⟨k.val + 1, hk⟩) ∧
      (∀ k, θ * secular d u (lam k) = 1) ∧
      (∀ k, ∃ v : Fin m → ℝ, v ≠ 0 ∧ (diagPlusSpike d u θ).mulVec v = lam k • v)

theorem multiplicative_rank1_secular_and_overlap {n : ℕ} (d u : Fin n → ℝ)
    (hu : normSq u = 1) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    (havoid : ∀ i, d i ≠ lam) :
    ((∃ v : Fin n → ℝ, v ≠ 0 ∧ (multSpike d u θ).mulVec v = lam • v) ↔
      lam * secular d u lam = (1 + θ) / θ) ∧
    (∀ v : Fin n → ℝ, v ≠ 0 → (multSpike d u θ).mulVec v = lam • v →
      dot v u ^ 2 / normSq v =
        1 / ((θ ^ 2 / (1 + θ)) * (lam ^ 2 * secularNegDeriv d u lam) - θ))

theorem mp_stieltjes_and_bbp_phase_transition {γ : ℝ} (hγ : 0 < γ) :
    (∀ g ∈ Set.Ioo (0 : ℝ) 1,
      mpEdgePlus γ ≤ mpZ γ g ∧ (mpZ γ g = mpEdgePlus γ ↔ g = 1 / (1 + Real.sqrt γ)) ∧
      HasDerivAt (mpZ γ) (γ / (1 - g) ^ 2 - 1 / g ^ 2) g) ∧
    (∀ θ, 0 < θ → θ ≤ Real.sqrt γ →
      ¬ ∃ lam > mpEdgePlus γ, lam * mpStieltjes γ lam = (1 + θ) / θ) ∧
    bbpOverlap γ (Real.sqrt γ) = 0 ∧
    (∀ θ, Real.sqrt γ < θ →
      (∃! lam : ℝ, mpEdgePlus γ < lam ∧ lam * mpStieltjes γ lam = (1 + θ) / θ) ∧
      let lam := bbpOutlier γ θ
      let g := mpCompanion γ lam
      mpEdgePlus γ < lam ∧
      lam - mpEdgePlus γ = (θ - Real.sqrt γ) ^ 2 / θ ∧
      g = 1 / (1 + θ) ∧
      lam * mpStieltjes γ lam = (1 + θ) / θ ∧
      (∃ s' : ℝ, HasDerivAt (mpStieltjes γ) s' lam ∧
        -(lam ^ 2 * s') = (1 + θ) ^ 2 / (θ ^ 2 * (1 - γ / θ ^ 2)) ∧
        1 / ((θ ^ 2 / (1 + θ)) * (lam ^ 2 * (-s')) - θ) = bbpOverlap γ θ) ∧
      bbpOverlap γ θ = (-(g) * (γ / (1 - g) ^ 2 - 1 / g ^ 2)) / lam ∧
      0 < bbpOverlap γ θ ∧ bbpOverlap γ θ < 1) ∧
    StrictMonoOn (bbpOverlap γ) (Set.Ioi (Real.sqrt γ)) ∧
    Tendsto (bbpOverlap γ) (nhdsWithin (Real.sqrt γ) (Set.Ioi (Real.sqrt γ))) (nhds 0) ∧
    Tendsto (bbpOverlap γ) atTop (nhds 1)

theorem spiked_rmt_bbp_m36_witness :
    let d : Fin 3 → ℝ := ![4, 1, 0]
    let u : Fin 3 → ℝ := ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let v : Fin 3 → ℝ := ![0, 6, 5]
    let e0 : Fin 3 → ℝ := ![1, 0, 0]
    normSq u = 1 ∧
    (secular d u 4)⁻¹ = 24 / 7 ∧
    (¬ ∃ lam : ℝ, lam > 4 ∧ ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ (diagPlusSpike d u 3).mulVec w = lam • w) ∧
    (diagPlusSpike d u 3).mulVec e0 = (4 : ℝ) • e0 ∧ dot e0 u = 0 ∧
    (diagPlusSpike d u (60 / 11)).mulVec v = (6 : ℝ) • v ∧
    dot v u ^ 2 / normSq v = 121 / 122 ∧
    (6 : ℝ) * secular d u 6 = (1 + 10) / 10 ∧
    1 / (((10 : ℝ) ^ 2 / (1 + 10)) * ((6 : ℝ) ^ 2 * secularNegDeriv d u 6) - 10) = 11 / 12 ∧
    mpEdgePlus 1 = 4 ∧
    (¬ ∃ lam > 4, lam * mpStieltjes 1 lam = 3) ∧
    bbpOverlap 1 1 = 0 ∧
    bbpOutlier 1 2 = 9 / 2 ∧
    mpCompanion 1 (9 / 2) = 1 / 3 ∧
    mpStieltjes 1 (9 / 2) = 1 / 3 ∧
    bbpOverlap 1 2 = 1 / 2

```

### `M17` — M37 (`M-7` | Level-2 Frontier: Information Theory, Bottleneck & Rate-Distortion): — Gaussian Rate-Distortion Reverse Water-Filling, Shannon Data-Processing Chain Rule — & Exact Inf
*File*: `TheoryLab/NNSubRiemannian/M17RateDistortionAndIB.lean` (611 lines | 4 theorems, 0 lemmas, 7 defs)

```lean
theorem gaussian_rate_distortion_reverse_waterfilling {n : ℕ}
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) {θ : ℝ} (hθ : 0 < θ) :
    let dStar := waterFill v θ
    let D := ∑ i : Fin n, dStar i
    (∀ i, 0 < dStar i ∧ dStar i ≤ v i) ∧
    (∀ i, (1 / 2) * Real.log (v i / dStar i) = 0 ↔ v i ≤ θ) ∧
    (∀ i, 0 < (1 / 2) * Real.log (v i / dStar i) ↔ θ < v i) ∧
    (∀ d : Fin n → ℝ, (∀ i, 0 < d i ∧ d i ≤ v i) → (∑ i : Fin n, d i) ≤ D →
      (D - ∑ i : Fin n, d i) / (2 * θ) ≤ gaussRate v d - gaussRate v dStar ∧
      gaussRate v dStar ≤ gaussRate v d ∧
      (gaussRate v d = gaussRate v dStar ↔ ∀ i, d i = dStar i))

theorem shannon_data_processing_inequality {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : X → Y → ℝ) (K : Y → Z → ℝ)
    (hpXY : ∀ x y, 0 ≤ pXY x y) (hK : ∀ y z, 0 ≤ K y z)
    (hK_sum : ∀ y, ∑ z : Z, K y z = 1) :
    let pXYZ : X → Y → Z → ℝ := fun x y z => pXY x y * K y z
    let pXZ : X → Z → ℝ := fun x z => ∑ y : Y, pXYZ x y z
    let pYZ : Y → Z → ℝ := fun y z => ∑ x : X, pXYZ x y z
    let pZ : Z → ℝ := fun z => ∑ x : X, ∑ y : Y, pXYZ x y z
    mutualInfo pXY - mutualInfo pXZ = condMutualInfo pXYZ ∧
    0 ≤ condMutualInfo pXYZ ∧
    mutualInfo pXZ ≤ mutualInfo pXY ∧
    (mutualInfo pXZ = mutualInfo pXY ↔
      ∀ x y z, 0 < pXYZ x y z → pXYZ x y z * pZ z = pXZ x z * pYZ y z)

theorem gaussian_information_bottleneck_phase_transition {ρ2 : ℝ}
    (hρ0 : 0 < ρ2) (hρ1 : ρ2 < 1) :
    (∀ β α : ℝ, 0 < β → 0 ≤ α →
      HasDerivAt (ibLag ρ2 β)
        ((1 / (2 * (1 + α))) * (ρ2 / (1 + (1 - ρ2) * α) - β⁻¹)) α) ∧
    (∀ β : ℝ, 0 < β → β ≤ ρ2⁻¹ →
      ∀ α : ℝ, 0 < α → ibLag ρ2 β α < ibLag ρ2 β 0) ∧
    (∀ β : ℝ, ρ2⁻¹ < β →
      let αStar := (β * ρ2 - 1) / (1 - ρ2)
      0 < αStar ∧
      (∀ α : ℝ, 0 ≤ α → α ≠ αStar → ibLag ρ2 β α < ibLag ρ2 β αStar) ∧
      ibRel ρ2 αStar = (1 / 2) * Real.log ((1 - β⁻¹) / (1 - ρ2)) ∧
      0 < ibRel ρ2 αStar) ∧
    Tendsto (fun β : ℝ => ibRel ρ2 ((β * ρ2 - 1) / (1 - ρ2)))
      (nhdsWithin ρ2⁻¹ (Set.Ioi ρ2⁻¹)) (nhds 0) ∧
    Tendsto (fun β : ℝ => ibRel ρ2 ((β * ρ2 - 1) / (1 - ρ2)))
      atTop (nhds ((1 / 2) * Real.log (1 / (1 - ρ2))))

theorem info_bottleneck_waterfilling_m37_witness :
    let v : Fin 3 → ℝ := ![4, 1, 1 / 4]
    let dAlt : Fin 3 → ℝ := ![5 / 4, 3 / 4, 1 / 4]
    waterFill v 1 = ![1, 1, 1 / 4] ∧
    (∑ i : Fin 3, waterFill v 1 i) = 9 / 4 ∧
    gaussRate v (waterFill v 1) = Real.log 2 ∧
    gaussRate v (waterFill v 1) < gaussRate v dAlt ∧
    (∀ α : ℝ, 0 < α → ibLag (1 / 2) 2 α < ibLag (1 / 2) 2 0) ∧
    (∀ α : ℝ, 0 ≤ α → α ≠ 2 → ibLag (1 / 2) 4 α < ibLag (1 / 2) 4 2) ∧
    ibRate 2 = (1 / 2) * Real.log 3 ∧
    ibRel (1 / 2) 2 = (1 / 2) * Real.log (3 / 2)

```

### `M18` — M38 (`M-8` | Level-2 Frontier: Mean-Field / Wasserstein Gradient Flow & Feature-Learning Bridges): — Entropic Boltzmann-Gibbs Global Optimality, Fenchel-Rockafellar Strong Duality,
*File*: `TheoryLab/NNSubRiemannian/M18MeanFieldEntropicAndMcKeanVlasov.lean` (768 lines | 5 theorems, 4 lemmas, 8 defs)

```lean
theorem klDiv_nonneg_and_eq_zero_iff {Θ : Type*} [Fintype Θ] {μ ν : Θ → ℝ}
    (hμ : IsProb μ) (hν_pos : ∀ θ, 0 < ν θ) (hν_sum : ∑ θ : Θ, ν θ = 1) :
    0 ≤ klDiv μ ν ∧ (klDiv μ ν = 0 ↔ μ = ν)

theorem meanfield_entropic_gibbs_global_optimality {Θ : Type*} [Fintype Θ] [Nonempty Θ] {d : ℕ}
    (φ : Θ → Fin d → ℝ) (μ₀ : Θ → ℝ) (hμ₀_pos : ∀ θ, 0 < μ₀ θ)
    (y : Fin d → ℝ) (τ : ℝ) (hτ : 0 < τ) :
    (∀ (μ : Θ → ℝ), (∀ θ, 0 ≤ μ θ) → ∑ θ : Θ, μ θ = 1 → ∀ lam : Fin d → ℝ,
      freeEnergy φ μ₀ y τ μ - dualObj φ μ₀ y τ lam =
        (1 / 2 : ℝ) * sqNorm ((mfPredict φ μ - y) - lam) +
          τ * klDiv μ (gibbsDist φ μ₀ τ lam)) ∧
    (∀ (μ : Θ → ℝ), IsProb μ → ∀ lam : Fin d → ℝ,
      dualObj φ μ₀ y τ lam ≤ freeEnergy φ μ₀ y τ μ) ∧
    (∀ (μStar : Θ → ℝ),
      let rStar := mfPredict φ μStar - y
      μStar = gibbsDist φ μ₀ τ rStar →
      dualObj φ μ₀ y τ rStar = freeEnergy φ μ₀ y τ μStar ∧
      (∀ μ : Θ → ℝ, IsProb μ →
        freeEnergy φ μ₀ y τ μ - freeEnergy φ μ₀ y τ μStar =
          (1 / 2 : ℝ) * sqNorm (mfPredict φ μ - mfPredict φ μStar) + τ * klDiv μ μStar ∧
        freeEnergy φ μ₀ y τ μStar ≤ freeEnergy φ μ₀ y τ μ ∧
        (freeEnergy φ μ₀ y τ μ = freeEnergy φ μ₀ y τ μStar ↔ μ = μStar)))

theorem meanfield_birth_death_dissipation {Θ : Type*} [Fintype Θ] [Nonempty Θ] {d : ℕ}
    (φ : Θ → Fin d → ℝ) (μ₀ : Θ → ℝ) (hμ₀_pos : ∀ θ, 0 < μ₀ θ)
    (y : Fin d → ℝ) (τ : ℝ) (hτ : 0 < τ) :
    (∀ (μ : ℝ → Θ → ℝ) (t : ℝ),
      let g := fun θ => dotProduct (φ θ) (mfPredict φ (μ t) - y) + τ * Real.log (μ t θ / μ₀ θ)
      let gbar := ∑ θ : Θ, μ t θ * g θ
      (∀ θ, 0 < μ t θ) →
      ∑ θ : Θ, μ t θ = 1 →
      (∀ θ, HasDerivAt (fun s => μ s θ) (-(μ t θ * (g θ - gbar))) t) →
      HasDerivAt (fun s => ∑ θ : Θ, μ s θ) 0 t ∧
      HasDerivAt (fun s => freeEnergy φ μ₀ y τ (μ s))
        (-∑ θ : Θ, μ t θ * (g θ - gbar) ^ 2) t ∧
      -∑ θ : Θ, μ t θ * (g θ - gbar) ^ 2 ≤ 0) ∧
    (∀ (μ : Θ → ℝ),
      let g := fun θ => dotProduct (φ θ) (mfPredict φ μ - y) + τ * Real.log (μ θ / μ₀ θ)
      let gbar := ∑ θ : Θ, μ θ * g θ
      (∀ θ, 0 < μ θ) → ∑ θ : Θ, μ θ = 1 →
      (∑ θ : Θ, μ θ * (g θ - gbar) ^ 2 = 0 ↔ μ = gibbsDist φ μ₀ τ (mfPredict φ μ - y)))

theorem mckean_vlasov_finite_particle_and_kantorovich {Θ : Type*} [Fintype Θ] {d m : ℕ}
    (φ : Θ → Fin d → ℝ) :
    (∀ (ω : Fin m → Θ) (π : Equiv.Perm (Fin m)), mfEmpirical φ (ω ∘ π) = mfEmpirical φ ω) ∧
    (0 < m → ∀ p : Θ → ℝ, ∑ θ : Θ, p θ = 1 →
      ∑ ω : Fin m → Θ, (∏ k : Fin m, p (ω k)) *
        sqNorm (mfEmpirical φ ω - mfPredict φ p) =
        (1 / (m : ℝ)) * ((∑ θ : Θ, p θ * sqNorm (φ θ)) - sqNorm (mfPredict φ p))) ∧
    (∀ (μ ν : Θ → ℝ) (γ : Θ → Θ → ℝ) (dist : Θ → Θ → ℝ) (L : ℝ),
      (∀ a b, 0 ≤ γ a b) →
      (∀ a, ∑ b : Θ, γ a b = μ a) →
      (∀ b, ∑ a : Θ, γ a b = ν b) →
      ∀ k : Fin d, (∀ a b, |φ a k - φ b k| ≤ L * dist a b) →
        |(mfPredict φ μ - mfPredict φ ν) k| ≤ L * ∑ a : Θ, ∑ b : Θ, γ a b * dist a b) ∧
    (0 < m → ∀ (r : ℝ),
      (m : ℝ) * (-(1 / (m : ℝ)) * r) = -r ∧
      (m : ℝ) * (-(1 / Real.sqrt (m : ℝ)) * r) / (m : ℝ) = -(r / Real.sqrt (m : ℝ)))

theorem meanfield_entropic_m38_witness :
    let φ : Fin 2 → Fin 1 → ℝ := fun θ _ => if θ = 0 then 1 else -1
    let μ₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μStar : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let y : Fin 1 → ℝ := ![1 / 2]
    let τ : ℝ := 1 / (3 * Real.log 2)
    let g := fun θ : Fin 2 => dotProduct (φ θ) (mfPredict φ μ₀ - y) + τ * Real.log (μ₀ θ / μ₀ θ)
    let gbar := ∑ θ : Fin 2, μ₀ θ * g θ
    (μStar = gibbsDist φ μ₀ τ (mfPredict φ μStar - y)) ∧
    (dualObj φ μ₀ y τ (mfPredict φ μStar - y) = freeEnergy φ μ₀ y τ μStar) ∧
    (freeEnergy φ μ₀ y τ μ₀ - freeEnergy φ μ₀ y τ μStar = 1 / 18 + τ * klDiv μ₀ μStar ∧
     freeEnergy φ μ₀ y τ μStar < freeEnergy φ μ₀ y τ μ₀) ∧
    (0 < ∑ θ : Fin 2, μ₀ θ * (g θ - gbar) ^ 2 ∧
     0 < -(μ₀ 0 * (g 0 - gbar)) ∧ -(μ₀ 1 * (g 1 - gbar)) < 0) ∧
    (∀ m : ℕ, 0 < m →
      ∑ ω : Fin m → Fin 2, (∏ k : Fin m, μ₀ (ω k)) *
        sqNorm (mfEmpirical φ ω - mfPredict φ μ₀) = 1 / (m : ℝ)) ∧
    (100 * (-(1 / (100 : ℝ)) * 1) = (-1 : ℝ) ∧
     100 * (-(1 / Real.sqrt 100) * 1) / 100 = (-1 / 10 : ℝ))

```

### `M19` — M39 (`M-9` | Level-2 Frontier: Test-Time Scaling, Reasoning Search & Generative Sample-Quality Laws): — Best-of-`N` vs. Verifier Tree Search Scaling, CoT Error vs. Self-Correction 
*File*: `TheoryLab/NNSubRiemannian/M19TestTimeScalingAndDiffusionKL.lean` (1510 lines | 5 theorems, 7 lemmas, 12 defs)

```lean
theorem bestOfN_vs_prm_tree_search_scaling
    (p η δ ε : ℝ) (H : ℕ)
    (hp0 : 0 < p) (hp1 : p < 1) (hH : 1 ≤ H) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (∀ N : ℕ, 1 - η ≤ bonSuccess p H N → (1 - η) * (p ^ H)⁻¹ ≤ (N : ℝ)) ∧
    (∀ N : ℕ, 1 - η ≤ bonSuccess p H N →
      (1 - p ^ H) * (p ^ H)⁻¹ * Real.log (η⁻¹) ≤ (N : ℝ)) ∧
    (∀ N : ℕ, (p ^ H)⁻¹ * Real.log (η⁻¹) ≤ (N : ℝ) → 1 - η ≤ bonSuccess p H N) ∧
    (∀ B : ℕ, p⁻¹ * Real.log ((H : ℝ) / η) ≤ (B : ℝ) → 1 - η ≤ prmSuccess p H B) ∧
    (∀ B : ℕ, bonSuccess p H B ≤ prmSuccess p H B) ∧
    (∀ B : ℕ, 2 ≤ H → 2 ≤ B → bonSuccess p H B < prmSuccess p H B) ∧
    (0 < prmStepPass p δ ε ∧ prmStepPass p δ ε < 1) ∧
    (0 < verifierPrecision p δ ε ∧ verifierPrecision p δ ε ≤ 1) ∧
    (0 < ε → verifierPrecision p δ ε < 1) ∧
    (∀ B : ℕ, noisyPrmSuccess p δ ε H B < (verifierPrecision p δ ε) ^ H) ∧
    Tendsto (fun B : ℕ => noisyPrmSuccess p δ ε H B) atTop (nhds ((verifierPrecision p δ ε) ^ H)) ∧
    ((verifierPrecision p δ ε) ^ H ≤ 1 - η → ∀ B : ℕ, noisyPrmSuccess p δ ε H B < 1 - η) ∧
    (1 - η < (verifierPrecision p δ ε) ^ H →
      ∀ B : ℕ, (prmStepPass p δ ε)⁻¹ * Real.log ((H : ℝ) / (1 - (1 - η) / (verifierPrecision p δ ε) ^ H)) ≤ (B : ℝ) →
        1 - η ≤ noisyPrmSuccess p δ ε H B)

theorem cot_error_vs_self_correction_phase_transition
    (α β p₀ : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let pStar := β / (α + β)
    (∀ t : ℕ, cotAcc α β p₀ t = pStar + (1 - α - β) ^ t * (p₀ - pStar)) ∧
    |1 - α - β| < 1 ∧
    Tendsto (cotAcc α β p₀) atTop (nhds pStar) ∧
    (α + β ≤ 1 → ∀ t : ℕ, |cotAcc α β p₀ (t + 1) - pStar| ≤ |cotAcc α β p₀ t - pStar| ∧
      0 ≤ (cotAcc α β p₀ t - pStar) * (cotAcc α β p₀ (t + 1) - pStar)) ∧
    (1 < α + β → ∀ t : ℕ,
      (cotAcc α β p₀ t - pStar) * (cotAcc α β p₀ (t + 1) - pStar) =
        (1 - α - β) * (cotAcc α β p₀ t - pStar) ^ 2 ∧
      (cotAcc α β p₀ t ≠ pStar → (cotAcc α β p₀ t - pStar) * (cotAcc α β p₀ (t + 1) - pStar) < 0)) ∧
    ((1 / 2 < pStar ↔ α < β) ∧ (pStar = 1 / 2 ↔ α = β) ∧ (pStar < 1 / 2 ↔ β < α)) ∧
    (α < β → ∀ᶠ t in atTop, 1 / 2 < cotAcc α β p₀ t) ∧
    (β < α → ∀ᶠ t in atTop, cotAcc α β p₀ t < 1 / 2) ∧
    (∀ t : ℕ, cotAcc α 0 p₀ t = (1 - α) ^ t * p₀) ∧
    Tendsto (cotAcc α 0 p₀) atTop (nhds 0) ∧
    (0 ≤ p₀ → p₀ ≤ 1 → ∀ t : ℕ, cotAcc α 0 p₀ t ≤ cotAcc α β p₀ t) ∧
    (0 ≤ p₀ → p₀ < 1 → ∀ t : ℕ, 1 ≤ t → cotAcc α 0 p₀ t < cotAcc α β p₀ t) ∧
    (0 ≤ p₀ → p₀ ≤ 1 → ∀ t : ℕ, 2 ≤ t → cotAcc α 0 p₀ t < cotAcc α β p₀ t)

theorem imperfect_verifier_best_of_n_goodhart_ceiling
    (q δ ε : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let sPass := q * (1 - δ) + (1 - q) * ε
    let sFail := 1 - sPass
    let precPass := verifierPrecision q δ ε
    let precFail := q * δ / sFail
    (∀ N : ℕ, 1 ≤ N →
      (q * (1 - δ) * (∑ k ∈ Finset.range N, sFail ^ k)) / (1 - sFail ^ N) = precPass) ∧
    precPass < 1 ∧
    (bonNoisyAcc q δ ε 1 = q) ∧
    (∀ N : ℕ, bonNoisyAcc q δ ε N = precPass - sFail ^ N * (precPass - precFail)) ∧
    Tendsto (bonNoisyAcc q δ ε) atTop (nhds precPass) ∧
    (precPass - q = q * (1 - q) * (1 - δ - ε) / sPass) ∧
    (precPass - precFail = q * (1 - q) * (1 - δ - ε) / (sPass * sFail)) ∧
    (ε < 1 - δ → StrictMono (bonNoisyAcc q δ ε) ∧ ∀ N : ℕ, 1 ≤ N → q ≤ bonNoisyAcc q δ ε N) ∧
    (1 - δ = ε → ∀ N : ℕ, bonNoisyAcc q δ ε N = q) ∧
    (1 - δ < ε → StrictAnti (bonNoisyAcc q δ ε) ∧ precPass < q ∧
      ∀ N : ℕ, 2 ≤ N → bonNoisyAcc q δ ε N < q) ∧
    (q + ε < 1 →
      (q < bonHackAcc q ε 2 ↔ q + 2 * ε < 1) ∧
      (∀ N : ℕ, bonHackAcc q ε N < bonHackAcc q ε (N + 1) ↔
        ((1 - ε) / (1 - q - ε)) ^ N < (q + ε) / ε) ∧
      (∀ N : ℕ, bonHackAcc q ε (N + 1) < bonHackAcc q ε N ↔
        (q + ε) / ε < ((1 - ε) / (1 - q - ε)) ^ N) ∧
      Tendsto (bonHackAcc q ε) atTop (nhds 0) ∧
      (∀ᶠ N in atTop, bonHackAcc q ε N < q) ∧
      Tendsto (bonHackAcc q 0) atTop (nhds 1))

theorem discrete_markov_diffusion_kl_contraction {α : Type*} [Fintype α]
    (K : α → α → ℝ) (ν : α → ℝ) (a : ℝ)
    (hα0 : 0 < a) (hα1 : a < 1)
    (hνnn : ∀ y, 0 ≤ ν y) (hνsum : ∑ y, ν y = 1)
    (hKrow : ∀ x, ∑ y, K x y = 1)
    (hdoeblin : ∀ x y, a * ν y ≤ K x y) :
    (∀ p q : α → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) → ∑ x, p x = 1 → ∑ x, q x = 1 →
      klDiv (markovStep K p) (markovStep K q) ≤ (1 - a) * klDiv p q) ∧
    (∀ p q : α → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) → ∑ x, p x = 1 → ∑ x, q x = 1 →
      (∀ T : ℕ, klDiv ((markovStep K)^[T] p) ((markovStep K)^[T] q) ≤ (1 - a) ^ T * klDiv p q) ∧
      Tendsto (fun T : ℕ => klDiv ((markovStep K)^[T] p) ((markovStep K)^[T] q)) atTop (nhds 0)) ∧
    (∀ β μ v : ℝ, 0 < β → β < 1 → 0 < v →
      gaussKL (Real.sqrt (1 - β) * μ) ((1 - β) * v + β) ≤ (1 - β) * gaussKL μ v) ∧
    (∀ β μ₀ v₀ : ℝ, 0 < β → β < 1 → 0 < v₀ →
      let step : ℝ × ℝ → ℝ × ℝ := fun s => (Real.sqrt (1 - β) * s.1, (1 - β) * s.2 + β)
      (∀ T : ℕ, gaussKL (step^[T] (μ₀, v₀)).1 (step^[T] (μ₀, v₀)).2 ≤
        (1 - β) ^ T * gaussKL μ₀ v₀) ∧
      Tendsto (fun T : ℕ => gaussKL (step^[T] (μ₀, v₀)).1 (step^[T] (μ₀, v₀)).2) atTop (nhds 0))

theorem test_time_scaling_m39_witness :
    (∀ N : ℕ, 3 / 4 ≤ bonSuccess (1 / 2) 6 N → 48 ≤ N ∧ 288 ≤ N * 6) ∧
    (3 / 4 < prmSuccess (1 / 2) 6 7 ∧ 7 * 6 = 42) ∧
    (bonSuccess (1 / 2) 2 2 = 7 / 16 ∧ prmSuccess (1 / 2) 2 2 = 9 / 16) ∧
    (Tendsto (cotAcc (1 / 10) (1 / 5) 0) atTop (nhds (2 / 3)) ∧
      cotAcc (1 / 10) (1 / 5) 0 1 = 1 / 5 ∧
      cotAcc (1 / 10) 0 1 10 = (9 / 10) ^ 10 ∧
      cotAcc (1 / 10) 0 1 10 < 2 / 3) ∧
    (verifierPrecision (1 / 2) (1 / 10) (1 / 5) = 9 / 11 ∧
      verifierPrecision (1 / 2) (3 / 5) (3 / 5) = 2 / 5 ∧
      bonNoisyAcc (1 / 2) (3 / 5) (3 / 5) 2 < 1 / 2) ∧
    (bonHackAcc (1 / 2) (1 / 10) 1 = 1 / 2 ∧
      bonHackAcc (1 / 2) (1 / 10) 2 = 65 / 100 ∧
      bonHackAcc (1 / 2) (1 / 10) 10 < 1 / 2 ∧
      Tendsto (bonHackAcc (1 / 2) (1 / 10)) atTop (nhds 0)) ∧
    (let K : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3 / 4 else 1 / 4
     ∀ p q : Fin 2 → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) → ∑ x, p x = 1 → ∑ x, q x = 1 →
       ∀ T : ℕ, klDiv ((markovStep K)^[T] p) ((markovStep K)^[T] q) ≤ (1 / 2) ^ T * klDiv p q) ∧
    (∀ μ v : ℝ, 0 < v →
      gaussKL (Real.sqrt (3 / 4) * μ) ((3 / 4) * v + 1 / 4) ≤ (3 / 4) * gaussKL μ v)

```

### `M20` — M40 (`M-6` | Level-2 Deepening toward `SOLID`: Random Matrix Theory & Free Probability Macro-Laws): — Wigner Semicircle / Catalan & Free Additive Convolution, Marchenko–Pastur / Na
*File*: `TheoryLab/NNSubRiemannian/M20FreeProbNarayanaWeylDK.lean` (2856 lines | 11 theorems, 7 lemmas, 18 defs)

```lean
theorem card_allDyck_eq_cat (k : ℕ) : (allDyck k).card = cat k

theorem catalan_closed_form (k : ℕ) :
    (k + 1) * cat k = Nat.choose (2 * k) k ∧
    k.factorial * (k + 1).factorial * cat k = (2 * k).factorial

theorem wigner_semicircle_stieltjes_and_free_additivity :
    (∀ k : ℕ, scMoment (2 * k + 1) = 0 ∧ scMoment (2 * k) = cat k) ∧
    (∀ k : ℕ, scMoment (2 * k + 2) = ∑ j : Fin (k + 1), scMoment (2 * j.val) * scMoment (2 * (k - j.val))) ∧
    (∀ v z : ℝ, 0 < v → 2 * Real.sqrt v < z →
      let G := scStieltjesVar v z
      v * G ^ 2 - z * G + 1 = 0 ∧
      0 < G ∧ v * G < Real.sqrt v ∧
      v * G + 1 / G = z ∧
      HasDerivAt (scStieltjesVar v) ((1 - z / Real.sqrt (z ^ 2 - 4 * v)) / (2 * v)) z) ∧
    (∀ z : ℝ, 2 < z →
      scStieltjesNeg z = -scStieltjesVar 1 z ∧
      scStieltjesNeg z ^ 2 + z * scStieltjesNeg z + 1 = 0) ∧
    (∀ v w : ℝ, 0 < v → 0 < w → v * w ^ 2 < 1 →
      scStieltjesVar v (1 / w + scR v w) = w) ∧
    (∀ v₁ v₂ w : ℝ, scR v₁ w + scR v₂ w = scR (v₁ + v₂) w) ∧
    (∀ K : ℕ, ∀ z : ℝ, z ≠ 0 →
      scTrunc K z ^ 2 - z * scTrunc K z + 1 =
        ∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          if K < j + l + 1 then (cat j : ℝ) * (cat l : ℝ) * (z⁻¹) ^ (2 * (j + l + 1)) else 0)

theorem narayana_eq_det_and_dvd (n s : ℕ) (hs : s ≤ n) :
    (n + 1) ∣ Nat.choose (n + 1) (s + 1) * Nat.choose (n + 1) s ∧
    badCount n s ≤ Nat.choose n s ^ 2 ∧
    narayana n s = Nat.choose n s ^ 2 - badCount n s

theorem card_goodPairs_eq_narayana (n s : ℕ) (hs : s ≤ n) :
    (goodPairs n s).card = narayana n s

theorem mpMoment_recurrence (γ : ℝ) (k : ℕ) :
    mpMoment γ (k + 1) =
      γ * (∑ j : Fin (k + 1), mpMoment γ j.val * mpMoment γ (k - j.val)) - (γ - 1) * mpMoment γ k

theorem marchenko_pastur_narayana_and_m36_bridge :
    (∀ k : ℕ, mpMoment 1 k = (cat k : ℝ)) ∧
    (∀ γ : ℝ, ∀ k : ℕ, γ ≠ 0 → 1 ≤ k → γ ^ (k - 1) * mpMoment γ⁻¹ k = mpMoment γ k) ∧
    (∀ γ : ℝ,
      mpMoment γ 1 = 1 ∧
      mpMoment γ 2 = 1 + γ ∧
      mpMoment γ 3 = 1 + 3 * γ + γ ^ 2 ∧
      mpMoment γ 4 = 1 + 6 * γ + 6 * γ ^ 2 + γ ^ 3 ∧
      mpMoment γ 2 - mpMoment γ 1 ^ 2 = γ ∧
      mpMoment γ 3 - 3 * mpMoment γ 2 * mpMoment γ 1 + 2 * mpMoment γ 1 ^ 3 = γ ^ 2 ∧
      mpMoment γ 4 - 4 * mpMoment γ 3 * mpMoment γ 1 + 6 * mpMoment γ 2 * mpMoment γ 1 ^ 2 -
        3 * mpMoment γ 1 ^ 4 = γ ^ 3 + 2 * γ ^ 2) ∧
    (∀ γ : ℝ, 0 < γ →
      (mpMoment γ 3 - 3 * mpMoment γ 2 * mpMoment γ 1 + 2 * mpMoment γ 1 ^ 3) /
        (γ * Real.sqrt γ) = Real.sqrt γ ∧
      (mpMoment γ 3 - 3 * mpMoment γ 2 * mpMoment γ 1 + 2 * mpMoment γ 1 ^ 3) / γ = γ) ∧
    (∀ γ z : ℝ, 0 < γ → M36.mpEdgePlus γ < z →
      let s := M36.mpStieltjes γ z
      γ * z * s ^ 2 - (z + γ - 1) * s + 1 = 0 ∧
      0 < s ∧ γ * s < 1 ∧
      1 / s + mpR γ s = z) ∧
    (∀ γ w : ℝ, 0 < γ → 0 < w → w < 1 / (Real.sqrt γ * (1 + Real.sqrt γ)) →
      M36.mpEdgePlus γ < 1 / w + mpR γ w ∧
      M36.mpStieltjes γ (1 / w + mpR γ w) = w) ∧
    (∀ γ : ℝ, ∀ K : ℕ, ∀ z : ℝ, z ≠ 0 →
      γ * z * mpTrunc γ K z ^ 2 - (z + γ - 1) * mpTrunc γ K z + 1 =
        γ * (∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          if K < j + l + 1 then mpMoment γ j * mpMoment γ l * (z⁻¹) ^ (j + l + 1) else 0) -
        (γ - 1) * mpMoment γ K * (z⁻¹) ^ (K + 1))

theorem exists_sorted_orth_eigen {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), IsOrthEigen A Q lam ∧ Monotone lam

theorem weyl_eigenvalue_stability_and_interlacing {n : ℕ}
    {A E Q_A Q_B : Matrix (Fin n) (Fin n) ℝ} {lamA lamB : Fin n → ℝ}
    (hEA : IsOrthEigen A Q_A lamA) (hMA : Monotone lamA)
    (hEB : IsOrthEigen (A + E) Q_B lamB) (hMB : Monotone lamB) :
    (∀ M : ℝ, OpBound E M → ∀ k : Fin n, |lamB k - lamA k| ≤ M) ∧
    ((∀ v : Fin n → ℝ, 0 ≤ dotProduct v (E.mulVec v)) →
      (∀ k : Fin n, lamA k ≤ lamB k) ∧
      (∀ (r : ℕ) (K : Submodule ℝ (Fin n → ℝ)), n ≤ Module.finrank ℝ K + r →
        (∀ v ∈ K, dotProduct v (E.mulVec v) = 0) →
        ∀ (k : Fin n) (hk : k.val + r < n), lamB k ≤ lamA ⟨k.val + r, hk⟩)) ∧
    (∀ (r : ℕ) (W : Submodule ℝ (Fin n → ℝ)) (μ : ℝ), r ≤ Module.finrank ℝ W →
      (∀ v ∈ W, v ≠ 0 → μ * dotProduct v v < dotProduct v ((A + E).mulVec v)) →
      ∀ k : Fin n, n - r ≤ k.val → μ < lamB k)

theorem davis_kahan_sin_theta {n s r : ℕ}
    {A E : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin s) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    {Λ₁ : Matrix (Fin s) (Fin s) ℝ} {Λ₂ : Matrix (Fin r) (Fin r) ℝ}
    (hA : Aᵀ = A) (hΛ₁_sym : Λ₁ᵀ = Λ₁) (hΛ₂_sym : Λ₂ᵀ = Λ₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hAU : A * U = U * Λ₁) (hBV : (A + E) * V = V * Λ₂) :
    (∀ (Δ : ℝ), 0 < Δ →
      (∀ (Q₁ : Matrix (Fin s) (Fin s) ℝ) (α : Fin s → ℝ)
         (Q₂ : Matrix (Fin r) (Fin r) ℝ) (β : Fin r → ℝ),
        IsOrthEigen Λ₁ Q₁ α → IsOrthEigen Λ₂ Q₂ β →
        (∀ i j, Δ ≤ |β j - α i|)) →
      Δ ^ 2 * (∑ i : Fin s, ∑ j : Fin r, (Uᵀ * V) i j ^ 2) ≤
        ∑ i : Fin s, ∑ j : Fin r, (Uᵀ * E * V) i j ^ 2) ∧
    (∀ (a Δ C_E : ℝ), 0 < Δ →
      (∀ u : Fin s → ℝ, dotProduct u (Λ₁.mulVec u) ≤ a * dotProduct u u) →
      (∀ v : Fin r → ℝ, (a + Δ) * dotProduct v v ≤ dotProduct v (Λ₂.mulVec v)) →
      OpNormLe E C_E →
      OpNormLe (Uᵀ * V) (C_E / Δ) ∧
      ∀ v : Fin r → ℝ, dotProduct ((Uᵀ * V).mulVec v) ((Uᵀ * V).mulVec v) ≤
        (C_E / Δ) ^ 2 * dotProduct v v)

theorem free_prob_narayana_weyl_dk_m40_witness :
    (cat 0 = 1 ∧ cat 1 = 1 ∧ cat 2 = 2 ∧ cat 3 = 5 ∧ cat 4 = 14) ∧
    (scStieltjesVar 1 (5 / 2) = 1 / 2 ∧ scStieltjesNeg (5 / 2) = -(1 / 2) ∧
      scStieltjesVar 1 (5 / 2) ^ 2 - (5 / 2) * scStieltjesVar 1 (5 / 2) + 1 = 0 ∧
      scStieltjesNeg (5 / 2) ^ 2 + (5 / 2) * scStieltjesNeg (5 / 2) + 1 = 0 ∧
      ∀ w : ℝ, scR 2 w + scR 3 w = scR 5 w) ∧
    (mpMoment (1 / 2) 1 = 1 ∧ mpMoment (1 / 2) 2 = 3 / 2 ∧
      mpMoment (1 / 2) 3 = 11 / 4 ∧ mpMoment (1 / 2) 4 = 45 / 8 ∧
      (1 / 2 : ℝ) ^ 2 * mpMoment 2 3 = mpMoment (1 / 2) 3) ∧
    (M36.mpStieltjes 1 (9 / 2) = 1 / 3 ∧ mpR 1 (1 / 3) = 3 / 2 ∧
      1 / (1 / 3 : ℝ) + mpR 1 (1 / 3) = 9 / 2) ∧
    (let Aw : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 3]
     let Ew : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
     Aw + Ew = Matrix.diagonal ![2, 5] ∧ OpBound Ew 2 ∧
       |(2 : ℝ) - 0| = 2 ∧ |(5 : ℝ) - 3| = 2) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
     let E : Matrix (Fin 2) (Fin 2) ℝ := ![![-(1 / 2), 1 / 2], ![1 / 2, 1 / 2]]
     let uperp : Matrix (Fin 2) (Fin 1) ℝ := ![![0], ![1]]
     let vhat : Matrix (Fin 2) (Fin 1) ℝ := ![![1 / Real.sqrt 2], ![1 / Real.sqrt 2]]
     OpNormLe E (1 / Real.sqrt 2) ∧
     A * uperp = 0 ∧ (A + E) * vhat = vhat ∧
     |(uperpᵀ * vhat) 0 0| = 1 / Real.sqrt 2)

```

### `M21` — M41 (`M-7` | Level-2 Deepening toward `SOLID`: Information Theory, Compression & Rate-Distortion): — Blahut–Arimoto Global `O(1/T)` Convergence (Csiszár–Tusnády 1984), — Finite Kra
*File*: `TheoryLab/NNSubRiemannian/M21BlahutArimotoKraftAndLloydMax.lean` (1707 lines | 6 theorems, 0 lemmas, 16 defs)

```lean
theorem blahut_arimoto_alternating_min_and_convergence {m n : ℕ}
    (hn : 0 < n) {p : Fin m → ℝ} (hp : IsSimplex p)
    (d : Fin m → Fin n → ℝ) (β : ℝ)
    {q₀ : Fin n → ℝ} (hq₀ : IsPosSimplex q₀) :
    let qSeq := baSeq p d β q₀
    let QSeq := fun t => baQStep d β (qSeq t)
    let FSeq := fun t => baFreeEnergy p d β (QSeq t) (qSeq (t + 1))
    (∀ t, IsPosSimplex (qSeq t) ∧ ∀ x, IsPosSimplex (QSeq t x)) ∧
    (∀ t Q, (∀ x, IsSimplex (Q x)) →
      baFreeEnergy p d β Q (qSeq t) - baFreeEnergy p d β (QSeq t) (qSeq t) =
        ∑ x : Fin m, p x * klDiv (Q x) (QSeq t x) ∧
      0 ≤ ∑ x : Fin m, p x * klDiv (Q x) (QSeq t x)) ∧
    (∀ t q, IsPosSimplex q →
      baFreeEnergy p d β (QSeq t) q - FSeq t = klDiv (qSeq (t + 1)) q ∧
      0 ≤ klDiv (qSeq (t + 1)) q ∧
      (klDiv (qSeq (t + 1)) q = 0 ↔ q = qSeq (t + 1))) ∧
    (∀ t,
      FSeq t - FSeq (t + 1) =
        ∑ x : Fin m, p x * klDiv (QSeq t x) (QSeq (t + 1) x) +
        klDiv (qSeq (t + 2)) (qSeq (t + 1)) ∧
      FSeq (t + 1) ≤ FSeq t) ∧
    (∀ QStar qStar, (∀ x, IsSimplex (QStar x)) → qStar = baMarg p QStar →
      ∀ t, FSeq t - baFreeEnergy p d β QStar qStar ≤
        klDiv qStar (qSeq t) - klDiv qStar (qSeq (t + 1))) ∧
    (∀ QStar qStar, (∀ x, IsSimplex (QStar x)) → qStar = baMarg p QStar →
      ∀ T : ℕ, 1 ≤ T →
        FSeq (T - 1) - baFreeEnergy p d β QStar qStar ≤ klDiv qStar q₀ / (T : ℝ) ∧
        ((∀ y, q₀ y = (n : ℝ)⁻¹) →
          FSeq (T - 1) - baFreeEnergy p d β QStar qStar ≤ Real.log (n : ℝ) / (T : ℝ))) ∧
    (∀ QStar qStar, (∀ x, IsSimplex (QStar x)) → qStar = baMarg p QStar →
      (∀ t, baFreeEnergy p d β QStar qStar ≤ FSeq t) →
      ∀ t, klDiv qStar (qSeq (t + 1)) ≤ klDiv qStar (qSeq t))

theorem kraft_shannon_source_coding_optimality {n : ℕ} :
    (∀ c : Fin n → List Bool, IsPrefixFree c →
      ∑ i : Fin n, (2 : ℝ)⁻¹ ^ (c i).length ≤ 1) ∧
    (∀ c : Fin n → List Bool, IsUniquelyDecodable c →
      ∑ i : Fin n, (2 : ℝ)⁻¹ ^ (c i).length ≤ 1) ∧
    (∀ p ℓ : Fin n → ℝ, IsSimplex p →
      ∑ i : Fin n, (2 : ℝ) ^ (-ℓ i) ≤ 1 →
      shannonH2 p ≤ ∑ i : Fin n, p i * ℓ i ∧
      (∑ i : Fin n, p i * ℓ i = shannonH2 p ↔
        ∑ i : Fin n, (2 : ℝ) ^ (-ℓ i) = 1 ∧ ∀ i, p i = (2 : ℝ) ^ (-ℓ i))) ∧
    (∀ p : Fin n → ℝ, IsPosSimplex p →
      let ℓ : Fin n → ℕ := fun i => Nat.ceil (-Real.log (p i) / Real.log 2)
      ∑ i : Fin n, (2 : ℝ)⁻¹ ^ ℓ i ≤ 1 ∧
      ∑ i : Fin n, p i * (ℓ i : ℝ) < shannonH2 p + 1)

theorem voronoi_midpoint_iff {c₀ c₁ x : ℝ} (hc : c₀ < c₁) :
    ((x - c₀) ^ 2 ≤ (x - c₁) ^ 2 ↔ x ≤ (c₀ + c₁) / 2) ∧
    ((x - c₀) ^ 2 = (x - c₁) ^ 2 ↔ x = (c₀ + c₁) / 2) ∧
    ((x - c₀) ^ 2 < (x - c₁) ^ 2 ↔ x < (c₀ + c₁) / 2)

theorem centroid_pythagorean_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (w : Fin m → ℝ) (x : Fin m → E)
    (hW : 0 < ∑ i : Fin m, w i) (c : E) :
    let W := ∑ i : Fin m, w i
    let μ := W⁻¹ • ∑ i : Fin m, w i • x i
    (∑ i : Fin m, w i * ‖x i - c‖ ^ 2 =
      ∑ i : Fin m, w i * ‖x i - μ‖ ^ 2 + W * ‖μ - c‖ ^ 2) ∧
    (∑ i : Fin m, w i * ‖x i - μ‖ ^ 2 ≤ ∑ i : Fin m, w i * ‖x i - c‖ ^ 2) ∧
    (∑ i : Fin m, w i * ‖x i - c‖ ^ 2 = ∑ i : Fin m, w i * ‖x i - μ‖ ^ 2 ↔ c = μ)

theorem lloyd_max_optimal_quantization :
    (∀ {m K : ℕ} (w x : Fin m → ℝ) (_hw : ∀ i, 0 ≤ w i)
      (a a' : Fin m → Fin K) (c : Fin K → ℝ),
      (∀ i k, (x i - c (a' i)) ^ 2 ≤ (x i - c k) ^ 2) →
      let c' := clusterCentroid w x a' c
      quantMSE w x a' c ≤ quantMSE w x a c ∧
      quantMSE w x a' c' + ∑ k : Fin K, clusterWt w a' k * (c' k - c k) ^ 2 =
        quantMSE w x a' c ∧
      quantMSE w x a' c' ≤ quantMSE w x a c ∧
      ((∃ k : Fin K, 0 < clusterWt w a' k ∧ c' k ≠ c k) →
        quantMSE w x a' c' < quantMSE w x a c)) ∧
    (∀ {m K : ℕ} (w x : Fin m → ℝ) (_hw : ∀ i, 0 ≤ w i)
      (a : ℕ → Fin m → Fin K) (c : ℕ → Fin K → ℝ),
      (∀ t i k, (x i - c t (a (t + 1) i)) ^ 2 ≤ (x i - c t k) ^ 2) →
      (∀ t, c (t + 1) = clusterCentroid w x (a (t + 1)) (c t)) →
      ∀ t, 0 ≤ quantMSE w x (a t) (c t) ∧
        quantMSE w x (a (t + 1)) (c (t + 1)) ≤ quantMSE w x (a t) (c t)) ∧
    (∀ u Δ c : ℝ, 0 < Δ →
      let mid := u + Δ / 2
      (∫ t in u..(u + Δ), (t - c) ^ 2 = Δ ^ 3 / 12 + Δ * (c - mid) ^ 2) ∧
      (Δ⁻¹ * ∫ t in u..(u + Δ), (t - mid) ^ 2 = Δ ^ 2 / 12)) ∧
    (∀ (a b : ℝ) (K : ℕ), a < b → 1 ≤ K →
      let Δ := (b - a) / (K : ℝ)
      (∑ k : Fin K,
        ∫ t in (a + (k.val : ℝ) * Δ)..(a + ((k.val : ℝ) + 1) * Δ),
          (t - (a + ((k.val : ℝ) + 1 / 2) * Δ)) ^ 2 = (b - a) * Δ ^ 2 / 12) ∧
      ((b - a)⁻¹ * ∑ k : Fin K,
        ∫ t in (a + (k.val : ℝ) * Δ)..(a + ((k.val : ℝ) + 1) * Δ),
          (t - (a + ((k.val : ℝ) + 1 / 2) * Δ)) ^ 2 = Δ ^ 2 / 12) ∧
      (Δ ^ 2 / 12 = (b - a) ^ 2 / (12 * (K : ℝ) ^ 2)))

theorem blahut_kraft_lloyd_m41_witness :
    (∀ β : ℝ, 0 < β →
      let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let d : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 0 else 1
      let qStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let QStar : Fin 2 → Fin 2 → ℝ := fun x y =>
        (if x = y then 1 else Real.exp (-β)) / (1 + Real.exp (-β))
      let fStar : ℝ := -Real.log ((1 + Real.exp (-β)) / 2)
      let q₀ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
      let qSeq := baSeq p d β q₀
      let FSeq := fun t => baFreeEnergy p d β (baQStep d β (qSeq t)) (qSeq (t + 1))
      baFreeEnergy p d β QStar qStar = fStar ∧
      (∀ Q, (∀ x, IsSimplex (Q x)) → fStar ≤ baFreeEnergy p d β Q (baMarg p Q)) ∧
      qSeq 1 0 < 3 / 4 ∧
      FSeq 1 < FSeq 0 ∧
      (∀ T : ℕ, 1 ≤ T → FSeq (T - 1) - fStar ≤ Real.log 2 / (T : ℝ))) ∧
    (let c : Fin 3 → List Bool := ![[false], [true, false], [true, true]]
     let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     IsPrefixFree c ∧
     ∑ i : Fin 3, (2 : ℝ)⁻¹ ^ (c i).length = 1 ∧
     shannonH2 p = 3 / 2 ∧
     ∑ i : Fin 3, p i * ((c i).length : ℝ) = 3 / 2) ∧
    (((1 - 0 : ℝ)⁻¹ * ∑ k : Fin 4,
        ∫ t in ((k.val : ℝ) * (1 / 4))..(((k.val : ℝ) + 1) * (1 / 4)),
          (t - ((k.val : ℝ) + 1 / 2) * (1 / 4)) ^ 2 = 1 / 192) ∧
     (∫ t in (0 : ℝ)..(1 / 4), (t - 1 / 8) ^ 2 = 1 / 768) ∧
     ((1 / 4 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(1 / 4), (t - 1 / 8) ^ 2 = 1 / 192) ∧
     ((1 / 4 : ℝ)⁻¹ * ∑ k : Fin 2,
        ∫ t in ((k.val : ℝ) * (1 / 8))..(((k.val : ℝ) + 1) * (1 / 8)),
          (t - ((k.val : ℝ) + 1 / 2) * (1 / 8)) ^ 2 = 1 / 768)) ∧
    (let w : Fin 4 → ℝ := ![1, 1, 1, 1]
     let x : Fin 4 → ℝ := ![0, 2, 10, 12]
     let a₀ : Fin 4 → Fin 2 := ![0, 0, 0, 0]
     let a₁ : Fin 4 → Fin 2 := ![0, 0, 1, 1]
     let c₀ : Fin 2 → ℝ := ![0, 4]
     let c₁ := clusterCentroid w x a₁ c₀
     c₁ 0 = 1 ∧ c₁ 1 = 11 ∧
     quantMSE w x a₁ c₀ = 104 ∧ quantMSE w x a₁ c₁ = 4 ∧
     quantMSE w x a₁ c₁ < quantMSE w x a₀ c₀)

```

### `M22` — M42 (`M-8` | Level-2 Deepening toward `✅ SOLID`: Mean-Field / Wasserstein Gradient Flow): — Entropic Optimal Transport & Sinkhorn Duality, 1D Gaussian `W₂` Displacement Convexity &
*File*: `TheoryLab/NNSubRiemannian/M22EntropicOTJKOLSIAndGronwall.lean` (2057 lines | 4 theorems, 0 lemmas, 26 defs)

```lean
theorem entropic_ot_sinkhorn_duality_and_limits {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {μ : Fin m → ℝ} {ν : Fin n → ℝ} (hμ : IsPosProb μ) (hν : IsPosProb ν)
    (C : Fin m → Fin n → ℝ) :
    (∀ {ε : ℝ} (_ : 0 < ε) (P : Fin m → Fin n → ℝ) (_ : IsCoupling μ ν P)
        (f : Fin m → ℝ) (g : Fin n → ℝ),
      otPrimal C ε P - otDual μ ν C ε f g = ε * klGen2D P (gibbsKernel C ε f g) ∧
      0 ≤ klGen2D P (gibbsKernel C ε f g) ∧
      (otPrimal C ε P = otDual μ ν C ε f g ↔ P = gibbsKernel C ε f g)) ∧
    (∀ {ε : ℝ} (_ : 0 < ε) (P : Fin m → Fin n → ℝ) (_ : IsCoupling μ ν P)
        (f : Fin m → ℝ) (g : Fin n → ℝ),
      otPrimal C ε P - otDualNorm μ ν C ε f g =
        ε * M38.klDiv (Function.uncurry P) (Function.uncurry (gibbsNorm C ε f g)) ∧
      otDualNorm μ ν C ε f g ≤ otPrimal C ε P ∧
      (otPrimal C ε P = otDualNorm μ ν C ε f g ↔ P = gibbsNorm C ε f g)) ∧
    (∀ {ε : ℝ} (_ : 0 < ε) (fStar : Fin m → ℝ) (gStar : Fin n → ℝ)
        (_ : IsCoupling μ ν (gibbsKernel C ε fStar gStar)),
      otDual μ ν C ε fStar gStar = otPrimal C ε (gibbsKernel C ε fStar gStar) ∧
      otDualNorm μ ν C ε fStar gStar = otPrimal C ε (gibbsKernel C ε fStar gStar) ∧
      ∀ P : Fin m → Fin n → ℝ, IsCoupling μ ν P →
        otPrimal C ε P - otPrimal C ε (gibbsKernel C ε fStar gStar) =
          ε * M38.klDiv (Function.uncurry P) (Function.uncurry (gibbsKernel C ε fStar gStar)) ∧
        otPrimal C ε (gibbsKernel C ε fStar gStar) ≤ otPrimal C ε P ∧
        (otPrimal C ε P = otPrimal C ε (gibbsKernel C ε fStar gStar) ↔
          P = gibbsKernel C ε fStar gStar)) ∧
    (∀ {ε : ℝ} (_ : 0 < ε) (f : Fin m → ℝ) (g : Fin n → ℝ),
      let f' := sinkhornRow μ C ε g
      let K := gibbsKernel C ε f g
      let K' := gibbsKernel C ε f' g
      let r : Fin m → ℝ := fun i => ∑ j : Fin n, K i j
      let Z := ∑ i : Fin m, r i
      (∀ i, ∑ j : Fin n, K' i j = μ i) ∧
      (∑ i : Fin m, ∑ j : Fin n, K' i j = 1) ∧
      otDual μ ν C ε f' g - otDual μ ν C ε f g = ε * klGen1D μ r ∧
      0 ≤ klGen1D μ r ∧
      (otDual μ ν C ε f' g = otDual μ ν C ε f g ↔ ∀ i, r i = μ i) ∧
      otDualNorm μ ν C ε f' g - otDualNorm μ ν C ε f g =
        ε * M38.klDiv μ (fun i => r i / Z) ∧
      0 ≤ M38.klDiv μ (fun i => r i / Z) ∧
      (∀ P : Fin m → Fin n → ℝ, IsCoupling μ ν P →
        klGen2D P K - M38.klDiv (Function.uncurry P) (Function.uncurry K') = klGen1D μ r ∧
        M38.klDiv (Function.uncurry P) (Function.uncurry K') ≤ klGen2D P K)) ∧
    (∀ {ε : ℝ} (_ : 0 < ε) (f : Fin m → ℝ) (g : Fin n → ℝ),
      let g' := sinkhornCol ν C ε f
      let K := gibbsKernel C ε f g
      let K' := gibbsKernel C ε f g'
      let c : Fin n → ℝ := fun j => ∑ i : Fin m, K i j
      let Z := ∑ j : Fin n, c j
      (∀ j, ∑ i : Fin m, K' i j = ν j) ∧
      (∑ i : Fin m, ∑ j : Fin n, K' i j = 1) ∧
      otDual μ ν C ε f g' - otDual μ ν C ε f g = ε * klGen1D ν c ∧
      0 ≤ klGen1D ν c ∧
      (otDual μ ν C ε f g' = otDual μ ν C ε f g ↔ ∀ j, c j = ν j) ∧
      otDualNorm μ ν C ε f g' - otDualNorm μ ν C ε f g =
        ε * M38.klDiv ν (fun j => c j / Z) ∧
      0 ≤ M38.klDiv ν (fun j => c j / Z) ∧
      (∀ P : Fin m → Fin n → ℝ, IsCoupling μ ν P →
        klGen2D P K - M38.klDiv (Function.uncurry P) (Function.uncurry K') = klGen1D ν c ∧
        M38.klDiv (Function.uncurry P) (Function.uncurry K') ≤ klGen2D P K)) ∧
    ((∀ i j, Filter.Tendsto
        (fun ε : ℝ => gibbsNorm C ε (fun a => ε * Real.log (μ a))
          (fun b => ε * Real.log (ν b)) i j)
        Filter.atTop (nhds (prodCoupling μ ν i j))) ∧
      (∀ (MC : ℝ) (_ : ∀ i j, |C i j| ≤ MC) (P : ℝ → Fin m → Fin n → ℝ)
          (_ : ∀ ε : ℝ, 0 < ε → IsCoupling μ ν (P ε))
          (_ : ∀ ε : ℝ, 0 < ε → otPrimal C ε (P ε) ≤ otPrimal C ε (prodCoupling μ ν)),
        (∀ ε : ℝ, 0 < ε →
          M38.klDiv (Function.uncurry (P ε)) (Function.uncurry (prodCoupling μ ν)) ≤
            2 * MC / ε) ∧
        (∀ ε : ℝ, 0 < ε →
          ∑ i : Fin m, ∑ j : Fin n, |P ε i j - prodCoupling μ ν i j| ≤
            2 * Real.sqrt (MC / ε)) ∧
        (∀ i j, Filter.Tendsto (fun ε : ℝ => P ε i j)
          Filter.atTop (nhds (prodCoupling μ ν i j)))))

theorem gaussian_w2_displacement_convexity_and_jko :
    (∀ {k : ℕ} (p z₀ z₁ : Fin k → ℝ) (_ : M38.IsProb p)
        (_ : ∑ i, p i * z₀ i = 0) (_ : ∑ i, p i * z₁ i = 0)
        (_ : ∑ i, p i * (z₀ i) ^ 2 = 1) (_ : ∑ i, p i * (z₁ i) ^ 2 = 1)
        (m₀ σ₀ m₁ σ₁ : ℝ) (_ : 0 < σ₀) (_ : 0 < σ₁),
      gaussW2Sq m₀ σ₀ m₁ σ₁ ≤
        ∑ i, p i * ((m₀ + σ₀ * z₀ i) - (m₁ + σ₁ * z₁ i)) ^ 2 ∧
      (∑ i, p i * ((m₀ + σ₀ * z₀ i) - (m₁ + σ₁ * z₁ i)) ^ 2 = gaussW2Sq m₀ σ₀ m₁ σ₁ ↔
        ∑ i, p i * (z₀ i - z₁ i) ^ 2 = 0)) ∧
    (∀ {lam τ m₀ σ₀ m₁ σ₁ t : ℝ} (_ : 0 < lam) (_ : 0 < τ)
        (_ : 0 < σ₀) (_ : 0 < σ₁) (_ : 0 < t) (_ : t < 1),
      let mt := fun u => (1 - u) * m₀ + u * m₁
      let σt := fun u => (1 - u) * σ₀ + u * σ₁
      let g := fun u => gaussFreeEnergy lam τ (mt u) (σt u)
      let g' := fun u => lam * (mt u * (m₁ - m₀) + σt u * (σ₁ - σ₀)) - τ * (σ₁ - σ₀) / σt u
      0 < σt t ∧
      g t ≤ (1 - t) * g 0 + t * g 1 - (lam / 2) * t * (1 - t) * gaussW2Sq m₀ σ₀ m₁ σ₁ ∧
      ((m₀, σ₀) ≠ (m₁, σ₁) →
        g t < (1 - t) * g 0 + t * g 1 - (lam / 2) * t * (1 - t) * gaussW2Sq m₀ σ₀ m₁ σ₁ ∨
          (σ₀ = σ₁ ∧ m₀ ≠ m₁)) ∧
      HasDerivAt g (g' t) t ∧
      HasDerivAt g' (lam * gaussW2Sq m₀ σ₀ m₁ σ₁ + τ * (σ₁ - σ₀) ^ 2 / (σt t) ^ 2) t) ∧
    (∀ {lam τ η m σ : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < η) (_ : 0 < σ),
      let m' := jkoMean lam η m
      let σ' := jkoStd lam τ η σ
      0 < σ' ∧
      (1 + η * lam) * σ' ^ 2 - σ * σ' - η * τ = 0 ∧
      (∀ m'' σ'' : ℝ, 0 < σ'' →
        ((1 + η * lam) / (2 * η)) * gaussW2Sq m' σ' m'' σ'' ≤
          jkoObj lam τ η m σ m'' σ'' - jkoObj lam τ η m σ m' σ' ∧
        (jkoObj lam τ η m σ m'' σ'' = jkoObj lam τ η m σ m' σ' ↔ m'' = m' ∧ σ'' = σ')) ∧
      gaussFreeEnergy lam τ m' σ' + (1 / (2 * η) + lam / 2) * gaussW2Sq m σ m' σ' ≤
        gaussFreeEnergy lam τ m σ) ∧
    (∀ {lam τ η : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < η),
      let σs := Real.sqrt (τ / lam)
      (0 < σs) ∧
      (∀ m σ : ℝ, 0 < σ →
        (jkoStep lam τ η (m, σ) = (m, σ) ↔ m = 0 ∧ σ = σs)) ∧
      (∀ m σ : ℝ, 0 < σ →
        (lam / 2) * gaussW2Sq 0 σs m σ ≤
          gaussFreeEnergy lam τ m σ - gaussFreeEnergy lam τ 0 σs) ∧
      (∀ m σ : ℝ, 0 < σ →
        let p' := jkoStep lam τ η (m, σ)
        (1 + η * lam + η * lam * σs / p'.2) * (p'.2 - σs) = σ - σs ∧
        gaussW2Sq p'.1 p'.2 0 σs ≤ gaussW2Sq m σ 0 σs / (1 + η * lam) ^ 2 ∧
        (σ ≠ σs → gaussW2Sq p'.1 p'.2 0 σs < gaussW2Sq m σ 0 σs / (1 + η * lam) ^ 2)) ∧
      (∀ (k : ℕ) (m σ : ℝ), 0 < σ →
        let pk := (jkoStep lam τ η)^[k] (m, σ)
        0 < pk.2 ∧
        gaussW2Sq pk.1 pk.2 0 σs ≤ gaussW2Sq m σ 0 σs / (1 + η * lam) ^ (2 * k)))

theorem lsi_kl_decay_and_mckean_vlasov_gronwall :
    (∀ {lam τ m σ : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < σ),
      let σs := Real.sqrt (τ / lam)
      τ * gaussKL m σ σs = gaussFreeEnergy lam τ m σ - gaussFreeEnergy lam τ 0 σs ∧
      0 ≤ gaussKL m σ σs ∧
      (gaussKL m σ σs = 0 ↔ m = 0 ∧ σ = σs) ∧
      2 * (1 / σs ^ 2) * gaussKL m σ σs ≤ gaussFisher m σ σs ∧
      (2 * (1 / σs ^ 2) * gaussKL m σ σs = gaussFisher m σ σs ↔ σ = σs) ∧
      gaussW2Sq m σ 0 σs / 2 ≤ σs ^ 2 * gaussKL m σ σs ∧
      (gaussW2Sq m σ 0 σs / 2 = σs ^ 2 * gaussKL m σ σs ↔ σ = σs)) ∧
    (∀ (kl fish : ℝ → ℝ) {α T : ℝ} (_ : 0 ≤ T)
        (_ : ∀ u ∈ Set.Icc 0 T, HasDerivAt kl (-fish u) u ∧ 2 * α * kl u ≤ fish u),
      kl T ≤ Real.exp (-2 * α * T) * kl 0) ∧
    (∀ {lam τ m₀ σ₀ T : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < σ₀) (_ : 0 ≤ T),
      let σs := Real.sqrt (τ / lam)
      0 < ouStd lam σ₀ σs T ∧
      HasDerivAt (fun u => gaussKL (ouMean lam m₀ u) (ouStd lam σ₀ σs u) σs)
        (-τ * gaussFisher (ouMean lam m₀ T) (ouStd lam σ₀ σs T) σs) T ∧
      gaussKL (ouMean lam m₀ T) (ouStd lam σ₀ σs T) σs ≤
        Real.exp (-2 * lam * T) * gaussKL m₀ σ₀ σs ∧
      gaussW2Sq (ouMean lam m₀ T) (ouStd lam σ₀ σs T) 0 σs / 2 ≤
        σs ^ 2 * Real.exp (-2 * lam * T) * gaussKL m₀ σ₀ σs) ∧
    (∀ {α s : ℝ} (_ : 0 < α) (_ : |s| < 1),
      0 ≤ binKL s ∧
      (binKL s = 0 ↔ s = 0) ∧
      binDirichlet α s - 2 * α * binKL s = -α * Real.log (1 - s ^ 2) ∧
      2 * α * binKL s ≤ binDirichlet α s ∧
      (∀ {T : ℝ}, 0 ≤ T →
        binKL (s * Real.exp (-2 * α * T)) ≤ Real.exp (-2 * α * T) * binKL s)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (_ : 0 < m)
        (b : E → E) (K : E → E → E) {κb L₁ L₂ δ T : ℝ}
        (_ : 0 ≤ L₁) (_ : 0 ≤ L₂) (_ : 0 ≤ δ) (_ : 0 ≤ T)
        (_ : ∀ u v : E, inner ℝ (u - v) (b u - b v) ≤ κb * ‖u - v‖ ^ 2)
        (_ : ∀ u₁ u₂ v₁ v₂ : E, ‖K u₁ u₂ - K v₁ v₂‖ ≤ L₁ * ‖u₁ - v₁‖ + L₂ * ‖u₂ - v₂‖)
        (x y r : ℝ → Fin m → E)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
          HasDerivAt (fun u => x u i)
            (b (x t i) + ((m : ℝ)⁻¹ • ∑ j : Fin m, K (x t i) (x t j)) + r t i) t)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
          HasDerivAt (fun u => y u i)
            (b (y t i) + (m : ℝ)⁻¹ • ∑ j : Fin m, K (y t i) (y t j)) t)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m, ‖r t i‖ ≤ δ),
      let G₀ := 2 * (κb + L₁ + L₂)
      (δ = 0 → particleMSE (x T) (y T) ≤ Real.exp (G₀ * T) * particleMSE (x 0) (y 0)) ∧
      (∀ μ : ℝ, 0 < μ → G₀ + μ ≠ 0 →
        particleMSE (x T) (y T) ≤
          Real.exp ((G₀ + μ) * T) * particleMSE (x 0) (y 0) +
            (δ ^ 2 / (μ * (G₀ + μ))) * (Real.exp ((G₀ + μ) * T) - 1)) ∧
      (∀ c μ : ℝ, 0 < c → 0 < μ → G₀ + μ = -2 * c →
        particleMSE (x T) (y T) ≤
          Real.exp (-2 * c * T) * particleMSE (x 0) (y 0) + δ ^ 2 / (2 * c * μ)))

theorem ot_jko_lsi_m42_witness :
    (let μ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let C : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
     let f : Fin 2 → ℝ := ![1, 0]
     let g : Fin 2 → ℝ := ![0, 0]
     let f' := sinkhornRow μ C 1 g
     (∀ i, ∑ j : Fin 2, gibbsKernel C 1 f' g i j = μ i) ∧
     otDual μ ν C 1 f g < otDual μ ν C 1 f' g) ∧
    (let p' := jkoStep 1 1 1 (2, 2)
     p'.1 = 1 ∧ 1 < p'.2 ∧ p'.2 < 2 ∧ gaussW2Sq p'.1 p'.2 0 1 < gaussW2Sq 2 2 0 1 / 4) ∧
    (0 < gaussKL 1 2 1 ∧
     gaussKL (ouMean 1 1 1) (ouStd 1 2 1 1) 1 ≤ Real.exp (-2) * gaussKL 1 2 1 ∧
     0 < binKL (1 / 2) ∧
     binKL ((1 / 2) * Real.exp (-2)) ≤ Real.exp (-2) * binKL (1 / 2)) ∧
    (let x : ℝ → Fin 2 → ℝ := fun t i =>
       if i = 0 then Real.exp (-(5 / 2 : ℝ) * t) else -Real.exp (-(5 / 2 : ℝ) * t)
     let y : ℝ → Fin 2 → ℝ := fun _ _ => 0
     particleMSE (x 1) (y 1) ≤ Real.exp (-2) * particleMSE (x 0) (y 0))

```

### `M23` — M43 (`M-9` | Level-2 Deepening): Condorcet Majority Vote & Branching-Tree Phase Transition, — UCB1 / PUCT MCTS Regret & `d`-D Reverse-Diffusion Score-Error KL / `W₂` Contraction
*File*: `TheoryLab/NNSubRiemannian/M23CondorcetMCTSandReverseDiffusion.lean` (1018 lines | 4 theorems, 0 lemmas, 10 defs)

```lean
theorem majority_vote_condorcet_and_branching_backtracking :
    (∀ (p : ℝ) (m : ℕ), majErr p m + majWin p m = 1) ∧
    (∀ (p : ℝ) (m : ℕ), majErr p m + majErr (1 - p) m = 1) ∧
    (∀ m : ℕ, majErr (1 / 2) m = 1 / 2) ∧
    (∀ (p : ℝ) (m : ℕ), majErr p (m + 1) - majErr p m =
      (Nat.choose (2 * m + 1) m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) * (1 - 2 * p)) ∧
    (∀ (p : ℝ), 1 / 2 < p → p ≤ 1 →
      (∀ m : ℕ, majErr p m ≤ (1 - p) * (4 * p * (1 - p)) ^ m) ∧
      Tendsto (majErr p) atTop (𝓝 0) ∧
      (p < 1 → ∀ m : ℕ, 1 ≤ m → majErr p m < 1 - p ∧ p < majWin p m)) ∧
    (∀ (p : ℝ), 0 ≤ p → p < 1 / 2 →
      Tendsto (majErr p) atTop (𝓝 1) ∧
      (0 < p → ∀ m : ℕ, 1 ≤ m → 1 - p < majErr p m ∧ majWin p m < p)) ∧
    (∀ (p : ℝ) (B H : ℕ), 0 ≤ p → p ≤ 1 →
      0 ≤ gwExtinct p B H ∧ gwExtinct p B H ≤ gwExtinct p B (H + 1) ∧ gwExtinct p B H ≤ 1 ∧
      1 - gwExtinct p B H ≤ ((B : ℝ) * p) ^ H) ∧
    (∀ (p : ℝ) (B : ℕ), 0 ≤ p → p ≤ 1 → (B : ℝ) * p < 1 →
      Tendsto (fun H : ℕ => 1 - gwExtinct p B H) atTop (𝓝 0)) ∧
    (∀ (p : ℝ) (B : ℕ), 0 < p → p < 1 → 2 ≤ B → 1 < (B : ℝ) * p →
      ∃ qStar : ℝ, 0 < qStar ∧ qStar < 1 ∧ (1 - p + p * qStar) ^ B = qStar ∧
        ∀ H : ℕ, 1 - qStar ≤ 1 - gwExtinct p B H) ∧
    (∀ (p : ℝ), 1 / 2 < p → p ≤ 1 →
      let qStar := ((1 - p) / p) ^ 2
      qStar < 1 ∧ (1 - p + p * qStar) ^ 2 = qStar ∧
      ∀ H : ℕ, (2 * p - 1) / p ^ 2 ≤ 1 - gwExtinct p 2 H) ∧
    (∀ H : ℕ, 1 - gwExtinct (1 / 2) 2 H ≤ 4 / ((H : ℝ) + 4))

theorem ucb1_mcts_regret_and_optimistic_allocation
    {K : ℕ} (hK : 1 ≤ K) (iStar : Fin K) (μ : Fin K → ℝ)
    (hμ_lo : ∀ i : Fin K, 0 ≤ μ i) (hμ_hi : ∀ i : Fin K, μ i ≤ 1)
    (hopt : ∀ i : Fin K, μ i ≤ μ iStar)
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    let Δ := fun i : Fin K => μ iStar - μ i
    (∀ (i : Fin K) (μhat_i μhat_star t ni nStar : ℝ),
      1 ≤ t → 0 < ni → 0 < nStar → 0 < Δ i →
      |μhat_i - μ i| ≤ ucbRad c t ni →
      |μhat_star - μ iStar| ≤ ucbRad c t nStar →
      4 * c * Real.log t / (Δ i) ^ 2 ≤ ni →
      ucbScore μhat_i c t ni ≤ ucbScore μhat_star c t nStar ∧
      (4 * c * Real.log t / (Δ i) ^ 2 < ni →
        ucbScore μhat_i c t ni < ucbScore μhat_star c t nStar)) ∧
    (∀ (N : Fin K → ℕ),
      (∀ i ∈ Finset.univ.erase iStar, 0 < Δ i →
        (N i : ℝ) ≤ 4 * c * Real.log T / (Δ i) ^ 2 + 1) →
      ∑ i : Fin K, Δ i * (N i : ℝ) ≤
        ∑ i ∈ Finset.univ.erase iStar,
          (if 0 < Δ i then 4 * c * Real.log T / Δ i + Δ i else 0)) ∧
    (∀ (N : Fin K → ℕ),
      ∑ i : Fin K, (N i : ℝ) ≤ T →
      (∀ i : Fin K, 0 < Δ i → (N i : ℝ) ≤ 4 * c * Real.log T / (Δ i) ^ 2 + 1) →
      ∑ i : Fin K, Δ i * (N i : ℝ) ≤
        2 * Real.sqrt (4 * c * (K : ℝ) * T * Real.log T) + (K : ℝ)) ∧
    (∀ (N : Fin K → ℕ),
      (∀ i ∈ Finset.univ.erase iStar, T / (K : ℝ) ≤ (N i : ℝ)) →
      (T / (K : ℝ)) * ∑ i ∈ Finset.univ.erase iStar, Δ i ≤ ∑ i : Fin K, Δ i * (N i : ℝ)) ∧
    (∀ (Q1 Q2 P1 P2 cpuct N_tot n1 n2 : ℝ),
      0 < cpuct → 0 < N_tot → 0 ≤ n1 → 0 ≤ n2 →
      (Q1 < Q2 → puctScore Q1 P1 cpuct N_tot n1 < puctScore Q2 P1 cpuct N_tot n1) ∧
      (P1 < P2 → puctScore Q1 P1 cpuct N_tot n1 < puctScore Q1 P2 cpuct N_tot n1) ∧
      (0 < P1 → n1 < n2 → puctScore Q1 P1 cpuct N_tot n2 < puctScore Q1 P1 cpuct N_tot n1) ∧
      (puctScore Q1 P1 cpuct N_tot n1 = puctScore Q1 P2 cpuct N_tot n2 ↔
        P1 / (1 + n1) = P2 / (1 + n2)))

theorem multidim_reverse_diffusion_score_error_kl_and_w2
    {d K : ℕ} {E : Type*} [SeminormedAddCommGroup E] :
    (∀ (μ₁ μ₂ : Fin d → ℝ) (v : ℝ), 0 < v →
      0 ≤ gaussKLVec μ₁ μ₂ v ∧ (gaussKLVec μ₁ μ₂ v = 0 ↔ μ₁ = μ₂)) ∧
    (∀ (x sStar sHat : Fin d → ℝ) (h : ℝ), 0 < h →
      gaussKLVec (fun i => x i + h * (x i + 2 * sStar i))
        (fun i => x i + h * (x i + 2 * sHat i)) (2 * h) =
      h * vecSqNorm (fun i => sStar i - sHat i)) ∧
    (∀ (h εSq stepKL : Fin K → ℝ) (klPath klInit tv : ℝ),
      (∀ k, 0 ≤ h k) →
      (∀ k, stepKL k ≤ h k * εSq k) →
      klPath ≤ klInit + ∑ k : Fin K, stepKL k →
      0 ≤ klPath →
      tv ≤ Real.sqrt (klPath / 2) →
      klPath ≤ klInit + ∑ k : Fin K, h k * εSq k ∧
      tv ≤ Real.sqrt ((klInit + ∑ k : Fin K, h k * εSq k) / 2)) ∧
    (∀ (μ₀ v₀ : Fin d → ℝ) (β : ℝ), 0 < β → β < 1 → (∀ i, 0 < v₀ i) →
      (∀ T : ℕ,
        diagGaussKL (fun i => (Real.sqrt (1 - β)) ^ T * μ₀ i)
          (fun i => (1 - β) ^ T * v₀ i + (1 - (1 - β) ^ T)) ≤
        (1 - β) ^ T * diagGaussKL μ₀ v₀) ∧
      Tendsto (fun T : ℕ =>
        diagGaussKL (fun i => (Real.sqrt (1 - β)) ^ T * μ₀ i)
          (fun i => (1 - β) ^ T * v₀ i + (1 - (1 - β) ^ T))) atTop (𝓝 0)) ∧
    (∀ (F Fhat : E → E) (X Xhat : ℕ → E) (ξ : ℕ → E) (ρ h ε : ℝ),
      0 ≤ ρ → 0 ≤ h → 0 ≤ ε →
      (∀ k, X (k + 1) = F (X k) + ξ k) →
      (∀ k, Xhat (k + 1) = Fhat (Xhat k) + ξ k) →
      (∀ a b, ‖F a - F b‖ ≤ ρ * ‖a - b‖) →
      (∀ y, ‖F y - Fhat y‖ ≤ 2 * h * ε) →
      (∀ k : ℕ, ‖X k - Xhat k‖ ≤
        ρ ^ k * ‖X 0 - Xhat 0‖ + (∑ j ∈ Finset.range k, ρ ^ j) * (2 * h * ε)) ∧
      (ρ < 1 → ∀ k : ℕ,
        ‖X k - Xhat k‖ ≤ ρ ^ k * ‖X 0 - Xhat 0‖ + (1 - ρ ^ k) / (1 - ρ) * (2 * h * ε) ∧
        ‖X k - Xhat k‖ ≤ ρ ^ k * ‖X 0 - Xhat 0‖ + (2 * h * ε) / (1 - ρ)) ∧
      (1 < ρ → ∀ k : ℕ,
        ‖X k - Xhat k‖ ≤ ρ ^ k * ‖X 0 - Xhat 0‖ + (ρ ^ k - 1) / (ρ - 1) * (2 * h * ε)))

theorem reasoning_search_diffusion_m43_witness :
    majErr (3 / 4) 0 = 1 / 4 ∧
    majErr (3 / 4) 1 = 5 / 32 ∧
    majErr (1 / 4) 1 = 27 / 32 ∧
    (∀ m : ℕ, majErr (3 / 4) m ≤ (1 / 4) * (3 / 4) ^ m) ∧
    (∀ H : ℕ, 1 - gwExtinct (1 / 3) 2 H ≤ (2 / 3) ^ H) ∧
    (∀ H : ℕ, (8 / 9 : ℝ) ≤ 1 - gwExtinct (3 / 4) 2 H) ∧
    (∀ (T : ℝ) (N : Fin 2 → ℕ), 1 ≤ T →
      (N 1 : ℝ) ≤ 32 * Real.log T + 1 →
      (1 / 2 : ℝ) * (N 1 : ℝ) ≤ 16 * Real.log T + 1 / 2) ∧
    puctScore (1 / 2) (2 / 3) 2 16 3 = puctScore (1 / 2) (1 / 3) 2 16 1 ∧
    gaussKLVec (fun _ : Fin 4 => (0 : ℝ) + (1 / 10) * (0 + 2 * (1 / 10)))
      (fun _ : Fin 4 => 0) (2 * (1 / 10)) = 1 / 250 ∧
    (∑ _k : Fin 10, (1 / 10 : ℝ) * (1 / 25 : ℝ)) = 1 / 25 ∧
    (1 - (1 / 2 : ℝ) ^ 10) / (1 - (1 / 2 : ℝ)) * (1 / 25) ≤ 2 / 25 ∧
    (1 : ℝ) < ((3 / 2 : ℝ) ^ 10 - 1) / ((3 / 2 : ℝ) - 1) * (1 / 25)

```

### `M24` — M44 (`M-10` | New Level-2 Frontier: Algorithmic Statistical Learning Theory): — PAC-Bayes Donsker–Varadhan / Gaussian Generalization, Exact Ledoux–Talagrand — Rademacher Contractio
*File*: `TheoryLab/NNSubRiemannian/M24PACBayesRademacherAndConformalPrediction.lean` (842 lines | 4 theorems, 1 lemmas, 4 defs)

```lean
theorem pac_bayes_donsker_varadhan_and_mcallester :
    (∀ (K : ℕ) (hK : 0 < K) (P Q f : Fin K → ℝ),
      (∀ k, 0 < P k) → ∑ k : Fin K, P k = 1 →
      (∀ k, 0 ≤ Q k) → ∑ k : Fin K, Q k = 1 →
      let Z := ∑ k : Fin K, P k * Real.exp (f k)
      let Qstar := fun k : Fin K => P k * Real.exp (f k) / Z
      0 < Z ∧
      (∑ k : Fin K, Q k * f k) - klFin Q P = Real.log Z - klFin Q Qstar ∧
      (∑ k : Fin K, Q k * f k) - klFin Q P ≤ Real.log Z ∧
      ((∑ k : Fin K, Q k * f k) - klFin Q P = Real.log Z ↔ Q = Qstar)) ∧
    (∀ (K : ℕ) (hK : 0 < K) (P Q R Rhat : Fin K → ℝ) (n lam δ : ℝ),
      (∀ k, 0 < P k) → ∑ k : Fin K, P k = 1 →
      (∀ k, 0 ≤ Q k) → ∑ k : Fin K, Q k = 1 →
      0 < n → 0 < lam → 0 < δ → δ ≤ 1 →
      (∑ k : Fin K, P k * Real.exp (n * lam * (R k - Rhat k))) ≤ Real.exp (n * lam ^ 2 / 8) / δ →
      ∑ k : Fin K, Q k * R k ≤ ∑ k : Fin K, Q k * Rhat k +
        (klFin Q P + Real.log (1 / δ)) / (n * lam) + lam / 8) ∧
    (∀ (K : ℕ) (hK : 0 < K) (P Q R Rhat : Fin K → ℝ) (n δ : ℝ),
      (∀ k, 0 < P k) → ∑ k : Fin K, P k = 1 →
      (∀ k, 0 ≤ Q k) → ∑ k : Fin K, Q k = 1 →
      0 < n → 0 < δ → δ < 1 →
      (∀ lam : ℝ, 0 < lam →
        ∑ k : Fin K, P k * Real.exp (n * lam * (R k - Rhat k)) ≤ Real.exp (n * lam ^ 2 / 8) / δ) →
      ∑ k : Fin K, Q k * R k ≤ ∑ k : Fin K, Q k * Rhat k +
        Real.sqrt ((klFin Q P + Real.log (1 / δ)) / (2 * n))) ∧
    (∀ (d : ℕ) (μ : Fin d → ℝ) (σ σ0 : ℝ), 0 < σ → 0 < σ0 →
      0 ≤ gaussKLd μ σ σ0 ∧ (gaussKLd μ σ σ0 = 0 ↔ (∀ i : Fin d, μ i = 0) ∧ (d = 0 ∨ σ = σ0)))

theorem rademacher_talagrand_contraction_and_linear_ball :
    (∀ (n : ℕ) (S : Finset (Fin n → ℝ)) (hS : S.Nonempty) (φ : ℝ → ℝ) (L : ℝ),
      0 ≤ L → (∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|) →
      empRad (S.image (fun f i => φ (f i))) (hS.image _) ≤ L * empRad S hS) ∧
    (∀ (n d : ℕ) (W : Finset (Fin d → ℝ)) (hW : W.Nonempty) (x : Fin n → Fin d → ℝ) (B : ℝ),
      0 ≤ B → (∀ w ∈ W, ∑ j : Fin d, (w j) ^ 2 ≤ B ^ 2) →
      empRad (W.image (fun w i => ∑ j : Fin d, w j * x i j)) (hW.image _) ≤
        (B / (n : ℝ)) * Real.sqrt (∑ i : Fin n, ∑ j : Fin d, (x i j) ^ 2))

theorem split_conformal_prediction_exact_coverage {n : ℕ} (hn : 0 < n)
    (a : Fin (n + 1) → ℝ) (hmono : Monotone a) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hk_le : Nat.ceil (((n + 1 : ℕ) : ℝ) * (1 - α)) ≤ n) :
    let k : ℕ := Nat.ceil (((n + 1 : ℕ) : ℝ) * (1 - α))
    let qHat := fun j : Fin (n + 1) => a (j.succAbove ⟨k - 1, by omega⟩)
    (1 ≤ k ∧ k ≤ n) ∧
    (1 - α ≤ (k : ℝ) / ((n + 1 : ℕ) : ℝ)) ∧
    ((k : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 - α + 1 / ((n + 1 : ℕ) : ℝ)) ∧
    (∀ j : Fin (n + 1), j.val < k → a j ≤ qHat j) ∧
    (1 - α ≤ (∑ j : Fin (n + 1), if a j ≤ qHat j then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ)) ∧
    (StrictMono a →
      (∀ j : Fin (n + 1), a j ≤ qHat j ↔ j.val < k) ∧
      (∑ j : Fin (n + 1), if a j ≤ qHat j then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) =
        (k : ℝ) / ((n + 1 : ℕ) : ℝ) ∧
      (∑ j : Fin (n + 1), if a j ≤ qHat j then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) <
        1 - α + 1 / ((n + 1 : ℕ) : ℝ))

theorem pacbayes_rademacher_conformal_m44_witness :
    (let P : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let f : Fin 2 → ℝ := ![Real.log 3, 0]
     let Qstar : Fin 2 → ℝ := ![3 / 4, 1 / 4]
     ∑ k : Fin 2, P k * Real.exp (f k) = 2 ∧
     (∑ k : Fin 2, Qstar k * f k) - klFin Qstar P = Real.log 2) ∧
    gaussKLd (d

```

### `M25` — M45 (`M-11` | New Level-2 Frontier: Differential Privacy, Rényi DP Composition & Algorithmic Stability): — Laplace/Gaussian RDP Mechanisms, Mironov `(ε, δ)`-DP Conversion, DP-SGD U
*File*: `TheoryLab/NNSubRiemannian/M25DifferentialPrivacyRDPAndStability.lean` (977 lines | 4 theorems, 0 lemmas, 6 defs)

```lean
theorem laplace_gaussian_rdp_mechanisms :
    (∀ (Δ₁ ε : ℝ) (_hΔ : 0 < Δ₁) (_hε : 0 < ε) (x x' z : ℝ),
      |x - x'| ≤ Δ₁ →
      let b : ℝ := Δ₁ / ε
      laplacePDF x b z ≤ Real.exp ε * laplacePDF x' b z ∧
      laplacePDF x' b z ≤ Real.exp ε * laplacePDF x b z) ∧
    (∀ (α Δ b : ℝ) (_hα : 1 < α) (_hΔ : 0 < Δ) (_hb : 0 < b),
      laplaceRDP α Δ b < Δ / b) ∧
    (∀ (d : ℕ) (α σ : ℝ) (_hα : 1 < α) (_hσ : 0 < σ) (μ₁ μ₂ z : Fin d → ℝ),
      let m : Fin d → ℝ := fun i => α * μ₁ i + (1 - α) * μ₂ i
      α * (-(∑ i : Fin d, (z i - μ₁ i) ^ 2) / (2 * σ ^ 2)) +
        (1 - α) * (-(∑ i : Fin d, (z i - μ₂ i) ^ 2) / (2 * σ ^ 2)) =
        -(∑ i : Fin d, (z i - m i) ^ 2) / (2 * σ ^ 2) +
          α * (α - 1) * (∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2) / (2 * σ ^ 2) ∧
      (1 / (α - 1)) * Real.log
          (Real.exp (α * (α - 1) * (∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2) / (2 * σ ^ 2))) =
        gaussRDP α (Real.sqrt (∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2)) σ) ∧
    (∀ (k : ℕ) (α Δ₂ σ : ℝ), gaussRDP α ((k : ℝ) * Δ₂) σ = (k : ℝ) ^ 2 * gaussRDP α Δ₂ σ) ∧
    (∀ {Ω Ω' : Type u} [Fintype Ω] [Fintype Ω']
      (P Q : Ω → ℝ) (K : Ω → Ω' → ℝ) (ε δ : ℝ),
      isEDP P Q ε δ →
      (∀ ω ω', 0 ≤ K ω ω') →
      (∀ ω, ∑ ω' : Ω', K ω ω' = 1) →
      isEDP (fun ω' => ∑ ω : Ω, P ω * K ω ω') (fun ω' => ∑ ω : Ω, Q ω * K ω ω') ε δ) ∧
    (∀ {Ω : Type u} [Fintype Ω] (ε : ℝ) (k : ℕ) (D : Fin (k + 1) → Ω → ℝ),
      (∀ j : Fin k, isEDP (D j.castSucc) (D j.succ) ε 0) →
      isEDP (D 0) (D (Fin.last k)) ((k : ℝ) * ε) 0)

theorem rdp_composition_conversion_and_dpsgd_utility :
    (∀ {Ω₁ Ω₂ : Type u} [Fintype Ω₁] [Fintype Ω₂]
      (α : ℝ) (_hα : 1 < α)
      (P₁ Q₁ : Ω₁ → ℝ) (P₂ Q₂ : Ω₁ → Ω₂ → ℝ) (ε₁ ε₂ : ℝ),
      (∀ x, 0 ≤ P₁ x) → (∑ x : Ω₁, P₁ x = 1) →
      (∀ x, 0 < Q₁ x) → (∑ x : Ω₁, Q₁ x = 1) →
      (∀ x y, 0 ≤ P₂ x y) → (∀ x, ∑ y : Ω₂, P₂ x y = 1) →
      (∀ x y, 0 < Q₂ x y) → (∀ x, ∑ y : Ω₂, Q₂ x y = 1) →
      rdpDiv α P₁ Q₁ ≤ ε₁ →
      (∀ x, rdpDiv α (P₂ x) (Q₂ x) ≤ ε₂) →
      rdpDiv α (fun p : Ω₁ × Ω₂ => P₁ p.1 * P₂ p.1 p.2)
               (fun p : Ω₁ × Ω₂ => Q₁ p.1 * Q₂ p.1 p.2) ≤ ε₁ + ε₂) ∧
    (∀ (T : ℕ) (α Δ₂ σ : ℝ), (T : ℝ) * gaussRDP α Δ₂ σ = α * ((T : ℝ) * Δ₂ ^ 2) / (2 * σ ^ 2)) ∧
    (∀ {Ω : Type u} [Fintype Ω] (α εR δ : ℝ) (_hα : 1 < α) (_hδ0 : 0 < δ) (_hδ1 : δ < 1)
      (P Q : Ω → ℝ),
      (∀ ω, 0 ≤ P ω) → (∀ ω, 0 < Q ω) →
      rdpMoment α P Q ≤ Real.exp ((α - 1) * εR) →
      isEDP P Q (εR + Real.log (1 / δ) / (α - 1)) δ) ∧
    (∀ (ρ L : ℝ) (_hρ : 0 < ρ) (_hL : 0 < L),
      (∀ α : ℝ, 1 < α → ρ + 2 * Real.sqrt (ρ * L) ≤ α * ρ + L / (α - 1)) ∧
      (1 + Real.sqrt (L / ρ)) * ρ + L / ((1 + Real.sqrt (L / ρ)) - 1) =
        ρ + 2 * Real.sqrt (ρ * L)) ∧
    (∀ (D G n ε L d T : ℝ) (_hD : 0 < D) (_hG : 0 < G) (_hn : 0 < n) (_hε : 0 < ε)
      (_hL : 0 < L) (_hd : 0 < d) (_hT : 1 ≤ T),
      let σ : ℝ := 2 * G * Real.sqrt (2 * T * L) / (n * ε)
      let η : ℝ := D / (Real.sqrt T * Real.sqrt (G ^ 2 + d * σ ^ 2))
      (D ^ 2 / (2 * η * T) + (η / 2) * (G ^ 2 + d * σ ^ 2)) =
        D * G * Real.sqrt (1 / T + 8 * d * L / (n ^ 2 * ε ^ 2)) ∧
      D * G * Real.sqrt (1 / T + 8 * d * L / (n ^ 2 * ε ^ 2)) ≤
        D * G * (1 / Real.sqrt T + 2 * Real.sqrt (2 * d * L) / (n * ε)))

theorem algorithmic_stability_and_dp_generalization :
    (∀ {Z : Type u} [Fintype Z] (n : ℕ) (_hn : 1 ≤ n)
      (p : Z → ℝ) (_hp_nn : ∀ z, 0 ≤ p z) (_hp_sum : ∑ z : Z, p z = 1)
      (loss : (Fin n → Z) → Z → ℝ) (β : ℝ)
      (_hstab : ∀ (S : Fin n → Z) (i : Fin n) (z' : Z),
        |loss S z' - loss (Function.update S i z') z'| ≤ β),
      let w : (Fin n → Z) → ℝ := fun S => ∏ j : Fin n, p (S j)
      let empRisk : ℝ := ∑ S : Fin n → Z, w S * ((1 / (n : ℝ)) * ∑ i : Fin n, loss S (S i))
      let popRisk : ℝ := ∑ S : Fin n → Z, w S * (∑ z' : Z, p z' * loss S z')
      popRisk - empRisk =
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
          w S * p z' * (loss S z' - loss (Function.update S i z') z') ∧
      |popRisk - empRisk| ≤ β) ∧
    (∀ {Z : Type u} [Fintype Z] (n : ℕ) (_hn : 1 ≤ n)
      (p : Z → ℝ) (_hp_nn : ∀ z, 0 ≤ p z) (_hp_sum : ∑ z : Z, p z = 1)
      (eloss : (Fin n → Z) → Z → ℝ) (ε δ : ℝ) (_hε : 0 ≤ ε) (_hδ : 0 ≤ δ),
      (∀ S z, 0 ≤ eloss S z ∧ eloss S z ≤ 1) →
      (∀ S i z', eloss S z' ≤ Real.exp ε * eloss (Function.update S i z') z' + δ) →
      let w : (Fin n → Z) → ℝ := fun S => ∏ j : Fin n, p (S j)
      let empRisk : ℝ := ∑ S : Fin n → Z, w S * ((1 / (n : ℝ)) * ∑ i : Fin n, eloss S (S i))
      let popRisk : ℝ := ∑ S : Fin n → Z, w S * (∑ z' : Z, p z' * eloss S z')
      popRisk - empRisk ≤ (Real.exp ε - 1) * empRisk + δ ∧
      popRisk - empRisk ≤ Real.exp ε - 1 + δ) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (L η : ℝ) (_hL : 0 < L) (_hη0 : 0 ≤ η) (_hηL : η ≤ 2 / L)
      (w₁ w₂ g₁ g₂ : E),
      (1 / L) * ‖g₁ - g₂‖ ^ 2 ≤ ⟪g₁ - g₂, w₁ - w₂⟫ →
      ‖(w₁ - η • g₁) - (w₂ - η • g₂)‖ ≤ ‖w₁ - w₂‖) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (μ L η : ℝ) (_hμ : 0 < μ) (_hμL : μ ≤ L) (_hη0 : 0 ≤ η) (_hη : η ≤ 2 / (L + μ))
      (w₁ w₂ g₁ g₂ : E),
      (μ * L / (L + μ)) * ‖w₁ - w₂‖ ^ 2 + (1 / (L + μ)) * ‖g₁ - g₂‖ ^ 2 ≤ ⟪g₁ - g₂, w₁ - w₂⟫ →
      ‖(w₁ - η • g₁) - (w₂ - η • g₂)‖ ≤ (1 - η * μ * L / (L + μ)) * ‖w₁ - w₂‖) ∧
    (∀ (ρ c : ℝ) (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ < 1) (_hc : 0 ≤ c) (b : ℕ → ℝ),
      b 0 = 0 → (∀ t : ℕ, b (t + 1) ≤ ρ * b t + c) →
      ∀ T : ℕ, b T ≤ c / (1 - ρ))

theorem dp_stability_m45_witness :
    ((∀ x x' z : ℝ, |x - x'| ≤ 1 →
        laplacePDF x 2 z ≤ Real.exp (1 / 2) * laplacePDF x' 2 z) ∧
      laplaceRDP 2 1 1 < 1) ∧
    (gaussRDP 5 1 2 = 5 / 8 ∧
      (16 : ℝ) * gaussRDP 5 1 2 = 10 ∧
      gaussRDP 5 (2 * 1) 2 = 5 / 2) ∧
    ((∀ α : ℝ, 1 < α → 5 ≤ α * 1 + 4 / (α - 1)) ∧
      (3 : ℝ) * 1 + 4 / (3 - 1) = 5) ∧
    (∀ w₁ w₂ : ℝ, ‖(w₁ - 1 • w₁) - (w₂ - 1 • w₂)‖ ≤ (1 / 2) * ‖w₁ - w₂‖) ∧
    (Real.exp (Real.log 2) - 1 + (1 / 10 : ℝ) = 11 / 10)

```

### `M26` — M46 (`M-12` | NEW Level-2 Frontier: Causal Inference, Structural Equations, Instrumental Variables & Invariant Prediction)
*File*: `TheoryLab/NNSubRiemannian/M26CausalSCMIVAndIRM.lean` (587 lines | 4 theorems, 1 lemmas, 3 defs)

```lean
theorem discrete_scm_backdoor_frontdoor_and_simpson :
    (∀ {Z X Y : Type*} [Fintype Z] [Fintype X] [Fintype Y]
      (pZ : Z → ℝ) (pX : X → Z → ℝ) (pY : Y → X → Z → ℝ),
      (∑ z : Z, pZ z = 1) →
      (∀ z : Z, ∑ x : X, pX x z = 1) →
      (∀ x : X, ∀ z : Z, ∑ y : Y, pY y x z = 1) →
      (∀ z : Z, 0 < pZ z) →
      (∀ x : X, ∀ z : Z, 0 < pX x z) →
      let p : Z → X → Y → ℝ := fun z x y => pZ z * pX x z * pY y x z
      let pDo : X → Y → ℝ := fun x y => ∑ z : Z, pZ z * pY y x z
      (∀ x : X, ∑ y : Y, pDo x y = 1) ∧
      (∀ x : X, ∀ y : Y,
        ∑ z : Z, (∑ x' : X, ∑ y' : Y, p z x' y') * (p z x y / ∑ y' : Y, p z x y') = pDo x y)) ∧
    (∀ {Z Y : Type*} [Fintype Z] [Fintype Y] [Nonempty Z]
      (pZ : Z → ℝ) (pX : Bool → Z → ℝ) (pY : Y → Bool → Z → ℝ) (r : Y → ℝ),
      (∑ z : Z, pZ z = 1) →
      (∀ x : Bool, ∀ z : Z, ∑ y : Y, pY y x z = 1) →
      (∀ z : Z, 0 < pZ z) →
      (∀ x : Bool, ∀ z : Z, 0 < pX x z) →
      let p : Z → Bool → Y → ℝ := fun z x y => pZ z * pX x z * pY y x z
      let μ : Bool → Z → ℝ := fun x z => ∑ y : Y, pY y x z * r y
      let ace : ℝ := ∑ z : Z, pZ z * (μ true z - μ false z)
      let eCond : Bool → ℝ := fun x =>
        (∑ z : Z, ∑ y : Y, p z x y * r y) / (∑ z : Z, ∑ y : Y, p z x y)
      ((∀ x : Bool, ∀ z₁ z₂ : Z, pX x z₁ = pX x z₂) → eCond true - eCond false = ace) ∧
      ((∀ z : Z, μ false z < μ true z) → eCond true < eCond false →
        ¬ (∀ x : Bool, ∀ z₁ z₂ : Z, pX x z₁ = pX x z₂))) ∧
    (∀ {U X M Y : Type*} [Fintype U] [Fintype X] [Fintype M] [Fintype Y]
      (pU : U → ℝ) (pX : X → U → ℝ) (pM : M → X → ℝ) (pY : Y → M → U → ℝ),
      (∀ u : U, ∑ x : X, pX x u = 1) →
      (∀ x : X, ∑ m : M, pM m x = 1) →
      (∀ m : M, ∀ u : U, ∑ y : Y, pY y m u = 1) →
      (∀ x : X, 0 < ∑ u : U, pU u * pX x u) →
      (∀ m : M, ∀ x : X, 0 < pM m x) →
      let p : U → X → M → Y → ℝ := fun u x m y => pU u * pX x u * pM m x * pY y m u
      let pX_m : X → ℝ := fun x => ∑ u : U, ∑ m : M, ∑ y : Y, p u x m y
      let pM_g_X : M → X → ℝ := fun m x => (∑ u : U, ∑ y : Y, p u x m y) / pX_m x
      let pY_g_MX : Y → M → X → ℝ := fun y m x =>
        (∑ u : U, p u x m y) / (∑ u : U, ∑ y' : Y, p u x m y')
      let pDoFD : X → Y → ℝ := fun x y => ∑ u : U, pU u * ∑ m : M, pM m x * pY y m u
      ∀ x : X, ∀ y : Y,
        ∑ m : M, pM_g_X m x * ∑ x' : X, pY_g_MX y m x' * pX_m x' = pDoFD x y)

theorem linear_sem_ols_bias_iv_and_2sls :
    (∀ {Ω : Type*} [Fintype Ω] (p X U ε : Ω → ℝ) (β γ : ℝ),
      let Y : Ω → ℝ := fun ω => β * X ω + γ * U ω + ε ω
      wExp p (fun ω => X ω * ε ω) = 0 →
      0 < wExp p (fun ω => X ω * X ω) →
      let β_ols : ℝ := wExp p (fun ω => X ω * Y ω) / wExp p (fun ω => X ω * X ω)
      β_ols = β + γ * (wExp p (fun ω => X ω * U ω) / wExp p (fun ω => X ω * X ω)) ∧
      (β_ols = β ↔ γ = 0 ∨ wExp p (fun ω => X ω * U ω) = 0)) ∧
    (∀ {Ω : Type*} [Fintype Ω] (p Z X U ε η : Ω → ℝ) (β γ π : ℝ),
      let Y : Ω → ℝ := fun ω => β * X ω + γ * U ω + ε ω
      (∀ ω : Ω, X ω = π * Z ω + η ω) →
      wExp p (fun ω => Z ω * η ω) = 0 →
      wExp p (fun ω => Z ω * ε ω) = 0 →
      π ≠ 0 →
      0 < wExp p (fun ω => Z ω * Z ω) →
      let β_iv : ℝ := wExp p (fun ω => Z ω * Y ω) / wExp p (fun ω => Z ω * X ω)
      wExp p (fun ω => Z ω * X ω) = π * wExp p (fun ω => Z ω * Z ω) ∧
      β_iv = β + γ * wExp p (fun ω => Z ω * U ω) / (π * wExp p (fun ω => Z ω * Z ω)) ∧
      (wExp p (fun ω => Z ω * U ω) = 0 → β_iv = β)) ∧
    (∀ (σ VarX VarZ π : ℝ), 0 < σ → 0 < VarX → 0 < VarZ → π ≠ 0 → π ^ 2 * VarZ ≤ VarX →
      let R2 : ℝ := π ^ 2 * VarZ / VarX
      0 < R2 ∧ R2 ≤ 1 ∧
      σ ^ 2 / VarX = R2 * (σ ^ 2 / (π ^ 2 * VarZ)) ∧
      σ ^ 2 / VarX ≤ σ ^ 2 / (π ^ 2 * VarZ)) ∧
    (∀ {n d : ℕ} (X Z : Matrix (Fin n) (Fin d) ℝ) (β : Fin d → ℝ) (e : Fin n → ℝ),
      IsUnit (Zᵀ * X) → Zᵀ.mulVec e = 0 →
      (Zᵀ * X)⁻¹.mulVec (Zᵀ.mulVec (X.mulVec β + e)) = β) ∧
    (∀ {n d m : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Z : Matrix (Fin n) (Fin m) ℝ)
      (β : Fin d → ℝ) (e : Fin n → ℝ),
      let PZ : Matrix (Fin n) (Fin n) ℝ := Z * (Zᵀ * Z)⁻¹ * Zᵀ
      IsUnit (Xᵀ * PZ * X) →
      (Xᵀ * PZ * X)⁻¹.mulVec (Xᵀ.mulVec (PZ.mulVec (X.mulVec β + e))) =
        β + (Xᵀ * PZ * X)⁻¹.mulVec (Xᵀ.mulVec (PZ.mulVec e)) ∧
      (Zᵀ.mulVec e = 0 →
        (Xᵀ * PZ * X)⁻¹.mulVec (Xᵀ.mulVec (PZ.mulVec (X.mulVec β + e))) = β))

theorem irm_environment_invariance_and_causal_recovery {β v_c σ_ε σ_η : ℝ}
    (hβ : β ≠ 0) (hv : 0 < v_c) (hε : 0 < σ_ε) (hη : 0 < σ_η) :
    (∀ α : ℝ, irmRisk β v_c σ_ε σ_η α β 0 = σ_ε) ∧
    (∀ α : ℝ, α ≠ 0 →
      let w_s_opt : ℝ := α * σ_ε / (α ^ 2 * σ_ε + σ_η)
      let w_c_opt : ℝ := β * (1 - α * w_s_opt)
      w_s_opt ≠ 0 ∧
      irmRisk β v_c σ_ε σ_η α w_c_opt w_s_opt = σ_ε * σ_η / (α ^ 2 * σ_ε + σ_η) ∧
      irmRisk β v_c σ_ε σ_η α w_c_opt w_s_opt < irmRisk β v_c σ_ε σ_η α β 0) ∧
    (∀ {E : ℕ} (p α : Fin E → ℝ),
      (∀ e : Fin E, 0 ≤ p e) → (∑ e : Fin E, p e * α e) ≠ 0 →
      ∃ w_s : ℝ, w_s ≠ 0 ∧
        ∑ e : Fin E, p e * irmRisk β v_c σ_ε σ_η (α e) β w_s <
        ∑ e : Fin E, p e * irmRisk β v_c σ_ε σ_η (α e) β 0) ∧
    (∀ w_c w_s : ℝ, w_s ≠ 0 → ∀ M : ℝ, ∃ α : ℝ, M < irmRisk β v_c σ_ε σ_η α w_c w_s) ∧
    (∀ α₀ α₁ α₂ w_c w_s : ℝ, α₀ ≠ α₁ → α₀ ≠ α₂ → α₁ ≠ α₂ →
      ((irmScaleStationary β v_c σ_ε σ_η α₀ w_c w_s ∧
        irmScaleStationary β v_c σ_ε σ_η α₁ w_c w_s ∧
        irmScaleStationary β v_c σ_ε σ_η α₂ w_c w_s) ↔
       ((w_c = 0 ∧ w_s = 0) ∨ (w_c = β ∧ w_s = 0))))

theorem causal_scm_iv_irm_m46_witness (w_c w_s : ℝ) :
    let pZ : Bool → ℝ := fun _ => 1 / 2
    let pX : Bool → Bool → ℝ := fun x z =>
      match x, z with
      | true, false => 1 / 5 | false, false => 4 / 5
      | true, true => 4 / 5 | false, true => 1 / 5
    let pY : Bool → Bool → Bool → ℝ := fun y x z =>
      let prob := match x, z with
        | true, false => (4 / 5 : ℝ) | false, false => 3 / 5
        | true, true => 2 / 5 | false, true => 1 / 5
      if y then prob else 1 - prob
    let p : Bool → Bool → Bool → ℝ := fun z x y => pZ z * pX x z * pY y x z
    let pDo : Bool → Bool → ℝ := fun x y => ∑ z : Bool, pZ z * pY y x z
    let eCond : Bool → ℝ := fun x =>
      (∑ z : Bool, ∑ y : Bool, p z x y * (if y then 1 else 0)) / (∑ z : Bool, ∑ y : Bool, p z x y)
    (pDo true true - pDo false true = 1 / 5 ∧ eCond true - eCond false = -1 / 25) ∧
    (let pU : Bool → ℝ := fun _ => 1 / 2
     let pXf : Bool → Bool → ℝ := fun x u => if x = u then 4 / 5 else 1 / 5
     let pMf : Bool → Bool → ℝ := fun m x => if m = x then 3 / 4 else 1 / 4
     let pYf : Bool → Bool → Bool → ℝ := fun y m u =>
       let pr := match m, u with
         | true, false => (4 / 5 : ℝ) | false, false => 2 / 5
         | true, true => 3 / 5 | false, true => 1 / 5
       if y then pr else 1 - pr
     let pF : Bool → Bool → Bool → Bool → ℝ := fun u x m y => pU u * pXf x u * pMf m x * pYf y m u
     let pX_m : Bool → ℝ := fun x => ∑ u : Bool, ∑ m : Bool, ∑ y : Bool, pF u x m y
     let pM_g_X : Bool → Bool → ℝ := fun m x => (∑ u : Bool, ∑ y : Bool, pF u x m y) / pX_m x
     let pY_g_MX : Bool → Bool → Bool → ℝ := fun y m x =>
       (∑ u : Bool, pF u x m y) / (∑ u : Bool, ∑ y' : Bool, pF u x m y')
     (∑ m : Bool, pM_g_X m true * ∑ x' : Bool, pY_g_MX true m x' * pX_m x') = 3 / 5 ∧
     (∑ m : Bool, pM_g_X m false * ∑ x' : Bool, pY_g_MX true m x' * pX_m x') = 2 / 5) ∧
    ((2 : ℝ) + 3 * (1 / 2) = 7 / 2 ∧
     (2 : ℝ) + 3 * 0 / ((1 / 2) * 4) = 2 ∧
     (2 : ℝ) + 3 * (1 / 2) / ((1 / 2) * 4) = 11 / 4 ∧
     (1 / 2 : ℝ) ^ 2 * 4 / 2 = 1 / 2) ∧
    (((irmScaleStationary 1 1 1 1 0 w_c w_s ∧
       irmScaleStationary 1 1 1 1 1 w_c w_s ∧
       irmScaleStationary 1 1 1 1 (-1) w_c w_s) ↔
      ((w_c = 0 ∧ w_s = 0) ∨ (w_c = 1 ∧ w_s = 0))) ∧
     irmRisk 1 1 1 1 1 (1 / 2) (1 / 2) = 1 / 2 ∧
     irmRisk 1 1 1 1 5 (1 / 2) (1 / 2) = 13 / 2 ∧
     irmRisk 1 1 1 1 5 1 0 = 1)

```

### `M27` — M47 (`M-13` | NEW Level-2 Frontier: Statistical Estimation, Minimax Lower Bounds & Shrinkage Dominance)
*File*: `TheoryLab/NNSubRiemannian/M27MinimaxLowerBoundsCramerRaoAndJamesStein.lean` (1104 lines | 4 theorems, 0 lemmas, 13 defs)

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

### `M28` — M48 (`M-14` | NEW Level-2 Frontier: Martingales, Ville/E-Values & Sharp Concentration)
*File*: `TheoryLab/NNSubRiemannian/M28MartingalesVilleAndConcentration.lean` (1826 lines | 4 theorems, 21 lemmas, 15 defs)

```lean
theorem martingale_optional_stopping_ville_and_doob {Ω α : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {tag : ℕ → Ω → α} {T : ℕ} (href : Refines tag) :
    (∀ (S : ℕ → Ω → ℝ) (τ : Ω → ℕ),
      IsSupermartingale p tag T S → IsStoppingTime tag T τ → fExp p (fun ω => S (τ ω) ω) ≤ fExp p (S 0)) ∧
    (∀ (M : ℕ → Ω → ℝ) (τ : Ω → ℕ),
      IsMartingale p tag T M → IsStoppingTime tag T τ → fExp p (fun ω => M (τ ω) ω) = fExp p (M 0)) ∧
    (∀ (S : ℕ → Ω → ℝ) (τ : Ω → ℕ),
      IsSubmartingale p tag T S → IsStoppingTime tag T τ → fExp p (S 0) ≤ fExp p (fun ω => S (τ ω) ω)) ∧
    (∀ (E : ℕ → Ω → ℝ) (a : ℝ),
      IsSupermartingale p tag T E →
      (∀ t ≤ T, ∀ ω, 0 ≤ E t ω) →
      (∀ ω, E 0 ω = 1) →
      (∑ ω : Ω, p ω = 1) →
      0 < a →
      fProb p (fun ω => ∃ t ≤ T, 1 / a ≤ E t ω) ≤ a) ∧
    (∀ (S : ℕ → Ω → ℝ) (c : ℝ),
      IsSubmartingale p tag T S →
      0 < c →
      letI

theorem azuma_bernstein_and_mcdiarmid :
    (∀ {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} {tag : ℕ → Ω → α} {T : ℕ}
      (M : ℕ → Ω → ℝ) (a b : ℕ → Ω → ℝ) (c : ℕ → ℝ) (ε : ℝ),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) → Refines tag →
      IsMartingale p tag T M →
      (∀ t < T, Adapted tag t (a t) ∧ Adapted tag t (b t)) →
      (∀ t < T, ∀ ω, a t ω ≤ M (t + 1) ω - M t ω ∧ M (t + 1) ω - M t ω ≤ b t ω) →
      (∀ t < T, 0 ≤ c t ∧ ∀ ω, b t ω - a t ω ≤ c t) →
      0 ≤ ε → 0 < ∑ t ∈ Finset.range T, (c t) ^ 2 →
      fProb p (fun ω => ε ≤ M T ω - M 0 ω) ≤
        Real.exp (-2 * ε ^ 2 / ∑ t ∈ Finset.range T, (c t) ^ 2)) ∧
    (∀ {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} {tag : ℕ → Ω → α} {T : ℕ}
      (M : ℕ → Ω → ℝ) (v : ℕ → ℝ) (K V ε : ℝ),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) → Refines tag →
      IsMartingale p tag T M →
      0 < K → 0 < V → 0 ≤ ε →
      (∀ t < T, ∀ ω, M (t + 1) ω - M t ω ≤ K) →
      (∀ t < T, 0 ≤ v t ∧ ∀ ω, condExp p tag t (fun ω' => (M (t + 1) ω' - M t ω') ^ 2) ω ≤ v t) →
      ∑ t ∈ Finset.range T, v t ≤ V →
      fProb p (fun ω => ε ≤ M T ω - M 0 ω) ≤
        Real.exp (-(ε ^ 2) / (2 * (V + K * ε / 3)))) ∧
    (∀ {n : ℕ} {A : Type*} [Fintype A] (q : Fin n → A → ℝ) (f : (Fin n → A) → ℝ)
      (c : Fin n → ℝ) (ε : ℝ),
      (∀ i a, 0 ≤ q i a) → (∀ i, ∑ a : A, q i a = 1) →
      (∀ i, 0 ≤ c i) →
      (∀ (i : Fin n) (x : Fin n → A) (a : A),
        |f x - f (Function.update x i a)| ≤ c i) →
      0 ≤ ε → 0 < ∑ i : Fin n, (c i) ^ 2 →
      fProb (prodWeight q) (fun x => ε ≤ f x - fExp (prodWeight q) f) ≤
        Real.exp (-2 * ε ^ 2 / ∑ i : Fin n, (c i) ^ 2))

theorem wald_identities_and_kelly_evalue :
    (∀ {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} {tag : ℕ → Ω → α} {T : ℕ}
      (S d : ℕ → Ω → ℝ) (τ : Ω → ℕ) (μ σSq : ℝ),
      (∀ ω, 0 ≤ p ω) → Refines tag → IsStoppingTime tag T τ →
      (∀ ω, S 0 ω = 0) →
      (∀ t < T, ∀ ω, S (t + 1) ω = S t ω + d t ω) →
      Adapted tag 0 (S 0) →
      (∀ t < T, Adapted tag (t + 1) (d t)) →
      (∀ t < T, ∀ ω, ∑ ω' ∈ fiber tag t ω, p ω' ≠ 0 → condExp p tag t (d t) ω = μ) →
      (∀ t < T, ∀ ω, ∑ ω' ∈ fiber tag t ω, p ω' ≠ 0 →
        condExp p tag t (fun ω' => (d t ω' - μ) ^ 2) ω = σSq) →
      fExp p (fun ω => S (τ ω) ω) = μ * fExp p (fun ω => (τ ω : ℝ)) ∧
      fExp p (fun ω => (S (τ ω) ω - (τ ω : ℝ) * μ) ^ 2) = σSq * fExp p (fun ω => (τ ω : ℝ))) ∧
    (∀ p lam : ℝ, 1 / 2 < p → p < 1 → -1 < lam → lam < 1 →
      (0 ≤ 1 + lam ∧ 0 ≤ 1 - lam ∧ (1 / 2 : ℝ) * (1 + lam) + (1 / 2 : ℝ) * (1 - lam) = 1) ∧
      (lam ≠ 2 * p - 1 → kellyLogGrowth p lam < kellyLogGrowth p (2 * p - 1)) ∧
      kellyLogGrowth p (2 * p - 1) =
        p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) ∧
      0 < kellyLogGrowth p (2 * p - 1))

theorem martingale_concentration_m48_witness :
    (let p : Fin 4 → ℝ := fun _ => 1 / 4
     let M : ℕ → Fin 4 → ℝ := fun t ω =>
       match t, ω with
       | 0, _ => 1
       | 1, 0 => 2 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 0
       | _, 0 => 4 | _, 1 => 0 | _, 2 => 0 | _, 3 => 0
     fProb p (fun ω => ∃ t ≤ 2, (2 : ℝ) ≤ M t ω) = 1 / 2 ∧
     fProb p (fun ω => (2 : ℝ) ≤ M 2 ω) = 1 / 4 ∧
     fExp p (fun ω => ((Finset.range 3).sup' (by simp) (fun t => M t ω)) ^ 2) = 11 / 2 ∧
     4 * fExp p (fun ω => (M 2 ω) ^ 2) = 16) ∧
    ((5 : ℝ) ^ 2 / (2 * (1 + 1 * 5 / 3)) = 75 / 16 ∧
     2 * (5 : ℝ) ^ 2 / 100 = 1 / 2 ∧
     9 * (2 * (5 : ℝ) ^ 2 / 100) < (5 : ℝ) ^ 2 / (2 * (1 + 1 * 5 / 3))) ∧
    (kellyLogGrowth (3 / 4) (1 / 2) = (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) ∧
     0 < kellyLogGrowth (3 / 4) (1 / 2))

```

### `M29` — M29 (`M-5` | `M06 × M08 × Support.RademacherMatrixConc`): — Finite-Sample Meta-GD Discovery of In-Context Linear Regression
*File*: `TheoryLab/NNSubRiemannian/M29ICLMetaGDFiniteSample.lean` (1236 lines | 7 theorems, 2 lemmas, 4 defs)

```lean
theorem icl_pop_risk_exact {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    let α := ((n : ℝ) + (d : ℝ) - 1) / (n : ℝ)
    iclPopRisk d n P =
      (2 : ℝ)⁻¹ * (α * frobNormSq (P - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1)) ∧
    iclPopRisk d n 0 = (d : ℝ) / 2

theorem hasDerivAt_iclEmpMetaLoss_entry {d n K : ℕ}
    (X : Fin n → Fin d → Bool) (W_data : Fin K → Fin d → Bool)
    (P : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    HasDerivAt
      (fun t : ℝ => iclEmpMetaLoss X W_data (Matrix.updateRow P a (Function.update (P a) b t)))
      (iclEmpMetaGrad X W_data P a b) (P a b)

theorem icl_emp_gd_frob_contraction {d : ℕ}
    (G B P₀ P_star : Matrix (Fin d) (Fin d) ℝ) (hG : G.IsHermitian)
    {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hquad : ∀ v : Fin d → ℝ,
      μ * ∑ j : Fin d, v j ^ 2 ≤ dotProduct v (G.mulVec v) ∧
      dotProduct v (G.mulVec v) ≤ L * ∑ j : Fin d, v j ^ 2)
    (hη0 : 0 < η) (hηL : η ≤ 1 / L)
    (hPstar : P_star * G = B) :
    let P : ℕ → Matrix (Fin d) (Fin d) ℝ :=
      Nat.rec P₀ fun _ Pk => Pk - η • (Pk * G - B)
    ∀ t : ℕ, frobNormSq (P t - P_star) ≤ (1 - η * μ) ^ (2 * t) * frobNormSq (P₀ - P_star)

theorem emp_meta_spectral_and_inv_bound {d : ℕ}
    (S Wh : Matrix (Fin d) (Fin d) ℝ)
    (hS_sym : S.IsHermitian) (hW_sym : Wh.IsHermitian)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hS_bd : ∀ u : Fin d → ℝ,
      ∑ j : Fin d, ((S - 1).mulVec u j) ^ 2 ≤ ε ^ 2 * ∑ j : Fin d, u j ^ 2)
    (hW_bd : ∀ u : Fin d → ℝ,
      ∑ j : Fin d, ((Wh - 1).mulVec u j) ^ 2 ≤ ε ^ 2 * ∑ j : Fin d, u j ^ 2) :
    IsUnit S.det ∧
    S⁻¹ * S = 1 ∧
    (S * Wh * S).IsHermitian ∧
    (∀ v : Fin d → ℝ,
      (1 - ε) ^ 3 * ∑ j : Fin d, v j ^ 2 ≤ dotProduct v ((S * Wh * S).mulVec v) ∧
      dotProduct v ((S * Wh * S).mulVec v) ≤ (1 + ε) ^ 3 * ∑ j : Fin d, v j ^ 2) ∧
    S⁻¹ * (S * Wh * S) = Wh * S ∧
    frobNormSq S⁻¹ ≤ (d : ℝ) / (1 - ε) ^ 2 ∧
    frobNormSq (S⁻¹ - 1) ≤ (d : ℝ) * (ε / (1 - ε)) ^ 2

theorem icl_finite_sample_meta_gd_pac {d n K : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (T : ℕ) :
    let α := ((n : ℝ) + (d : ℝ) - 1) / (n : ℝ)
    let η := ((1 + ε) ^ 3)⁻¹
    let ρ := 1 - η * (1 - ε) ^ 3
    let errB := 2 * ρ ^ (2 * T) * ((d : ℝ) / (1 - ε) ^ 2) +
      4 * (d : ℝ) * ((ε / (1 - ε)) ^ 2 + ((d : ℝ) / (n : ℝ)) ^ 2)
    let Ω := (Fin n → Fin d → Bool) × (Fin K → Fin d → Bool)
    ((Finset.univ.filter (fun p : Ω =>
      let PT := iclEmpGDTraj p.1 p.2 η 0 T
      ¬(frobNormSq (PT - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ errB ∧
        iclPopRisk d n PT ≤
          (2 : ℝ)⁻¹ * (α * errB + (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1))))).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) +
      2 * (9 : ℝ) ^ d * Real.exp (-(K : ℝ) * ε ^ 2 / 16384)

theorem icl_meta_gd_strictly_beats_zero_pac {d n K T : ℕ}
    (hd : 1 ≤ d) (hn : 10 * d ≤ n) (hK : 1 ≤ K) (hT : 6 ≤ T) :
    let η := ((1 + (1 / 8 : ℝ)) ^ 3)⁻¹
    let Ω := (Fin n → Fin d → Bool) × (Fin K → Fin d → Bool)
    ((Finset.univ.filter (fun p : Ω =>
      ¬(iclPopRisk d n (iclEmpGDTraj p.1 p.2 η 0 T) < (d : ℝ) / 4 ∧
        (d : ℝ) / 4 < iclPopRisk d n 0))).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) / 1048576) +
      2 * (9 : ℝ) ^ d * Real.exp (-(K : ℝ) / 1048576)

theorem m29_icl_finite_sample_witness :
    iclPopRisk 2 2 ((2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 / 3 ∧
    iclPopRisk 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 / 2 ∧
    iclPopRisk 2 2 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
    let S : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1 / 4], ![1 / 4, 1]]
    let Wh : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -(1 / 8)], ![-(1 / 8), 1]]
    let Pstar : Matrix (Fin 2) (Fin 2) ℝ := ![![16 / 15, -(4 / 15)], ![-(4 / 15), 16 / 15]]
    Pstar * S = 1 ∧
    Pstar * (S * Wh * S) = Wh * S ∧
    (∀ v : Fin 2 → ℝ,
      (27 / 64 : ℝ) * ∑ j : Fin 2, v j ^ 2 ≤ dotProduct v ((S * Wh * S).mulVec v) ∧
      dotProduct v ((S * Wh * S).mulVec v) ≤ (125 / 64 : ℝ) * ∑ j : Fin 2, v j ^ 2)

```

### `M30` — M30 (`M-1` | `M01 × M02 × E08`): — Multi-Step Finite-Width `μP` Macroscopic Closure, Exact Width Transfer & Nonlinear NTK Freezing
*File*: `TheoryLab/NNSubRiemannian/M30MuPMultiStepFeatureEvolution.lean` (748 lines | 4 theorems, 2 lemmas, 6 defs)

```lean
theorem mup_multistep_exact_closure {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (η : ℝ)
    (gFn : (Fin d → ℝ) → Fin d → ℝ) (a₀ : Fin N → ℝ) (W₀ : Matrix (Fin N) (Fin d) ℝ) (t : ℕ) :
    let st := (mupNetStep η gFn)^[t] (a₀, W₀)
    let ms := (mupMacroStep η gFn)^[t] (extractMacro a₀ W₀)
    extractMacro st.1 st.2 = ms ∧
    ∀ x : Fin d → ℝ, dotProduct st.1 (st.2.mulVec x) / (N : ℝ) = dotProduct ms.p x

theorem mup_exact_width_transfer {N₁ N₂ d : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hd : 0 < d)
    (η : ℝ) (gFn : (Fin d → ℝ) → Fin d → ℝ)
    (a₁ : Fin N₁ → ℝ) (W₁ : Matrix (Fin N₁) (Fin d) ℝ)
    (a₂ : Fin N₂ → ℝ) (W₂ : Matrix (Fin N₂) (Fin d) ℝ)
    (hinit : extractMacro a₁ W₁ = extractMacro a₂ W₂) (t : ℕ) :
    let s₁ := (mupNetStep η gFn)^[t] (a₁, W₁)
    let s₂ := (mupNetStep η gFn)^[t] (a₂, W₂)
    extractMacro s₁.1 s₁.2 = extractMacro s₂.1 s₂.2 ∧
    ∀ x : Fin d → ℝ,
      dotProduct s₁.1 (s₁.2.mulVec x) / (N₁ : ℝ) =
      dotProduct s₂.1 (s₂.2.mulVec x) / (N₂ : ℝ)

theorem ntk_nonlinear_multistep_kernel_freeze {N d n T : ℕ}
    (hN : 0 < N) (hd : 0 < d) (hn : 0 < n)
    (σ σ' : ℝ → ℝ) {Lσ R B A₀ W₀ η : ℝ}
    (hLσ : 0 ≤ Lσ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hA₀ : 0 ≤ A₀) (hW₀ : 0 ≤ W₀) (hη : 0 ≤ η)
    (hσ0 : σ 0 = 0)
    (hσ_deriv : ∀ z : ℝ, HasDerivAt σ (σ' z) z)
    (hσ'_bd : ∀ z : ℝ, |σ' z| ≤ Lσ)
    (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (hX : ∀ i : Fin n, rmsNormSq (X i) ≤ R ^ 2)
    (a₀ : Fin N → ℝ) (W₀_mat : Fin N → Fin d → ℝ)
    (ha₀ : ∀ j : Fin N, |a₀ j| ≤ A₀)
    (hW₀_mat : ∀ j : Fin N, dotProduct (W₀_mat j) (W₀_mat j) ≤ W₀ ^ 2)
    (hbud_a : η * (T : ℝ) * B * Lσ * (W₀ + 1) * Real.sqrt (d : ℝ) * R / Real.sqrt (N : ℝ) ≤ A₀)
    (hbud_w : 2 * η * (T : ℝ) * A₀ * Lσ * B * Real.sqrt (d : ℝ) * R / Real.sqrt (N : ℝ) ≤ 1)
    (hloss : ∀ t : ℕ, t < T →
      let st := (ntkNonlinearStep σ σ' X y η)^[t] (a₀, W₀_mat)
      (∑ i : Fin n,
        ((∑ j : Fin N, st.1 j * σ (dotProduct (st.2 j) (X i))) / Real.sqrt (N : ℝ) - y i) ^ 2) /
        (n : ℝ) ≤ B ^ 2) :
    let traj := fun t : ℕ => (ntkNonlinearStep σ σ' X y η)^[t] (a₀, W₀_mat)
    let Cw := 2 * η * A₀ * Lσ * B * Real.sqrt (d : ℝ) * R / Real.sqrt (N : ℝ)
    let Ca := η * B * Lσ * (W₀ + 1) * Real.sqrt (d : ℝ) * R / Real.sqrt (N : ℝ)
    ∀ t : ℕ, t ≤ T →
      (∀ j : Fin N, |((traj t).1 j) - a₀ j| ≤ (t : ℝ) * Ca) ∧
      (∀ j : Fin N, dotProduct ((traj t).2 j - W₀_mat j) ((traj t).2 j - W₀_mat j) ≤
        ((t : ℝ) * Cw) ^ 2) ∧
      (∀ i₁ i₂ : Fin n, |featKernel σ X (traj t).2 i₁ i₂ - featKernel σ X W₀_mat i₁ i₂| ≤
        2 * Lσ ^ 2 * (W₀ + 1) * (d : ℝ) * R ^ 2 * ((t : ℝ) * Cw))

theorem m30_mup_ntk_sp_witness {N : ℕ} (hN : 0 < N) :
    let gFn : (Fin 1 → ℝ) → Fin 1 → ℝ := fun p _ => 1 - p 0
    let a₀ : Fin N → ℝ := fun _ => 1
    let W₀ : Matrix (Fin N) (Fin 1) ℝ := 0
    let s1 := mupNetStep (1 / 2) gFn (a₀, W₀)
    let s2 := (mupNetStep (1 / 2) gFn)^[2] (a₀, W₀)
    let W_ntk1 : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun _ _ => (1 / 2) / Real.sqrt (N : ℝ)
    let W_sp1 : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun _ _ => (1 / 2 : ℝ)
    (extractMacro s1.1 s1.2).p 0 = 1 / 2 ∧
    (extractMacro s1.1 s1.2).H 0 0 = 1 / 4 ∧
    (extractMacro s2.1 s2.2).α = 81 / 64 ∧
    (extractMacro s2.1 s2.2).p 0 = 27 / 32 ∧
    (extractMacro s2.1 s2.2).H 0 0 = 9 / 16 ∧
    (extractMacro a₀ W_ntk1).H 0 0 = 1 / (4 * (N : ℝ)) ∧
    dotProduct a₀ (W_sp1.mulVec (fun _ => 1)) = (N : ℝ) / 2

```

### `M31` — M31 (`M-2` | `M05 × E08`): — Dynamic Nonlinear NFA / AGOP Closure Control, Mixed Active+Dead ReLU Extinction & Nullspace Alignment
*File*: `TheoryLab/NNSubRiemannian/M31NonlinearNFAClosureControl.lean` (845 lines | 9 theorems, 8 lemmas, 0 defs)

```lean
theorem nfa_hadamard_frob_le {m d : ℕ} (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (E : Matrix (Fin m) (Fin m) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ j₁ j₂, |E j₁ j₂| ≤ ε) :
    frobNorm (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * E j₁ j₂) * W) ≤
      ε * (∑ j : Fin m, a j ^ 2) * frobNorm W ^ 2

theorem p_homog_wd_balance_exp_decay {m d N : ℕ} (σ : ℝ → ℝ) (p lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (hhom : ∀ z : ℝ, z * deriv σ z = p * σ z)
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    (j : Fin m) :
    ∀ t : ℝ, 0 ≤ t →
      (∑ k : Fin d, W t j k ^ 2) - p * a t j ^ 2 =
        Real.exp (-(2 * lam) * t) * ((∑ k : Fin d, W 0 j k ^ 2) - p * a 0 j ^ 2)

theorem active_cone_imbalance_wd_decay {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    {j₁ j₂ : Fin m}
    (hact₁ : ∀ t, 0 ≤ t → ∀ α, deriv σ (nlPreAct (W t) X j₁ α) = 1 ∧
      σ (nlPreAct (W t) X j₁ α) = nlPreAct (W t) X j₁ α)
    (hact₂ : ∀ t, 0 ≤ t → ∀ α, deriv σ (nlPreAct (W t) X j₂ α) = 1 ∧
      σ (nlPreAct (W t) X j₂ α) = nlPreAct (W t) X j₂ α) :
    ∀ t : ℝ, 0 ≤ t →
      nlImbalance (a t) (W t) j₁ j₂ =
        Real.exp (-(2 * lam) * t) * nlImbalance (a 0) (W 0) j₁ j₂

theorem dead_neuron_wd_extinction {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    {j : Fin m}
    (hdead : ∀ t, 0 ≤ t → ∀ α, deriv σ (nlPreAct (W t) X j α) = 0 ∧
      σ (nlPreAct (W t) X j α) = 0) :
    ∀ t : ℝ, 0 ≤ t →
      a t j = Real.exp (-lam * t) * a 0 j ∧
      ∀ k : Fin d, W t j k = Real.exp (-lam * t) * W 0 j k

theorem mixed_active_dead_nfa_exp_decay {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    {lam B : ℝ} (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (X : Matrix (Fin d) (Fin N) ℝ) (isActive : Fin m → Bool)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    (hact : ∀ j, isActive j = true → ∀ t, 0 ≤ t → ∀ α,
      deriv σ (nlPreAct (W t) X j α) = 1 ∧ σ (nlPreAct (W t) X j α) = nlPreAct (W t) X j α)
    (hdead : ∀ j, isActive j = false → ∀ t, 0 ≤ t → ∀ α,
      deriv σ (nlPreAct (W t) X j α) = 0 ∧ σ (nlPreAct (W t) X j α) = 0)
    (hbound : ∀ t, 0 ≤ t →
      frobNorm (Matrix.of fun j k => if isActive j then W t j k else 0) ≤ B) :
    let W_A : ℝ → Matrix (Fin m) (Fin d) ℝ :=
      fun t => Matrix.of fun j k => if isActive j then W t j k else 0
    let W_D0 : Matrix (Fin m) (Fin d) ℝ :=
      Matrix.of fun j k => if isActive j then 0 else W 0 j k
    let C_A0 : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun j₁ j₂ => if isActive j₁ && isActive j₂ then nlImbalance (a 0) (W 0) j₁ j₂ else 0
    let G_D0 : Matrix (Fin d) (Fin d) ℝ := featGram W_D0
    (∀ t, 0 ≤ t →
      featGram (W t) * featGram (W t) - nlAGOP σ (a t) (W t) X =
        Real.exp (-(2 * lam) * t) •
          ((W_A t)ᵀ * C_A0 * W_A t + featGram (W_A t) * G_D0 + G_D0 * featGram (W_A t) +
            Real.exp (-(2 * lam) * t) • (G_D0 * G_D0))) ∧
    (∀ t, 0 ≤ t →
      frobNorm (featGram (W t) * featGram (W t) - nlAGOP σ (a t) (W t) X) ≤
        Real.exp (-(2 * lam) * t) *
          (B ^ 2 * frobNorm C_A0 + 2 * B ^ 2 * frobNorm G_D0 + frobNorm G_D0 ^ 2))

theorem leaky_relu_nfa_frob_bound {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hlo : ∀ j α, γ ≤ deriv σ (nlPreAct W X j α))
    (hhi : ∀ j α, deriv σ (nlPreAct W X j α) ≤ 1) :
    frobNorm (featGram W * featGram W - nlAGOP σ a W X) ≤
      frobNorm W ^ 2 * (frobNorm (nlImbalance a W) + (1 - γ ^ 2) * ∑ j : Fin m, a j ^ 2)

theorem smooth_nfa_agop_frob_bound {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {L₁ L₂ Z_max : ℝ} (hZ : 0 ≤ Z_max)
    (hσ' : Differentiable ℝ (deriv σ))
    (h0 : deriv σ 0 = 1)
    (hb1 : ∀ ξ : ℝ, |deriv σ ξ| ≤ L₁)
    (hb2 : ∀ ξ : ℝ, |deriv (deriv σ) ξ| ≤ L₂)
    (hz : ∀ j α, |nlPreAct W X j α| ≤ Z_max) :
    frobNorm (featGram W * featGram W - nlAGOP σ a W X) ≤
      frobNorm W ^ 2 *
        (frobNorm (nlImbalance a W) + 2 * L₁ * L₂ * Z_max * ∑ j : Fin m, a j ^ 2)

theorem nonlinear_gram_nullspace_wd_decay {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (v : Fin d → ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (hnull : ∀ α : Fin N, ∑ k : Fin d, X k α * v k = 0)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t) :
    ∀ t : ℝ, 0 ≤ t →
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * featGram (W t) k₁ k₂ * v k₂) =
        Real.exp (-(2 * lam) * t) *
          (∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * featGram (W 0) k₁ k₂ * v k₂)

theorem m31_nfa_closure_control_witness :
    (∀ (a : ℝ → Fin 1 → ℝ) (W : ℝ → Matrix (Fin 1) (Fin 2) ℝ) (u : ℝ → Fin 1 → ℝ),
      a 0 0 = 1 → W 0 0 0 = 2 → W 0 0 1 = 0 →
      (∀ t, 0 ≤ t → HasDerivAt (fun s => a s 0)
        (-1 * a t 0 + ∑ α : Fin 1, u t α * (nlPreAct (W t) ![![1], ![0]] 0 α) ^ 2) t) →
      (∀ t, 0 ≤ t → ∀ k, HasDerivAt (fun s => W s 0 k)
        (-1 * W t 0 k + nlHorizW (fun z => z ^ 2) (a t) (W t) ![![1], ![0]] (u t) 0 k) t) →
      ∀ t, 0 ≤ t → (W t 0 0 ^ 2 + W t 0 1 ^ 2) - 2 * a t 0 ^ 2 = 2 * Real.exp (-2 * t)) ∧
    (let X : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
     let W₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![-1, 0]]
     let a₀ : Fin 2 → ℝ := ![1, 3]
     let isA : Fin 2 → Bool := ![true, false]
     let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => Real.exp (-t) • W₀
     let a : ℝ → Fin 2 → ℝ := fun t => Real.exp (-t) • a₀
     ∀ t, 0 ≤ t →
       (featGram (W t) * featGram (W t) - nlAGOP (fun z => max z 0) (a t) (W t) X) 0 0 =
         21 * Real.exp (-4 * t) ∧
       (∀ j, isA j = true → ∀ α, deriv (fun z => max z 0) (nlPreAct (W t) X j α) = 1) ∧
       (∀ j, isA j = false → ∀ α, deriv (fun z => max z 0) (nlPreAct (W t) X j α) = 0)) ∧
    (1 - (4 / 5 : ℝ) ^ 2 = 9 / 25) ∧
    (let X : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
     let v : Fin 2 → ℝ := ![0, 1]
     ∀ (σ : ℝ → ℝ) (a : ℝ → Fin 1 → ℝ) (W : ℝ → Matrix (Fin 1) (Fin 2) ℝ) (u : ℝ → Fin 1 → ℝ),
       W 0 0 1 = 3 →
       (∀ t, 0 ≤ t → ∀ j k, HasDerivAt (fun s => W s j k)
         (-1 * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t) →
       ∀ t, 0 ≤ t →
         (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, v k₁ * featGram (W t) k₁ k₂ * v k₂) =
           9 * Real.exp (-2 * t))

```

### `M32` — M32 (`M-4` | `M04`): — First-Principles Spectral Emergence & Systems-Overhead Distortion for Neural Scaling Laws
*File*: `TheoryLab/NNSubRiemannian/M32SpectralEmergenceAndOverhead.lean` (1195 lines | 14 theorems, 0 lemmas, 5 defs)

```lean
theorem spectral_transfer_to_m04 {a b κ_lo κ_hi μ_lo μ_hi : ℝ} {lam cSq : ℕ → ℝ} {M : ℕ}
    (ha : 0 < a) (hb : 1 < b) (hκlo : 0 < κ_lo) (hκhi : 0 < κ_hi)
    (hμlo : 0 < μ_lo) (hμhi : 0 < μ_hi)
    (hlam_lo : ∀ k ∈ Finset.Icc 1 M, κ_lo * (k : ℝ) ^ (-a) ≤ lam k)
    (hlam_hi : ∀ k ∈ Finset.Icc 1 M, lam k ≤ κ_hi * (k : ℝ) ^ (-a))
    (hc_lo : ∀ k ∈ Finset.Icc 1 M, μ_lo * (k : ℝ) ^ (-b) ≤ cSq k)
    (hc_hi : ∀ k ∈ Finset.Icc 1 M, cSq k ≤ μ_hi * (k : ℝ) ^ (-b)) :
    let γ : ℝ := (b - 1) / a
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
      generalSpectralLoss lam cSq M t ≤ μ_hi * c_hi * (κ_lo * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_hi * t → 2 * Nat.ceil ((κ_hi * t) ^ (1 / a)) ≤ M →
      μ_lo * c_lo * (κ_hi * t) ^ (-γ) ≤ generalSpectralLoss lam cSq M t)

theorem hierTreeCov_haar_eigenvalue_exact (L : ℕ) (q : ℝ) {d m : ℕ}
    (hd : d < L) (hm : m < 2 ^ d) :
    ((hierTreeCov L q).mulVec (haarVec L d m) = fun i => hierTreeEig L d q * haarVec L d m i) ∧
    ((hierTreeCov L q).mulVec (fun _ => (1 : ℝ)) =
      fun _ => ∑ d' ∈ Finset.range (L + 1), q ^ d' * (2 : ℝ) ^ (L - d'))

theorem haarVec_orthogonal {L d₁ m₁ d₂ m₂ : ℕ}
    (hd₁ : d₁ < L) (hm₁ : m₁ < 2 ^ d₁) (hd₂ : d₂ < L) (hm₂ : m₂ < 2 ^ d₂) :
    (∑ i : Fin (2 ^ L), haarVec L d₁ m₁ i = 0) ∧
    (∑ i : Fin (2 ^ L), haarVec L d₁ m₁ i * haarVec L d₂ m₂ i =
      if d₁ = d₂ ∧ m₁ = m₂ then (2 : ℝ) ^ (L - d₁) else 0)

theorem hierTree_emergent_powerlaw_scaling {L : ℕ} {q s : ℝ}
    (hq0 : 0 < q) (hq2 : q < 2) (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    let r : ℝ := q / 2
    let a : ℝ := Real.log (2 / q) / Real.log 2
    let b : ℝ := Real.log (1 / s) / Real.log 2
    let γ : ℝ := Real.log (1 / (2 * s)) / Real.log (2 / q)
    let lam : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ L * hierTreeEig L (Nat.log 2 k) q
    let cSq : ℕ → ℝ := fun k => s ^ Nat.log 2 k
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (0 < a ∧ 1 < b ∧ γ = (b - 1) / a) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ r * t →
      generalSpectralLoss lam cSq (2 ^ L - 1) t ≤ s⁻¹ * c_hi * (r * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ (1 / (1 - r)) * t →
      2 * Nat.ceil (((1 / (1 - r)) * t) ^ (1 / a)) ≤ 2 ^ L - 1 →
      c_lo * ((1 / (1 - r)) * t) ^ (-γ) ≤ generalSpectralLoss lam cSq (2 ^ L - 1) t)

theorem discrete_laplacian_eig_exact {N : ℕ} (hN : 1 ≤ N) (k x : ℤ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
    2 * ω ^ x - ω ^ (x - 1) - ω ^ (x + 1) = (lapEig N k.natAbs : ℂ) * ω ^ x

theorem discrete_laplacian_two_sided_bound {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) :
    16 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ lapEig N k ∧
    lapEig N k ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2

theorem sobolev_energy_tail_bound {N K M : ℕ} {s B : ℝ} {cSq : ℕ → ℝ}
    (hN : 2 ≤ N) (hM : 2 * M ≤ N) (hK : 1 ≤ K) (hs : 0 < s)
    (hc_nn : ∀ k ∈ Finset.Icc 1 M, 0 ≤ cSq k)
    (hsob : ∑ k ∈ Finset.Icc 1 M, ((N : ℝ) ^ 2 * lapEig N k) ^ s * cSq k ≤ B ^ 2) :
    ∑ k ∈ Finset.Icc K M, cSq k ≤ B ^ 2 * ((16 : ℝ) ^ (-s)) * (K : ℝ) ^ (-2 * s)

theorem sobolev_matern_emergent_scaling {N M : ℕ} {α s : ℝ}
    (hN : 2 ≤ N) (hM : 2 * M ≤ N) (hα : 0 < α) (hs : 1 / 2 < s) :
    let lam : ℕ → ℝ := fun k => ((N : ℝ) ^ 2 * lapEig N k) ^ (-α)
    let cSq : ℕ → ℝ := fun k => ((N : ℝ) ^ 2 * lapEig N k) ^ (-s)
    let a : ℝ := 2 * α
    let b : ℝ := 2 * s
    let γ : ℝ := (2 * s - 1) / (2 * α)
    let κ_lo : ℝ := (4 * Real.pi ^ 2) ^ (-α)
    let κ_hi : ℝ := (16 : ℝ) ^ (-α)
    let μ_lo : ℝ := (4 * Real.pi ^ 2) ^ (-s)
    let μ_hi : ℝ := (16 : ℝ) ^ (-s)
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
      generalSpectralLoss lam cSq M t ≤ μ_hi * c_hi * (κ_lo * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_hi * t → 2 * Nat.ceil ((κ_hi * t) ^ (1 / a)) ≤ M →
      μ_lo * c_lo * (κ_hi * t) ^ (-γ) ≤ generalSpectralLoss lam cSq M t)

theorem exp_kernel_rough_target_log_plateau {α b t : ℝ} {M : ℕ}
    (hα : 0 < α) (hb : 1 < b) (ht : 1 ≤ t)
    (hM : 2 * max 1 (Nat.ceil (Real.log t / α)) ≤ M) :
    (2 : ℝ) ^ (-b) * Real.exp (-2) * (Real.log t / α + 1) ^ (-(b - 1)) ≤
      generalSpectralLoss (fun k => Real.exp (-α * (k : ℝ))) (fun k => (k : ℝ) ^ (-b)) M t

theorem log_plateau_beats_every_powerlaw {α b γ C₁ C₂ : ℝ}
    (hα : 0 < α) (hb : 1 < b) (hγ : 0 < γ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∀ᶠ t : ℝ in atTop, C₂ * t ^ (-γ) < C₁ * (Real.log t / α + 1) ^ (-(b - 1))

theorem powerlaw_kernel_analytic_target_stretched_exp {a β t : ℝ} {M : ℕ}
    (ha : 0 < a) (hβ : 0 < β) (ht : 1 ≤ t) :
    generalSpectralLoss (fun k => (k : ℝ) ^ (-a)) (fun k => Real.exp (-β * (k : ℝ))) M t ≤
      (2 / (1 - Real.exp (-β))) * Real.exp (-min 2 β * t ^ (1 / (a + 1)))

theorem fixed_overhead_apparent_plateau_and_recovery {cStep cFixed γ c_lo c_hi t L : ℝ}
    (hcs : 0 < cStep) (hcf : 0 < cFixed) (hγ : 0 < γ) (hlo : 0 < c_lo) (hhi : 0 < c_hi)
    (ht : 0 < t) (hL_lo : c_lo * t ^ (-γ) ≤ L) (hL_hi : L ≤ c_hi * t ^ (-γ)) :
    let C := cStep * t + cFixed
    (t ≤ cFixed / cStep → cFixed ≤ C ∧ C ≤ 2 * cFixed ∧ c_lo * (cFixed / cStep) ^ (-γ) ≤ L) ∧
    (cFixed / cStep ≤ t →
      cStep * t ≤ C ∧ C ≤ 2 * cStep * t ∧
      c_lo * cStep ^ γ * C ^ (-γ) ≤ L ∧ L ≤ c_hi * (2 * cStep) ^ γ * C ^ (-γ))

theorem superlinear_overhead_degrades_exponent {cLo cHi β γ c_lo c_hi t C L : ℝ}
    (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hβ : 1 < β) (hγ : 0 < γ)
    (hlo : 0 < c_lo) (hhi : 0 < c_hi) (ht : 0 < t)
    (hC_lo : cLo * t ^ β ≤ C) (hC_hi : C ≤ cHi * t ^ β)
    (hL_lo : c_lo * t ^ (-γ) ≤ L) (hL_hi : L ≤ c_hi * t ^ (-γ)) :
    γ / β < γ ∧
    c_lo * cLo ^ (γ / β) * C ^ (-(γ / β)) ≤ L ∧
    L ≤ c_hi * cHi ^ (γ / β) * C ^ (-(γ / β))

theorem m32_spectral_emergence_witness :
    (hierTreeEig 3 0 1 = 7 ∧ hierTreeEig 3 1 1 = 3 ∧ hierTreeEig 3 2 1 = 1 ∧
      (∑ i : Fin (2 ^ 3), haarVec 3 0 0 i * haarVec 3 0 0 i = 8) ∧
      (∑ i : Fin (2 ^ 3), haarVec 3 0 0 i * haarVec 3 1 0 i = 0) ∧
      Real.log (1 / (2 * (1 / 4 : ℝ))) / Real.log (2 / (1 : ℝ)) = 1) ∧
    (lapEig 8 2 = 2 ∧ lapEig 8 4 = 4 ∧
      16 * (2 : ℝ) ^ 2 / (8 : ℝ) ^ 2 ≤ lapEig 8 2 ∧
      lapEig 8 2 ≤ 4 * Real.pi ^ 2 * (2 : ℝ) ^ 2 / (8 : ℝ) ^ 2) ∧
    ((∀ t : ℝ, 1 ≤ t → ∀ M : ℕ, 2 * max 1 (Nat.ceil (Real.log t / 1)) ≤ M →
        (1 / 4 : ℝ) * Real.exp (-2) * (Real.log t + 1) ^ (-(1 : ℝ)) ≤
          generalSpectralLoss (fun k => Real.exp (-1 * (k : ℝ))) (fun k => (k : ℝ) ^ (-(2 : ℝ))) M t) ∧
      (∀ t : ℝ, 1 ≤ t → ∀ M : ℕ,
        generalSpectralLoss (fun k => (k : ℝ) ^ (-(1 : ℝ))) (fun k => Real.exp (-1 * (k : ℝ))) M t ≤
          (2 / (1 - Real.exp (-1))) * Real.exp (-t ^ (1 / 2 : ℝ)))) ∧
    ((1 : ℝ) / 2 < 1 ∧ ∀ t : ℝ, 0 < t →
      (1 : ℝ) * (1 : ℝ) ^ ((1 : ℝ) / 2) * (t ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 : ℝ)))

```

### `M33` — M33 (`M-1` | `M01 × M30` | Unconditional Nonlinear `NTK` Convergence & `μP` Coupling Limit)
*File*: `TheoryLab/NNSubRiemannian/M33NonlinearNTKAndMuPLimit.lean` (1522 lines | 10 theorems, 13 lemmas, 10 defs)

```lean
theorem mvt_taylor1_remainder {σ σ' : ℝ → ℝ} {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hlip : ∀ a b, |σ' a - σ' b| ≤ L₂ * |a - b|) (z₁ z₂ : ℝ) :
    |σ z₂ - σ z₁ - σ' z₁ * (z₂ - z₁)| ≤ L₂ * (z₂ - z₁) ^ 2

theorem symm_contraction_norm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hSym : Aᵀ = A) {lamLo lamHi η : ℝ} (_hlo0 : 0 ≤ lamLo) (hη : 0 < η) (hηHi : η * lamHi ≤ 1)
    (hlo : ∀ v : Fin n → ℝ, lamLo * dotProduct v v ≤ dotProduct v (A.mulVec v))
    (hhi : ∀ v : Fin n → ℝ, dotProduct v (A.mulVec v) ≤ lamHi * dotProduct v v)
    (r : Fin n → ℝ) :
    vecNorm ((1 - η • A).mulVec r) ≤ (1 - η * lamLo) * vecNorm r

theorem hasDerivAt_ntkLoss_entry {N n d : ℕ} (a : Fin N → ℝ) {σ σ' : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt σ (σ' z) z) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W : Fin N → Fin d → ℝ) (j₀ : Fin N) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => (2 : ℝ)⁻¹ * vecNormSq (ntkRes a σ x y (Function.update W j₀ (Function.update (W j₀) k₀ t))))
      (∑ i : Fin n, ntkRes a σ x y W i *
        ((Real.sqrt N)⁻¹ * a j₀ * σ' (dotProduct (W j₀) (x i)) * x i k₀))
      (W j₀ k₀)

theorem ntkGram_psd_and_upper {N n d : ℕ} (hN : 0 < N) {σ' : ℝ → ℝ} {L₁ R : ℝ}
    (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R) (hσ' : ∀ z, |σ' z| ≤ L₁)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (W : Fin N → Fin d → ℝ) (v : Fin n → ℝ) :
    0 ≤ dotProduct v ((ntkGram σ' x W).mulVec v) ∧
    dotProduct v ((ntkGram σ' x W).mulVec v) ≤ (n : ℝ) * L₁ ^ 2 * R ^ 2 * dotProduct v v

theorem ntkGram_perturbation_bound {N n d : ℕ} (hN : 0 < N) {σ' : ℝ → ℝ} {L₁ L₂ R D : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ a b, |σ' a - σ' b| ≤ L₂ * |a - b|)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (W W₀ : Fin N → Fin d → ℝ) (hW : ∀ j, vecNorm (W j - W₀ j) ≤ D)
    (v : Fin n → ℝ) :
    |dotProduct v ((ntkGram σ' x W - ntkGram σ' x W₀).mulVec v)| ≤
      (2 * (n : ℝ) * L₁ * L₂ * R ^ 3 * D) * dotProduct v v

theorem ntkStep_weight_drift {N n d : ℕ} {η L₁ R : ℝ}
    (hη : 0 ≤ η) (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R)
    (a : Fin N → ℝ) (ha : ∀ j, (a j) ^ 2 = 1)
    {σ σ' : ℝ → ℝ} (hσ' : ∀ z, |σ' z| ≤ L₁)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (W : Fin N → Fin d → ℝ) (j : Fin N) :
    vecNorm (ntkStep η a σ σ' x y W j - W j) ≤
      (η * L₁ * R * Real.sqrt n / Real.sqrt N) * vecNorm (ntkRes a σ x y W)

theorem ntk_nonlinear_unconditional_global_exp_conv {N n d : ℕ} (hN : 0 < N) (hn : 0 < n)
    (a : Fin N → ℝ) (ha : ∀ j, (a j) ^ 2 = 1)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R lam₀ η : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hR : 0 ≤ R) (hlam₀ : 0 < lam₀) (hη : 0 < η)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (W₀ : Fin N → Fin d → ℝ)
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hK₀ : ∀ v : Fin n → ℝ, lam₀ * dotProduct v v ≤ dotProduct v ((ntkGram σ' x W₀).mulVec v))
    (hW1 : 2 * (n : ℝ) * L₁ * L₂ * R ^ 3 *
        (4 * L₁ * R * Real.sqrt n * vecNorm (ntkRes a σ x y W₀) / (lam₀ * Real.sqrt N)) ≤ lam₀ / 2)
    (hW2 : (η * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) *
        vecNorm (ntkRes a σ x y W₀) ≤ lam₀ / 4) :
    let W : ℕ → Fin N → Fin d → ℝ := fun t => (ntkStep η a σ σ' x y)^[t] W₀
    let r₀ := vecNorm (ntkRes a σ x y W₀)
    let ρ := 1 - η * lam₀ / 4
    let Dmax := 4 * L₁ * R * Real.sqrt n * r₀ / (lam₀ * Real.sqrt N)
    ∀ t : ℕ,
      vecNorm (ntkRes a σ x y (W t)) ≤ ρ ^ t * r₀ ∧
      (∀ j : Fin N, vecNorm (W t j - W₀ j) ≤ Dmax) ∧
      (∀ v : Fin n → ℝ, |dotProduct v ((ntkGram σ' x (W t) - ntkGram σ' x W₀).mulVec v)| ≤
        (lam₀ / 2) * dotProduct v v) ∧
      (∀ v : Fin n → ℝ, (lam₀ / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (W t)).mulVec v))

theorem mup_nonlinear_replication_invariance {N k n d : ℕ} (hN : 0 < N) (hk : 0 < k)
    (η : ℝ) (σ σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (st₀ : (Fin N → ℝ) × (Fin N → Fin d → ℝ)) :
    let replIdx : Fin (N * k) → Fin N := fun j => ⟨j.val / k, Nat.div_lt_of_lt_mul (by linarith [j.isLt])⟩
    let repl : (Fin N → ℝ) × (Fin N → Fin d → ℝ) →
        (Fin (N * k) → ℝ) × (Fin (N * k) → Fin d → ℝ)

theorem mup_nonlinear_w1_coupling_gronwall {N₁ N₂ n d T : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (π : Fin N₁ → Fin N₂ → ℝ)
    (hπ_nn : ∀ j l, 0 ≤ π j l)
    (hπ_l : ∀ j : Fin N₁, ∑ l : Fin N₂, π j l = (N₁ : ℝ)⁻¹)
    (hπ_r : ∀ l : Fin N₂, ∑ j : Fin N₁, π j l = (N₂ : ℝ)⁻¹)
    {η B_σ L₁ L₂ R Y A : ℝ}
    (hη : 0 ≤ η) (hB : 0 ≤ B_σ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hR : 0 ≤ R) (hY : 0 ≤ Y) (hA : 0 ≤ A)
    {σ σ' : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ_b : ∀ z, |σ z| ≤ B_σ) (hσ' : ∀ z, |σ' z| ≤ L₁)
    (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ Y)
    (st₁₀ : (Fin N₁ → ℝ) × (Fin N₁ → Fin d → ℝ))
    (st₂₀ : (Fin N₂ → ℝ) × (Fin N₂ → Fin d → ℝ))
    (hbd₁ : ∀ t < T, ∀ j : Fin N₁, |((mupNLStep η σ σ' x y)^[t] st₁₀).1 j| ≤ A)
    (hbd₂ : ∀ t < T, ∀ l : Fin N₂, |((mupNLStep η σ σ' x y)^[t] st₂₀).1 l| ≤ A) :
    let st₁ := fun t => (mupNLStep η σ σ' x y)^[t] st₁₀
    let st₂ := fun t => (mupNLStep η σ σ' x y)^[t] st₂₀
    let Kr := A * B_σ + Y
    let Mf := max B_σ (A * L₁ * R)
    let C := (n : ℝ) * ((B_σ + R * A * L₁) * Mf + max (R * Kr * L₁) (Kr * L₁ * R + R ^ 2 * Kr * A * L₂))
    ∀ t ≤ T,
      couplingDist π (st₁ t) (st₂ t) ≤ Real.exp (η * C * t) * couplingDist π st₁₀ st₂₀ ∧
      (t < T → ∀ i : Fin n,
        |mupNLPred σ (st₁ t) (x i) - mupNLPred σ (st₂ t) (x i)| ≤
          Mf * Real.exp (η * C * t) * couplingDist π st₁₀ st₂₀)

theorem m33_ntk_vs_mup_tanh_witness :
    (∀ (N : ℕ), 1024 ≤ N →
      let W₀ : Fin N → Fin 1 → ℝ := fun _ _ => 0
      let a : Fin N → ℝ := fun _ => 1
      let x : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
      let y : Fin 1 → ℝ := fun _ => 1
      let W : ℕ → Fin N → Fin 1 → ℝ :=
        fun t => (ntkStep (1 / 2) a Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2) x y)^[t] W₀
      ∀ t : ℕ,
        vecNorm (ntkRes a Real.tanh x y (W t)) ≤ (7 / 8 : ℝ) ^ t ∧
        (∀ j : Fin N, vecNorm (W t j - W₀ j) ≤ 4 / Real.sqrt N)) ∧
    (∀ (N : ℕ), 0 < N →
      let st₀ : (Fin N → ℝ) × (Fin N → Fin 1 → ℝ) := (fun _ => 1, fun _ _ => 0)
      let x : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
      let y : Fin 1 → ℝ := fun _ => 1
      let st₁ := mupNLStep (1 / 2) Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2) x y st₀
      (∀ j : Fin N, st₁.2 j 0 = 1 / 2) ∧
      mupNLFeatGram Real.tanh x st₀.2 0 0 = 0 ∧
      1 / 9 < mupNLFeatGram Real.tanh x st₁.2 0 0)

```

### `M34` — M34 (`M-5` | `M29 × M31 × Support.BooleanFourierHypercontractivityAndArrow × Support.ProductAzuma`): — Fresh-Prompt-Per-Task Nonlinear Softmax Attention In-Context Retrieval & Full
*File*: `TheoryLab/NNSubRiemannian/M34SoftmaxICLFreshPrompt.lean` (2592 lines | 23 theorems, 18 lemmas, 16 defs)

```lean
theorem iclCELoss_eq_lse_shift {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss Q X istar =
      Real.log ((matchCount X istar : ℝ) +
          ∑ j : Fin n, if X j ≠ X istar then Real.exp (shiftedLogit Q X istar j) else 0) -
        Real.log (matchCount X istar : ℝ)

theorem pop_matchCount_exact {d n : ℕ} (hn : 0 < n) :
    (Fintype.card (Prompt d n) : ℝ)⁻¹ * ∑ p : Prompt d n, (matchCount p.1 p.2 : ℝ) =
      1 + ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d

theorem iclPopCELoss_zero_lower {d n : ℕ} (hn : 0 < n) :
    Real.log ((n : ℝ) / (1 + ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d)) ≤
      iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ)

theorem iclPopCELoss_zero_lower_of_le_pow {d n : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ d) :
    Real.log ((n : ℝ) / 2) ≤ iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ)

theorem iclCELoss_scalar_upper {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss (β • (1 : Matrix (Fin d) (Fin d) ℝ)) X istar ≤
      ((n : ℝ) - 1) * Real.exp (-2 * β)

theorem hasDerivAt_iclCELoss_dir {d n : ℕ} (Q H : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    HasDerivAt (fun t : ℝ => iclCELoss (Q + t • H) X istar)
      (frobInner (iclCEGrad Q X istar) H) 0

theorem hasDerivAt_iclCELoss_entry {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) (a b : Fin d) :
    HasDerivAt
      (fun t : ℝ => iclCELoss (Q + t • Matrix.of (fun r c => if r = a ∧ c = b then (1 : ℝ) else 0))
        X istar)
      (iclCEGrad Q X istar a b) 0

theorem iclCELoss_convex {d n : ℕ} (Q Q' : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss Q X istar + frobInner (iclCEGrad Q X istar) (Q' - Q) ≤ iclCELoss Q' X istar

theorem iclCELoss_smooth {d n : ℕ} (Q Q' : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss Q' X istar ≤
      iclCELoss Q X istar + frobInner (iclCEGrad Q X istar) (Q' - Q) +
        (4 * (d : ℝ) ^ 2 / 2) * frobNorm (Q' - Q) ^ 2

theorem iclCELoss_lipschitz {d n : ℕ} (Q Q' : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    |iclCELoss Q' X istar - iclCELoss Q X istar| ≤ 2 * (d : ℝ) * frobNorm (Q' - Q)

theorem iclCELoss_ball_bound {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    0 ≤ iclCELoss Q X istar ∧
      iclCELoss Q X istar ≤ Real.log (n : ℝ) + 2 * (d : ℝ) * frobNorm Q

theorem iclPopCEGrad_zero {d n : ℕ} (hn : 0 < n) :
    iclPopCEGrad d n (0 : Matrix (Fin d) (Fin d) ℝ) =
      -(((n : ℝ) - 1) / (n : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem iclPopCEGrad_scalar_diag {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (β : ℝ) :
    ∃ g : ℝ,
      iclPopCEGrad d n (β • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        -g • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      (2 / (d : ℝ)) *
          ((Fintype.card (Prompt d n) : ℝ)⁻¹ *
            ∑ p : Prompt d n, (1 - matchProb (β • (1 : Matrix (Fin d) (Fin d) ℝ)) p.1 p.2)) ≤ g ∧
      g ≤ 2

theorem valueCopyMSE_eq_bExp {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    bExp (fun v : Fin n → Bool =>
      ((∑ j : Fin n, attnProb Q X (X istar) j *
          (if X j = X istar then sgnB (v istar) else sgnB (v j))) - sgnB (v istar)) ^ 2) =
      valueCopyMSE Q X istar

theorem valueCopyMSE_le_two_ce {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    valueCopyMSE Q X istar ≤ 2 * iclCELoss Q X istar

theorem prob_match_le_half_le_ce_div_log2 {d n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    ((Finset.univ.filter (fun p : Prompt d n => matchProb Q p.1 p.2 ≤ 1 / 2)).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ≤
      iclPopCELoss d n Q / Real.log 2

theorem icl_emp_gd_descent {d n K : ℕ} (S : Fin K → Prompt d n) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (d : ℝ) ^ 2)) (Q : Matrix (Fin d) (Fin d) ℝ) :
    iclEmpCELoss S (iclGDStep S η Q) ≤
      iclEmpCELoss S Q - (η / 2) * frobNorm (iclEmpCEGrad S Q) ^ 2

theorem icl_emp_gd_loss_and_norm_bound {d n K T : ℕ} (hn : 0 < n) (hT : 0 < T)
    (S : Fin K → Prompt d n)
    {η β : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (d : ℝ) ^ 2)) (hβ : 0 ≤ β) :
    let QT := iclGDIter S η T (0 : Matrix (Fin d) (Fin d) ℝ)
    iclEmpCELoss S QT ≤
        ((n : ℝ) - 1) * Real.exp (-2 * β) + (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) ∧
      (2 * η * (T : ℝ) * (((n : ℝ) - 1) * Real.exp (-2 * β)) ≤ (d : ℝ) * β ^ 2 →
        frobNorm QT ≤ 3 * Real.sqrt (d : ℝ) * β)

theorem finite_hoeffding_two_sided {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) {B : ℝ} (hB : 0 < B) (hbound : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B)
    (K : ℕ) (hK : 0 < K) {τ : ℝ} (hτ : 0 ≤ τ) :
    let μ := (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω
    ((Finset.univ.filter (fun S : Fin K → Ω =>
        τ ≤ |(K : ℝ)⁻¹ * (∑ k : Fin K, f (S k)) - μ|)).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ K ≤
      2 * Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2))

theorem icl_uniform_conv_frob_ball {d n K m : ℕ} (hd : 0 < d) (hn : 0 < n) (hK : 0 < K)
    (hmd : d ≤ m) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) :
    let B := Real.log (n : ℝ) + 4 * (d : ℝ) * R
    ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ∃ Q : Matrix (Fin d) (Fin d) ℝ, frobNorm Q ≤ R ∧
          4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) + τ ≤
            |iclPopCELoss d n Q - iclEmpCELoss S Q|)).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ^ K ≤
      2 * ((2 * m + 1 : ℝ) ^ (d * d)) *
        Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2))

theorem icl_softmax_fresh_prompt_meta_gd_pac {d n K T m : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hK : 0 < K) (hT : 0 < T) (hmd : d ≤ m)
    {η β τ : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (d : ℝ) ^ 2))
    (hβ_pos : 0 < β) (hτ_pos : 0 < τ)
    (hball : 2 * η * (T : ℝ) * (((n : ℝ) - 1) * Real.exp (-2 * β)) ≤ (d : ℝ) * β ^ 2) :
    let R := 3 * Real.sqrt (d : ℝ) * β
    let B := Real.log (n : ℝ) + 4 * (d : ℝ) * R
    let eps := ((n : ℝ) - 1) * Real.exp (-2 * β) +
      (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) +
      4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) + τ
    ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ¬ (iclPopCELoss d n (iclGDIter S η T 0) ≤ eps ∧
          ((Finset.univ.filter (fun p : Prompt d n =>
              matchProb (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)).card : ℝ) /
              (Fintype.card (Prompt d n) : ℝ) ≤ eps / Real.log 2 ∧
          (Fintype.card (Prompt d n) : ℝ)⁻¹ *
              ∑ p : Prompt d n, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 2 * eps))).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ^ K ≤
      2 * ((2 * m + 1 : ℝ) ^ (d * d)) *
        Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2))

theorem icl_softmax_beats_zero_pac {d n K : ℕ} (hd : 0 < d) (hn4 : 4 ≤ n) (hle : n ≤ 2 ^ d)
    {γ : ℝ} (hγ : 0 < γ)
    (hK_ge : let β := Real.log (4 * (n : ℝ))
             let R := 3 * Real.sqrt (d : ℝ) * β
             let m := Nat.ceil (64 * (d : ℝ) ^ 2 * R) + d
             let B := Real.log (n : ℝ) + 4 * (d : ℝ) * R
             512 * B ^ 2 * (2 * ((2 * m + 1 : ℝ) ^ (d * d)) / γ) ≤ (K : ℝ)) :
    let η := 1 / (4 * (d : ℝ) ^ 2)
    let β := Real.log (4 * (n : ℝ))
    let T := Nat.ceil (8 * (d : ℝ) * β ^ 2 / η) + 1
    ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ¬ (iclPopCELoss d n (iclGDIter S η T 0) ≤ 1 / 4 ∧
          1 / 4 < iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ) ∧
          (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt d n =>
              (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) /
              (Fintype.card (Prompt d n) : ℝ) ∧
          (Fintype.card (Prompt d n) : ℝ)⁻¹ *
              ∑ p : Prompt d n, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2))).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ^ K ≤ γ

theorem m34_softmax_icl_witness :
    Real.log 2 ≤ iclPopCELoss 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      iclPopCEGrad 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) =
        -(3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      iclPopCELoss 2 4 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) < 1 / 16 ∧
      (1 : ℝ) / 16 < Real.log 2 ∧
      (let X0 : Fin 4 → Fin 2 → Bool :=
         ![![false, false], ![false, true], ![true, false], ![true, true]]
       iclCEGrad (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0 = ![![(-1 : ℝ), -1], ![-1, -1]] ∧
         iclCELoss (0 - (1 / 32 : ℝ) • iclCEGrad (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0) X0 0 <
           iclCELoss (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0) ∧
      (∃ (K : ℕ) (S : Fin K → Prompt 2 4),
        let η := (1 : ℝ) / 16
        let β := Real.log 16
        let T := Nat.ceil (16 * β ^ 2 / η) + 1
        iclPopCELoss 2 4 (iclGDIter S η T 0) ≤ 1 / 4 ∧
          1 / 4 < iclPopCELoss 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
          (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt 2 4 =>
              (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) /
              (Fintype.card (Prompt 2 4) : ℝ) ∧
          (Fintype.card (Prompt 2 4) : ℝ)⁻¹ *
              ∑ p : Prompt 2 4, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)

```
