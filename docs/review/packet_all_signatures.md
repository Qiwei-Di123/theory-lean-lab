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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `e53fc1f`, committed `2026-12-27 14:47:53 +0000`)
- **Generated**: `2026-12-27 14:52 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 194 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `194` Lean files (`127,482` lines), **`1286`** public `theorem` declarations, **`440`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=40 (Architecture) | `O`=41 (Optimizers) | `D`=40 (Dynamics & Generalization) | `M`=40 (Macro Effective Theory) | Base=2

---
## All 194 Modules — Exact Lean Theorem Signatures (Grouped by Pillar, Proof Bodies Stripped)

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

## === Pillar `A` (40 modules) ===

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

### `A24` — A24 (`A01 × A03 × A05 × A16 × A18 × A22 × A23 × D23 × M24` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 16): — `Attention` Output Convex-Hull & `TV` Sensitivity, `RMSN
*File*: `TheoryLab/NNSubRiemannian/A24AttnConvexHullRMSAndCausal.lean` (373 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem attn_convex_hull_value_and_tv_sensitivity {T d : ℕ} (hT : 1 ≤ T)
    (z w : Fin T → ℝ) (V V' : Fin T → EuclideanSpace ℝ (Fin d)) (B B' : ℝ)
    (hV : ∀ j, ‖V j‖ ≤ B) (hVV' : ∀ j, ‖V j - V' j‖ ≤ B') :
    ‖smaxAttnOut z V‖ ≤ B ∧
    ‖smaxAttnOut z V - smaxAttnOut z V'‖ ≤ B' ∧
    ‖smaxAttnOut z V - smaxAttnOut w V‖ ≤ 2 * B * tvDist (smaxVec z) (smaxVec w) ∧
    (∀ c : ℝ, smaxAttnOut (fun j => z j + c) V = smaxAttnOut z V)

theorem rmsnorm_eps_contraction_and_leakage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    (∀ x : E, ‖rmsNormEpsVec ε x‖ < 1) ∧
    (∀ x : E, HasDerivAt (fun t : ℝ => rmsNormEpsVec ε ((1 + t) • x))
      ((ε / (‖x‖ ^ 2 + ε)) • rmsNormEpsVec ε x) 0) ∧
    (∀ x : E, x ≠ 0 →
      Tendsto (fun e : ℝ => ‖rmsNormEpsVec e x‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))

theorem causal_softmax_isolation_and_shift {T d : ℕ} (z : Fin T → ℝ)
    (V : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    (∀ j : Fin T, i < j → causalSmax z i j = 0) ∧
    ((∀ j : Fin T, 0 ≤ causalSmax z i j) ∧ ∑ j : Fin T, causalSmax z i j = 1) ∧
    (∀ c : ℝ, causalSmax (fun j => z j + c) i = causalSmax z i) ∧
    (∀ (z' : Fin T → ℝ) (V' : Fin T → EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin T, j ≤ i → z' j = z j) → (∀ j : Fin T, j ≤ i → V' j = V j) →
      causalSmax z' i = causalSmax z i ∧ causalAttnOut z' V' i = causalAttnOut z V i) ∧
    (∀ B : ℝ, (∀ j : Fin T, j ≤ i → ‖V j‖ ≤ B) → ‖causalAttnOut z V i‖ ≤ B)

theorem attn_rmsnorm_causal_a24_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let V : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![0, 5], e ![-4, 3]]
     ‖smaxAttnOut (![0, 1, 2] : Fin 3 → ℝ) V‖ ≤ 5 ∧
     ‖smaxAttnOut (![0, 1, 2] : Fin 3 → ℝ) V - smaxAttnOut (![2, 1, 0] : Fin 3 → ℝ) V‖ ≤
       10 * tvDist (smaxVec (![0, 1, 2] : Fin 3 → ℝ)) (smaxVec (![2, 1, 0] : Fin 3 → ℝ))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     ‖rmsNormEpsVec (1 / 4) x‖ < 1 ∧
     HasDerivAt (fun t : ℝ => rmsNormEpsVec (1 / 4) ((1 + t) • x))
       ((1 / 101 : ℝ) • rmsNormEpsVec (1 / 4) x) 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : Fin 4 → ℝ := ![1, 2, 0, 0]
     let z' : Fin 4 → ℝ := ![1, 2, 0, 1000]
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![2, 2], e ![0, 0]]
     let V' : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![2, 2], e ![999, 999]]
     causalSmax z 1 3 = 0 ∧ causalAttnOut z' V' 1 = causalAttnOut z V 1)

```

### `A25` — A25 (`A01 × A03 × A05 × A16 × A23 × A24 × O25 × D24 × M25` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 17): — `Multi-Head` Concatenated Attention `√H` Convex-Hull & `
*File*: `TheoryLab/NNSubRiemannian/A25MultiHeadPreNormAndRoPECausal.lean` (501 lines | 7 theorems, 0 lemmas, 5 defs)

```lean
theorem mha_convex_hull_value_and_tv_sensitivity {H T d_v d_o : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T)
    (z w : Fin H → Fin T → ℝ)
    (V V' : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o)))
    (L : Fin H → ℝ) (B B' : ℝ)
    (hL_nn : ∀ h, 0 ≤ L h)
    (hWO : ∀ h u, ‖W_O h u‖ ≤ L h * ‖u‖)
    (hV : ∀ h j, ‖V h j‖ ≤ B)
    (hVV' : ∀ h j, ‖V h j - V' h j‖ ≤ B') :
    ‖mhaOut z V W_O‖ ≤ (∑ h : Fin H, L h) * B ∧
    ‖mhaOut z V W_O - mhaOut z V' W_O‖ ≤ (∑ h : Fin H, L h) * B' ∧
    ‖mhaOut z V W_O - mhaOut w V W_O‖ ≤
      2 * B * ∑ h : Fin H, L h * tvDist (smaxVec (z h)) (smaxVec (w h)) ∧
    (∀ c : Fin H → ℝ, mhaOut (fun h j => z h j + c h) V W_O = mhaOut z V W_O)

theorem mha_concat_sqrt_hull {H T d_v d_o : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T)
    (z : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o))
    {L_tot B : ℝ} (hL : 0 ≤ L_tot)
    (hWO : ∀ u, ‖W_O_cat u‖ ≤ L_tot * ‖u‖)
    (hV : ∀ h j, ‖V h j‖ ≤ B) :
    ‖concatHeads z V‖ ≤ Real.sqrt (H : ℝ) * B ∧
    ‖W_O_cat (concatHeads z V)‖ ≤ L_tot * Real.sqrt (H : ℝ) * B

theorem prenorm_causal_stack_growth_and_isolation {T d : ℕ} {ε α : ℝ} (hε : 0 < ε)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (B : ℕ → ℝ)
    (hV_bound : ∀ ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ B ℓ)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z ℓ u' i j = z ℓ u i j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V ℓ u' j = V ℓ u j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let h := prenormCausalStack ε α z V h₀
    let h' := prenormCausalStack ε α z V h₀'
    (∀ ℓ i, ‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + |α| * B ℓ) ∧
    (∀ L i, ‖h L i‖ ≤ ‖h₀ i‖ + |α| * ∑ ℓ ∈ Finset.range L, B ℓ) ∧
    (∀ L i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' L j = h L j)

theorem prenorm_causal_stack_invL_uniform_bound {T d L : ℕ} {ε B_max : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (B : ℕ → ℝ) (hB : ∀ ℓ, ℓ < L → B ℓ ≤ B_max)
    (hV_bound : ∀ ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ B ℓ)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z ℓ u' i j = z ℓ u i j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V ℓ u' j = V ℓ u j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    ‖prenormCausalStack ε (1 / (L : ℝ)) z V h₀ L i‖ ≤ ‖h₀ i‖ + B_max

theorem rope_causal_attn_invariance {T d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E →ₗᵢ[ℝ] E) (s : ℝ)
    (q k : Fin T → E) (V : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    let z : Fin T → ℝ := fun j => s * inner ℝ (q i) (k j)
    let zR : Fin T → ℝ := fun j => s * inner ℝ (R (q i)) (R (k j))
    (∀ j : Fin T, inner ℝ (R (q i)) (R (k j)) = inner ℝ (q i) (k j)) ∧
    causalSmax zR i = causalSmax z i ∧
    causalAttnOut zR V i = causalAttnOut z V i ∧
    (∀ (k' : Fin T → E) (V' : Fin T → EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin T, j ≤ i → k' j = k j) → (∀ j : Fin T, j ≤ i → V' j = V j) →
      causalSmax (fun j => s * inner ℝ (R (q i)) (R (k' j))) i = causalSmax z i ∧
      causalAttnOut (fun j => s * inner ℝ (R (q i)) (R (k' j))) V' i = causalAttnOut z V i)

theorem rope_relative_pos_causal_invariance {T d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R_pos : ℤ → (E ≃ₗᵢ[ℝ] E))
    (hadd : ∀ a b : ℤ, ∀ x : E, R_pos a (R_pos b x) = R_pos (a + b) x)
    (hzero : ∀ x : E, R_pos 0 x = x)
    (s : ℝ) (q k : Fin T → E) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (pos : Fin T → ℤ) (i : Fin T) :
    (∀ p r : ℤ, ∀ u v : E, inner ℝ (R_pos p u) (R_pos r v) = inner ℝ (R_pos (p - r) u) v) ∧
    (∀ Δ : ℤ,
      causalSmax (fun j => s * inner ℝ (R_pos (pos i + Δ) (q i)) (R_pos (pos j + Δ) (k j))) i =
        causalSmax (fun j => s * inner ℝ (R_pos (pos i) (q i)) (R_pos (pos j) (k j))) i ∧
      causalAttnOut (fun j => s * inner ℝ (R_pos (pos i + Δ) (q i)) (R_pos (pos j + Δ) (k j))) V i =
        causalAttnOut (fun j => s * inner ℝ (R_pos (pos i) (q i)) (R_pos (pos j) (k j))) V i)

theorem mha_prenorm_rope_a25_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![2, 0]]
     let V : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![![e ![3, 4], e ![0, 5]], ![e ![-4, 3], e ![5, 0]]]
     let W_O : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ => (1 / 2 : ℝ) • LinearMap.id
     ‖mhaOut z V W_O‖ ≤ 5 ∧ ‖concatHeads z V‖ ≤ Real.sqrt 2 * 5) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ u i j => inner ℝ (u i) (u j)
     let V : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun _ u j => (4 : ℝ) • u j
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     let h := prenormCausalStack (1 / 4) (1 / 4) z V h₀
     let h' := prenormCausalStack (1 / 4) (1 / 4) z V h₀'
     (∀ i : Fin 3, ‖h 4 i‖ ≤ ‖h₀ i‖ + 4) ∧ h' 4 0 = h 4 0 ∧ h' 4 1 = h 4 1) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 2], e ![3, -1]]
     let k : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![2, -1], e ![1, 4]]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1]]
     causalSmax (fun j => inner ℝ (rot90Equiv (q 1)) (rot90Equiv (k j))) 1 =
       causalSmax (fun j => inner ℝ (q 1) (k j)) 1 ∧
     causalAttnOut (fun j => inner ℝ (rot90Equiv (q 1)) (rot90Equiv (k j))) V 1 =
       causalAttnOut (fun j => inner ℝ (q 1) (k j)) V 1)

```

### `A26` — A26 (`A04 × A07 × A11 × A22 × A23 × A24 × A25` | Deepens `A-1`, `A-3`, `A-4`, `A-5` — opens Round 18, 136th Lean file): — `Log-Softmax` / Cross-Entropy `2`-Lipschitz Margin Bounds,
*File*: `TheoryLab/NNSubRiemannian/A26LogSmaxFullBlockAndMoE.lean` (494 lines | 5 theorems, 0 lemmas, 5 defs)

```lean
theorem log_softmax_shift_and_lipschitz {V : ℕ} (hV : 1 ≤ V)
    (z w p : Fin V → ℝ) {δ : ℝ}
    (hdiff : ∀ j : Fin V, |z j - w j| ≤ δ)
    (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1) :
    (∀ c : ℝ, ∀ i : Fin V, logSmax (fun j => z j + c) i = logSmax z i) ∧
    (∀ c : ℝ, ceLoss p (fun j => z j + c) = ceLoss p z) ∧
    (∀ i : Fin V, Real.exp (logSmax z i) = smaxVec z i ∧ logSmax z i ≤ 0) ∧
    (∀ iStar : Fin V, (∀ j : Fin V, z j ≤ z iStar) → -Real.log (V : ℝ) ≤ logSmax z iStar) ∧
    |lseVec z - lseVec w| ≤ δ ∧
    (∀ i : Fin V, |logSmax z i - logSmax w i| ≤ 2 * δ) ∧
    |ceLoss p z - ceLoss p w| ≤ 2 * δ

theorem full_transformer_block_stack_bound {T d : ℕ} {ε α β : ℝ} (hε : 0 < ε)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B_attn B_mlp : ℕ → ℝ)
    (hV_bound : ∀ ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ B_attn ℓ)
    (hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ B_mlp ℓ)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z ℓ u' i j = z ℓ u i j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V ℓ u' j = V ℓ u j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let h := fullBlockStack ε α β z V mlp h₀
    let h' := fullBlockStack ε α β z V mlp h₀'
    (∀ ℓ i, ‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + |α| * B_attn ℓ + |β| * B_mlp ℓ) ∧
    (∀ L i, ‖h L i‖ ≤ ‖h₀ i‖ + |α| * (∑ ℓ ∈ Finset.range L, B_attn ℓ) +
      |β| * (∑ ℓ ∈ Finset.range L, B_mlp ℓ)) ∧
    (∀ L i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' L j = h L j)

theorem full_transformer_block_invL_bound {T d L : ℕ} {ε B_attn_max B_mlp_max : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B_attn B_mlp : ℕ → ℝ)
    (hBa : ∀ ℓ, ℓ < L → B_attn ℓ ≤ B_attn_max)
    (hBm : ∀ ℓ, ℓ < L → B_mlp ℓ ≤ B_mlp_max)
    (hV_bound : ∀ ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ B_attn ℓ)
    (hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ B_mlp ℓ)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z ℓ u' i j = z ℓ u i j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V ℓ u' j = V ℓ u j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    ‖fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) z V mlp h₀ L i‖ ≤
      ‖h₀ i‖ + B_attn_max + B_mlp_max

theorem moe_gating_hull_and_margin_gap {E d : ℕ} (hE : 1 ≤ E)
    (g g' : Fin E → ℝ) (f : Fin E → EuclideanSpace ℝ (Fin d))
    (eStar : Fin E) {B_e Δ : ℝ} (hF : ∀ e, ‖f e‖ ≤ B_e)
    (hgap : ∀ e : Fin E, e ≠ eStar → g e + Δ ≤ g eStar) :
    ‖moeOut g f‖ ≤ B_e ∧
    ‖moeOut g f - moeOut g' f‖ ≤ 2 * B_e * tvDist (smaxVec g) (smaxVec g') ∧
    1 / (1 + ((E : ℝ) - 1) * Real.exp (-Δ)) ≤ smaxVec g eStar ∧
    ‖moeOut g f - f eStar‖ ≤ 2 * B_e * (1 - smaxVec g eStar)

theorem logsmax_fullblock_moe_a26_witness :
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 1, 2, 3]
     let w : Fin 4 → ℝ := ![1 / 4, 3 / 4, 9 / 4, 11 / 4]
     |ceLoss p z - ceLoss p w| ≤ 1 / 2 ∧ -Real.log 4 ≤ logSmax z 3) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ u i j => inner ℝ (u i) (u j)
     let V : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun _ u j => (2 : ℝ) • u j
     let mlp : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun _ u => (2 : ℝ) • u
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     let h := fullBlockStack (1 / 4) (1 / 4) (1 / 4) z V mlp h₀
     let h' := fullBlockStack (1 / 4) (1 / 4) (1 / 4) z V mlp h₀'
     (∀ i : Fin 3, ‖h 4 i‖ ≤ ‖h₀ i‖ + 4) ∧ h' 4 0 = h 4 0 ∧ h' 4 1 = h 4 1) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let g : Fin 4 → ℝ := ![Real.log 3, 0, 0, 0]
     let f : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![0, 5], e ![-4, 3], e ![5, 0]]
     (1 / 2 : ℝ) ≤ smaxVec g 0 ∧ ‖moeOut g f - f 0‖ ≤ 5)

```

### `A27` — A27 (`A01 × A04 × A05 × A11 × A23 × A25 × A26` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 19, 140th Lean file milestone!): — Gemma-2 `Soft-Capped` Cross-Entropy, Tem
*File*: `TheoryLab/NNSubRiemannian/A27SoftcapCETempKLAndMHAStack.lean` (667 lines | 5 theorems, 0 lemmas, 7 defs)

```lean
theorem softcap_ce_bounds_and_lipschitz {V : ℕ} (hV : 1 ≤ V) {c δ : ℝ} (hc : 0 < c)
    (z w p : Fin V → ℝ)
    (hdiff : ∀ j : Fin V, |z j - w j| ≤ δ)
    (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1) :
    let zs : Fin V → ℝ := fun j => logitSoftcap27 c (z j)
    let ws : Fin V → ℝ := fun j => logitSoftcap27 c (w j)
    (∀ j : Fin V, |zs j| < c) ∧
    (∀ x y : ℝ, |logitSoftcap27 c x - logitSoftcap27 c y| ≤ |x - y|) ∧
    0 ≤ ceLoss p zs ∧
    ceLoss p zs ≤ Real.log (V : ℝ) + 2 * c ∧
    (∀ i : Fin V, |logSmax zs i - logSmax ws i| ≤ 2 * δ) ∧
    |ceLoss p zs - ceLoss p ws| ≤ 2 * δ

theorem temp_ce_and_entropy_kl_decomp {V : ℕ} (hV : 1 ≤ V) {β δ : ℝ} (hβ : 0 < β)
    (p z w : Fin V → ℝ)
    (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (hdiff : ∀ j : Fin V, |z j - w j| ≤ δ) :
    ceLoss p z = finEnt p + klDiv p (smaxVec z) ∧
    0 ≤ klDiv p (smaxVec z) ∧
    finEnt p ≤ ceLoss p z ∧
    (∀ c : ℝ, ceLoss p (fun j => β * (z j + c)) = ceLoss p (fun j => β * z j)) ∧
    (∀ iStar : Fin V, (∀ j : Fin V, z j ≤ z iStar) →
      -Real.log (V : ℝ) ≤ logSmax (fun j => β * z j) iStar) ∧
    |ceLoss p (fun j => β * z j) - ceLoss p (fun j => β * w j)| ≤ 2 * β * δ

theorem full_mha_mlp_stack_bound {H T d d_v L : ℕ} {ε B_v B_mlp : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : ℕ → Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (L_head : Fin H → ℝ) (hLh_nn : ∀ hd, 0 ≤ L_head hd)
    (hWO : ∀ ℓ hd u, ‖W_O ℓ hd u‖ ≤ L_head hd * ‖u‖)
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hV_bound : ∀ ℓ u hd j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u hd j‖ ≤ B_v)
    (hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ B_mlp)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → V ℓ u' hd j = V ℓ u hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let L_tot : ℝ := ∑ hd : Fin H, L_head hd
    let h := fullMHABlockStack ε α α z V W_O mlp h₀
    let h' := fullMHABlockStack ε α α z V W_O mlp h₀'
    (∀ ℓ i, ‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + α * (L_tot * B_v + B_mlp)) ∧
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot * B_v + B_mlp) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j)

theorem full_mha_mlp_concat_stack_bound {H T d d_v L : ℕ} {ε L_tot_cat B_v B_mlp : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hLcat : 0 ≤ L_tot_cat) (hBv : 0 ≤ B_v)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWO : ∀ ℓ u, ‖W_O_cat ℓ u‖ ≤ L_tot_cat * ‖u‖)
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hV_bound : ∀ ℓ u hd j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u hd j‖ ≤ B_v)
    (hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ B_mlp)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → V ℓ u' hd j = V ℓ u hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let h := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀
    let h' := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀'
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * Real.sqrt (H : ℝ) * B_v + B_mlp) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j)

theorem softcap_temp_mha_a27_witness :
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 1, 2, 100]
     let w : Fin 4 → ℝ := ![1 / 4, 3 / 4, 9 / 4, 399 / 4]
     ceLoss p (fun j => logitSoftcap27 2 (z j)) ≤ Real.log 4 + 4 ∧
     |ceLoss p (fun j => logitSoftcap27 2 (z j)) - ceLoss p (fun j => logitSoftcap27 2 (w j))| ≤ 1 / 2) ∧
    (let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let z0 : Fin 2 → ℝ := ![0, 0]
     let z1 : Fin 2 → ℝ := ![1, 0]
     finEnt p = Real.log 2 ∧
     klDiv p (smaxVec z0) = 0 ∧
     ceLoss p z0 = Real.log 2 ∧
     finEnt p < ceLoss p z1) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_O : ℕ → Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ _ => (1 / 2 : ℝ) • LinearMap.id
     let z : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ u i _ j => inner ℝ (u i) (u j)
     let V : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun _ u _ j => (2 : ℝ) • u j
     let mlp : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun _ u => (2 : ℝ) • u
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ i : Fin 3,
       ‖fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O mlp h₀ 4 i‖ ≤ ‖h₀ i‖ + 4) ∧
     (∀ j : Fin 3, j ≤ 1 →
       fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O mlp h₀' 4 j =
         fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O mlp h₀ 4 j))

```

### `A28` — A28 (`A11 × A24 × A25 × A26 × A27 × M20 × D15` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 20, 144th Lean file): — `Label-Smoothing` Cross-Entropy & Entropy Bounds, C
*File*: `TheoryLab/NNSubRiemannian/A28LabelSmoothCausalCapAndSwiGLU.lean` (361 lines | 5 theorems, 0 lemmas, 4 defs)

```lean
theorem label_smoothing_ce_and_stability {V : ℕ} (hV : 1 ≤ V) {α c δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c)
    (p z w : Fin V → ℝ)
    (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (hdiff : ∀ j : Fin V, |z j - w j| ≤ δ) :
    let ps := smoothLabel α p
    (∀ i : Fin V, 0 ≤ ps i) ∧
    (∑ i : Fin V, ps i = 1) ∧
    ceLoss ps z = (1 - α) * ceLoss p z + α * (-(∑ i : Fin V, logSmax z i) / (V : ℝ)) ∧
    ceLoss ps z = finEnt ps + klDiv ps (smaxVec z) ∧
    0 ≤ klDiv ps (smaxVec z) ∧
    |ceLoss ps z - ceLoss ps w| ≤ 2 * δ ∧
    ceLoss ps (fun j => logitSoftcap27 c (z j)) ≤ Real.log (V : ℝ) + 2 * c

theorem causal_softcap_max_weight_cap {T : ℕ} {c : ℝ} (hc : 0 < c)
    (z : Fin T → ℝ) (i j : Fin T) (hi : 1 ≤ i.val) (hj : j ≤ i) :
    let zs : Fin T → ℝ := fun k => logitSoftcap27 c (z k)
    causalSmax zs i j ≤ Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) ∧
    Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) < 1

theorem swiglu_ffn_dim_free_bound {d d_ff : ℕ}
    (W_gate W_up : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff))
    (W_down : EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {G U D : ℝ} (hG : 0 ≤ G) (_hU : 0 ≤ U) (hD : 0 ≤ D)
    (hWg : ∀ u, ‖W_gate u‖ ≤ G * ‖u‖)
    (hWu : ∀ u, ‖W_up u‖ ≤ U * ‖u‖)
    (hWd : ∀ w, ‖W_down w‖ ≤ D * ‖w‖) :
    (∀ x : ℝ, |silu28 x| ≤ |x|) ∧
    (∀ g v : EuclideanSpace ℝ (Fin d_ff), ‖swigluVec28 g v‖ ≤ ‖g‖ * ‖v‖) ∧
    (∀ u : EuclideanSpace ℝ (Fin d), ‖swigluFFN W_gate W_up W_down u‖ ≤ D * G * U * ‖u‖ ^ 2)

theorem full_mha_concat_swiglu_stack_bound {H T d d_v d_ff L : ℕ}
    {ε L_tot_cat B_v G U D : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hLcat : 0 ≤ L_tot_cat) (hBv : 0 ≤ B_v)
    (hG : 0 ≤ G) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWO : ∀ ℓ u, ‖W_O_cat ℓ u‖ ≤ L_tot_cat * ‖u‖)
    (W_gate W_up : ℕ → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff)))
    (W_down : ℕ → (EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWg : ∀ ℓ u, ‖W_gate ℓ u‖ ≤ G * ‖u‖)
    (hWu : ∀ ℓ u, ‖W_up ℓ u‖ ≤ U * ‖u‖)
    (hWd : ∀ ℓ w, ‖W_down ℓ w‖ ≤ D * ‖w‖)
    (hV_bound : ∀ ℓ u hd j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u hd j‖ ≤ B_v)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → V ℓ u' hd j = V ℓ u hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun ℓ u => swigluFFN (W_gate ℓ) (W_up ℓ) (W_down ℓ) u
    let h := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀
    let h' := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀'
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j)

theorem label_smooth_softcap_swiglu_a28_witness :
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 1, 2, 3]
     let w : Fin 4 → ℝ := ![1 / 4, 3 / 4, 9 / 4, 11 / 4]
     (∑ i : Fin 4, smoothLabel (1 / 4) p i = 1) ∧
     |ceLoss (smoothLabel (1 / 4) p) z - ceLoss (smoothLabel (1 / 4) p) w| ≤ 1 / 2) ∧
    (let z : Fin 3 → ℝ := ![0, 0, 100]
     causalSmax (fun k => logitSoftcap27 1 (z k)) 2 2 ≤ Real.exp 2 / (Real.exp 2 + 2) ∧
     Real.exp 2 / (Real.exp 2 + 2) < 1) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_O_cat : ℕ → (EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ =>
         { toFun

```

### `A29` — A29 (`A04 × A08 × A22 × A26 × A28 × M22` | Deepens `A-1`, `A-4`, `A-5` — opens Round 21, 148th Lean file): — `PaLM/OLMo` `Z-Loss` Logit-Drift Regularizer, Exact `CE` Softmax Gradie
*File*: `TheoryLab/NNSubRiemannian/A29ZLossCEGradAndGQAStack.lean` (418 lines | 4 theorems, 1 lemmas, 2 defs)

```lean
theorem palm_olmo_zloss_geometry {V : ℕ} (hV : 1 ≤ V) {α_z : ℝ} (hα : 0 < α_z)
    (z : Fin V → ℝ) :
    |lseVec z| ≤ Real.sqrt (zLoss α_z z / α_z) ∧
    (∀ c : ℝ, zLoss α_z (fun j => z j + c) = α_z * (lseVec z + c) ^ 2) ∧
    zLoss α_z (fun j => z j - lseVec z) = 0 ∧
    (∀ c : ℝ, c ≠ -lseVec z → 0 < zLoss α_z (fun j => z j + c)) ∧
    (∀ j : Fin V,
      HasDerivAt (fun t : ℝ => zLoss α_z (Function.update z j (z j + t)))
        (2 * α_z * lseVec z * smaxVec z j) 0) ∧
    ∑ j : Fin V, |2 * α_z * lseVec z * smaxVec z j| = 2 * α_z * |lseVec z|

theorem ce_softmax_grad_and_bounds {V : ℕ} (hV : 1 ≤ V)
    (p z : Fin V → ℝ) (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1) :
    (∀ j : Fin V,
      HasDerivAt (fun t : ℝ => ceLoss p (Function.update z j (z j + t)))
        (smaxVec z j - p j) 0) ∧
    (∑ j : Fin V, (smaxVec z j - p j) = 0) ∧
    (∑ j : Fin V, |smaxVec z j - p j| = 2 * tvDist (smaxVec z) p) ∧
    (2 * tvDist (smaxVec z) p ≤ 2) ∧
    (∑ j : Fin V, (smaxVec z j - p j) ^ 2 ≤ 2) ∧
    ((∀ j : Fin V, smaxVec z j - p j = 0) ↔ smaxVec z = p)

theorem gqa_concat_swiglu_stack_bound {H H_kv T d d_v d_ff L : ℕ}
    (hH : 1 ≤ H) (hdv : 1 ≤ d_v)
    (grp : Fin H → Fin H_kv)
    {ε L_tot_cat B_v G U D : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hLcat : 0 ≤ L_tot_cat) (hBv : 0 ≤ B_v)
    (hG : 0 ≤ G) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V_kv : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWO : ∀ ℓ u, ‖W_O_cat ℓ u‖ ≤ L_tot_cat * ‖u‖)
    (W_gate W_up : ℕ → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff)))
    (W_down : ℕ → (EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWg : ∀ ℓ u, ‖W_gate ℓ u‖ ≤ G * ‖u‖)
    (hWu : ∀ ℓ u, ‖W_up ℓ u‖ ≤ U * ‖u‖)
    (hWd : ∀ ℓ w, ‖W_down ℓ w‖ ≤ D * ‖w‖)
    (hV_bound : ∀ ℓ u hk j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V_kv ℓ u hk j‖ ≤ B_v)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hk : Fin H_kv, ∀ j : Fin T, j ≤ i → V_kv ℓ u' hk j = V_kv ℓ u hk j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V := gqaLift grp V_kv
    let mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun ℓ u => swigluFFN (W_gate ℓ) (W_up ℓ) (W_down ℓ) u
    let h := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀
    let h' := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀'
    (((H_kv * d_v : ℕ) : ℝ) / ((H * d_v : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j)

theorem zloss_cegrad_gqa_a29_witness :
    (let z : Fin 4 → ℝ := ![2, 2, 2, 2]
     lseVec z = 2 + Real.log 4 ∧
     zLoss (1 / 4) (fun j => z j - lseVec z) = 0 ∧
     ∑ j : Fin 4, |2 * (1 / 4 : ℝ) * lseVec z * smaxVec z j| = (2 + Real.log 4) / 2) ∧
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     ∑ j : Fin 4, |smaxVec z j - p j| = 3 / 2 ∧
     ∑ j : Fin 4, (smaxVec z j - p j) ^ 2 = 3 / 4 ∧
     2 * tvDist (smaxVec z) p ≤ 2) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O_cat : ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ =>
         { toFun

```

### `A30` — A30 (`A04 × A12 × A23 × A28 × A29` | Deepens `A-1`, `A-4`, `A-5` — **30th `A` milestone, opens Round 22, 152nd Lean file!**): — Softmax `CE` Exact Fisher–Hessian `Var_p(v)` PSD/Pop
*File*: `TheoryLab/NNSubRiemannian/A30CEFisherSWAAndGQAStack.lean` (732 lines | 4 theorems, 2 lemmas, 6 defs)

```lean
theorem ce_fisher_hessian_and_zloss_shift_curvature {V : ℕ} (hV : 1 ≤ V)
    {α_z : ℝ} (hα : 0 < α_z)
    (p_tgt z v : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1) :
    let p := smaxVec z
    let μ : ℝ := ∑ j : Fin V, p j * v j
    (∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ceLoss p_tgt (fun k => z k + s * v k))
        (∑ i : Fin V, (smaxVec (fun k => z k + t * v k) i - p_tgt i) * v i) t) ∧
    HasDerivAt
      (fun t : ℝ => ∑ i : Fin V, (smaxVec (fun k => z k + t * v k) i - p_tgt i) * v i)
      (ceFisherQuad z v) 0 ∧
    (ceFisherQuad z v = ∑ i : Fin V, p i * (v i - μ) ^ 2) ∧
    (∀ c : ℝ, ceFisherQuad z (fun _ => c) = 0) ∧
    (0 ≤ ceFisherQuad z v) ∧
    (ceFisherQuad z v ≤ (1 / 2) * ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ c : ℝ,
      HasDerivAt (fun s : ℝ => zLoss α_z (fun j => z j + s)) (2 * α_z * (lseVec z + c)) c ∧
      HasDerivAt (fun s : ℝ => 2 * α_z * (lseVec z + s)) (2 * α_z) c ∧
      0 < 2 * α_z)

theorem swa_causal_softmax_isolation_and_window {T d : ℕ} (W : ℕ) (z : Fin T → ℝ)
    (V : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    (∀ j : Fin T, (i < j ∨ j.val + W < i.val) → swaCausalSmax W z i j = 0) ∧
    ((∀ j : Fin T, 0 ≤ swaCausalSmax W z i j) ∧ ∑ j : Fin T, swaCausalSmax W z i j = 1) ∧
    (∀ c : ℝ, swaCausalSmax W (fun j => z j + c) i = swaCausalSmax W z i) ∧
    (∀ (z' : Fin T → ℝ) (V' : Fin T → EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z' j = z j) →
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → V' j = V j) →
      swaCausalSmax W z' i = swaCausalSmax W z i ∧
      swaCausalAttnOut W z' V' i = swaCausalAttnOut W z V i) ∧
    (∀ B : ℝ, (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → ‖V j‖ ≤ B) →
      ‖swaCausalAttnOut W z V i‖ ≤ B)

theorem swa_gqa_swiglu_stack_bound {H H_kv T d d_v d_ff L : ℕ} (W : ℕ)
    (hT : 1 ≤ T) (hH : 1 ≤ H) (hdv : 1 ≤ d_v)
    (grp : Fin H → Fin H_kv)
    {ε L_tot_cat B_v G U D : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hLcat : 0 ≤ L_tot_cat) (hBv : 0 ≤ B_v)
    (hG : 0 ≤ G) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V_kv : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWO : ∀ ℓ u, ‖W_O_cat ℓ u‖ ≤ L_tot_cat * ‖u‖)
    (W_gate W_up : ℕ → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff)))
    (W_down : ℕ → (EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWg : ∀ ℓ u, ‖W_gate ℓ u‖ ≤ G * ‖u‖)
    (hWu : ∀ ℓ u, ‖W_up ℓ u‖ ≤ U * ‖u‖)
    (hWd : ∀ ℓ w, ‖W_down ℓ w‖ ≤ D * ‖w‖)
    (hV_bound : ∀ ℓ u hk j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V_kv ℓ u hk j‖ ≤ B_v)
    (hz_window : ∀ ℓ u u' i,
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_window : ∀ ℓ u u' (i : Fin T),
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hk : Fin H_kv, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → V_kv ℓ u' hk j = V_kv ℓ u hk j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V := gqaLift grp V_kv
    let mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun ℓ u => swigluFFN (W_gate ℓ) (W_up ℓ) (W_down ℓ) u
    let h := swaMHACatBlockStack W ε α α z V W_O_cat mlp h₀
    let h' := swaMHACatBlockStack W ε α α z V W_O_cat mlp h₀'
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
      ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) ≤
      ((W + 1 : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j) ∧
    (∀ K i, (∀ j : Fin T, (i.val ≤ j.val + K * W ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
      h' K i = h K i)

theorem ce_fisher_swa_gqa_a30_witness :
    (let z : Fin 2 → ℝ := ![0, 0]
     let v : Fin 2 → ℝ := ![1, -1]
     ceFisherQuad z v = 1 ∧
     ceFisherQuad z v = (1 / 2) * ∑ i : Fin 2, (v i) ^ 2) ∧
    (let z : Fin 4 → ℝ := ![2, 2, 2, 2]
     ∀ c : ℝ,
       HasDerivAt (fun s : ℝ => zLoss (1 / 4) (fun j => z j + s))
         ((1 / 2) * (lseVec z + c)) c ∧
       HasDerivAt (fun s : ℝ => (1 / 2) * (lseVec z + s)) (1 / 2) c) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O_cat : ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ =>
         { toFun

```

### `A31` — A31 (`A30 × O31 × A29 × A26 × A24` | Deepens `A-1`, `A-4`, `A-5` — **opens Round 23, 156th Lean file!**): — `SWA` Attention Score-to-Output Exact Jacobian (`B_v / √2` Popoviciu Lip
*File*: `TheoryLab/NNSubRiemannian/A31SWAScoreJacobianAndTempFisher.lean` (509 lines | 3 theorems, 1 lemmas, 1 defs)

```lean
theorem swa_attn_score_jacobian_and_lipschitz {T d : ℕ} (W : ℕ) (i : Fin T)
    (z u : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d)) {B_v : ℝ}
    (hV : ∀ j ∈ swaWin W i, ‖V j‖ ≤ B_v) :
    let Win := swaWin W i
    let p : Fin T → ℝ := swaCausalSmax W z i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let y : EuclideanSpace ℝ (Fin d) := swaCausalAttnOut W z V i
    let D : EuclideanSpace ℝ (Fin d) := ∑ j ∈ Win, (p j * (u j - μ)) • V j
    (∀ t : ℝ,
      let pt := swaCausalSmax W (fun k => z k + t * u k) i
      let μt := ∑ k ∈ Win, pt k * u k
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => z k + s * u k) V i)
        (∑ j ∈ Win, (pt j * (u j - μt)) • V j) t) ∧
    (D = ∑ j ∈ Win, (p j * (u j - μ)) • (V j - y)) ∧
    ((∀ c : ℝ, u = (fun _ => c) → D = 0)) ∧
    ((∀ j ∈ Win, u j = 0) → D = 0) ∧
    (‖D‖ ≤ B_v * Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2)) ∧
    (B_v * Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2) ≤
      (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2))

theorem temp_ce_fisher_and_zloss_scaling {V : ℕ} (hV : 1 ≤ V)
    {β α_z : ℝ} (hβ : 0 < β) (hα : 0 < α_z)
    (p_tgt z v : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1) :
    let zβ : Fin V → ℝ := fun k => β * z k
    let vβ : Fin V → ℝ := fun k => β * v k
    (ceFisherQuad zβ vβ = β ^ 2 * ceFisherQuad zβ v) ∧
    (∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ceLoss p_tgt (fun k => β * (z k + s * v k)))
        (∑ i : Fin V, (smaxVec (fun k => zβ k + t * vβ k) i - p_tgt i) * vβ i) t) ∧
    HasDerivAt
      (fun t : ℝ => ∑ i : Fin V, (smaxVec (fun k => zβ k + t * vβ k) i - p_tgt i) * vβ i)
      (β ^ 2 * ceFisherQuad zβ v) 0 ∧
    (0 ≤ β ^ 2 * ceFisherQuad zβ v) ∧
    (β ^ 2 * ceFisherQuad zβ v ≤ (β ^ 2 / 2) * ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ c : ℝ,
      HasDerivAt (fun s : ℝ => zLoss α_z (fun j => β * (z j + s)))
        (2 * α_z * β * (lseVec zβ + β * c)) c ∧
      HasDerivAt (fun s : ℝ => 2 * α_z * β * (lseVec zβ + β * s))
        (2 * α_z * β ^ 2) c ∧
      0 < 2 * α_z * β ^ 2) ∧
    (ceFisherQuad zβ vβ + zLossHessQuad α_z zβ vβ =
      β ^ 2 * (ceFisherQuad zβ v + zLossHessQuad α_z zβ v)) ∧
    (0 ≤ 1 + 2 * α_z * lseVec zβ →
      0 ≤ ceFisherQuad zβ vβ + zLossHessQuad α_z zβ vβ) ∧
    (2 * α_z * |lseVec zβ| ≤ 1 →
      0 ≤ ceFisherQuad zβ vβ + zLossHessQuad α_z zβ vβ)

theorem swa_jac_temp_fisher_a31_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let Win := swaWin (T := 4) 1 2
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![999, 999], e ![1, 0], e ![-1, 0], e ![999, 999]]
     let p := swaCausalSmax 1 z 2
     let μ := ∑ j ∈ Win, p j * u j
     let D := ∑ j ∈ Win, (p j * (u j - μ)) • V j
     HasDerivAt (fun s : ℝ => swaCausalAttnOut 1 (fun k => z k + s * u k) V 2) D 0 ∧
     D = e ![1, 0] ∧
     ‖D‖ = 1 ∧
     (1 / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) = 1 ∧
     ‖D‖ = (1 / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (let z : Fin 2 → ℝ := ![0, 0]
     let v : Fin 2 → ℝ := ![1, -1]
     let z2 : Fin 2 → ℝ := fun k => (2 : ℝ) * z k
     (2 : ℝ) ^ 2 * ceFisherQuad z2 v = 4 ∧
     (2 : ℝ) ^ 2 * ceFisherQuad z2 v = ((2 : ℝ) ^ 2 / 2) * ∑ i : Fin 2, (v i) ^ 2)

```

### `A32` — A32 (`A31 × A30 × A27 × A24` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **opens Round 24, 160th Lean file milestone!**): — Soft-Capped `SWA` Score Jacobian (`sech²` Outlier Damp
*File*: `TheoryLab/NNSubRiemannian/A32SoftcapSWAJacAndRMSNormJac.lean` (539 lines | 3 theorems, 2 lemmas, 0 defs)

```lean
theorem softcap_swa_score_jacobian_and_damping {T d : ℕ} (W : ℕ) (i : Fin T)
    {c B_v κ : ℝ} (hc : 0 < c)
    (z u : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (hV : ∀ j ∈ swaWin W i, ‖V j‖ ≤ B_v)
    (hκ : ∀ j ∈ swaWin W i, 1 / Real.cosh (z j / c) ^ 2 ≤ κ) :
    let Win := swaWin W i
    let zsc : Fin T → ℝ := fun k => logitSoftcap27 c (z k)
    let psc : Fin T → ℝ := swaCausalSmax W zsc i
    let w : Fin T → ℝ := fun k => (1 / Real.cosh (z k / c) ^ 2) * u k
    let μsc : ℝ := ∑ j ∈ Win, psc j * w j
    let Dsc : EuclideanSpace ℝ (Fin d) := ∑ j ∈ Win, (psc j * (w j - μsc)) • V j
    HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => logitSoftcap27 c (z k + s * u k)) V i)
      Dsc 0 ∧
    (‖Dsc‖ ≤ (B_v / Real.sqrt 2) * κ * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (‖Dsc‖ ≤ (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ x : ℝ, 1 / Real.cosh x ^ 2 ≤ 4 * Real.exp (-2 * |x|)) ∧
    (∀ j : Fin T,
      psc j ≤ Real.exp (2 * c) / (Real.exp (2 * c) + ((Win.card : ℝ) - 1)))

theorem rmsnorm_eps_jacobian_and_contraction {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ε : ℝ} (hε : 0 < ε) (x v : E) :
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let D : E := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    HasDerivAt (fun s : ℝ => rmsNormEpsVec ε (x + s • v)) D 0 ∧
    (inner ℝ x v = 0 → D = r⁻¹ • v ∧ ‖D‖ = ‖v‖ / r) ∧
    (v = x → D = (ε / r ^ 3) • x ∧ ‖D‖ = ε * ‖x‖ / r ^ 3 ∧ (x ≠ 0 → ‖D‖ < ‖x‖ / r)) ∧
    (‖v - ((r ^ 2)⁻¹ * inner ℝ x v) • x‖ ^ 2 =
      ‖v‖ ^ 2 - ((‖x‖ ^ 2 + 2 * ε) / r ^ 4) * (inner ℝ x v) ^ 2) ∧
    (‖D‖ ≤ ‖v‖ / r) ∧
    (‖v‖ / r ≤ ‖v‖ / Real.sqrt ε)

theorem softcap_swa_rmsnorm_a32_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let Win := swaWin (T := 4) 1 2
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![999, 999], e ![1, 0], e ![-1, 0], e ![999, 999]]
     let zsc : Fin 4 → ℝ := fun k => logitSoftcap27 1 (z k)
     let psc := swaCausalSmax 1 zsc 2
     let w : Fin 4 → ℝ := fun k => (1 / Real.cosh (z k / 1) ^ 2) * u k
     let μsc := ∑ j ∈ Win, psc j * w j
     let Dsc := ∑ j ∈ Win, (psc j * (w j - μsc)) • V j
     HasDerivAt (fun s : ℝ => swaCausalAttnOut 1 (fun k => logitSoftcap27 1 (z k + s * u k)) V 2)
       Dsc 0 ∧
     Dsc = e ![1, 0] ∧
     ‖Dsc‖ = 1 ∧
     (∀ j : Fin 4, psc j ≤ Real.exp 2 / (Real.exp 2 + 1) ∧ Real.exp 2 / (Real.exp 2 + 1) < 1) ∧
     1 / Real.cosh (10 : ℝ) ^ 2 ≤ 4 * Real.exp (-20) ∧
     4 * Real.exp (-20) < (1 : ℝ) / 1000) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![1, 0]
     let v_orth : EuclideanSpace ℝ (Fin 2) := e ![0, 1]
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let D_orth := r⁻¹ • (v_orth - ((r ^ 2)⁻¹ * inner ℝ x v_orth) • x)
     let D_rad := r⁻¹ • (x - ((r ^ 2)⁻¹ * inner ℝ x x) • x)
     ‖D_orth‖ = 1 / Real.sqrt 2 ∧
     D_rad = (1 / (2 * Real.sqrt 2)) • x ∧
     ‖D_rad‖ = 1 / (2 * Real.sqrt 2) ∧
     ‖D_rad‖ < ‖D_orth‖)

```

### `A33` — A33 (`A32 × A28 × A24` | Deepens `A-1`, `A-3`, `A-4`, `A-5` — **opens Round 25, 164th Lean file!**): — `SiLU` Exact Derivative & `5/4`-Lipschitz Law, Dimension-Free `SwiGLU` Direct
*File*: `TheoryLab/NNSubRiemannian/A33SiLUDerivSwiGLUJacAndPreNorm.lean` (409 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem silu_deriv_and_lipschitz :
    (∀ x : ℝ, HasDerivAt silu28 (siluDeriv33 x) x) ∧
    (∀ x : ℝ, |x * sigmoid33 x * (1 - sigmoid33 x)| ≤ 1 / 4) ∧
    (∀ x : ℝ, -(1 / 4 : ℝ) ≤ siluDeriv33 x ∧ siluDeriv33 x ≤ 5 / 4) ∧
    (∀ x : ℝ, |siluDeriv33 x| ≤ 5 / 4) ∧
    (∀ x y : ℝ, |silu28 x - silu28 y| ≤ (5 / 4) * |x - y|)

theorem swiglu_ffn_directional_jacobian {d d_ff : ℕ}
    (W_gate W_up : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff))
    (W_down : EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {G U D : ℝ} (hG : 0 ≤ G) (_hU : 0 ≤ U) (hD : 0 ≤ D)
    (hWg : ∀ x, ‖W_gate x‖ ≤ G * ‖x‖)
    (hWu : ∀ x, ‖W_up x‖ ≤ U * ‖x‖)
    (hWd : ∀ w, ‖W_down w‖ ≤ D * ‖w‖)
    (u v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let g := W_gate u
    let dg := W_gate v
    let p := W_up u
    let dp := W_up v
    let dmid : EuclideanSpace ℝ (Fin d_ff) :=
      e (fun k => siluDeriv33 (g k) * dg k * p k + silu28 (g k) * dp k)
    let Dffn : EuclideanSpace ℝ (Fin d) := W_down dmid
    HasDerivAt (fun s : ℝ => swigluFFN W_gate W_up W_down (u + s • v)) Dffn 0 ∧
    ‖Dffn‖ ≤ (9 / 4) * D * G * U * ‖u‖ * ‖v‖

theorem prenorm_residual_jacobian_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (D_F : E) {ε α L_F : ℝ} {L : ℕ}
    (hε : 0 < ε) (hLF : 0 ≤ L_F) (hL : 1 ≤ L) (x v : E)
    (hF_deriv : HasDerivAt (fun s : ℝ => F (rmsNormEpsVec ε (x + s • v))) D_F 0)
    (hF_bound : ‖D_F‖ ≤ L_F * ‖(Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ •
      (v - ((Real.sqrt (‖x‖ ^ 2 + ε) ^ 2)⁻¹ * inner ℝ x v) • x)‖) :
    HasDerivAt (fun s : ℝ => (x + s • v) + α • F (rmsNormEpsVec ε (x + s • v)))
      (v + α • D_F) 0 ∧
    (‖v + α • D_F‖ ≤ (1 + |α| * L_F / Real.sqrt ε) * ‖v‖) ∧
    ((1 + L_F / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (L_F / Real.sqrt ε))

theorem silu_swiglu_prenorm_a33_witness :
    (siluDeriv33 0 = 1 / 2 ∧ ∀ x y : ℝ, |silu28 x - silu28 y| ≤ (5 / 4) * |x - y|) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
     let W_gu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
       { toFun

```

### `A34` — A34 (`A01 × A05 × A24 × A31 × A32` | Deepens `A-1`, `A-2`, `A-3`, `A-5` — **opens Round 26, 168th Lean file!**): — `QK-Norm` Attention Score Jacobian & Radial Damping, `RoPE` `SO(2
*File*: `TheoryLab/NNSubRiemannian/A34QKNormRoPEJacAndSWA.lean` (614 lines | 4 theorems, 0 lemmas, 3 defs)

```lean
theorem qknorm_logit_exact_jacobian_and_damping {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (q k u v : E) :
    let rq : ℝ := Real.sqrt (‖q‖ ^ 2 + ε)
    let rk : ℝ := Real.sqrt (‖k‖ ^ 2 + ε)
    let qhat : E := rmsNormEpsVec ε q
    let khat : E := rmsNormEpsVec ε k
    let Dq : E := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
    let Dk : E := rk⁻¹ • (v - ((rk ^ 2)⁻¹ * inner ℝ k v) • k)
    let dz : ℝ := (inner ℝ Dq khat + inner ℝ qhat Dk) / s
    HasDerivAt (fun t : ℝ =>
      inner ℝ (rmsNormEpsVec ε (q + t • u)) (rmsNormEpsVec ε (k + t • v)) / s) dz 0 ∧
    |dz| ≤ (‖u‖ / rq + ‖v‖ / rk) / s ∧
    |dz| ≤ (‖u‖ + ‖v‖) / (s * Real.sqrt ε) ∧
    (u = q → v = 0 → |dz| ≤ (ε * ‖q‖ / rq ^ 3) / s) ∧
    (u = 0 → v = k → |dz| ≤ (ε * ‖k‖ / rk ^ 3) / s)

theorem rope_angular_deriv_and_shift_sensitivity {F : ℕ}
    (ω : Fin F → ℝ) {ω_max : ℝ} (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max) :
    (∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2), ‖ropeF ω Δ q‖ = ‖q‖) ∧
    (∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      HasDerivAt (fun t : ℝ => ropeF ω t q) (ropeGenF ω Δ q) Δ) ∧
    (∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      inner ℝ (ropeF ω Δ q) (ropeGenF ω Δ q) = 0) ∧
    (∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      ‖ropeGenF ω Δ q‖ ≤ ω_max * ‖q‖) ∧
    (∀ Δ Δ' : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      ‖ropeF ω Δ q - ropeF ω Δ' q‖ ≤ ω_max * |Δ - Δ'| * ‖q‖) ∧
    (∀ Δ Δ' : ℝ, ∀ q k : EuclideanSpace ℝ (Fin F × Fin 2),
      |inner ℝ (ropeF ω Δ q) k - inner ℝ (ropeF ω Δ' q) k| ≤
        ω_max * |Δ - Δ'| * ‖q‖ * ‖k‖)

theorem qknorm_rope_swa_output_jacobian_bound {T F d_v : ℕ} (W : ℕ) (i : Fin T)
    (ω : Fin F → ℝ) {ω_max ε s B_v : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (pos : Fin T → ℝ)
    (q u : EuclideanSpace ℝ (Fin F × Fin 2))
    (k v : Fin T → EuclideanSpace ℝ (Fin F × Fin 2))
    (V : Fin T → EuclideanSpace ℝ (Fin d_v))
    (hV : ∀ j ∈ swaWin W i, ‖V j‖ ≤ B_v) :
    let Win := swaWin W i
    let rq : ℝ := Real.sqrt (‖q‖ ^ 2 + ε)
    let rk : Fin T → ℝ := fun j => Real.sqrt (‖k j‖ ^ 2 + ε)
    let Dq : EuclideanSpace ℝ (Fin F × Fin 2) := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
    let Dk : Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
    let zt : ℝ → Fin T → ℝ := fun t j =>
      inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q + t • u)))
        (rmsNormEpsVec ε (k j + t • v j)) / s
    let dz : Fin T → ℝ := fun j =>
      (inner ℝ (ropeF ω (pos i - pos j) Dq) (rmsNormEpsVec ε (k j)) +
        inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε q)) (Dk j)) / s
    let p : Fin T → ℝ := swaCausalSmax W (zt 0) i
    let μ : ℝ := ∑ j ∈ Win, p j * dz j
    let Dout : EuclideanSpace ℝ (Fin d_v) := ∑ j ∈ Win, (p j * (dz j - μ)) • V j
    HasDerivAt (fun t : ℝ => swaCausalAttnOut W (zt t) V i) Dout 0 ∧
    (‖Dout‖ ≤ (B_v / (s * Real.sqrt 2)) *
      Real.sqrt (∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2)) ∧
    (‖Dout‖ ≤ (B_v / (s * Real.sqrt (2 * ε))) *
      Real.sqrt (∑ j ∈ Win, (‖u‖ + ‖v j‖) ^ 2)) ∧
    (∀ Δ Δ' : ℝ, ∀ j : Fin T,
      |inner ℝ (ropeF ω Δ (rmsNormEpsVec ε q)) (rmsNormEpsVec ε (k j)) / s -
        inner ℝ (ropeF ω Δ' (rmsNormEpsVec ε q)) (rmsNormEpsVec ε (k j)) / s| ≤
        ω_max * |Δ - Δ'| / s)

theorem qknorm_rope_swa_a34_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
     let k : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
     let rq := Real.sqrt (‖q‖ ^ 2 + 1)
     let rk := Real.sqrt (‖k‖ ^ 2 + 1)
     let Dq_o := rq⁻¹ • (k - ((rq ^ 2)⁻¹ * inner ℝ q k) • q)
     let Dq_r := rq⁻¹ • (q - ((rq ^ 2)⁻¹ * inner ℝ q q) • q)
     |(inner ℝ Dq_o (rmsNormEpsVec 1 k) + inner ℝ (rmsNormEpsVec 1 q) (0 : EuclideanSpace ℝ (Fin 2))) /
       Real.sqrt 2| ≤ 1 / 2 ∧
     |(inner ℝ Dq_r (rmsNormEpsVec 1 k) + inner ℝ (rmsNormEpsVec 1 q) (0 : EuclideanSpace ℝ (Fin 2))) /
       Real.sqrt 2| ≤ 1 / 4) ∧
    (let e22 := (WithLp.equiv 2 (Fin 2 × Fin 2 → ℝ)).symm
     let ω : Fin 2 → ℝ := ![1, 1 / 4]
     let q : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
       e22 fun p => if p = (0, 0) ∨ p = (1, 1) then 1 else 0
     ∀ Δ Δ' : ℝ,
       ‖ropeF ω Δ q‖ = ‖q‖ ∧
       inner ℝ (ropeF ω Δ q) (ropeGenF ω Δ q) = 0 ∧
       ‖ropeGenF ω Δ q‖ ≤ ‖q‖ ∧
       ‖ropeF ω Δ q - ropeF ω Δ' q‖ ≤ |Δ - Δ'| * ‖q‖) ∧
    (let e12 := (WithLp.equiv 2 (Fin 1 × Fin 2 → ℝ)).symm
     let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let ω : Fin 1 → ℝ := ![1]
     let q : EuclideanSpace ℝ (Fin 1 × Fin 2) := e12 fun p => if p.2 = 0 then 1 else 0
     let u : EuclideanSpace ℝ (Fin 1 × Fin 2) := e12 fun p => if p.2 = 1 then 1 else 0
     let k : Fin 4 → EuclideanSpace ℝ (Fin 1 × Fin 2) := fun _ => u
     let v : Fin 4 → EuclideanSpace ℝ (Fin 1 × Fin 2) := fun _ => q
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![0, 0], e2 ![1, 0], e2 ![0, 1], e2 ![0, 0]]
     let pos : Fin 4 → ℝ := ![0, 1, 2, 3]
     let Win := swaWin (T := 4) 1 2
     let rq := Real.sqrt (‖q‖ ^ 2 + 1)
     let rk : Fin 4 → ℝ := fun j => Real.sqrt (‖k j‖ ^ 2 + 1)
     let Dq := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
     let Dk : Fin 4 → EuclideanSpace ℝ (Fin 1 × Fin 2) :=
       fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
     let z0 : Fin 4 → ℝ := fun j =>
       inner ℝ (ropeF ω (pos 2 - pos j) (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k j)) / Real.sqrt 2
     let dz : Fin 4 → ℝ := fun j =>
       (inner ℝ (ropeF ω (pos 2 - pos j) Dq) (rmsNormEpsVec 1 (k j)) +
         inner ℝ (ropeF ω (pos 2 - pos j) (rmsNormEpsVec 1 q)) (Dk j)) / Real.sqrt 2
     let p := swaCausalSmax 1 z0 2
     let μ := ∑ j ∈ Win, p j * dz j
     ‖∑ j ∈ Win, (p j * (dz j - μ)) • V j‖ ≤ 1 ∧
     ∀ Δ Δ' : ℝ,
       |inner ℝ (ropeF ω Δ (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k 1)) / Real.sqrt 2 -
         inner ℝ (ropeF ω Δ' (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k 1)) / Real.sqrt 2| ≤
         |Δ - Δ'| / Real.sqrt 2)

```

### `A35` — A35 (`A12 × A14 × A15 × A31 × A32 × A33` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **opens Round 27, 172nd Lean file!**): — `LayerNorm-ε` vs `RMSNorm-ε` Shift-Annihilation Dich
*File*: `TheoryLab/NNSubRiemannian/A35LayerNormQuickGELUAndALiBi.lean` (383 lines | 4 theorems, 0 lemmas, 6 defs)

```lean
theorem layernorm_eps_jacobian_and_shift_annihilation {d : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let xc := meanCenter35 x
    let vc := meanCenter35 v
    let rc := Real.sqrt (‖xc‖ ^ 2 + ε)
    let Dln := rc⁻¹ • (vc - ((rc ^ 2)⁻¹ * inner ℝ xc vc) • xc)
    let Drms0 := (Real.sqrt (‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ε))⁻¹ •
      (onesVec35 d - ((Real.sqrt (‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ε) ^ 2)⁻¹ *
        inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (onesVec35 d)) • (0 : EuclideanSpace ℝ (Fin d)))
    inner ℝ xc (onesVec35 d) = 0 ∧
    meanCenter35 xc = xc ∧
    ‖xc‖ ≤ ‖x‖ ∧
    HasDerivAt (fun t : ℝ => layerNormEps35 ε (x + t • v)) Dln 0 ∧
    (∀ c : ℝ, v = c • onesVec35 d → Dln = 0) ∧
    ‖Dln‖ ≤ ‖v‖ / rc ∧
    ‖Dln‖ ≤ ‖v‖ / Real.sqrt ε ∧
    ‖Drms0‖ = Real.sqrt (d : ℝ) / Real.sqrt ε

theorem quickgelu_deriv_lipschitz_and_relu_gap {β : ℝ} (hβ : 0 < β) :
    (∀ x : ℝ, HasDerivAt (quickGelu35 β) (siluDeriv33 (β * x)) x) ∧
    (∀ x : ℝ, |siluDeriv33 (β * x)| ≤ 5 / 4) ∧
    (∀ x y : ℝ, |quickGelu35 β x - quickGelu35 β y| ≤ (5 / 4) * |x - y|) ∧
    (∀ x : ℝ, |quickGelu35 β x - max x 0| ≤ 1 / β)

theorem alibi_slope_swa_output_jacobian {T d_v : ℕ} (W : ℕ) (i : Fin T)
    (pos z₀ : Fin T → ℝ) (m δ_m B_v : ℝ)
    (V : Fin T → EuclideanSpace ℝ (Fin d_v))
    (hpos : ∀ j ∈ swaWin W i, 0 ≤ pos i - pos j ∧ pos i - pos j ≤ (W : ℝ))
    (hV : ∀ j ∈ swaWin W i, ‖V j‖ ≤ B_v) :
    let Win := swaWin W i
    let z_m : Fin T → ℝ := fun j => z₀ j - m * (pos i - pos j)
    let u : Fin T → ℝ := fun j => -(δ_m * (pos i - pos j))
    let p : Fin T → ℝ := swaCausalSmax W z_m i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let Dout : EuclideanSpace ℝ (Fin d_v) := ∑ j ∈ Win, (p j * (u j - μ)) • V j
    HasDerivAt (fun τ : ℝ =>
      swaCausalAttnOut W (fun j => z₀ j - (m + τ * δ_m) * (pos i - pos j)) V i) Dout 0 ∧
    ‖Dout‖ ≤ (B_v * (W : ℝ) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) * |δ_m|

theorem layernorm_quickgelu_alibi_a35_witness :
    (let x : EuclideanSpace ℝ (Fin 3) := 0
     let v : EuclideanSpace ℝ (Fin 3) := onesVec35 3
     let rc := Real.sqrt (‖meanCenter35 x‖ ^ 2 + 1)
     let Dln := rc⁻¹ • (meanCenter35 v - ((rc ^ 2)⁻¹ * inner ℝ (meanCenter35 x) (meanCenter35 v)) • meanCenter35 x)
     let r0 := Real.sqrt (‖x‖ ^ 2 + 1)
     let Drms := r0⁻¹ • (v - ((r0 ^ 2)⁻¹ * inner ℝ x v) • x)
     Dln = 0 ∧ ‖Drms‖ = Real.sqrt 3) ∧
    ((∀ x y : ℝ, |quickGelu35 (17 / 10) x - quickGelu35 (17 / 10) y| ≤ (5 / 4) * |x - y|) ∧
     (∀ x : ℝ, |quickGelu35 (17 / 10) x - max x 0| ≤ 10 / 17)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let pos : Fin 4 → ℝ := ![0, 1, 2, 3]
     let z₀ : Fin 4 → ℝ := ![0, 0, 0, 0]
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![0, 0], e2 ![1, 0], e2 ![0, 1], e2 ![0, 0]]
     let Win := swaWin (T := 4) 1 2
     let z_m : Fin 4 → ℝ := fun j => z₀ j - (1 / 2) * (pos 2 - pos j)
     let u : Fin 4 → ℝ := fun j => -((1 : ℝ) * (pos 2 - pos j))
     let p := swaCausalSmax 1 z_m 2
     let μ := ∑ j ∈ Win, p j * u j
     ‖∑ j ∈ Win, (p j * (u j - μ)) • V j‖ ≤ 1)

```

### `A36` — A36 (`A-7` | Level-2 Frontier: Generative Flow Matching & Rectified Flow Geometry): — Conditional Flow Matching Unbiasedness, Benamou-Brenier Straight-Line Optimality, — 1-Step Rec
*File*: `TheoryLab/NNSubRiemannian/A36FlowMatchingAndRectifiedFlow.lean` (651 lines | 5 theorems, 3 lemmas, 5 defs)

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

### `A37` — A37 (`A-6` | Level-2 Frontier): Permutation-Invariant Attention vs. Recurrent State-Tracking Separation
*File*: `TheoryLab/NNSubRiemannian/A37AttentionVsRNNStateTracking.lean` (502 lines | 4 theorems, 0 lemmas, 9 defs)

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

### `A38` — A38 (`A-8` | Level-2 Frontier: Equivariant, Geometric, Graph & Multimodal Architectures): — DeepSets `S_n` Equivariance Characterization, Reynolds Group Averaging, GNN Oversmoothin
*File*: `TheoryLab/NNSubRiemannian/A38EquivariantGNNAndWL.lean` (512 lines | 6 theorems, 0 lemmas, 6 defs)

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

### `A39` — A39 (`A-9` | Level-2 Frontier: Test-Time Compute, Looped / Universal Transformers & Adaptive Depth): — DEQ Fixed-Point Implicit Differentiation & `O(1)`-Memory Neumann Backward, — 
*File*: `TheoryLab/NNSubRiemannian/A39LoopedDEQAndCoTScratchpad.lean` (1107 lines | 5 theorems, 1 lemmas, 15 defs)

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

### `A40` — A40 (`A-7` | Level-2 Deepening toward `SOLID`: Generative Models & Continuous-Time Flows): — Exact Tweedie Formula, Hyvärinen Score-Matching Equivalence, Probability-Flow ODE Conti
*File*: `TheoryLab/NNSubRiemannian/A40ScoreMatchingTweedieAndPFODE.lean` (615 lines | 4 theorems, 0 lemmas, 14 defs)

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

## === Pillar `O` (41 modules) ===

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

### `O25` — O25 (`O02 × O15 × O18 × O20 × O23 × O24 × A24 × M23` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — `Attention` Robustness Under `KL-Prox` Score Noise, Multi-Step `Muon` Spectral-
*File*: `TheoryLab/NNSubRiemannian/O25AttnKLProxMuonEnvAndRMSLeak.lean` (251 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem attn_klprox_score_robustness {T d : ℕ} (hT : 1 ≤ T)
    (q g g' : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d)) (η δ B : ℝ)
    (hq : ∀ j, 0 < q j) (hη : 0 < η) (hdiff : ∀ j, |g j - g' j| ≤ δ)
    (hV : ∀ j, ‖V j‖ ≤ B) :
    ‖(∑ j : Fin T, klProxDist q g η j • V j) - (∑ j : Fin T, klProxDist q g' η j • V j)‖ ≤
      2 * B * Real.sqrt (η * δ)

theorem muon_multistep_spectral_envelope {m n : Type*} [Fintype m] [Fintype n]
    (W U : ℕ → Matrix m n ℝ) {η lam R₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t) :
    (∀ t : ℕ, SpecLe (W t) ((1 - η * lam) ^ t * R₀ + (1 - (1 - η * lam) ^ t) / lam)) ∧
    (R₀ ≤ 1 / lam → ∀ t : ℕ, SpecLe (W t) (1 / lam))

theorem rmsnorm_eps_leakage_monotone_decay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    (∀ x : E, 0 < ε / (‖x‖ ^ 2 + ε) ∧ (x ≠ 0 → ε / (‖x‖ ^ 2 + ε) < 1)) ∧
    (∀ x y : E, ‖x‖ ≤ ‖y‖ → ε / (‖y‖ ^ 2 + ε) ≤ ε / (‖x‖ ^ 2 + ε)) ∧
    (∀ x y : E, ‖x‖ < ‖y‖ → ε / (‖y‖ ^ 2 + ε) < ε / (‖x‖ ^ 2 + ε)) ∧
    (∀ x : E, HasDerivAt (fun t : ℝ => rmsNormEpsVec ε ((1 + t) • x))
      ((ε / (‖x‖ ^ 2 + ε)) • rmsNormEpsVec ε x) 0)

theorem attn_muon_rmsnorm_o25_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![-4, 3]]
     ‖(∑ j : Fin 2, klProxDist q ![0, 0] (1 / 8) j • V j) -
       (∑ j : Fin 2, klProxDist q ![0, 2] (1 / 8) j • V j)‖ ≤ 5) ∧
    (let env : ℕ → ℝ := fun t => (1 - (1 / 2 : ℝ) * (1 / 2)) ^ t * 4 +
       (1 - (1 - (1 / 2 : ℝ) * (1 / 2)) ^ t) / (1 / 2)
     env 0 = 4 ∧ env 1 = 7 / 2 ∧ env 2 = 25 / 8 ∧ env 2 < env 1 ∧ env 1 < env 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     let y : EuclideanSpace ℝ (Fin 2) := e ![6, 8]
     (1 / 4 : ℝ) / (‖x‖ ^ 2 + 1 / 4) = 1 / 101 ∧
     (1 / 4 : ℝ) / (‖y‖ ^ 2 + 1 / 4) = 1 / 401 ∧
     (1 / 4 : ℝ) / (‖y‖ ^ 2 + 1 / 4) < (1 / 4 : ℝ) / (‖x‖ ^ 2 + 1 / 4))

```

### `O26` — O26 (`O02 × O20 × O25 × A24 × A25 × M23 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — `Multi-Head` `KL-Prox` Score-Noise Robustness, `Muon`-Trained `Pre-Norm` Causal Stack
*File*: `TheoryLab/NNSubRiemannian/O26MHAKLProxMuonStackAndRoPE.lean` (426 lines | 4 theorems, 1 lemmas, 1 defs)

```lean
theorem mha_klprox_score_robustness {H T d_v d_o : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T)
    (q g g' : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o)))
    (L η δ : Fin H → ℝ) (B : ℝ)
    (hq : ∀ h j, 0 < q h j)
    (hη : ∀ h, 0 < η h)
    (hL_nn : ∀ h, 0 ≤ L h)
    (hWO : ∀ h u, ‖W_O h u‖ ≤ L h * ‖u‖)
    (hV : ∀ h j, ‖V h j‖ ≤ B)
    (hdiff : ∀ h j, |g h j - g' h j| ≤ δ h) :
    ‖(∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) (η h) j • V h j)) -
      (∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) (η h) j • V h j))‖ ≤
      2 * B * ∑ h : Fin H, L h * Real.sqrt (η h * δ h) ∧
    (∀ η₀ δ₀ : ℝ, 0 < η₀ → (∀ h, η h = η₀) → (∀ h, δ h = δ₀) →
      ‖(∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) (η h) j • V h j)) -
        (∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) (η h) j • V h j))‖ ≤
        2 * B * (∑ h : Fin H, L h) * Real.sqrt (η₀ * δ₀))

theorem muon_prenorm_causal_stack_bound {T d L : ℕ} {ε η lam R₀ : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (W_V U : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hW0 : ∀ ℓ, SpecLe (W_V ℓ 0) R₀) (hR₀ : R₀ ≤ 1 / lam)
    (hU : ∀ ℓ t, SpecLe (U ℓ t) 1)
    (hstep : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η * lam) • W_V ℓ t + η • U ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let h := fun t => prenormCausalStack ε (1 / (L : ℝ)) (z t) (V_step t) h₀
    let h' := fun t => prenormCausalStack ε (1 / (L : ℝ)) (z t) (V_step t) h₀'
    (∀ t ℓ, SpecLe (W_V ℓ t) (1 / lam)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + 1 / lam) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem rope_qk_perturbation_and_klprox_stability {T d : ℕ} (hT : 1 ≤ T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R_pos : ℤ → (E ≃ₗᵢ[ℝ] E))
    (hadd : ∀ a b : ℤ, ∀ x : E, R_pos a (R_pos b x) = R_pos (a + b) x)
    (hzero : ∀ x : E, R_pos 0 x = x)
    (q_pr : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (pos : Fin T → ℤ) (q q' : E) (k k' : Fin T → E)
    (s η δ B : ℝ)
    (hq_pr : ∀ j, 0 < q_pr j) (hη : 0 < η) (hV : ∀ j, ‖V j‖ ≤ B)
    (hδ : ∀ j, |s| * (‖q - q'‖ * ‖k j‖ + ‖q'‖ * ‖k j - k' j‖) ≤ δ) :
    (∀ p r : ℤ, ∀ u u' v v' : E,
      |inner ℝ (R_pos p u) (R_pos r v) - inner ℝ (R_pos p u') (R_pos r v')| ≤
        ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖) ∧
    (∀ Δ : ℤ,
      let g : Fin T → ℝ := fun j => s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q) (R_pos (pos j + Δ) (k j))
      let g' : Fin T → ℝ := fun j => s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q') (R_pos (pos j + Δ) (k' j))
      ‖(∑ j : Fin T, klProxDist q_pr g η j • V j) - (∑ j : Fin T, klProxDist q_pr g' η j • V j)‖ ≤
        2 * B * Real.sqrt (η * δ))

theorem mha_muon_rope_o26_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → Fin 2 → ℝ := fun _ => ![1 / 2, 1 / 2]
     let g : Fin 2 → Fin 2 → ℝ := fun _ => ![0, 0]
     let g' : Fin 2 → Fin 2 → ℝ := fun _ => ![0, 2]
     let V : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![![e ![3, 4], e ![-4, 3]], ![e ![0, 5], e ![5, 0]]]
     let W_O : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ => (1 / 2 : ℝ) • LinearMap.id
     ‖(∑ h : Fin 2, W_O h (∑ j : Fin 2, klProxDist (q h) (g h) (1 / 8) j • V h j)) -
       (∑ h : Fin 2, W_O h (∑ j : Fin 2, klProxDist (q h) (g' h) (1 / 8) j • V h j))‖ ≤ 5) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let U : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖prenormCausalStack (1 / 4) (1 / 4) (z t) (V_step t) h₀ 4 i‖ ≤ ‖h₀ i‖ + 2) ∧
     (∀ t : ℕ,
       prenormCausalStack (1 / 4) (1 / 4) (z t) (V_step t) h₀' 4 0 =
         prenormCausalStack (1 / 4) (1 / 4) (z t) (V_step t) h₀ 4 0)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : EuclideanSpace ℝ (Fin 2) := e ![1, 2]
     let k : EuclideanSpace ℝ (Fin 2) := e ![3, -1]
     inner ℝ (rot90Group 1000000 q) (rot90Group 999997 k) =
       inner ℝ (rot90Group 3 q) (rot90Group 0 k))

```

### `O27` — O27 (`O20 × O25 × O26 × A26 × M23 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — 137th Lean file): — `MoE` `KL-Prox` Router Robustness, `Muon`-Trained Full `Attn + MLP` Stack
*File*: `TheoryLab/NNSubRiemannian/O27MoEKLProxMuonFullStackAndCE.lean` (335 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem moe_klprox_router_robustness {E d : ℕ} (hE : 1 ≤ E)
    (q g g' : Fin E → ℝ) (f : Fin E → EuclideanSpace ℝ (Fin d))
    (eStar : Fin E) {η δ B_e Δ : ℝ}
    (hq : ∀ e, 0 < q e) (hη : 0 < η) (hdiff : ∀ e, |g e - g' e| ≤ δ)
    (hF : ∀ e, ‖f e‖ ≤ B_e)
    (hgap : ∀ e : Fin E, e ≠ eStar →
      (Real.log (q e) - η * g e) + Δ ≤ Real.log (q eStar) - η * g eStar) :
    ‖(∑ e : Fin E, klProxDist q g η e • f e) -
      (∑ e : Fin E, klProxDist q g' η e • f e)‖ ≤ 2 * B_e * Real.sqrt (η * δ) ∧
    1 / (1 + ((E : ℝ) - 1) * Real.exp (-Δ)) ≤ klProxDist q g η eStar ∧
    ‖(∑ e : Fin E, klProxDist q g η e • f e) - f eStar‖ ≤
      2 * B_e * (1 - klProxDist q g η eStar)

theorem muon_full_transformer_stack_bound {T d L : ℕ}
    {ε η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ, SpecLe (W_V ℓ 0) R_a) (hRa : R_a ≤ 1 / lam_a)
    (hUV : ∀ ℓ t, SpecLe (U_V ℓ t) 1)
    (hstepV : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η_a * lam_a) • W_V ℓ t + η_a • U_V ℓ t)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : R_m ≤ 1 / lam_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    let h := fun t => fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀
    let h' := fun t => fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀'
    (∀ t ℓ, SpecLe (W_V ℓ t) (1 / lam_a) ∧ SpecLe (W_M ℓ t) (1 / lam_m)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + 1 / lam_a + 1 / lam_m) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem ce_loss_muon_logit_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    (∀ t : ℕ, SpecLe (W_lm t) (1 / lam)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j - z' t j| ≤ ε_h / lam) ∧
    (∀ t : ℕ, |ceLoss p (z t) - ceLoss p (z' t)| ≤ 2 * ε_h / lam)

theorem moe_muon_ce_o27_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
     let g : Fin 4 → ℝ := ![0, 0, 0, 0]
     let g' : Fin 4 → ℝ := ![0, 2, 0, 2]
     let f : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![0, 5], e ![-4, 3], e ![5, 0]]
     ‖(∑ j : Fin 4, klProxDist q g (1 / 8) j • f j) -
       (∑ j : Fin 4, klProxDist q g' (1 / 8) j • f j)‖ ≤ 5) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 6) ∧
     (∀ t : ℕ,
       fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (mlp_step t) h₀' 4 0 =
         fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (mlp_step t) h₀ 4 0)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
       fun _ => Matrix.of fun i j => if i.val = j.val then (2 : ℝ) else 0
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1, 1]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![1, 5 / 4]
     ∀ t : ℕ,
       |ceLoss p ((W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)) -
         ceLoss p ((W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h'))| ≤ 1)

```

### `O28` — O28 (`O25 × O26 × O27 × A27 × D15 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — 141st Lean file): — `Muon` Soft-Capped & Temperature-Scaled `CE` LM-Head Stability, `KL` Gap 
*File*: `TheoryLab/NNSubRiemannian/O28MuonSoftcapTempKLAndMHAStack.lean` (323 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_softcap_and_temp_ce_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h c β : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hc : 0 < c) (hβ : 0 < β)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    (∀ t : ℕ, SpecLe (W_lm t) (1 / lam)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j - z' t j| ≤ ε_h / lam) ∧
    (∀ t : ℕ, ceLoss p (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c) ∧
    (∀ t : ℕ, |ceLoss p (fun j => logitSoftcap27 c (z t j)) -
      ceLoss p (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h / lam) ∧
    (∀ t : ℕ, |ceLoss p (fun j => β * z t j) -
      ceLoss p (fun j => β * z' t j)| ≤ 2 * β * ε_h / lam)

theorem muon_kl_div_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h β : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hβ : 0 < β)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    (∀ t : ℕ, 0 ≤ klDiv p (smaxVec (fun j => β * z t j))) ∧
    (∀ t : ℕ, |klDiv p (smaxVec (fun j => β * z t j)) -
      klDiv p (smaxVec (fun j => β * z' t j))| ≤ 2 * β * ε_h / lam)

theorem muon_full_mha_mlp_stack_bound {H T d L : ℕ}
    {ε η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_a) (hRa : R_a ≤ 1 / lam_a)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_a * lam_a) • W_V ℓ hd t + η_a • U_V ℓ hd t)
    (W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : R_m ≤ 1 / lam_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (W_O : ℕ → Fin H → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (L_head : Fin H → ℝ) (hLh_nn : ∀ hd, 0 ≤ L_head hd)
    (hWO : ∀ ℓ hd u, ‖W_O ℓ hd u‖ ≤ L_head hd * ‖u‖)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let L_tot : ℝ := ∑ hd : Fin H, L_head hd
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    let h := fun t => fullMHABlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) W_O (mlp_step t) h₀
    let h' := fun t => fullMHABlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) W_O (mlp_step t) h₀'
    (∀ t ℓ hd, SpecLe (W_V ℓ hd t) (1 / lam_a)) ∧
    (∀ t ℓ, SpecLe (W_M ℓ t) (1 / lam_m)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + L_tot / lam_a + 1 / lam_m) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem muon_softcap_kl_mha_o28_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 2 else 0
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     (∀ t : ℕ, ceLoss p (fun j => logitSoftcap27 2 (z t j)) ≤ Real.log 4 + 4) ∧
     (∀ t : ℕ, |ceLoss p (fun j => logitSoftcap27 2 (z t j)) -
       ceLoss p (fun j => logitSoftcap27 2 (z' t j))| ≤ 1) ∧
     (∀ t : ℕ, |klDiv p (smaxVec (fun j => 3 * z t j)) -
       klDiv p (smaxVec (fun j => 3 * z' t j))| ≤ 3)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ _ => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ => (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_O : ℕ → Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ _ => (1 / 2 : ℝ) • LinearMap.id
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) W_O (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 6) ∧
     (∀ t : ℕ,
       fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) W_O (mlp_step t) h₀' 4 0 =
         fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) W_O (mlp_step t) h₀ 4 0))

```

### `O29` — O29 (`O25 × O27 × O28 × A28 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — 145th Lean file): — `Muon`-Trained `Label-Smoothing` `CE`/`KL` Stability, `SwiGLU` Triple-Spectral-
*File*: `TheoryLab/NNSubRiemannian/O29MuonLabelSmoothSwiGLUAndConcat.lean` (450 lines | 4 theorems, 1 lemmas, 1 defs)

```lean
theorem muon_label_smoothing_ce_kl_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h α c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let ps := smoothLabel α p
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    (∀ t : ℕ, SpecLe (W_lm t) (1 / lam)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j - z' t j| ≤ ε_h / lam) ∧
    (∀ t : ℕ, |ceLoss ps (z t) - ceLoss ps (z' t)| ≤ 2 * ε_h / lam) ∧
    (∀ t : ℕ, 0 ≤ klDiv ps (smaxVec (z t))) ∧
    (∀ t : ℕ, |klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t))| ≤ 2 * ε_h / lam) ∧
    (∀ t : ℕ, ceLoss ps (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c) ∧
    (∀ t : ℕ, |ceLoss ps (fun j => logitSoftcap27 c (z t j)) -
      ceLoss ps (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h / lam)

theorem muon_swiglu_triple_ball_bound {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g) (hRg : R_g ≤ 1 / lam_g) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u) (hRu : R_u ≤ 1 / lam_u) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d) (hRd : R_d ≤ 1 / lam_d) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t) :
    (∀ t : ℕ, SpecLe (W_gate t) (1 / lam_g) ∧ SpecLe (W_up t) (1 / lam_u) ∧
      SpecLe (W_down t) (1 / lam_d)) ∧
    (∀ t : ℕ, ∀ u : EuclideanSpace ℝ (Fin d),
      ‖swigluFFN (rectMatToEuclLin (W_gate t)) (rectMatToEuclLin (W_up t))
        (rectMatToEuclLin (W_down t)) u‖ ≤ (1 / (lam_d * lam_g * lam_u)) * ‖u‖ ^ 2)

theorem muon_concat_mha_swiglu_stack_bound {H T d d_v d_ff L : ℕ}
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : R_o ≤ 1 / lam_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_v) (hRv : R_v ≤ 1 / lam_v)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_v * lam_v) • W_V ℓ hd t + η_v • U_V ℓ hd t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : R_g ≤ 1 / lam_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : R_u ≤ 1 / lam_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : R_d ≤ 1 / lam_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => fullMHACatBlockStack ε α α (z t) (V_step t) (WO_step t) (mlp_step t) h₀
    let h' := fun t => fullMHACatBlockStack ε α α (z t) (V_step t) (WO_step t) (mlp_step t) h₀'
    (∀ t ℓ, SpecLe (W_O_cat ℓ t) (1 / lam_o) ∧
      (∀ hd, SpecLe (W_V ℓ hd t) (1 / lam_v)) ∧
      SpecLe (W_gate ℓ t) (1 / lam_g) ∧ SpecLe (W_up ℓ t) (1 / lam_u) ∧
      SpecLe (W_down ℓ t) (1 / lam_d)) ∧
    (∀ t i, ‖h t L i‖ ≤
      ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem muon_ls_swiglu_concat_o29_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 2 else 0
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let ps := smoothLabel (1 / 4) p
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     (∀ t : ℕ, |ceLoss ps (z t) - ceLoss ps (z' t)| ≤ 1) ∧
     (∀ t : ℕ, |klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t))| ≤ 1) ∧
     (∀ t : ℕ, ceLoss ps (fun j => logitSoftcap27 2 (z t j)) ≤ Real.log 4 + 4)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_O0 : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := fun _ _ => W_O0
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ _ => (Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ :=
       fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ :=
       fun i j => if i.val = j.val then 2 else 0
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ _ => W_d0
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (WO_step t) (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 4) ∧
     (∀ t : ℕ,
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (WO_step t) (mlp_step t) h₀' 4 0 =
         fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (WO_step t) (mlp_step t) h₀ 4 0))

```

### `O30` — O30 (`O29 × A29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **30th `O` milestone, 149th Lean file!**): — `Muon`-Trained `Z-Loss` Regularized `CE` Gradient/Stability, Exact
*File*: `TheoryLab/NNSubRiemannian/O30MuonZLossShiftAndGQAStack.lean` (431 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_zloss_ce_grad_and_drift {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα : 0 < α_z)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    (∀ t : ℕ, SpecLe (W_lm t) (1 / lam)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j| ≤ R_h / lam) ∧
    (∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h / lam) ∧
    (∀ t : ℕ, zLoss α_z (z t) ≤ α_z * (Real.log (V : ℝ) + R_h / lam) ^ 2) ∧
    (∀ t : ℕ, ∀ j : Fin V,
      HasDerivAt (fun s : ℝ =>
        ceLoss p (Function.update (z t) j (z t j + s)) +
          zLoss α_z (Function.update (z t) j (z t j + s)))
        ((smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j) 0) ∧
    (∀ t : ℕ,
      ∑ j : Fin V, |(smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j| ≤
        2 + 2 * α_z * |lseVec (z t)|)

theorem zloss_shift_centering_gd_step {V : ℕ} (hV : 1 ≤ V) {α_z η : ℝ} (hα : 0 < α_z)
    (z : Fin V → ℝ) (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hstep : ∀ t : ℕ, c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))) :
    (∀ t : ℕ, lseVec (fun j => z j + c (t + 1)) = (1 - 2 * η * α_z) * lseVec (fun j => z j + c t)) ∧
    (∀ t : ℕ, lseVec (fun j => z j + c t) = (1 - 2 * η * α_z) ^ t * lseVec z) ∧
    (∀ t : ℕ, zLoss α_z (fun j => z j + c t) = (1 - 2 * η * α_z) ^ (2 * t) * zLoss α_z z) ∧
    (η = 1 / (2 * α_z) → zLoss α_z (fun j => z j + c 1) = 0)

theorem muon_gqa_concat_swiglu_stack_bound {H H_kv T d d_v d_ff L : ℕ}
    (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d)
    (grp : Fin H → Fin H_kv)
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : R_o ≤ 1 / lam_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : R_v ≤ 1 / lam_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : R_g ≤ 1 / lam_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : R_u ≤ 1 / lam_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : R_d ≤ 1 / lam_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => fullMHACatBlockStack ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀
    let h' := fun t => fullMHACatBlockStack ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀'
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (∀ t ℓ, SpecLe (W_O_cat ℓ t) (1 / lam_o) ∧
      (∀ hk, SpecLe (W_V_kv ℓ hk t) (1 / lam_v)) ∧
      SpecLe (W_gate ℓ t) (1 / lam_g) ∧ SpecLe (W_up ℓ t) (1 / lam_u) ∧
      SpecLe (W_down ℓ t) (1 / lam_d)) ∧
    (∀ t i, ‖h t L i‖ ≤
      ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem muon_zloss_gqa_o30_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 2 else 0
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     (∀ t : ℕ, |lseVec (z t)| ≤ Real.log 4 + 1) ∧
     (∀ t : ℕ,
       ∑ j : Fin 4, |(smaxVec (z t) j - p j) + 2 * (1 / 4 : ℝ) * lseVec (z t) * smaxVec (z t) j| ≤
         2 + (Real.log 4 + 1) / 2)) ∧
    (let z : Fin 4 → ℝ := ![2, 2, 2, 2]
     let c : ℕ → ℝ := Nat.rec 0 (fun _ ct => ct - 2 * (2 * (1 / 4 : ℝ) * (lseVec z + ct)))
     zLoss (1 / 4) (fun j => z j + c 1) = 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 2 else 0
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := fun _ _ => W_O0
     let W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ _ => W_d0
     let V_kv_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 4 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (((2 * 2 * 2 : ℕ) : ℝ) / ((4 * 2 * 2 : ℕ) : ℝ) = 1 / 2) ∧
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 4) ∧
     (∀ t : ℕ,
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀' 4 0 =
         fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 0))

```

### `O31` — O31 (`O30 × A30 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **153rd Lean file!**): — `Muon`-Trained `CE + Z-Loss` Full Directional Hessian (Non-Convexity vs. Global PSD Th
*File*: `TheoryLab/NNSubRiemannian/O31MuonZLossHessianAndSWAStack.lean` (638 lines | 4 theorems, 0 lemmas, 1 defs)

```lean
theorem zloss_full_hessian_and_ce_psd_dichotomy {V : ℕ} (hV : 1 ≤ V)
    {α_z : ℝ} (hα : 0 < α_z) (p_tgt z v : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1) :
    let p := smaxVec z
    let μ : ℝ := ∑ i : Fin V, p i * v i
    let μt : ℝ → ℝ := fun t => ∑ i : Fin V, smaxVec (fun k => z k + t * v k) i * v i
    (∀ t : ℝ,
      HasDerivAt (fun s : ℝ => zLoss α_z (fun k => z k + s * v k))
        (2 * α_z * lseVec (fun k => z k + t * v k) * μt t) t) ∧
    HasDerivAt
      (fun t : ℝ => 2 * α_z * lseVec (fun k => z k + t * v k) * μt t)
      (zLossHessQuad α_z z v) 0 ∧
    HasDerivAt
      (fun t : ℝ =>
        (∑ i : Fin V, (smaxVec (fun k => z k + t * v k) i - p_tgt i) * v i) +
          2 * α_z * lseVec (fun k => z k + t * v k) * μt t)
      (ceFisherQuad z v + zLossHessQuad α_z z v) 0 ∧
    (ceFisherQuad z v + zLossHessQuad α_z z v =
      2 * α_z * μ ^ 2 + (1 + 2 * α_z * lseVec z) * ceFisherQuad z v) ∧
    (0 ≤ lseVec z → 0 ≤ zLossHessQuad α_z z v) ∧
    (0 ≤ 1 + 2 * α_z * lseVec z → 0 ≤ ceFisherQuad z v + zLossHessQuad α_z z v) ∧
    (|ceFisherQuad z v + zLossHessQuad α_z z v| ≤
      ((1 / 2) + 2 * α_z * (1 + |lseVec z|)) * ∑ i : Fin V, (v i) ^ 2)

theorem muon_ce_zloss_hessian_psd_and_ceiling {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p_tgt i) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    (∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h / lam) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v| ≤
        ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + R_h / lam)) * ∑ i : Fin V, (v i) ^ 2) ∧
    (2 * α_z * (Real.log (V : ℝ) + R_h / lam) ≤ 1 →
      ∀ t : ℕ, ∀ v : Fin V → ℝ, 0 ≤ ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v)

theorem muon_swa_gqa_swiglu_stack_bound {H H_kv T d d_v d_ff L : ℕ} (W : ℕ)
    (hT : 1 ≤ T) (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d)
    (grp : Fin H → Fin H_kv)
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : R_o ≤ 1 / lam_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : R_v ≤ 1 / lam_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : R_g ≤ 1 / lam_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : R_u ≤ 1 / lam_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : R_d ≤ 1 / lam_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_window : ∀ t ℓ u u' i,
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => swaMHACatBlockStack W ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀
    let h' := fun t => swaMHACatBlockStack W ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀'
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
      ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) ≤
      ((W + 1 : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (∀ t ℓ, SpecLe (W_O_cat ℓ t) (1 / lam_o) ∧
      (∀ hk, SpecLe (W_V_kv ℓ hk t) (1 / lam_v)) ∧
      SpecLe (W_gate ℓ t) (1 / lam_g) ∧ SpecLe (W_up ℓ t) (1 / lam_u) ∧
      SpecLe (W_down ℓ t) (1 / lam_d)) ∧
    (∀ t i, ‖h t L i‖ ≤
      ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
    (∀ t K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t K j = h t K j) ∧
    (∀ t K i, (∀ j : Fin T, (i.val ≤ j.val + K * W ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
      h' t K i = h t K i)

theorem muon_zloss_hess_swa_o31_witness :
    (let z : Fin 2 → ℝ := ![-2, -2]
     let v : Fin 2 → ℝ := ![1, -1]
     zLossHessQuad (1 / 4) z v < 0 ∧
     ceFisherQuad z v + zLossHessQuad (1 / 4) z v = Real.log 2 / 2 ∧
     0 < ceFisherQuad z v + zLossHessQuad (1 / 4) z v) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 2 else 0
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => W₀
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     2 * (1 / 8 : ℝ) * (Real.log 4 + (1 / 2 : ℝ) / (1 / 2)) ≤ 1 ∧
     ∀ t : ℕ, ∀ v : Fin 4 → ℝ, 0 ≤ ceFisherQuad (z t) v + zLossHessQuad (1 / 8) (z t) v) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 2 else 0
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := fun _ _ => W_O0
     let W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ _ => W_d0
     let V_kv_step : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 5 → Fin 4 → Fin 5 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     let h_stale : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![999, 999], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     let h_fut : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![999, 999]]
     (((min 5 (1 + 1) * 2 * 2 : ℕ) : ℝ) / ((5 * 4 * 2 : ℕ) : ℝ) = 1 / 5) ∧
     (∀ t : ℕ, ∀ i : Fin 5,
       ‖swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 4) ∧
     (∀ t : ℕ,
       swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h_stale 1 2 =
         swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 1 2) ∧
     (∀ t : ℕ, ∀ j : Fin 5, j ≤ 3 →
       swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h_fut 4 j =
         swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 j))

```

### `O32` — O32 (`O31 × A31 × O25 × O29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **157th Lean file!**): — `Muon`-Trained `SWA` Score-to-Output Jacobian (`1/(√2 λ_v)`), Inverse-Temp
*File*: `TheoryLab/NNSubRiemannian/O32MuonSWAJacTempAndQKV.lean` (518 lines | 4 theorems, 1 lemmas, 0 defs)

```lean
theorem muon_swa_score_jacobian_bound {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 R_x : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z u : Fin T → ℝ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let p : Fin T → ℝ := swaCausalSmax W z i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p j * (u j - μ)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (1 / lam_v)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => z k + s * u k) (V t) i) (D t) 0) ∧
    (∀ t : ℕ, ∀ c : ℝ, u = (fun _ => c) → D t = 0) ∧
    (∀ t : ℕ, (∀ j ∈ Win, u j = 0) → D t = 0) ∧
    (∀ t : ℕ, ‖D t‖ ≤ (R_x / lam_v) * Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2)) ∧
    (∀ t : ℕ, ‖D t‖ ≤ (R_x / (Real.sqrt 2 * lam_v)) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2))

theorem muon_temp_ce_zloss_hessian_psd_and_ceiling {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h β α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hβ : 0 < β) (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let zβ : ℕ → Fin V → ℝ := fun t k => β * z t k
    (∀ t : ℕ, |lseVec (zβ t)| ≤ Real.log (V : ℝ) + β * R_h / lam) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k)| ≤
        β ^ 2 * ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h / lam)) *
          ∑ i : Fin V, (v i) ^ 2) ∧
    (2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) ≤ 1 →
      ∀ t : ℕ, ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k))

theorem muon_swa_qk_input_jacobian_bound {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 R_x R_k δ_q : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z : ℕ → Fin T → ℝ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (z t) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (u t j - μ t)) • V t j
    (∀ t : ℕ, ∀ j ∈ Win, |u t j| ≤ δ_q * R_k / (lam_q * lam_k)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun m => z t m + s * u t m) (V t) i) (D t) 0) ∧
    (∀ t : ℕ,
      ‖D t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ)) /
        (Real.sqrt 2 * lam_v * lam_q * lam_k) * δ_q)

theorem muon_swa_jac_temp_o32_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbed32
     let U_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbed32
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![999, 999], e2 ![1, 0], e2 ![0, 1], e2 ![999, 999]]
     let Win := swaWin (T := 4) 1 2
     let p := swaCausalSmax 1 z 2
     let μ := ∑ j ∈ Win, p j * u j
     ∀ t : ℕ,
       (W_V (t + 1) = (1 - (1 : ℝ) * (1 / 2)) • W_V t + (1 : ℝ) • U_V t) ∧
       ‖∑ j ∈ Win, (p j * (u j - μ)) • rectMatToEuclLin (W_V t) (x j)‖ ≤ 2) ∧
    (let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => 0
     let h : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z2 : ℕ → Fin 4 → ℝ := fun t k => (2 : ℝ) * z t k
     2 * ((1 : ℝ) / 16) * (Real.log (4 : ℝ) + 2 * (1 / 2) / 1) ≤ 1 ∧
     ∀ t : ℕ, ∀ v : Fin 4 → ℝ,
       0 ≤ ceFisherQuad (z2 t) (fun k => (2 : ℝ) * v k) +
         zLossHessQuad (1 / 16) (z2 t) (fun k => (2 : ℝ) * v k)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbed32
     let z : ℕ → Fin 5 → ℝ := fun _ _ => 0
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let p : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (z t) 3
     let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
     ∀ t : ℕ,
       ‖∑ j ∈ Win, (p t j * (u t j - μ t)) • rectMatToEuclLin (W_Q t) (x j)‖ ≤ 1 / 2)

```

### `O33` — O33 (`O32 × A32 × O25 × O29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **161st Lean file!**): — `Muon`-Trained Soft-Capped `SWA` `sech²`-Damped Jacobian, `RMSNorm-ε → Lin
*File*: `TheoryLab/NNSubRiemannian/O33MuonSoftcapRMSNormAndQKV.lean` (480 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_softcap_swa_jacobian_bound {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 c R_x κ : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z u : Fin T → ℝ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hκ : ∀ j ∈ swaWin W i, 1 / Real.cosh (z j / c) ^ 2 ≤ κ) :
    let Win := swaWin W i
    let zsc : Fin T → ℝ := fun k => logitSoftcap27 c (z k)
    let psc : Fin T → ℝ := swaCausalSmax W zsc i
    let w : Fin T → ℝ := fun k => (1 / Real.cosh (z k / c) ^ 2) * u k
    let μsc : ℝ := ∑ j ∈ Win, psc j * w j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc j * (w j - μsc)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (1 / lam_v)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => logitSoftcap27 c (z k + s * u k)) (V t) i)
        (Dsc t) 0) ∧
    (∀ t : ℕ, ‖Dsc t‖ ≤ (R_x * κ / (Real.sqrt 2 * lam_v)) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ t : ℕ, ‖Dsc t‖ ≤ (R_x / (Real.sqrt 2 * lam_v)) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ x0 : ℝ, 1 / Real.cosh x0 ^ 2 ≤ 4 * Real.exp (-2 * |x0|)) ∧
    (∀ j : Fin T,
      psc j ≤ Real.exp (2 * c) / (Real.exp (2 * c) + ((Win.card : ℝ) - 1)))

theorem muon_rmsnorm_linear_jacobian_chain {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Drms
    (∀ t : ℕ, SpecLe (W t) (1 / lam)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))) (Dlin t) 0) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v‖ / (lam * r)) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v‖ / (lam * Real.sqrt ε)) ∧
    (v = x → ∀ t : ℕ, ‖Dlin t‖ ≤ ε * ‖x‖ / (lam * r ^ 3))

theorem muon_softcap_swa_qkv_jacobian_bound {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 c R_x R_k δ_q κ : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z : ℕ → Fin T → ℝ)
    (hκ : ∀ t : ℕ, ∀ j ∈ swaWin W i, 1 / Real.cosh (z t j / c) ^ 2 ≤ κ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let psc : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (fun m => logitSoftcap27 c (z t m)) i
    let w : ℕ → Fin T → ℝ := fun t j => (1 / Real.cosh (z t j / c) ^ 2) * u t j
    let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc t j * (w t j - μsc t)) • V t j
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        swaCausalAttnOut W (fun m => logitSoftcap27 c (z t m + s * u t m)) (V t) i) (Dsc t) 0) ∧
    (∀ t : ℕ,
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ)) /
        (Real.sqrt 2 * lam_v * lam_q * lam_k) * δ_q)

theorem muon_softcap_rmsnorm_o33_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbedO33
     let z : Fin 4 → ℝ := ![0, 10, 10, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![999,999], e2 ![1,0], e2 ![0,1], e2 ![999,999]]
     let Win := swaWin (T := 4) 1 2
     let psc := swaCausalSmax 1 (fun k => logitSoftcap27 1 (z k)) 2
     let w : Fin 4 → ℝ := fun k => (1 / Real.cosh (z k / 1) ^ 2) * u k
     let μsc := ∑ j ∈ Win, psc j * w j
     ∀ t : ℕ,
       ‖∑ j ∈ Win, (psc j * (w j - μsc)) • rectMatToEuclLin (W_V t) (x j)‖ ≤
         8 * Real.exp (-20) ∧ 8 * Real.exp (-20) < (1 : ℝ) / 500) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbedO33
     let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
     let v_orth : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let D_orth := r⁻¹ • (v_orth - ((r ^ 2)⁻¹ * inner ℝ x v_orth) • x)
     let D_rad := r⁻¹ • (x - ((r ^ 2)⁻¹ * inner ℝ x x) • x)
     ∀ t : ℕ,
       ‖rectMatToEuclLin (W t) D_orth‖ ≤ Real.sqrt 2 ∧
       ‖rectMatToEuclLin (W t) D_rad‖ ≤ 1 / Real.sqrt 2) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbedO33
     let z : ℕ → Fin 5 → ℝ := fun _ => ![0, 10, 10, 10, 0]
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let psc : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (fun m => logitSoftcap27 1 (z t m)) 3
     let w : ℕ → Fin 5 → ℝ := fun t j => (1 / Real.cosh (z t j / 1) ^ 2) * u t j
     let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
     ∀ t : ℕ,
       ‖∑ j ∈ Win, (psc t j * (w t j - μsc t)) • rectMatToEuclLin (W_Q t) (x j)‖ ≤
         2 * Real.exp (-20) ∧ 2 * Real.exp (-20) < (1 : ℝ) / 2000)

```

### `O34` — O34 (`O33 × A33 × O25 × O29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **165th Lean file!**): — `Muon`-Trained Dimension-Free `SwiGLU` Jacobian, `Pre-Norm` `L`-Layer Resi
*File*: `TheoryLab/NNSubRiemannian/O34MuonSwiGLUJacAndPreNormBlock.lean` (526 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_swiglu_directional_jacobian_bound {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g) (hRg : R_g ≤ 1 / lam_g) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u) (hRu : R_u ≤ 1 / lam_u) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d) (hRd : R_d ≤ 1 / lam_d) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (u v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t v k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t v k)))
    (∀ t : ℕ, SpecLe (W_gate t) (1 / lam_g) ∧ SpecLe (W_up t) (1 / lam_u) ∧
      SpecLe (W_down t) (1 / lam_d)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swigluFFN (Wg t) (Wu t) (Wd t) (u + s • v)) (Dffn t) 0) ∧
    (∀ t : ℕ,
      ‖Dffn t‖ ≤ (9 / 4) / (lam_d * lam_g * lam_u) * ‖u‖ * ‖v‖)

theorem muon_prenorm_residual_stack_jacobian {m d L : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (G : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (D_F : ℕ → EuclideanSpace ℝ (Fin d))
    {η lam R₀ ε L_F : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (hLF : 0 ≤ L_F) (hL : 1 ≤ L)
    (x v : EuclideanSpace ℝ (Fin d))
    (hG_deriv : ∀ t : ℕ,
      HasDerivAt (fun s : ℝ => G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (D_F t) 0)
    (hG_bound : ∀ t : ℕ,
      ‖D_F t‖ ≤ L_F * ‖rectMatToEuclLin (W t)
        ((Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ •
          (v - ((Real.sqrt (‖x‖ ^ 2 + ε) ^ 2)⁻¹ * inner ℝ x v) • x))‖) :
    let α : ℝ := 1 / (L : ℝ)
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • D_F t
    (∀ t : ℕ, SpecLe (W t) (1 / lam)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (Dblock t) 0) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + L_F / ((L : ℝ) * lam * r)) * ‖v‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + L_F / ((L : ℝ) * lam * Real.sqrt ε)) * ‖v‖) ∧
    ((1 + L_F / ((L : ℝ) * lam * Real.sqrt ε)) ^ L ≤ Real.exp (L_F / (lam * Real.sqrt ε))) ∧
    (∀ v_seq : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ ℓ < L, ‖v_seq (ℓ + 1)‖ ≤ (1 + L_F / ((L : ℝ) * lam * Real.sqrt ε)) * ‖v_seq ℓ‖) →
      ‖v_seq L‖ ≤ Real.exp (L_F / (lam * Real.sqrt ε)) * ‖v_seq 0‖)

theorem muon_swiglu_prenorm_block_bound {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d ε α : ℝ} {L : ℕ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g) (hRg : R_g ≤ 1 / lam_g) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u) (hRu : R_u ≤ 1 / lam_u) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d) (hRd : R_d ≤ 1 / lam_d) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (hε : 0 < ε) (hL : 1 ≤ L) (x v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let u : EuclideanSpace ℝ (Fin d) := rmsNormEpsVec ε x
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t Drms k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t Drms k)))
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • Dffn t
    let K : ℝ := (9 / 4) / (lam_d * lam_g * lam_u)
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • swigluFFN (Wg t) (Wu t) (Wd t) (rmsNormEpsVec ε (x + s • v)))
        (Dblock t) 0) ∧
    (∀ t : ℕ, ‖Dffn t‖ ≤ K * ‖Drms‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + |α| * K / r) * ‖v‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + |α| * K / Real.sqrt ε) * ‖v‖) ∧
    ((1 + K / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (K / Real.sqrt ε))

theorem muon_swiglu_prenorm_o34_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let Wg : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbed32O34
    let Wu : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectSwap32O34
    let Wd : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ => (2 : ℝ) • rectProj23O34
    let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    (Wg 0 ≠ Wu 0) ∧
    (∀ t : ℕ,
      let Lwg := rectMatToEuclLin (Wg t)
      let Lwu := rectMatToEuclLin (Wu t)
      let Lwd := rectMatToEuclLin (Wd t)
      let Dffn := Lwd (e3 (fun k =>
        siluDeriv33 (Lwg x k) * (Lwg v k) * (Lwu x k) + silu28 (Lwg x k) * (Lwu v k)))
      HasDerivAt (fun s : ℝ => swigluFFN Lwg Lwu Lwd (x + s • v)) Dffn 0 ∧
      ‖Dffn‖ ≤ 9 / 2) ∧
    (let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbed32O34
     let G : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
       fun _ y => rectMatToEuclLin rectProj23O34 y
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     (∀ t : ℕ,
       let D_F := G t (rectMatToEuclLin (W t) Drms)
       HasDerivAt (fun s : ℝ =>
         (x + s • v) + (1 / (4 : ℝ)) • G t (rectMatToEuclLin (W t) (rmsNormEpsVec 1 (x + s • v))))
         (v + (1 / (4 : ℝ)) • D_F) 0 ∧
       ‖v + (1 / (4 : ℝ)) • D_F‖ ≤ 3 / 2) ∧
     (3 / 2 : ℝ) ^ 4 ≤ Real.exp 2) ∧
    (let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let u := rmsNormEpsVec 1 x
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     (∀ t : ℕ,
       let Lwg := rectMatToEuclLin (Wg t)
       let Lwu := rectMatToEuclLin (Wu t)
       let Lwd := rectMatToEuclLin (Wd t)
       let Dffn := Lwd (e3 (fun k =>
         siluDeriv33 (Lwg u k) * (Lwg Drms k) * (Lwu u k) + silu28 (Lwg u k) * (Lwu Drms k)))
       HasDerivAt (fun s : ℝ =>
         (x + s • v) + (1 / (4 : ℝ)) • swigluFFN Lwg Lwu Lwd (rmsNormEpsVec 1 (x + s • v)))
         (v + (1 / (4 : ℝ)) • Dffn) 0 ∧
       ‖v + (1 / (4 : ℝ)) • Dffn‖ ≤ 17 / 8) ∧
     (17 / 8 : ℝ) ^ 4 ≤ Real.exp (9 / 2))

```

### `O35` — O35 (`O34 × O25 × O29 × A34 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **169th Lean file!**): — `Muon`-Trained `QK-Norm` Score Sensitivity, `QK-Norm + RoPE + SWA` Context
*File*: `TheoryLab/NNSubRiemannian/O35MuonQKNormRoPESWA.lean` (427 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_qknorm_logit_jacobian_bound {F d : ℕ}
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 ε s : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hε : 0 < ε) (hs : 0 < s)
    (x_q x_k δ_q δ_k : EuclideanSpace ℝ (Fin d)) :
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let k : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) x_k
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let v : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) δ_k
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → ℝ := fun t => Real.sqrt (‖k t‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rk t)⁻¹ • (v t - (((rk t) ^ 2)⁻¹ * inner ℝ (k t) (v t)) • k t)
    let dz : ℕ → ℝ :=
      fun t => (inner ℝ (Dq t) (rmsNormEpsVec ε (k t)) +
        inner ℝ (rmsNormEpsVec ε (q t)) (Dk t)) / s
    (∀ t : ℕ, SpecLe (W_Q t) (1 / lam_q) ∧ SpecLe (W_K t) (1 / lam_k)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun τ : ℝ =>
        inner ℝ (rmsNormEpsVec ε (rectMatToEuclLin (W_Q t) (x_q + τ • δ_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin (W_K t) (x_k + τ • δ_k))) / s) (dz t) 0) ∧
    (∀ t : ℕ, |dz t| ≤ (‖δ_q‖ / lam_q + ‖δ_k‖ / lam_k) / (s * Real.sqrt ε))

theorem muon_qknorm_rope_swa_qkv_jacobian_bound {T F d d_v : ℕ} (W : ℕ) (i : Fin T)
    (ω : Fin F → ℝ) {ω_max ε s R_x δ_k_max : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos : Fin T → ℝ)
    (x_q δ_q : EuclideanSpace ℝ (Fin d))
    (x δ_k : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hδk : ∀ j ∈ swaWin W i, ‖δ_k j‖ ≤ δ_k_max) :
    let Win := swaWin W i
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let k : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (x j)
    let v : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (δ_k j)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → Fin T → ℝ := fun t j => Real.sqrt (‖k t j‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => (rk t j)⁻¹ • (v t j - (((rk t j) ^ 2)⁻¹ * inner ℝ (k t j) (v t j)) • k t j)
    let zt : ℕ → ℝ → Fin T → ℝ := fun t τ j =>
      inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t + τ • u t)))
        (rmsNormEpsVec ε (k t j + τ • v t j)) / s
    let dz : ℕ → Fin T → ℝ := fun t j =>
      (inner ℝ (ropeF ω (pos i - pos j) (Dq t)) (rmsNormEpsVec ε (k t j)) +
        inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t))) (Dk t j)) / s
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (zt t 0) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * dz t j
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (dz t j - μ t)) • V t j
    (∀ t : ℕ, HasDerivAt (fun τ : ℝ => swaCausalAttnOut W (zt t τ) (V t) i) (Dout t) 0) ∧
    (∀ t : ℕ,
      ‖Dout t‖ ≤ (R_x * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (s * lam_v * Real.sqrt (2 * ε))) * (‖δ_q‖ / lam_q + δ_k_max / lam_k))

theorem muon_qknorm_rope_shift_stability {F d : ℕ}
    (ω : Fin F → ℝ) {ω_max ε s : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (W_Q W_K : Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (x_q x_k : EuclideanSpace ℝ (Fin d)) (Δ Δ' : ℝ) :
    |inner ℝ (ropeF ω Δ (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
        (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s -
      inner ℝ (ropeF ω Δ' (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
        (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s| ≤
      ω_max * |Δ - Δ'| / s

theorem muon_qknorm_rope_swa_o35_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let W_Q : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun _ => matId12O35
    let W_K : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun _ => matSwap12O35
    let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbed32O35
    let ω : Fin 1 → ℝ := ![1]
    let x_q : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let δ_q : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
    let δ_k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
    let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let Win := swaWin (T := 5) 1 3
    (W_Q 0 ≠ W_K 0) ∧
    (∀ t : ℕ,
      let q := rectMatToEuclLin (W_Q t) x_q
      let u := rectMatToEuclLin (W_Q t) δ_q
      let k := fun j => rectMatToEuclLin (W_K t) (x j)
      let v := fun j => rectMatToEuclLin (W_K t) (δ_k j)
      let V := fun j => rectMatToEuclLin (W_V t) (x j)
      let rq := Real.sqrt (‖q‖ ^ 2 + 1)
      let rk := fun j => Real.sqrt (‖k j‖ ^ 2 + 1)
      let Dq := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
      let Dk := fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
      let z0 := fun j =>
        inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k j)) / Real.sqrt 2
      let dz := fun j =>
        (inner ℝ (ropeF ω (pos 3 - pos j) Dq) (rmsNormEpsVec 1 (k j)) +
          inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (Dk j)) / Real.sqrt 2
      let p := swaCausalSmax 1 z0 3
      let μ := ∑ j ∈ Win, p j * dz j
      |dz 2| ≤ Real.sqrt 2 ∧
      ‖∑ j ∈ Win, (p j * (dz j - μ)) • V j‖ ≤ 2 * Real.sqrt 2) ∧
    (∀ Δ Δ' : ℝ,
      |inner ℝ (ropeF ω Δ (rmsNormEpsVec 1 (rectMatToEuclLin (W_Q 0) x_q)))
          (rmsNormEpsVec 1 (rectMatToEuclLin (W_K 0) (x 0))) / Real.sqrt 2 -
        inner ℝ (ropeF ω Δ' (rmsNormEpsVec 1 (rectMatToEuclLin (W_Q 0) x_q)))
          (rmsNormEpsVec 1 (rectMatToEuclLin (W_K 0) (x 0))) / Real.sqrt 2| ≤
        |Δ - Δ'| / Real.sqrt 2)

```

### `O36` — O36 (`O35 × O25 × O29 × A35 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **173rd Lean file!**): — `LayerNorm-ε → Muon Linear` Shift-Annihilation Chain, `Muon` `QuickGELU(β)
*File*: `TheoryLab/NNSubRiemannian/O36MuonLayerNormQuickGELUAndALiBi.lean` (340 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_layernorm_linear_jacobian_chain {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hd : 1 ≤ d) (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let xc := meanCenter35 x
    let vc := meanCenter35 v
    let rc := Real.sqrt (‖xc‖ ^ 2 + ε)
    let Dln := rc⁻¹ • (vc - ((rc ^ 2)⁻¹ * inner ℝ xc vc) • xc)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Dln
    (∀ t : ℕ, SpecLe (W t) (1 / lam)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun τ : ℝ => rectMatToEuclLin (W t) (layerNormEps35 ε (x + τ • v))) (Dlin t) 0) ∧
    (∀ c : ℝ, v = c • onesVec35 d → ∀ t : ℕ, Dlin t = 0) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v‖ / (lam * rc)) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v‖ / (lam * Real.sqrt ε))

theorem muon_quickgelu_mlp_lipschitz_and_relu_gap {d d_ff : ℕ}
    (W_1 U_1 : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_2 U_2 : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_1 lam_1 R_1 η_2 lam_2 R_2 β : ℝ}
    (hη_1 : 0 < η_1) (hlam_1 : 0 < lam_1) (hηlam_1 : η_1 * lam_1 ≤ 1)
    (hW10 : SpecLe (W_1 0) R_1) (hR1 : R_1 ≤ 1 / lam_1) (hU1 : ∀ t, SpecLe (U_1 t) 1)
    (hstep1 : ∀ t, W_1 (t + 1) = (1 - η_1 * lam_1) • W_1 t + η_1 • U_1 t)
    (hη_2 : 0 < η_2) (hlam_2 : 0 < lam_2) (hηlam_2 : η_2 * lam_2 ≤ 1)
    (hW20 : SpecLe (W_2 0) R_2) (hR2 : R_2 ≤ 1 / lam_2) (hU2 : ∀ t, SpecLe (U_2 t) 1)
    (hstep2 : ∀ t, W_2 (t + 1) = (1 - η_2 * lam_2) • W_2 t + η_2 • U_2 t)
    (hβ : 0 < β) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let mlpQG : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t x => rectMatToEuclLin (W_2 t)
        (e fun k => quickGelu35 β (rectMatToEuclLin (W_1 t) x k))
    let mlpReLU : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t x => rectMatToEuclLin (W_2 t)
        (e fun k => max (rectMatToEuclLin (W_1 t) x k) 0)
    (∀ t : ℕ, SpecLe (W_1 t) (1 / lam_1) ∧ SpecLe (W_2 t) (1 / lam_2)) ∧
    (∀ t : ℕ, ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖mlpQG t x - mlpQG t y‖ ≤ (5 / 4) / (lam_1 * lam_2) * ‖x - y‖) ∧
    (∀ t : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖mlpQG t x - mlpReLU t x‖ ≤ Real.sqrt (d_ff : ℝ) / (lam_2 * β))

theorem muon_alibi_swa_slope_jacobian_bound {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 R_x : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos z₀ : Fin T → ℝ) (m δ_m : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hpos : ∀ j ∈ swaWin W i, 0 ≤ pos i - pos j ∧ pos i - pos j ≤ (W : ℝ))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let z_m : Fin T → ℝ := fun j => z₀ j - m * (pos i - pos j)
    let u : Fin T → ℝ := fun j => -(δ_m * (pos i - pos j))
    let p : Fin T → ℝ := swaCausalSmax W z_m i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) := fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) := fun t => ∑ j ∈ Win, (p j * (u j - μ)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (1 / lam_v)) ∧
    (∀ t : ℕ, HasDerivAt (fun τ : ℝ =>
      swaCausalAttnOut W (fun j => z₀ j - (m + τ * δ_m) * (pos i - pos j)) (V t) i) (Dout t) 0) ∧
    (∀ t : ℕ,
      ‖Dout t‖ ≤ (R_x * (W : ℝ) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (Real.sqrt 2 * lam_v)) * |δ_m|)

theorem muon_ln_qg_alibi_o36_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbed32O36
    let W1 : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbed32O36
    let W2 : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ => (2 : ℝ) • rectProj23O36
    (let x : EuclideanSpace ℝ (Fin 2) := 0
     let v : EuclideanSpace ℝ (Fin 2) := onesVec35 2
     let rc := Real.sqrt (‖meanCenter35 x‖ ^ 2 + 1)
     let Dln := rc⁻¹ • (meanCenter35 v - ((rc ^ 2)⁻¹ * inner ℝ (meanCenter35 x) (meanCenter35 v)) • meanCenter35 x)
     ∀ t : ℕ, rectMatToEuclLin (W t) Dln = 0) ∧
    (∀ t : ℕ, ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖rectMatToEuclLin (W2 t) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 t) x k)) -
        rectMatToEuclLin (W2 t) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 t) y k))‖ ≤
        (5 / 2) * ‖x - y‖ ∧
      ‖rectMatToEuclLin (W2 t) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 t) x k)) -
        rectMatToEuclLin (W2 t) (e3 fun k => max (rectMatToEuclLin (W1 t) x k) 0)‖ ≤
        (20 / 17) * Real.sqrt 3) ∧
    (let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
     let z₀ : Fin 5 → ℝ := fun _ => 0
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let Win := swaWin (T := 5) 1 3
     let z_m : Fin 5 → ℝ := fun j => z₀ j - (1 / 2) * (pos 3 - pos j)
     let u : Fin 5 → ℝ := fun j => -((1 : ℝ) * (pos 3 - pos j))
     let p := swaCausalSmax 1 z_m 3
     let μ := ∑ j ∈ Win, p j * u j
     ∀ t : ℕ, ‖∑ j ∈ Win, (p j * (u j - μ)) • rectMatToEuclLin (W t) (x j)‖ ≤ 2)

```

### `O37` — O37 (`O-8` | Level-2 Frontier: RL Policy-Gradient, Trust-Region Monotonic Improvement & Reward Hacking): — Exact Performance-Difference Lemma, KL-Mirror Symmetric Ascent & Goodhart
*File*: `TheoryLab/NNSubRiemannian/O37RLPolicyGradAndGoodhart.lean` (701 lines | 5 theorems, 3 lemmas, 6 defs)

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

### `O38` — O38 (`O-7` | Level-2 Frontier): Fisher-Rao Natural Gradient Invariance, Gauss-Newton vs. Hessian PSD Gap & K-FAC
*File*: `TheoryLab/NNSubRiemannian/O38NaturalGradGaussNewtonAndKFAC.lean` (272 lines | 4 theorems, 0 lemmas, 3 defs)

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

### `O39` — O39 (`O-6` | Level-2 Frontier: SDE / Fokker-Planck & Continuous-vs-Discrete Stochastic Dynamics): — Anisotropic Discrete-SGD Stationary Covariance, Continuous OU Fokker-Planck PDE 
*File*: `TheoryLab/NNSubRiemannian/O39AnisotropicSGDDiffusion.lean` (1512 lines | 7 theorems, 0 lemmas, 18 defs)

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

### `O40` — O40 (`O-9` | Level-2 Frontier: Non-Convex Saddle Escape, Perturbed GD & Distributed Optimization): — Strict-Saddle Perturbed-GD Escape, Local-SGD / DiLoCo Client-Drift Tradeoff, — 
*File*: `TheoryLab/NNSubRiemannian/O40SaddleEscapeDiLoCoAndAsyncSGD.lean` (1425 lines | 6 theorems, 0 lemmas, 14 defs)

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

### `O41` — O41 (`O-8` | Level-2 Deepening toward `SOLID`: RL, Post-Training & Preference Optimization Geometry): — Off-Policy Importance-Sampling `χ²` / ESS Horizon Blowup, PPO Clipped Surrog
*File*: `TheoryLab/NNSubRiemannian/O41OffPolicyISPPOPolicyGradAndRLOO.lean` (691 lines | 4 theorems, 5 lemmas, 9 defs)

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

### `D24` — D24 (`D04 × D22 × D23 × O25 × A24 × M23 × M24` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **130th Lean File Milestone!**): — Multi-Step `Muon` Exponential Spectral Convergence R
*File*: `TheoryLab/NNSubRiemannian/D24MuonExpRateAttnHoeffdingAndRMSDecay.lean` (284 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_excess_spectral_exp_rate {m n : Type*} [Fintype m] [Fintype n]
    (W U : ℕ → Matrix m n ℝ) {η lam R₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hR₀ : 1 / lam ≤ R₀) :
    let env : ℕ → ℝ := fun t => (1 - η * lam) ^ t * R₀ + (1 - (1 - η * lam) ^ t) / lam
    (∀ t : ℕ, env t - 1 / lam = (1 - η * lam) ^ t * (R₀ - 1 / lam)) ∧
    (∀ t : ℕ, SpecLe (W t) (1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam))) ∧
    (∀ t : ℕ, ∀ ε : ℝ, 0 < ε →
      R₀ - 1 / lam ≤ ε * Real.exp ((t : ℝ) * (η * lam)) →
      SpecLe (W t) (1 / lam + ε))

theorem attn_klprox_iid_score_noise_concentration {T d n K : ℕ}
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (p ξ : Fin K → ℝ) (η δ ε B : ℝ)
    (hq : ∀ j, 0 < q j) (hη : 0 < η) (hV : ∀ j, ‖V j‖ ≤ B)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin T → ℝ, (∀ j, |g j - g' j| ≤ |ξbar x|) →
        ‖(∑ j : Fin T, klProxDist q g η j • V j) -
          (∑ j : Fin T, klProxDist q g' η j • V j)‖ ≤
          2 * B * Real.sqrt (η * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))) ∧
    (1 - 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k))

theorem rmsnorm_eps_tail_and_geometric_decay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    (∀ R : ℝ, 0 < R → ∀ x : E, R ≤ ‖x‖ → ε / (‖x‖ ^ 2 + ε) ≤ ε / R ^ 2) ∧
    (∀ α : ℝ, 0 < α → ∀ x : E, x ≠ 0 → ∀ t : ℕ,
      ε / (‖((1 + α) ^ t) • x‖ ^ 2 + ε) < ((1 + α) ^ (2 * t))⁻¹ * (ε / ‖x‖ ^ 2))

theorem muon_attn_rms_d24_witness :
    (let env : ℕ → ℝ := fun t => (1 - (1 / 2 : ℝ) * (1 / 2)) ^ t * 4 +
       (1 - (1 - (1 / 2 : ℝ) * (1 / 2)) ^ t) / (1 / 2)
     env 2 - 2 = 9 / 8 ∧ env 2 - 2 ≤ 2 * Real.exp (-(1 / 2 : ℝ))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![-4, 3]]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ξ : Fin 2 → ℝ := ![-1, 1]
     let ξbar : (Fin 8 → Fin 2) → ℝ := fun x => (∑ k : Fin 8, ξ (x k)) / (8 : ℝ)
     (∀ x : Fin 8 → Fin 2, |ξbar x| ≤ 1 / 2 →
       ∀ g' : Fin 2 → ℝ, (∀ j, |![(0 : ℝ), 0] j - g' j| ≤ |ξbar x|) →
         ‖(∑ j : Fin 2, klProxDist q ![0, 0] (1 / 8) j • V j) -
           (∑ j : Fin 2, klProxDist q g' (1 / 8) j • V j)‖ ≤ 5 / 2) ∧
     (∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Fin 2 => (1 / 2 : ℝ) ≤ |ξbar x|),
         ∏ k : Fin 8, p (x k) ≤ 2 * Real.exp (-1))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     (1 / 4 : ℝ) / (‖((1 + 1 : ℝ) ^ 1) • x‖ ^ 2 + 1 / 4) = 1 / 401 ∧
     (1 / 4 : ℝ) / (‖((1 + 1 : ℝ) ^ 1) • x‖ ^ 2 + 1 / 4) < ((1 + 1 : ℝ) ^ 2)⁻¹ * ((1 / 4 : ℝ) / ‖x‖ ^ 2))

```

### `D25` — D25 (`D23 × D24 × O26 × A25 × M24` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — High-Probability `Multi-Head` Attention Score-Noise Concentration, `Muon` `Pre-Norm` Stack Expone
*File*: `TheoryLab/NNSubRiemannian/D25MHAConcMuonStackRateAndRoPE.lean` (487 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem mha_iid_score_noise_concentration {H T d_v d_o n K : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o)))
    (L : Fin H → ℝ) (p ξ : Fin K → ℝ) (η₀ δ ε B : ℝ)
    (hq : ∀ h j, 0 < q h j) (hη₀ : 0 < η₀) (hL_nn : ∀ h, 0 ≤ L h)
    (hWO : ∀ h u, ‖W_O h u‖ ≤ L h * ‖u‖) (hV : ∀ h j, ‖V h j‖ ≤ B)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin H → Fin T → ℝ, (∀ h j, |g h j - g' h j| ≤ |ξbar x|) →
        ‖(∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) η₀ j • V h j)) -
          (∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) η₀ j • V h j))‖ ≤
          2 * B * (∑ h : Fin H, L h) * Real.sqrt (η₀ * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))) ∧
    (1 - 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k))

theorem muon_prenorm_stack_entry_bound {T d L : ℕ} {ε η lam R₀ : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (W_V U : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hW0 : ∀ ℓ, SpecLe (W_V ℓ 0) R₀) (hR₀ : 1 / lam ≤ R₀)
    (hU : ∀ ℓ t, SpecLe (U ℓ t) 1)
    (hstep : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η * lam) • W_V ℓ t + η • U ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let h := fun t => prenormCausalStack ε (1 / (L : ℝ)) (z t) (V_step t) h₀
    let h' := fun t => prenormCausalStack ε (1 / (L : ℝ)) (z t) (V_step t) h₀'
    let B_t : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t ℓ, SpecLe (W_V ℓ t) (B_t t)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_t t) ∧
    (∀ t : ℕ, ∀ ε_m : ℝ, 0 < ε_m → R₀ - 1 / lam ≤ ε_m * Real.exp ((t : ℝ) * (η * lam)) →
      ∀ i : Fin T, ‖h t L i‖ ≤ ‖h₀ i‖ + (1 / lam + ε_m)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem rope_iid_qk_noise_concentration {T d n K : ℕ}
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R_pos : ℤ → (E ≃ₗᵢ[ℝ] E))
    (hadd : ∀ a b : ℤ, ∀ x : E, R_pos a (R_pos b x) = R_pos (a + b) x)
    (hzero : ∀ x : E, R_pos 0 x = x)
    (q_pr : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (pos : Fin T → ℤ) (q : E) (k : Fin T → E)
    (p ξ : Fin K → ℝ) (s η δ ε B : ℝ)
    (hq_pr : ∀ j, 0 < q_pr j) (hη : 0 < η) (hV : ∀ j, ‖V j‖ ≤ B)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ m : Fin n, ξ (x m)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ (q' : E) (k' : Fin T → E),
        (∀ j, |s| * (‖q - q'‖ * ‖k j‖ + ‖q'‖ * ‖k j - k' j‖) ≤ |ξbar x|) →
        ∀ Δ : ℤ,
          let g : Fin T → ℝ := fun j =>
            s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q) (R_pos (pos j + Δ) (k j))
          let g' : Fin T → ℝ := fun j =>
            s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q') (R_pos (pos j + Δ) (k' j))
          ‖(∑ j : Fin T, klProxDist q_pr g η j • V j) -
            (∑ j : Fin T, klProxDist q_pr g' η j • V j)‖ ≤
            2 * B * Real.sqrt (η * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ m : Fin n, p (x m) ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))) ∧
    (1 - 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ m : Fin n, p (x m))

theorem mha_muon_rope_d25_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → Fin 2 → ℝ := fun _ => ![1 / 2, 1 / 2]
     let g : Fin 2 → Fin 2 → ℝ := fun _ => ![0, 0]
     let V : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![![e ![3, 4], e ![-4, 3]], ![e ![0, 5], e ![5, 0]]]
     let W_O : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ => (1 / 2 : ℝ) • LinearMap.id
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ξ : Fin 2 → ℝ := ![-1, 1]
     let ξbar : (Fin 8 → Fin 2) → ℝ := fun x => (∑ k : Fin 8, ξ (x k)) / (8 : ℝ)
     (∀ x : Fin 8 → Fin 2, |ξbar x| ≤ 1 / 2 →
       ∀ g' : Fin 2 → Fin 2 → ℝ, (∀ h j, |g h j - g' h j| ≤ |ξbar x|) →
         ‖(∑ h : Fin 2, W_O h (∑ j : Fin 2, klProxDist (q h) (g h) (1 / 8) j • V h j)) -
           (∑ h : Fin 2, W_O h (∑ j : Fin 2, klProxDist (q h) (g' h) (1 / 8) j • V h j))‖ ≤ 5 / 2) ∧
     (∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Fin 2 => (1 / 2 : ℝ) ≤ |ξbar x|),
         ∏ k : Fin 8, p (x k) ≤ 2 * Real.exp (-1))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let coeff : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => coeff t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let U : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ i : Fin 3,
       ‖prenormCausalStack (1 / 4) (1 / 4) (z 2) (V_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + (2 + 2 * Real.exp (-(1 / 2 : ℝ)))) ∧
     prenormCausalStack (1 / 4) (1 / 4) (z 2) (V_step 2) h₀' 4 0 =
       prenormCausalStack (1 / 4) (1 / 4) (z 2) (V_step 2) h₀ 4 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q_pr : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![-4, 3]]
     let pos : Fin 2 → ℤ := ![1000000, 1000001]
     let q : EuclideanSpace ℝ (Fin 2) := e ![1, 0]
     let k : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1]]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ξ : Fin 2 → ℝ := ![-1, 1]
     let ξbar : (Fin 8 → Fin 2) → ℝ := fun x => (∑ m : Fin 8, ξ (x m)) / (8 : ℝ)
     (∀ x : Fin 8 → Fin 2, |ξbar x| ≤ 1 / 2 →
       ∀ (q' : EuclideanSpace ℝ (Fin 2)) (k' : Fin 2 → EuclideanSpace ℝ (Fin 2)),
         (∀ j, ‖q - q'‖ * ‖k j‖ + ‖q'‖ * ‖k j - k' j‖ ≤ |ξbar x|) →
         let g : Fin 2 → ℝ := fun j =>
           inner ℝ (rot90DGroup (pos 0 + 500000) q) (rot90DGroup (pos j + 500000) (k j))
         let g' : Fin 2 → ℝ := fun j =>
           inner ℝ (rot90DGroup (pos 0 + 500000) q') (rot90DGroup (pos j + 500000) (k' j))
         ‖(∑ j : Fin 2, klProxDist q_pr g (1 / 8) j • V j) -
           (∑ j : Fin 2, klProxDist q_pr g' (1 / 8) j • V j)‖ ≤ 5 / 2) ∧
     (∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Fin 2 => (1 / 2 : ℝ) ≤ |ξbar x|),
         ∏ m : Fin 8, p (x m) ≤ 2 * Real.exp (-1)))

```

### `D26` — D26 (`D23 × D24 × O27 × A26` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — 138th Lean file): — High-Probability `MoE` Router Concentration, Dual-Ball `Muon` Full `Attn + MLP` Stack
*File*: `TheoryLab/NNSubRiemannian/D26MoEConcFullStackAndCERate.lean` (412 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem moe_iid_router_noise_concentration {E d n K : ℕ}
    (hE : 1 ≤ E) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin E → ℝ) (f : Fin E → EuclideanSpace ℝ (Fin d))
    (p ξ : Fin K → ℝ) (η δ ε B_e : ℝ)
    (hq : ∀ e, 0 < q e) (hη : 0 < η) (hF : ∀ e, ‖f e‖ ≤ B_e)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin E → ℝ, (∀ e, |g e - g' e| ≤ |ξbar x|) →
        ‖(∑ e : Fin E, klProxDist q g η e • f e) -
          (∑ e : Fin E, klProxDist q g' η e • f e)‖ ≤
          2 * B_e * Real.sqrt (η * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))) ∧
    (1 - 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k))

theorem muon_full_stack_dual_entry_bound {T d L : ℕ}
    {ε η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ, SpecLe (W_V ℓ 0) R_a) (hRa : 1 / lam_a ≤ R_a)
    (hUV : ∀ ℓ t, SpecLe (U_V ℓ t) 1)
    (hstepV : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η_a * lam_a) • W_V ℓ t + η_a • U_V ℓ t)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : 1 / lam_m ≤ R_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    let h := fun t => fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀
    let h' := fun t => fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀'
    let B_a : ℕ → ℝ := fun t => 1 / lam_a + Real.exp (-((t : ℝ) * (η_a * lam_a))) * (R_a - 1 / lam_a)
    let B_m : ℕ → ℝ := fun t => 1 / lam_m + Real.exp (-((t : ℝ) * (η_m * lam_m))) * (R_m - 1 / lam_m)
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_a t + B_m t) ∧
    (∀ t : ℕ, ∀ ε_a ε_m : ℝ, 0 < ε_a → 0 < ε_m →
      R_a - 1 / lam_a ≤ ε_a * Real.exp ((t : ℝ) * (η_a * lam_a)) →
      R_m - 1 / lam_m ≤ ε_m * Real.exp ((t : ℝ) * (η_m * lam_m)) →
      ∀ i : Fin T, ‖h t L i‖ ≤ ‖h₀ i‖ + (1 / lam_a + ε_a) + (1 / lam_m + ε_m)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem ce_loss_muon_exp_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    let B_t : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, SpecLe (W_lm t) (B_t t)) ∧
    (∀ t : ℕ, |ceLoss p (z t) - ceLoss p (z' t)| ≤ 2 * ε_h * B_t t)

theorem moe_muon_ce_d26_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
     let g : Fin 4 → ℝ := ![0, 0, 0, 0]
     let f : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![0, 5], e ![-4, 3], e ![5, 0]]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ξ : Fin 2 → ℝ := ![-1, 1]
     let ξbar : (Fin 8 → Fin 2) → ℝ := fun x => (∑ k : Fin 8, ξ (x k)) / (8 : ℝ)
     (∀ x : Fin 8 → Fin 2, |ξbar x| ≤ 1 / 2 →
       ∀ g' : Fin 4 → ℝ, (∀ e', |g e' - g' e'| ≤ |ξbar x|) →
         ‖(∑ e' : Fin 4, klProxDist q g (1 / 8) e' • f e') -
           (∑ e' : Fin 4, klProxDist q g' (1 / 8) e' • f e')‖ ≤ 5 / 2) ∧
     (∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Fin 2 => (1 / 2 : ℝ) ≤ |ξbar x|),
         ∏ k : Fin 8, p (x k) ≤ 2 * Real.exp (-1))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let cA : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let cM : ℕ → ℝ := fun t => (7 / 8 : ℝ) ^ t * 6 + (1 - (7 / 8 : ℝ) ^ t) * 4
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => cA t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => cM t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ i : Fin 3,
       ‖fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + (2 + 2 * Real.exp (-(1 / 2 : ℝ))) + (4 + 2 * Real.exp (-(1 / 4 : ℝ)))) ∧
     fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (mlp_step 2) h₀' 4 0 =
       fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (mlp_step 2) h₀ 4 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let cL : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
       fun t => Matrix.of fun i j => if i.val = j.val then cL t else 0
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1, 1]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![1, 5 / 4]
     |ceLoss p ((W_lm 2).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)) -
       ceLoss p ((W_lm 2).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h'))| ≤ 1 + Real.exp (-(1 / 2 : ℝ)))

```

### `D27` — D27 (`D24 × D26 × O28 × A27 × D15` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — 142nd Lean file): — Exponential-Rate `Muon` Soft-Capped `CE` & `KL` Stability and Dual-Ball `Muon` 
*File*: `TheoryLab/NNSubRiemannian/D27MuonSoftcapKLExpAndMHARate.lean` (342 lines | 3 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_softcap_kl_exp_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h c β : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hc : 0 < c) (hβ : 0 < β)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, SpecLe (W_lm t) (B t)) ∧
    (∀ t : ℕ, ceLoss p (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c) ∧
    (∀ t : ℕ, |ceLoss p (fun j => logitSoftcap27 c (z t j)) -
      ceLoss p (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h * B t) ∧
    (∀ t : ℕ, |ceLoss p (fun j => β * z t j) -
      ceLoss p (fun j => β * z' t j)| ≤ 2 * β * ε_h * B t) ∧
    (∀ t : ℕ, |klDiv p (smaxVec (fun j => β * z t j)) -
      klDiv p (smaxVec (fun j => β * z' t j))| ≤ 2 * β * ε_h * B t)

theorem muon_full_mha_mlp_dual_entry_bound {H T d L : ℕ}
    {ε η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_a) (hRa : 1 / lam_a ≤ R_a)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_a * lam_a) • W_V ℓ hd t + η_a • U_V ℓ hd t)
    (W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : 1 / lam_m ≤ R_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (W_O : ℕ → Fin H → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (L_head : Fin H → ℝ) (hLh_nn : ∀ hd, 0 ≤ L_head hd)
    (hWO : ∀ ℓ hd u, ‖W_O ℓ hd u‖ ≤ L_head hd * ‖u‖)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let L_tot : ℝ := ∑ hd : Fin H, L_head hd
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    let h := fun t => fullMHABlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) W_O (mlp_step t) h₀
    let h' := fun t => fullMHABlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) W_O (mlp_step t) h₀'
    let B_a : ℕ → ℝ := fun t => 1 / lam_a + Real.exp (-((t : ℝ) * (η_a * lam_a))) * (R_a - 1 / lam_a)
    let B_m : ℕ → ℝ := fun t => 1 / lam_m + Real.exp (-((t : ℝ) * (η_m * lam_m))) * (R_m - 1 / lam_m)
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + L_tot * B_a t + B_m t) ∧
    (∀ t : ℕ, ∀ ε_a ε_m : ℝ, 0 < ε_a → 0 < ε_m →
      R_a - 1 / lam_a ≤ ε_a * Real.exp ((t : ℝ) * (η_a * lam_a)) →
      R_m - 1 / lam_m ≤ ε_m * Real.exp ((t : ℝ) * (η_m * lam_m)) →
      ∀ i : Fin T, ‖h t L i‖ ≤ ‖h₀ i‖ + L_tot * (1 / lam_a + ε_a) + (1 / lam_m + ε_m)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem muon_softcap_kl_mha_d27_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     ceLoss p (fun j => logitSoftcap27 2 (z 2 j)) ≤ Real.log 4 + 4 ∧
     |ceLoss p (fun j => logitSoftcap27 2 (z 2 j)) -
       ceLoss p (fun j => logitSoftcap27 2 (z' 2 j))| ≤ 1 + Real.exp (-(1 / 2 : ℝ)) ∧
     |klDiv p (smaxVec (fun j => 3 * z 2 j)) -
       klDiv p (smaxVec (fun j => 3 * z' 2 j))| ≤ 3 + 3 * Real.exp (-(1 / 2 : ℝ))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let cA : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let cM : ℕ → ℝ := fun t => (7 / 8 : ℝ) ^ t * 6 + (1 - (7 / 8 : ℝ) ^ t) * 4
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => cA t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ t => cM t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_O : ℕ → Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ _ => (1 / 2 : ℝ) • LinearMap.id
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ i : Fin 3,
       ‖fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) W_O (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + (2 + 2 * Real.exp (-(1 / 2 : ℝ))) + (4 + 2 * Real.exp (-(1 / 4 : ℝ)))) ∧
     (fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) W_O (mlp_step 2) h₀' 4 0 =
       fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) W_O (mlp_step 2) h₀ 4 0))

```

### `D28` — D28 (`D24 × D27 × O29 × A28 × D15` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — 146th Lean file): — Exponential-Rate `Muon` `Label-Smoothing` `CE`/`KL` Stability, Quintuple-Ball `
*File*: `TheoryLab/NNSubRiemannian/D28MuonLSKLExpAndSwiGLURate.lean` (505 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_ls_kl_exp_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h α c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let ps := smoothLabel α p
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, SpecLe (W_lm t) (B t)) ∧
    (∀ t : ℕ, |ceLoss ps (z t) - ceLoss ps (z' t)| ≤ 2 * ε_h * B t) ∧
    (∀ t : ℕ, 0 ≤ klDiv ps (smaxVec (z t))) ∧
    (∀ t : ℕ, |klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t))| ≤ 2 * ε_h * B t) ∧
    (∀ t : ℕ, ceLoss ps (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c) ∧
    (∀ t : ℕ, |ceLoss ps (fun j => logitSoftcap27 c (z t j)) -
      ceLoss ps (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h * B t)

theorem muon_concat_mha_swiglu_exp_entry_bound {H T d d_v d_ff L : ℕ}
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : 1 / lam_o ≤ R_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_v) (hRv : 1 / lam_v ≤ R_v)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_v * lam_v) • W_V ℓ hd t + η_v • U_V ℓ hd t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : 1 / lam_g ≤ R_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : 1 / lam_u ≤ R_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : 1 / lam_d ≤ R_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => fullMHACatBlockStack ε α α (z t) (V_step t) (WO_step t) (mlp_step t) h₀
    let h' := fun t => fullMHACatBlockStack ε α α (z t) (V_step t) (WO_step t) (mlp_step t) h₀'
    let B_o : ℕ → ℝ := fun t => 1 / lam_o + Real.exp (-((t : ℝ) * (η_o * lam_o))) * (R_o - 1 / lam_o)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v - 1 / lam_v)
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d - 1 / lam_d)
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_o t * Real.sqrt (H : ℝ) * B_v t + B_d t * B_g t * B_u t) ∧
    (∀ t : ℕ, ∀ ε_o ε_v ε_g ε_u ε_d : ℝ,
      0 < ε_o → 0 < ε_v → 0 < ε_g → 0 < ε_u → 0 < ε_d →
      R_o - 1 / lam_o ≤ ε_o * Real.exp ((t : ℝ) * (η_o * lam_o)) →
      R_v - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      R_g - 1 / lam_g ≤ ε_g * Real.exp ((t : ℝ) * (η_g * lam_g)) →
      R_u - 1 / lam_u ≤ ε_u * Real.exp ((t : ℝ) * (η_u * lam_u)) →
      R_d - 1 / lam_d ≤ ε_d * Real.exp ((t : ℝ) * (η_d * lam_d)) →
      ∀ i : Fin T, ‖h t L i‖ ≤
        ‖h₀ i‖ + (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) +
          (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem causal_softcap_uniform_anti_collapse {T : ℕ} {c : ℝ} (hc : 0 < c)
    (z : ℕ → Fin T → ℝ) (i j : Fin T) (hi : 1 ≤ i.val) (hj : j ≤ i) :
    ∀ t : ℕ,
      causalSmax (fun k => logitSoftcap27 c (z t k)) i j ≤
        Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) ∧
      Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) < 1 ∧
      (i.val : ℝ) / (Real.exp (2 * c) + (i.val : ℝ)) ≤
        1 - causalSmax (fun k => logitSoftcap27 c (z t k)) i j

theorem muon_ls_swiglu_d28_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let ps := smoothLabel (1 / 4) (![0, 0, 0, 1] : Fin 4 → ℝ)
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     |ceLoss ps (z 2) - ceLoss ps (z' 2)| ≤ 1 + Real.exp (-(1 / 2 : ℝ)) ∧
     |klDiv ps (smaxVec (z 2)) - klDiv ps (smaxVec (z' 2))| ≤ 1 + Real.exp (-(1 / 2 : ℝ)) ∧
     ceLoss ps (fun j => logitSoftcap27 2 (z 2 j)) ≤ Real.log 4 + 4) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_O0 : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 1 else 0
     let c1 : ℕ → ℝ := fun t => (1 / 2 : ℝ) ^ t * 2 + (1 - (1 / 2 : ℝ) ^ t) * 1
     let cD : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let rV : ℝ := 1 - 1 / (2 * Real.sqrt 2)
     let cV : ℕ → ℝ := fun t => rV ^ t * (2 * Real.sqrt 2) + (1 - rV ^ t) * Real.sqrt 2
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := fun _ t => c1 t • W_O0
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => cV t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ t => cD t • W_d0
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     let B1 : ℝ := 1 + Real.exp (-1)
     let Bv : ℝ := Real.sqrt 2 * (1 + Real.exp (-(1 / Real.sqrt 2)))
     let Bd : ℝ := 2 + 2 * Real.exp (-(1 / 2 : ℝ))
     (∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (WO_step 2) (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + B1 * Real.sqrt 2 * Bv + Bd * B1 * B1) ∧
     fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (WO_step 2) (mlp_step 2) h₀' 4 0 =
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (WO_step 2) (mlp_step 2) h₀ 4 0) ∧
    (∀ t : ℕ,
      causalSmax (fun k => logitSoftcap27 1 ((![0, 0, (t : ℝ) + 100] : Fin 3 → ℝ) k)) 2 2 ≤
        Real.exp 2 / (Real.exp 2 + 2) ∧
      2 / (Real.exp 2 + 2) ≤
        1 - causalSmax (fun k => logitSoftcap27 1 ((![0, 0, (t : ℝ) + 100] : Fin 3 → ℝ) k)) 2 2)

```

### `D29` — D29 (`D24 × D28 × O30 × A29` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **150th Lean File Milestone!**): — Exponential-Rate `Muon` `Z-Loss` Drift Control, Geometric `Z-Loss` Shi
*File*: `TheoryLab/NNSubRiemannian/D29MuonZLossExpAndGQAEntry.lean` (470 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_zloss_drift_exp_rate {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα : 0 < α_z)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, SpecLe (W_lm t) (B t)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j| ≤ R_h * B t) ∧
    (∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h * B t) ∧
    (∀ t : ℕ, zLoss α_z (z t) ≤ α_z * (Real.log (V : ℝ) + R_h * B t) ^ 2) ∧
    (∀ t : ℕ,
      ∑ j : Fin V, |(smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j| ≤
        2 + 2 * α_z * (Real.log (V : ℝ) + R_h * B t))

theorem zloss_shift_centering_exp_rate {V : ℕ} (hV : 1 ≤ V) {α_z η : ℝ}
    (hα : 0 < α_z) (_hη : 0 < η) (hηα : 2 * η * α_z ≤ 1)
    (z : Fin V → ℝ) (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hstep : ∀ t : ℕ, c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))) :
    (∀ t : ℕ, |lseVec (fun j => z j + c t)| ≤
      Real.exp (-((t : ℝ) * (2 * η * α_z))) * |lseVec z|) ∧
    (∀ t : ℕ, zLoss α_z (fun j => z j + c t) ≤
      Real.exp (-((t : ℝ) * (4 * η * α_z))) * zLoss α_z z) ∧
    (∀ t : ℕ, ∀ ε_z : ℝ, 0 < ε_z →
      |lseVec z| ≤ ε_z * Real.exp ((t : ℝ) * (2 * η * α_z)) →
      |lseVec (fun j => z j + c t)| ≤ ε_z)

theorem muon_gqa_swiglu_exp_entry_bound {H H_kv T d d_v d_ff L : ℕ}
    (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d)
    (grp : Fin H → Fin H_kv)
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : 1 / lam_o ≤ R_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : 1 / lam_v ≤ R_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : 1 / lam_g ≤ R_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : 1 / lam_u ≤ R_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : 1 / lam_d ≤ R_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => fullMHACatBlockStack ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀
    let h' := fun t => fullMHACatBlockStack ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀'
    let B_o : ℕ → ℝ := fun t => 1 / lam_o + Real.exp (-((t : ℝ) * (η_o * lam_o))) * (R_o - 1 / lam_o)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v - 1 / lam_v)
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d - 1 / lam_d)
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_o t * Real.sqrt (H : ℝ) * B_v t + B_d t * B_g t * B_u t) ∧
    (∀ t : ℕ, ∀ ε_o ε_v ε_g ε_u ε_d : ℝ,
      0 < ε_o → 0 < ε_v → 0 < ε_g → 0 < ε_u → 0 < ε_d →
      R_o - 1 / lam_o ≤ ε_o * Real.exp ((t : ℝ) * (η_o * lam_o)) →
      R_v - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      R_g - 1 / lam_g ≤ ε_g * Real.exp ((t : ℝ) * (η_g * lam_g)) →
      R_u - 1 / lam_u ≤ ε_u * Real.exp ((t : ℝ) * (η_u * lam_u)) →
      R_d - 1 / lam_d ≤ ε_d * Real.exp ((t : ℝ) * (η_d * lam_d)) →
      ∀ i : Fin T, ‖h t L i‖ ≤
        ‖h₀ i‖ + (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) +
          (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem muon_zloss_gqa_d29_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     |lseVec (z 2)| ≤ Real.log 4 + 1 + Real.exp (-(1 / 2 : ℝ)) ∧
     ∑ j : Fin 4, |(smaxVec (z 2) j - p j) + 2 * (1 / 4 : ℝ) * lseVec (z 2) * smaxVec (z 2) j| ≤
       2 + (Real.log 4 + 1 + Real.exp (-(1 / 2 : ℝ))) / 2) ∧
    (let z : Fin 4 → ℝ := ![2, 2, 2, 2]
     let c : ℕ → ℝ := Nat.rec 0 (fun _ ct => ct - (1 / 2 : ℝ) * (2 * (1 / 4 : ℝ) * (lseVec z + ct)))
     |lseVec (fun j => z j + c 4)| ≤ Real.exp (-1) * (2 + Real.log 4)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 1 else 0
     let c1 : ℕ → ℝ := fun t => (1 / 2 : ℝ) ^ t * 2 + (1 - (1 / 2 : ℝ) ^ t) * 1
     let cD : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := fun _ t => c1 t • W_O0
     let W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => c1 t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ t => cD t • W_d0
     let V_kv_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 4 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     let B1 : ℝ := 1 + Real.exp (-1)
     let Bd : ℝ := 2 + 2 * Real.exp (-(1 / 2 : ℝ))
     (((2 * 2 * 2 : ℕ) : ℝ) / ((4 * 2 * 2 : ℕ) : ℝ) = 1 / 2) ∧
     (∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 2 * B1 ^ 2 + Bd * B1 ^ 2) ∧
     fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) h₀' 4 0 =
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) h₀ 4 0)

```

### `D30` — D30 (`D29 × O31 × A30` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **30th `D` milestone, 154th Lean file!**): — Exponential-Rate `Muon` `CE + Z-Loss` Hessian Entry to Global PSD,
*File*: `TheoryLab/NNSubRiemannian/D30MuonZLossConvexifyAndSWAEntry.lean` (671 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_ce_zloss_hessian_exp_rate {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p_tgt i) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h * B t) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v| ≤
        ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + R_h * B t)) * ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ t : ℕ,
      2 * α_z * (Real.log (V : ℝ) + R_h / lam) < 1 →
      2 * α_z * R_h * (R₀ - 1 / lam) ≤
        (1 - 2 * α_z * (Real.log (V : ℝ) + R_h / lam)) * Real.exp ((t : ℝ) * (η * lam)) →
      ∀ v : Fin V → ℝ, 0 ≤ ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v)

theorem zloss_shift_convexification_exp_rate {V : ℕ} (hV : 1 ≤ V) {α_z η : ℝ}
    (hα : 0 < α_z) (hη : 0 < η) (hηα : 2 * η * α_z ≤ 1)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (z : Fin V → ℝ) (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hstep : ∀ t : ℕ, c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))) :
    (∀ t : ℕ, ∀ v : Fin V → ℝ, ceFisherQuad (fun j => z j + c t) v = ceFisherQuad z v) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (fun j => z j + c t) v + zLossHessQuad α_z (fun j => z j + c t) v| ≤
        ((1 / 2) + 2 * α_z * (1 + Real.exp (-((t : ℝ) * (2 * η * α_z))) * |lseVec z|)) *
          ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ t : ℕ, 2 * α_z * |lseVec z| ≤ Real.exp ((t : ℝ) * (2 * η * α_z)) →
      ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (fun j => z j + c t) v + zLossHessQuad α_z (fun j => z j + c t) v)

theorem muon_swa_gqa_swiglu_exp_entry_bound {H H_kv T d d_v d_ff L : ℕ} (W : ℕ)
    (hT : 1 ≤ T) (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d)
    (grp : Fin H → Fin H_kv)
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : 1 / lam_o ≤ R_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : 1 / lam_v ≤ R_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : 1 / lam_g ≤ R_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : 1 / lam_u ≤ R_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : 1 / lam_d ≤ R_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_window : ∀ t ℓ u u' i,
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => swaMHACatBlockStack W ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀
    let h' := fun t => swaMHACatBlockStack W ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀'
    let B_o : ℕ → ℝ := fun t => 1 / lam_o + Real.exp (-((t : ℝ) * (η_o * lam_o))) * (R_o - 1 / lam_o)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v - 1 / lam_v)
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d - 1 / lam_d)
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
      ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) ≤
      ((W + 1 : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_o t * Real.sqrt (H : ℝ) * B_v t + B_d t * B_g t * B_u t) ∧
    (∀ t : ℕ, ∀ ε_o ε_v ε_g ε_u ε_d : ℝ,
      0 < ε_o → 0 < ε_v → 0 < ε_g → 0 < ε_u → 0 < ε_d →
      R_o - 1 / lam_o ≤ ε_o * Real.exp ((t : ℝ) * (η_o * lam_o)) →
      R_v - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      R_g - 1 / lam_g ≤ ε_g * Real.exp ((t : ℝ) * (η_g * lam_g)) →
      R_u - 1 / lam_u ≤ ε_u * Real.exp ((t : ℝ) * (η_u * lam_u)) →
      R_d - 1 / lam_d ≤ ε_d * Real.exp ((t : ℝ) * (η_d * lam_d)) →
      ∀ i : Fin T, ‖h t L i‖ ≤
        ‖h₀ i‖ + (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) +
          (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)) ∧
    (∀ t K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t K j = h t K j) ∧
    (∀ t K i, (∀ j : Fin T, (i.val ≤ j.val + K * W ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
      h' t K i = h t K i)

theorem muon_zloss_convexify_swa_d30_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     (∀ v : Fin 4 → ℝ,
       |ceFisherQuad (z 2) v + zLossHessQuad (1 / 8) (z 2) v| ≤
         ((1 / 2) + (1 / 4) * (1 + Real.log 4 + 1 + Real.exp (-(1 / 2 : ℝ)))) *
           ∑ i : Fin 4, (v i) ^ 2) ∧
     (∀ v : Fin 4 → ℝ, 0 ≤ ceFisherQuad (z 2) v + zLossHessQuad (1 / 8) (z 2) v)) ∧
    (let z : Fin 2 → ℝ := ![-6, -6]
     let v : Fin 2 → ℝ := ![1, -1]
     let c : ℕ → ℝ := Nat.rec 0 (fun _ ct => ct - (1 / 2 : ℝ) * (2 * (1 / 4 : ℝ) * (lseVec z + ct)))
     ceFisherQuad (fun j => z j + c 0) v + zLossHessQuad (1 / 4) (fun j => z j + c 0) v < 0 ∧
     ∀ w : Fin 2 → ℝ,
       0 ≤ ceFisherQuad (fun j => z j + c 4) w + zLossHessQuad (1 / 4) (fun j => z j + c 4) w) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 1 else 0
     let c1 : ℕ → ℝ := fun t => (1 / 2 : ℝ) ^ t * 2 + (1 - (1 / 2 : ℝ) ^ t) * 1
     let cD : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := fun _ t => c1 t • W_O0
     let W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => c1 t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ t => cD t • W_d0
     let V_kv_step : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 5 → Fin 4 → Fin 5 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     let h_stale : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![999, 999], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     let h_fut : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![999, 999]]
     let B1 : ℝ := 1 + Real.exp (-1)
     let Bd : ℝ := 2 + 2 * Real.exp (-(1 / 2 : ℝ))
     (((min 5 (1 + 1) * 2 * 2 : ℕ) : ℝ) / ((5 * 4 * 2 : ℕ) : ℝ) = 1 / 5) ∧
     (∀ i : Fin 5,
       ‖swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 2 * B1 ^ 2 + Bd * B1 ^ 2) ∧
     (∀ t : ℕ,
       swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h_stale 1 2 =
         swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 1 2) ∧
     (∀ t : ℕ, ∀ j : Fin 5, j ≤ 3 →
       swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h_fut 4 j =
         swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 j))

```

### `D31` — D31 (`D30 × D24 × O32 × A31` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **158th Lean file!**): — Exponential-Rate `Muon` `SWA` Score-to-Output Jacobian, Finite-Time `β`-Scaled `
*File*: `TheoryLab/NNSubRiemannian/D31MuonSWAJacTempExpAndQKV.lean` (540 lines | 4 theorems, 1 lemmas, 0 defs)

```lean
theorem muon_swa_score_jacobian_exp_rate {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 R_x : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z u : Fin T → ℝ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let p : Fin T → ℝ := swaCausalSmax W z i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p j * (u j - μ)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (B_v t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => z k + s * u k) (V t) i) (D t) 0) ∧
    (∀ t : ℕ, ∀ c : ℝ, u = (fun _ => c) → D t = 0) ∧
    (∀ t : ℕ, (∀ j ∈ Win, u j = 0) → D t = 0) ∧
    (∀ t : ℕ, ‖D t‖ ≤ (R_x * B_v t / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ t : ℕ, ∀ ε_v : ℝ, 0 < ε_v →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖D t‖ ≤ (R_x * (1 / lam_v + ε_v) / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2))

theorem muon_temp_ce_zloss_hessian_exp_rate {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h β α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hβ : 0 < β) (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let zβ : ℕ → Fin V → ℝ := fun t k => β * z t k
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, |lseVec (zβ t)| ≤ Real.log (V : ℝ) + β * R_h * B t) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k)| ≤
        β ^ 2 * ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h * B t)) *
          ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ t : ℕ,
      2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) < 1 →
      2 * α_z * β * R_h * (R₀ - 1 / lam) ≤
        (1 - 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam)) * Real.exp ((t : ℝ) * (η * lam)) →
      ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k))

theorem muon_swa_qk_input_jacobian_exp_rate {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 R_x R_k δ_q : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q ≤ R_q0) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k ≤ R_k0) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z : ℕ → Fin T → ℝ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let B_q : ℕ → ℝ := fun t => 1 / lam_q + Real.exp (-((t : ℝ) * (η_q * lam_q))) * (R_q0 - 1 / lam_q)
    let B_k : ℕ → ℝ := fun t => 1 / lam_k + Real.exp (-((t : ℝ) * (η_k * lam_k))) * (R_k0 - 1 / lam_k)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (z t) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (u t j - μ t)) • V t j
    (∀ t : ℕ, ∀ j ∈ Win, |u t j| ≤ δ_q * R_k * B_q t * B_k t) ∧
    (∀ t : ℕ,
      ‖D t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        B_v t * B_q t * B_k t * δ_q) ∧
    (∀ t : ℕ, ∀ ε_q ε_k ε_v : ℝ, 0 < ε_q → 0 < ε_k → 0 < ε_v →
      R_q0 - 1 / lam_q ≤ ε_q * Real.exp ((t : ℝ) * (η_q * lam_q)) →
      R_k0 - 1 / lam_k ≤ ε_k * Real.exp ((t : ℝ) * (η_k * lam_k)) →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖D t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / lam_v + ε_v) * (1 / lam_q + ε_q) * (1 / lam_k + ε_k) * δ_q)

theorem muon_swa_jac_temp_d31_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD31 3 2
     let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((4 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * (1 / 2)) • W + (1 / 2 : ℝ) • E)
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![999, 999], e2 ![1, 0], e2 ![0, 1], e2 ![999, 999]]
     let Win := swaWin (T := 4) 1 2
     let p := swaCausalSmax 1 z 2
     let μ := ∑ j ∈ Win, p j * u j
     ‖∑ j ∈ Win, (p j * (u j - μ)) • rectMatToEuclLin (W_V 2) (x j)‖ ≤
       2 + 2 * Real.exp (-(1 / 2))) ∧
    (let E := rectEmbedD31 4 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
       Nat.rec ((2 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let h : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0]
     let z2 : Fin 4 → ℝ := fun k => (2 : ℝ) * (W_lm 2).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h) k
     ∀ v : Fin 4 → ℝ,
       0 ≤ ceFisherQuad z2 (fun k => (2 : ℝ) * v k) +
         zLossHessQuad (1 / 16) z2 (fun k => (2 : ℝ) * v k)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD31 3 2
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((2 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let z : ℕ → Fin 5 → ℝ := fun _ _ => 0
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let p : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (z t) 3
     let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
     ‖∑ j ∈ Win, (p 2 j * (u 2 j - μ 2)) • rectMatToEuclLin (W_Q 2) (x j)‖ ≤
       (1 + Real.exp (-1)) ^ 3 / 2)

```

### `D32` — D32 (`D31 × D24 × O33 × A32` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **162nd Lean file!**): — Exponential-Rate `Muon` Soft-Capped `SWA` `sech²`-Damped Jacobian, `RMSNorm-ε → 
*File*: `TheoryLab/NNSubRiemannian/D32MuonSoftcapRMSNormExp.lean` (445 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_softcap_swa_jacobian_exp_rate {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 c R_x κ : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z u : Fin T → ℝ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hκ : ∀ j ∈ swaWin W i, 1 / Real.cosh (z j / c) ^ 2 ≤ κ) :
    let Win := swaWin W i
    let zsc : Fin T → ℝ := fun k => logitSoftcap27 c (z k)
    let psc : Fin T → ℝ := swaCausalSmax W zsc i
    let w : Fin T → ℝ := fun k => (1 / Real.cosh (z k / c) ^ 2) * u k
    let μsc : ℝ := ∑ j ∈ Win, psc j * w j
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc j * (w j - μsc)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (B_v t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => logitSoftcap27 c (z k + s * u k)) (V t) i)
        (Dsc t) 0) ∧
    (∀ t : ℕ, ‖Dsc t‖ ≤ (R_x * κ * B_v t / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ t : ℕ, ∀ ε_v : ℝ, 0 < ε_v →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖Dsc t‖ ≤ (R_x * κ * (1 / lam_v + ε_v) / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2))

theorem muon_rmsnorm_linear_jacobian_exp_rate {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Drms
    (∀ t : ℕ, SpecLe (W t) (B t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))) (Dlin t) 0) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ B t * ‖v‖ / r) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ B t * ‖v‖ / Real.sqrt ε) ∧
    (v = x → ∀ t : ℕ, ‖Dlin t‖ ≤ B t * ε * ‖x‖ / r ^ 3) ∧
    (∀ t : ℕ, ∀ ε_w : ℝ, 0 < ε_w →
      R₀ - 1 / lam ≤ ε_w * Real.exp ((t : ℝ) * (η * lam)) →
      ‖Dlin t‖ ≤ (1 / lam + ε_w) * ‖v‖ / r)

theorem muon_softcap_swa_qkv_exp_rate {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 c R_x R_k δ_q κ : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q ≤ R_q0) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k ≤ R_k0) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z : ℕ → Fin T → ℝ)
    (hκ : ∀ t : ℕ, ∀ j ∈ swaWin W i, 1 / Real.cosh (z t j / c) ^ 2 ≤ κ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let B_q : ℕ → ℝ := fun t => 1 / lam_q + Real.exp (-((t : ℝ) * (η_q * lam_q))) * (R_q0 - 1 / lam_q)
    let B_k : ℕ → ℝ := fun t => 1 / lam_k + Real.exp (-((t : ℝ) * (η_k * lam_k))) * (R_k0 - 1 / lam_k)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let psc : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (fun m => logitSoftcap27 c (z t m)) i
    let w : ℕ → Fin T → ℝ := fun t j => (1 / Real.cosh (z t j / c) ^ 2) * u t j
    let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc t j * (w t j - μsc t)) • V t j
    (∀ t : ℕ,
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        B_v t * B_q t * B_k t * δ_q) ∧
    (∀ t : ℕ, ∀ ε_q ε_k ε_v : ℝ, 0 < ε_q → 0 < ε_k → 0 < ε_v →
      R_q0 - 1 / lam_q ≤ ε_q * Real.exp ((t : ℝ) * (η_q * lam_q)) →
      R_k0 - 1 / lam_k ≤ ε_k * Real.exp ((t : ℝ) * (η_k * lam_k)) →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / lam_v + ε_v) * (1 / lam_q + ε_q) * (1 / lam_k + ε_k) * δ_q)

theorem muon_softcap_rmsnorm_d32_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD32
     let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((4 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * (1 / 2)) • W + (1 / 2 : ℝ) • E)
     let z : Fin 4 → ℝ := ![0, 10, 10, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![999,999], e2 ![1,0], e2 ![0,1], e2 ![999,999]]
     let Win := swaWin (T := 4) 1 2
     let psc := swaCausalSmax 1 (fun k => logitSoftcap27 1 (z k)) 2
     let w : Fin 4 → ℝ := fun k => (1 / Real.cosh (z k / 1) ^ 2) * u k
     let μsc := ∑ j ∈ Win, psc j * w j
     ‖∑ j ∈ Win, (psc j * (w j - μsc)) • rectMatToEuclLin (W_V 2) (x j)‖ ≤
       4 * Real.exp (-20) * (2 + 2 * Real.exp (-(1 / 2)))) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD32
     let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((4 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * (1 / 2)) • W + (1 / 2 : ℝ) • E)
     let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
     let v_orth : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let D_orth := r⁻¹ • (v_orth - ((r ^ 2)⁻¹ * inner ℝ x v_orth) • x)
     let D_rad := r⁻¹ • (x - ((r ^ 2)⁻¹ * inner ℝ x x) • x)
     ‖rectMatToEuclLin (W 2) D_orth‖ ≤ (2 + 2 * Real.exp (-(1 / 2))) / Real.sqrt 2 ∧
     ‖rectMatToEuclLin (W 2) D_rad‖ ≤ (2 + 2 * Real.exp (-(1 / 2))) / (2 * Real.sqrt 2)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD32
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((2 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let z : ℕ → Fin 5 → ℝ := fun _ => ![0, 10, 10, 10, 0]
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let psc : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (fun m => logitSoftcap27 1 (z t m)) 3
     let w : ℕ → Fin 5 → ℝ := fun t j => (1 / Real.cosh (z t j / 1) ^ 2) * u t j
     let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
     ‖∑ j ∈ Win, (psc 2 j * (w 2 j - μsc 2)) • rectMatToEuclLin (W_Q 2) (x j)‖ ≤
       2 * Real.exp (-20) * (1 + Real.exp (-1)) ^ 3)

```

### `D33` — D33 (`D32 × D24 × O34 × A33` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **166th Lean file!**): — Exponential-Rate `Muon` Dimension-Free `SwiGLU` Jacobian, `Pre-Norm` `L`-Layer S
*File*: `TheoryLab/NNSubRiemannian/D33MuonSwiGLUPreNormExp.lean` (549 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_swiglu_jacobian_exp_rate {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g0 η_u lam_u R_u0 η_d lam_d R_d0 : ℝ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g0) (hRg0 : 1 / lam_g ≤ R_g0) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u0) (hRu0 : 1 / lam_u ≤ R_u0) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d0) (hRd0 : 1 / lam_d ≤ R_d0) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (u v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g0 - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u0 - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d0 - 1 / lam_d)
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t v k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t v k)))
    (∀ t : ℕ, SpecLe (W_gate t) (B_g t) ∧ SpecLe (W_up t) (B_u t) ∧ SpecLe (W_down t) (B_d t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swigluFFN (Wg t) (Wu t) (Wd t) (u + s • v)) (Dffn t) 0) ∧
    (∀ t : ℕ, ‖Dffn t‖ ≤ (9 / 4) * B_d t * B_g t * B_u t * ‖u‖ * ‖v‖) ∧
    (∀ t : ℕ, ∀ ε_g ε_u ε_d : ℝ, 0 < ε_g → 0 < ε_u → 0 < ε_d →
      R_g0 - 1 / lam_g ≤ ε_g * Real.exp ((t : ℝ) * (η_g * lam_g)) →
      R_u0 - 1 / lam_u ≤ ε_u * Real.exp ((t : ℝ) * (η_u * lam_u)) →
      R_d0 - 1 / lam_d ≤ ε_d * Real.exp ((t : ℝ) * (η_d * lam_d)) →
      ‖Dffn t‖ ≤ (9 / 4) * (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u) * ‖u‖ * ‖v‖)

theorem muon_prenorm_stack_exp_rate {m d L : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (G : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (D_F : ℕ → EuclideanSpace ℝ (Fin d))
    {η lam R₀ ε L_F : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (hLF : 0 ≤ L_F) (hL : 1 ≤ L)
    (x v : EuclideanSpace ℝ (Fin d))
    (hG_deriv : ∀ t : ℕ,
      HasDerivAt (fun s : ℝ => G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (D_F t) 0)
    (hG_bound : ∀ t : ℕ,
      ‖D_F t‖ ≤ L_F * ‖rectMatToEuclLin (W t)
        ((Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ •
          (v - ((Real.sqrt (‖x‖ ^ 2 + ε) ^ 2)⁻¹ * inner ℝ x v) • x))‖) :
    let α : ℝ := 1 / (L : ℝ)
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • D_F t
    (∀ t : ℕ, SpecLe (W t) (B t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (Dblock t) 0) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + L_F * B t / ((L : ℝ) * r)) * ‖v‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + L_F * B t / ((L : ℝ) * Real.sqrt ε)) * ‖v‖) ∧
    (∀ t : ℕ, (1 + L_F * B t / ((L : ℝ) * Real.sqrt ε)) ^ L ≤
      Real.exp (L_F * B t / Real.sqrt ε)) ∧
    (∀ t : ℕ, ∀ ε_w : ℝ, 0 < ε_w →
      R₀ - 1 / lam ≤ ε_w * Real.exp ((t : ℝ) * (η * lam)) →
      let Be : ℝ := 1 / lam + ε_w
      ‖Dblock t‖ ≤ (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) * ‖v‖ ∧
      (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (L_F * Be / Real.sqrt ε) ∧
      (∀ v_seq : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ ℓ < L, ‖v_seq (ℓ + 1)‖ ≤ (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) * ‖v_seq ℓ‖) →
        ‖v_seq L‖ ≤ Real.exp (L_F * Be / Real.sqrt ε) * ‖v_seq 0‖))

theorem muon_swiglu_prenorm_block_exp_rate {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g0 η_u lam_u R_u0 η_d lam_d R_d0 ε α : ℝ} {L : ℕ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g0) (hRg0 : 1 / lam_g ≤ R_g0) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u0) (hRu0 : 1 / lam_u ≤ R_u0) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d0) (hRd0 : 1 / lam_d ≤ R_d0) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (hε : 0 < ε) (hL : 1 ≤ L) (x v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g0 - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u0 - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d0 - 1 / lam_d)
    let K : ℕ → ℝ := fun t => (9 / 4) * B_d t * B_g t * B_u t
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let u : EuclideanSpace ℝ (Fin d) := rmsNormEpsVec ε x
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t Drms k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t Drms k)))
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • Dffn t
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • swigluFFN (Wg t) (Wu t) (Wd t) (rmsNormEpsVec ε (x + s • v)))
        (Dblock t) 0) ∧
    (∀ t : ℕ, ‖Dffn t‖ ≤ K t * ‖Drms‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + |α| * K t / r) * ‖v‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + |α| * K t / Real.sqrt ε) * ‖v‖) ∧
    (∀ t : ℕ, (1 + K t / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (K t / Real.sqrt ε)) ∧
    (∀ t : ℕ, ∀ ε_g ε_u ε_d : ℝ, 0 < ε_g → 0 < ε_u → 0 < ε_d →
      R_g0 - 1 / lam_g ≤ ε_g * Real.exp ((t : ℝ) * (η_g * lam_g)) →
      R_u0 - 1 / lam_u ≤ ε_u * Real.exp ((t : ℝ) * (η_u * lam_u)) →
      R_d0 - 1 / lam_d ≤ ε_d * Real.exp ((t : ℝ) * (η_d * lam_d)) →
      let Ke : ℝ := (9 / 4) * (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)
      ‖Dblock t‖ ≤ (1 + |α| * Ke / r) * ‖v‖ ∧
      ‖Dblock t‖ ≤ (1 + |α| * Ke / Real.sqrt ε) * ‖v‖ ∧
      (1 + Ke / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (Ke / Real.sqrt ε))

theorem muon_swiglu_prenorm_d33_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let Wg : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • rectEmbed32D33
    let Wu : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • rectSwap32D33
    let Wd : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectProj23D33
    let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    (Wg 0 ≠ Wu 0 ∧ ¬ SpecLe (Wg 0) 1 ∧ ¬ SpecLe (Wd 0) 2) ∧
    (let Lwg := rectMatToEuclLin (Wg 2)
     let Lwu := rectMatToEuclLin (Wu 2)
     let Lwd := rectMatToEuclLin (Wd 2)
     let Dffn2 := Lwd (e3 (fun k =>
       siluDeriv33 (Lwg x k) * (Lwg v k) * (Lwu x k) + silu28 (Lwg x k) * (Lwu v k)))
     ‖Dffn2‖ ≤ 243 / 16) ∧
    (let Wl : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectEmbed32D33
     let G : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
       fun _ y => rectMatToEuclLin rectProj23D33 y
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     let D_F2 := G 2 (rectMatToEuclLin (Wl 2) Drms)
     ‖v + (1 / (4 : ℝ)) • D_F2‖ ≤ 7 / 4 ∧ (7 / 4 : ℝ) ^ 4 ≤ Real.exp 3) ∧
    (let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let u := rmsNormEpsVec 1 x
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     let Lwg := rectMatToEuclLin (Wg 2)
     let Lwu := rectMatToEuclLin (Wu 2)
     let Lwd := rectMatToEuclLin (Wd 2)
     let Dffn2 := Lwd (e3 (fun k =>
       siluDeriv33 (Lwg u k) * (Lwg Drms k) * (Lwu u k) + silu28 (Lwg u k) * (Lwu Drms k)))
     ‖v + (1 / (4 : ℝ)) • Dffn2‖ ≤ 307 / 64 ∧
     (1 + (243 / 64 : ℝ)) ^ 4 ≤ Real.exp (243 / 16))

```

### `D34` — D34 (`D33 × D24 × O35 × A34` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **170th Lean file milestone!**): — Exponential-Rate `Muon` `QK-Norm` Score Sensitivity, Triple-Ball `QK-N
*File*: `TheoryLab/NNSubRiemannian/D34MuonQKNormRoPESWAExp.lean` (449 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_qknorm_logit_exp_rate {F d : ℕ}
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 ε s : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q ≤ R_q0) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k ≤ R_k0) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hε : 0 < ε) (hs : 0 < s)
    (x_q x_k δ_q δ_k : EuclideanSpace ℝ (Fin d)) :
    let B_q : ℕ → ℝ := fun t => 1 / lam_q + Real.exp (-((t : ℝ) * (η_q * lam_q))) * (R_q0 - 1 / lam_q)
    let B_k : ℕ → ℝ := fun t => 1 / lam_k + Real.exp (-((t : ℝ) * (η_k * lam_k))) * (R_k0 - 1 / lam_k)
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let k : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) x_k
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let v : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) δ_k
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → ℝ := fun t => Real.sqrt (‖k t‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rk t)⁻¹ • (v t - (((rk t) ^ 2)⁻¹ * inner ℝ (k t) (v t)) • k t)
    let dz : ℕ → ℝ :=
      fun t => (inner ℝ (Dq t) (rmsNormEpsVec ε (k t)) +
        inner ℝ (rmsNormEpsVec ε (q t)) (Dk t)) / s
    (∀ t : ℕ, SpecLe (W_Q t) (B_q t) ∧ SpecLe (W_K t) (B_k t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun τ : ℝ =>
        inner ℝ (rmsNormEpsVec ε (rectMatToEuclLin (W_Q t) (x_q + τ • δ_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin (W_K t) (x_k + τ • δ_k))) / s) (dz t) 0) ∧
    (∀ t : ℕ, |dz t| ≤ (B_q t * ‖δ_q‖ + B_k t * ‖δ_k‖) / (s * Real.sqrt ε)) ∧
    (∀ t : ℕ, ∀ ε_q ε_k : ℝ, 0 < ε_q → 0 < ε_k →
      R_q0 - 1 / lam_q ≤ ε_q * Real.exp ((t : ℝ) * (η_q * lam_q)) →
      R_k0 - 1 / lam_k ≤ ε_k * Real.exp ((t : ℝ) * (η_k * lam_k)) →
      |dz t| ≤ ((1 / lam_q + ε_q) * ‖δ_q‖ + (1 / lam_k + ε_k) * ‖δ_k‖) / (s * Real.sqrt ε))

theorem muon_qknorm_rope_swa_qkv_exp_rate {T F d d_v : ℕ} (W : ℕ) (i : Fin T)
    (ω : Fin F → ℝ) {ω_max ε s R_x δ_k_max : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q ≤ R_q0) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k ≤ R_k0) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos : Fin T → ℝ)
    (x_q δ_q : EuclideanSpace ℝ (Fin d))
    (x δ_k : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hδk : ∀ j ∈ swaWin W i, ‖δ_k j‖ ≤ δ_k_max) :
    let Win := swaWin W i
    let B_q : ℕ → ℝ := fun t => 1 / lam_q + Real.exp (-((t : ℝ) * (η_q * lam_q))) * (R_q0 - 1 / lam_q)
    let B_k : ℕ → ℝ := fun t => 1 / lam_k + Real.exp (-((t : ℝ) * (η_k * lam_k))) * (R_k0 - 1 / lam_k)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let k : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (x j)
    let v : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (δ_k j)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → Fin T → ℝ := fun t j => Real.sqrt (‖k t j‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => (rk t j)⁻¹ • (v t j - (((rk t j) ^ 2)⁻¹ * inner ℝ (k t j) (v t j)) • k t j)
    let zt : ℕ → ℝ → Fin T → ℝ := fun t τ j =>
      inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t + τ • u t)))
        (rmsNormEpsVec ε (k t j + τ • v t j)) / s
    let dz : ℕ → Fin T → ℝ := fun t j =>
      (inner ℝ (ropeF ω (pos i - pos j) (Dq t)) (rmsNormEpsVec ε (k t j)) +
        inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t))) (Dk t j)) / s
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (zt t 0) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * dz t j
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (dz t j - μ t)) • V t j
    (∀ t : ℕ, HasDerivAt (fun τ : ℝ => swaCausalAttnOut W (zt t τ) (V t) i) (Dout t) 0) ∧
    (∀ t : ℕ,
      ‖Dout t‖ ≤ (R_x * B_v t * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (s * Real.sqrt (2 * ε))) * (B_q t * ‖δ_q‖ + B_k t * δ_k_max)) ∧
    (∀ t : ℕ, ∀ ε_q ε_k ε_v : ℝ, 0 < ε_q → 0 < ε_k → 0 < ε_v →
      R_q0 - 1 / lam_q ≤ ε_q * Real.exp ((t : ℝ) * (η_q * lam_q)) →
      R_k0 - 1 / lam_k ≤ ε_k * Real.exp ((t : ℝ) * (η_k * lam_k)) →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖Dout t‖ ≤ (R_x * (1 / lam_v + ε_v) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (s * Real.sqrt (2 * ε))) * ((1 / lam_q + ε_q) * ‖δ_q‖ + (1 / lam_k + ε_k) * δ_k_max))

theorem qknorm_radial_scale_vanishing {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε s α : ℝ} (hε : 0 < ε) (hs : 0 < s) (hα : 0 < α)
    (q k : E) (hq : q ≠ 0) :
    let qα : E := α • q
    let rα : ℝ := Real.sqrt (‖qα‖ ^ 2 + ε)
    let Dq : E := rα⁻¹ • (qα - ((rα ^ 2)⁻¹ * inner ℝ qα qα) • qα)
    let dz : ℝ := inner ℝ Dq (rmsNormEpsVec ε k) / s
    HasDerivAt (fun τ : ℝ =>
      inner ℝ (rmsNormEpsVec ε ((1 + τ) • qα)) (rmsNormEpsVec ε k) / s) dz 0 ∧
    |dz| ≤ (ε * ‖qα‖ / rα ^ 3) / s ∧
    (ε * ‖qα‖ / rα ^ 3) / s ≤ ε / (s * α ^ 2 * ‖q‖ ^ 2)

theorem muon_qknorm_rope_swa_d34_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let W_Q : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • matId12D34
    let W_K : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • matSwap12D34
    let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectEmbed32D34
    let ω : Fin 1 → ℝ := ![1]
    let x_q : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let δ_q : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
    let δ_k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
    let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let Win := swaWin (T := 5) 1 3
    (W_Q 0 ≠ W_K 0 ∧ ¬ SpecLe (W_Q 0) 1 ∧ ¬ SpecLe (W_V 0) 2) ∧
    (let q := rectMatToEuclLin (W_Q 2) x_q
     let u := rectMatToEuclLin (W_Q 2) δ_q
     let k := fun j => rectMatToEuclLin (W_K 2) (x j)
     let v := fun j => rectMatToEuclLin (W_K 2) (δ_k j)
     let V := fun j => rectMatToEuclLin (W_V 2) (x j)
     let rq := Real.sqrt (‖q‖ ^ 2 + 1)
     let rk := fun j => Real.sqrt (‖k j‖ ^ 2 + 1)
     let Dq := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
     let Dk := fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
     let z0 := fun j =>
       inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k j)) / Real.sqrt 2
     let dz := fun j =>
       (inner ℝ (ropeF ω (pos 3 - pos j) Dq) (rmsNormEpsVec 1 (k j)) +
         inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (Dk j)) / Real.sqrt 2
     let p := swaCausalSmax 1 z0 3
     let μ := ∑ j ∈ Win, p j * dz j
     ‖∑ j ∈ Win, (p j * (dz j - μ)) • V j‖ ≤ (9 / 2) * Real.sqrt 2) ∧
    (∀ α : ℝ, α = 2 ∨ α = 4 →
      let qα : EuclideanSpace ℝ (Fin 2) := α • x_q
      let rα := Real.sqrt (‖qα‖ ^ 2 + 1)
      let Dq := rα⁻¹ • (qα - ((rα ^ 2)⁻¹ * inner ℝ qα qα) • qα)
      |inner ℝ Dq (rmsNormEpsVec 1 δ_q) / Real.sqrt 2| ≤ 1 / (Real.sqrt 2 * α ^ 2))

```

### `D35` — D35 (`D34 × D24 × O36 × A35` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **174th Lean file!**): — Exponential-Rate `LayerNorm-ε → Muon` Shift Annihilation, `QuickGELU(β)`-`MLP` L
*File*: `TheoryLab/NNSubRiemannian/D35MuonLayerNormQuickGELUExp.lean` (361 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_layernorm_linear_exp_rate {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hd : 1 ≤ d) (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    let xc := meanCenter35 x
    let vc := meanCenter35 v
    let rc := Real.sqrt (‖xc‖ ^ 2 + ε)
    let Dln := rc⁻¹ • (vc - ((rc ^ 2)⁻¹ * inner ℝ xc vc) • xc)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Dln
    (∀ t : ℕ, SpecLe (W t) (B t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun τ : ℝ => rectMatToEuclLin (W t) (layerNormEps35 ε (x + τ • v))) (Dlin t) 0) ∧
    (∀ c : ℝ, v = c • onesVec35 d → ∀ t : ℕ, Dlin t = 0) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ B t * ‖v‖ / rc) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ B t * ‖v‖ / Real.sqrt ε) ∧
    (∀ t : ℕ, ∀ ε_w : ℝ, 0 < ε_w →
      R₀ - 1 / lam ≤ ε_w * Real.exp ((t : ℝ) * (η * lam)) →
      ‖Dlin t‖ ≤ (1 / lam + ε_w) * ‖v‖ / Real.sqrt ε)

theorem muon_quickgelu_mlp_exp_rate {d d_ff : ℕ}
    (W_1 U_1 : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_2 U_2 : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_1 lam_1 R_10 η_2 lam_2 R_20 β : ℝ}
    (hη_1 : 0 < η_1) (hlam_1 : 0 < lam_1) (hηlam_1 : η_1 * lam_1 ≤ 1)
    (hW10 : SpecLe (W_1 0) R_10) (hR10 : 1 / lam_1 ≤ R_10) (hU1 : ∀ t, SpecLe (U_1 t) 1)
    (hstep1 : ∀ t, W_1 (t + 1) = (1 - η_1 * lam_1) • W_1 t + η_1 • U_1 t)
    (hη_2 : 0 < η_2) (hlam_2 : 0 < lam_2) (hηlam_2 : η_2 * lam_2 ≤ 1)
    (hW20 : SpecLe (W_2 0) R_20) (hR20 : 1 / lam_2 ≤ R_20) (hU2 : ∀ t, SpecLe (U_2 t) 1)
    (hstep2 : ∀ t, W_2 (t + 1) = (1 - η_2 * lam_2) • W_2 t + η_2 • U_2 t)
    (hβ : 0 < β) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let B_1 : ℕ → ℝ := fun t => 1 / lam_1 + Real.exp (-((t : ℝ) * (η_1 * lam_1))) * (R_10 - 1 / lam_1)
    let B_2 : ℕ → ℝ := fun t => 1 / lam_2 + Real.exp (-((t : ℝ) * (η_2 * lam_2))) * (R_20 - 1 / lam_2)
    let mlpQG : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t x => rectMatToEuclLin (W_2 t)
        (e fun k => quickGelu35 β (rectMatToEuclLin (W_1 t) x k))
    let mlpReLU : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t x => rectMatToEuclLin (W_2 t)
        (e fun k => max (rectMatToEuclLin (W_1 t) x k) 0)
    (∀ t : ℕ, SpecLe (W_1 t) (B_1 t) ∧ SpecLe (W_2 t) (B_2 t)) ∧
    (∀ t : ℕ, ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖mlpQG t x - mlpQG t y‖ ≤ (5 / 4) * B_1 t * B_2 t * ‖x - y‖) ∧
    (∀ t : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖mlpQG t x - mlpReLU t x‖ ≤ B_2 t * Real.sqrt (d_ff : ℝ) / β) ∧
    (∀ t : ℕ, ∀ ε_1 ε_2 : ℝ, 0 < ε_1 → 0 < ε_2 →
      R_10 - 1 / lam_1 ≤ ε_1 * Real.exp ((t : ℝ) * (η_1 * lam_1)) →
      R_20 - 1 / lam_2 ≤ ε_2 * Real.exp ((t : ℝ) * (η_2 * lam_2)) →
      (∀ x y, ‖mlpQG t x - mlpQG t y‖ ≤ (5 / 4) * (1 / lam_1 + ε_1) * (1 / lam_2 + ε_2) * ‖x - y‖) ∧
      (∀ x, ‖mlpQG t x - mlpReLU t x‖ ≤ (1 / lam_2 + ε_2) * Real.sqrt (d_ff : ℝ) / β))

theorem muon_alibi_swa_slope_exp_rate {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 R_x : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos z₀ : Fin T → ℝ) (m δ_m : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hpos : ∀ j ∈ swaWin W i, 0 ≤ pos i - pos j ∧ pos i - pos j ≤ (W : ℝ))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let z_m : Fin T → ℝ := fun j => z₀ j - m * (pos i - pos j)
    let u : Fin T → ℝ := fun j => -(δ_m * (pos i - pos j))
    let p : Fin T → ℝ := swaCausalSmax W z_m i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) := fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) := fun t => ∑ j ∈ Win, (p j * (u j - μ)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (B_v t)) ∧
    (∀ t : ℕ,
      ‖Dout t‖ ≤ (R_x * B_v t * (W : ℝ) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) * |δ_m|) ∧
    (∀ t : ℕ, ∀ ε_v : ℝ, 0 < ε_v →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖Dout t‖ ≤ (R_x * (1 / lam_v + ε_v) * (W : ℝ) *
        Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) * |δ_m|)

theorem muon_ln_qg_alibi_d35_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let W1 : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • rectEmbed32D35
    let W2 : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectProj23D35
    (¬ SpecLe (W1 0) 1 ∧ ¬ SpecLe (W2 0) 2) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖rectMatToEuclLin (W2 2) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 2) x k)) -
        rectMatToEuclLin (W2 2) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 2) y k))‖ ≤
        (45 / 8) * ‖x - y‖ ∧
      ‖rectMatToEuclLin (W2 2) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 2) x k)) -
        rectMatToEuclLin (W2 2) (e3 fun k => max (rectMatToEuclLin (W1 2) x k) 0)‖ ≤
        (30 / 17) * Real.sqrt 3) ∧
    (let WV : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectEmbed32D35
     let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
     let z₀ : Fin 5 → ℝ := fun _ => 0
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let Win := swaWin (T := 5) 1 3
     let z_m : Fin 5 → ℝ := fun j => z₀ j - (1 / 2) * (pos 3 - pos j)
     let u : Fin 5 → ℝ := fun j => -((1 : ℝ) * (pos 3 - pos j))
     let p := swaCausalSmax 1 z_m 3
     let μ := ∑ j ∈ Win, p j * u j
     ‖∑ j ∈ Win, (p j * (u j - μ)) • rectMatToEuclLin (WV 2) (x j)‖ ≤ 3)

```

### `D36` — D36 (`D-8` | Level-2 Frontier: Self-Supervised / Contrastive Learning & BYOL Anti-Collapse): — Hyperspherical InfoNCE Alignment-Uniformity, Simplex ETF Optimality, Dimensional-Coll
*File*: `TheoryLab/NNSubRiemannian/D36ContrastiveETFAndBYOL.lean` (718 lines | 5 theorems, 4 lemmas, 4 defs)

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

### `D37` — D37 (`D-9` | Level-2 Frontier: Multi-Agent, Self-Play & Game-Theoretic Training Dynamics): — Bilinear Min-Max Games — Simultaneous-GDA Blowup, Continuous Hamiltonian Conservation, 
*File*: `TheoryLab/NNSubRiemannian/D37BilinearMinMaxAndExtragradient.lean` (869 lines | 8 theorems, 11 lemmas, 8 defs)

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

### `D38` — D38 (`D-6` | Level-2 Frontier: True Multi-Step Nonlinear Feature Learning & Circuit Formation): — 2-Layer Quadratic XOR Phase-Transition ODE, `k`-Sparse Parity Orthonormality, — 4-
*File*: `TheoryLab/NNSubRiemannian/D38NonlinearCircuitsXORParityAndFourier.lean` (829 lines | 5 theorems, 0 lemmas, 14 defs)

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

### `D39` — D39 (`D-7` | Level-2 Frontier: Distribution Shift, OOD Generalization, Calibration & Spurious Shortcuts): — Spurious-Shortcut ERM vs. Group-DRO Minimax Optimality, Covariate/Label-
*File*: `TheoryLab/NNSubRiemannian/D39DistributionShiftDROAndCalibration.lean` (762 lines | 5 theorems, 0 lemmas, 7 defs)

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

### `D40` — D40 (`D-9` | Level-2 Deepening toward `SOLID`: Multi-Agent & Game-Theoretic Training Dynamics): — Exact Potential Games, Hedge/MWU Hoeffding Regret & Zero-Sum Minimax Convergence, 
*File*: `TheoryLab/NNSubRiemannian/D40PotentialHedgeReplicatorAndOMWU.lean` (1822 lines | 6 theorems, 13 lemmas, 23 defs)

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

## === Pillar `M` (40 modules) ===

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

### `M15` — M15 (`M04 × M12 × M13 × A04 × A09` | Deepens `M-4`, `M-5`): — Speculative Decoding Speedup Law, Roofline Critical Batch `B*` & Perplexity Bounds
*File*: `TheoryLab/NNSubRiemannian/M15SpecRooflinePPL.lean` (263 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem speculative_decoding_speedup_law {α c : ℝ} (γ : ℕ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hc : 0 < c) :
    expectedAccepted α γ = (1 - α ^ (γ + 1)) / (1 - α) ∧
    (1 ≤ expectedAccepted α γ ∧ expectedAccepted α γ ≤ (γ : ℝ) + 1 ∧
      expectedAccepted α γ ≤ 1 / (1 - α) ∧ (0 < α → expectedAccepted α γ < 1 / (1 - α))) ∧
    (1 < specSpeedup α γ c ↔ (γ : ℝ) * c + 1 < expectedAccepted α γ) ∧
    (1 < specSpeedup α 1 c ↔ c < α)

theorem roofline_crossover_batch {F W cOps : ℝ}
    (hF : 0 < F) (hW : 0 < W) (hc : 0 < cOps) :
    let Bstar := F / (W * cOps)
    (0 < Bstar ∧ rooflineTput F W cOps Bstar = F ∧ F = W * (cOps * Bstar)) ∧
    (∀ B : ℝ, 0 < B → B ≤ Bstar →
      rooflineTput F W cOps B = W * (cOps * B) ∧ rooflineTput F W cOps B / F = B / Bstar) ∧
    (∀ B : ℝ, B < Bstar → rooflineTput F W cOps B / F < 1) ∧
    (∀ B : ℝ, Bstar ≤ B →
      rooflineTput F W cOps B = F ∧ rooflineTput F W cOps B / F = 1)

theorem perplexity_and_error_bounds :
    (∀ ce₁ ce₂ : ℝ, ce₁ < ce₂ ↔ perplexity ce₁ < perplexity ce₂) ∧
    (∀ ce : ℝ, 1 + ce ≤ perplexity ce) ∧
    (∀ ce₁ ce₂ : ℝ, perplexity ((ce₁ + ce₂) / 2) =
      Real.sqrt (perplexity ce₁ * perplexity ce₂)) ∧
    (∀ K : ℕ, 1 ≤ K → perplexity (Real.log (K : ℝ)) = (K : ℝ)) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 → perplexity (-Real.log p) = 1 / p ∧ 1 - p ≤ -Real.log p)

theorem spec_roofline_ppl_m15_witness :
    (expectedAccepted (4 / 5) 4 = 2101 / 625 ∧
      specSpeedup (4 / 5) 4 (1 / 10) = 2101 / 875 ∧
      12 / 5 < specSpeedup (4 / 5) 4 (1 / 10) ∧
      specSpeedup (1 / 2) 1 (1 / 4) = 6 / 5 ∧
      1 < specSpeedup (1 / 2) 1 (1 / 4)) ∧
    ((990 : ℝ) / (3 * 2) = 165 ∧
      rooflineTput 990 3 2 165 = 990 ∧
      rooflineTput 990 3 2 1 / 990 = 1 / 165) ∧
    (perplexity (Real.log (32000 : ℝ)) = 32000 ∧
      perplexity (-Real.log (1 / 2 : ℝ)) = 2 ∧
      (1 / 2 : ℝ) ≤ -Real.log (1 / 2 : ℝ))

```

### `M16` — M16 (`M12 × M13 × M14 × M15 × A13 × D15` | Deepens `M-4`, `M-5`): — `KV-Cache` Group Quantization, Arbitrary-Alphabet `TV–Hellinger–KL` Hierarchy & All-`n` `Self-Consistency` Chern
*File*: `TheoryLab/NNSubRiemannian/M16KVQuantHellingerAndMajority.lean` (394 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem kv_cache_group_quant_law {b₀ b_q b_s : ℝ}
    (hb₀ : 0 < b₀) (hb_q : 0 ≤ b_q) (hb_s : 0 ≤ b_s) :
    (∀ G : ℕ, 1 ≤ G → 0 < kvEffBits b_q b_s G →
      (1 < kvCompRatio b₀ b_q b_s G ↔ b_s < (G : ℝ) * (b₀ - b_q))) ∧
    (∀ (M d_kv : ℝ) (G : ℕ), 0 < M → 0 < d_kv → 1 ≤ G → 0 < kvEffBits b_q b_s G →
      (M / (d_kv * kvEffBits b_q b_s G)) / (M / (d_kv * b₀)) = kvCompRatio b₀ b_q b_s G) ∧
    (0 < b_s → ∀ G₁ G₂ : ℕ, 1 ≤ G₁ → G₁ < G₂ →
      kvEffBits b_q b_s G₂ < kvEffBits b_q b_s G₁ ∧
      kvCompRatio b₀ b_q b_s G₁ < kvCompRatio b₀ b_q b_s G₂) ∧
    (0 < b_q → Tendsto (fun G : ℕ => kvCompRatio b₀ b_q b_s G) atTop (nhds (b₀ / b_q)))

theorem tv_hellinger_kl_hierarchy {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : ι, p i = 1) (hsq : ∑ i : ι, q i = 1) :
    (hellingerSq p q = 1 - ∑ i : ι, Real.sqrt (p i * q i) ∧
      0 ≤ hellingerSq p q ∧ hellingerSq p q ≤ 1) ∧
    (hellingerSq p q ≤ tvDist p q ∧ tvDist p q ≤ Real.sqrt (2 * hellingerSq p q)) ∧
    (2 * hellingerSq p q ≤ klDiv p q) ∧
    (tvDist p q ≤ Real.sqrt (klDiv p q))

theorem self_consistency_majority_law :
    (∀ p : ℝ,
      3 * p ^ 2 - 2 * p ^ 3 - p = p * (1 - p) * (2 * p - 1) ∧
      (1 / 2 < p → p < 1 → p < 3 * p ^ 2 - 2 * p ^ 3) ∧
      (0 < p → p < 1 / 2 → 3 * p ^ 2 - 2 * p ^ 3 < p)) ∧
    (∀ (n : ℕ) {p : ℝ}, 1 / 2 ≤ p → p ≤ 1 →
      majErrSum n p ≤ (2 * Real.sqrt (p * (1 - p))) ^ n) ∧
    (∀ {p : ℝ}, 1 / 2 < p → p ≤ 1 →
      0 ≤ 2 * Real.sqrt (p * (1 - p)) ∧ 2 * Real.sqrt (p * (1 - p)) < 1)

theorem kv_hellinger_majority_m16_witness :
    (kvEffBits 4 16 128 = 33 / 8 ∧
     kvCompRatio 16 4 16 128 = 128 / 33 ∧
     kvCompRatio 16 4 16 64 < kvCompRatio 16 4 16 128) ∧
    (let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     let q : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
     tvDist p q = 1 / 4 ∧
     hellingerSq p q = 3 / 4 - Real.sqrt 2 / 2 ∧
     klDiv p q = (1 / 4) * Real.log 2 ∧
     hellingerSq p q ≤ tvDist p q ∧
     tvDist p q ≤ Real.sqrt (2 * hellingerSq p q) ∧
     Real.sqrt (2 * hellingerSq p q) ≤ Real.sqrt (klDiv p q)) ∧
    ((3 * (3 / 4 : ℝ) ^ 2 - 2 * (3 / 4) ^ 3 = 27 / 32) ∧
     (3 / 4 : ℝ) < 27 / 32 ∧
     (2 * Real.sqrt ((3 / 4 : ℝ) * (1 - 3 / 4)) = Real.sqrt 3 / 2) ∧
     majErrSum 10 (3 / 4) ≤ 243 / 1024 ∧
     (243 / 1024 : ℝ) < 1 / 4)

```

### `M17` — M17 (`M04 × M12 × M13 × M14 × M15 × M16 × D15` | Deepens `M-1`, `M-4`, `M-5`): — `Pipeline-Parallel` Bubble Law, General-`(α, β)` `Chinchilla` Global Optimality & `Rényi-2` Collisi
*File*: `TheoryLab/NNSubRiemannian/M17PipelineChinchillaAndRenyi.lean` (342 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem pipeline_parallel_bubble_law :
    (∀ p m : ℕ, 1 ≤ p → 1 ≤ m →
      pipeBubble p m + pipeEff p m = 1 ∧
      (pipeBubble p m = 0 ↔ p = 1) ∧
      (pipeEff p m = 1 / 2 ↔ m = p - 1) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        (pipeBubble p m < ε ↔ ((p : ℝ) - 1) * (1 - ε) / ε < (m : ℝ)))) ∧
    (∀ p m₁ m₂ : ℕ, 2 ≤ p → 1 ≤ m₁ → m₁ < m₂ → pipeEff p m₁ < pipeEff p m₂) ∧
    (∀ p₁ p₂ m : ℕ, 1 ≤ p₁ → p₁ < p₂ → 1 ≤ m → pipeEff p₂ m < pipeEff p₁ m) ∧
    (∀ p : ℕ, 1 ≤ p → Tendsto (fun m : ℕ => pipeEff p m) atTop (nhds 1))

theorem chinchilla_general_iso_compute_opt {A B α β Nstar Dstar : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β)
    (hN : 0 < Nstar) (hD : 0 < Dstar)
    (hbal : α * (A / Nstar ^ α) = β * (B / Dstar ^ β)) :
    ((A / Nstar ^ α) / (B / Dstar ^ β) = β / α) ∧
    (∀ r : ℝ, 0 < r →
      (Nstar * r) * (Dstar / r) = Nstar * Dstar ∧
      A / Nstar ^ α + B / Dstar ^ β ≤ A / (Nstar * r) ^ α + B / (Dstar / r) ^ β ∧
      (r ≠ 1 → A / Nstar ^ α + B / Dstar ^ β < A / (Nstar * r) ^ α + B / (Dstar / r) ^ β))

theorem renyi2_shannon_perplexity_sandwich {K : ℕ} (hK : 1 ≤ K) (p : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin K, p i = 1) :
    (1 / (K : ℝ) ≤ collProb p ∧ collProb p ≤ 1) ∧
    (0 ≤ renyi2 p ∧ renyi2 p ≤ shannonEnt p ∧ shannonEnt p ≤ Real.log (K : ℝ)) ∧
    (1 / collProb p ≤ Real.exp (shannonEnt p) ∧ Real.exp (shannonEnt p) ≤ (K : ℝ))

theorem pipe_chinchilla_renyi_m17_witness :
    (pipeBubble 8 28 = 1 / 5 ∧ pipeEff 8 28 = 4 / 5 ∧ pipeEff 8 7 = 1 / 2) ∧
    (4 / (4 : ℝ) ^ (1 / 2 : ℝ) + 1 / (1 : ℝ) ^ (1 : ℝ) = 3 ∧
     4 / (4 : ℝ) ^ (1 / 2 : ℝ) + 1 / (1 : ℝ) ^ (1 : ℝ) <
       4 / ((4 * 4 : ℝ)) ^ (1 / 2 : ℝ) + 1 / ((1 / 4 : ℝ)) ^ (1 : ℝ) ∧
     4 / (4 : ℝ) ^ (1 / 2 : ℝ) + 1 / (1 : ℝ) ^ (1 : ℝ) <
       4 / ((4 * (1 / 4) : ℝ)) ^ (1 / 2 : ℝ) + 1 / ((1 / (1 / 4) : ℝ)) ^ (1 : ℝ)) ∧
    (let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     collProb p = 3 / 8 ∧ renyi2 p = Real.log (8 / 3) ∧
     (8 / 3 : ℝ) ≤ Real.exp (shannonEnt p) ∧ Real.exp (shannonEnt p) ≤ 3)

```

### `M18` — M18 (`M04 × M12 × M13 × M14 × M15 × M16 × M17 × D15 × D17` | Deepens `M-1`, `M-4`, `M-5`): — `Amdahl` vs. `Gustafson` Scaling, `Ring All-Reduce` Bandwidth Optimality & Unified `cro
*File*: `TheoryLab/NNSubRiemannian/M18AmdahlRingAndUnifiedCE.lean` (268 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem amdahl_vs_gustafson_law {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∀ N : ℕ, 1 ≤ N →
      1 ≤ amdahl s N ∧
      amdahl s N ≤ (N : ℝ) ∧
      (0 < s → amdahl s N ≤ 1 / s ∧ (s < 1 → amdahl s N < 1 / s)) ∧
      amdahl s N ≤ gustafson s N ∧
      (0 < s → s < 1 → 2 ≤ N → amdahl s N < gustafson s N)) ∧
    (0 < s → Tendsto (fun N : ℕ => amdahl s N) atTop (nhds (1 / s)))

theorem ring_allreduce_bandwidth_law {M B : ℝ} (hM : 0 < M) (hB : 0 < B) :
    (∀ N : ℕ, 2 ≤ N →
      0 < ringVol M N ∧
      ringVol M N < 2 * M ∧
      ringTime M N B < 2 * M / B ∧
      ringVol M N / ((N : ℝ) * M) = 2 * ((N : ℝ) - 1) / (N : ℝ) ^ 2) ∧
    (∀ N₁ N₂ : ℕ, 2 ≤ N₁ → N₁ < N₂ → ringVol M N₁ < ringVol M N₂) ∧
    Tendsto (fun N : ℕ => ringVol M N) atTop (nhds (2 * M))

theorem unified_crossent_entropy_kl_and_top1 {K : ℕ} (p q : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    crossEnt p q = shannonEnt p + klDiv p q ∧
    (∀ y : Fin K, 1 - p y ≤ -Real.log (p y)) ∧
    (∑ i : Fin K, p i = 1 → ∀ y : Fin K, 1 / 2 < p y → ∀ j : Fin K, j ≠ y → p j < p y)

theorem amdahl_ring_ce_m18_witness :
    (amdahl (1 / 10) 10 = 100 / 19 ∧
     gustafson (1 / 10) 10 = 91 / 10 ∧
     amdahl (1 / 10) 10 < gustafson (1 / 10) 10 ∧
     gustafson (1 / 10) 10 < 1 / (1 / 10 : ℝ)) ∧
    (ringVol 8 8 = 14 ∧ ringTime 8 8 2 = 7 ∧
     ringVol 8 64 = 63 / 4 ∧ ringVol 8 64 < 16) ∧
    (let p : Fin 3 → ℝ := ![3 / 5, 1 / 4, 3 / 20]
     let q : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     crossEnt p q = shannonEnt p + klDiv p q ∧
     ∀ j : Fin 3, j ≠ 0 → p j < p 0)

```

### `M19` — M19 (`M04 × M15 × M16 × M17 × M18 × D15 × D17 × D18 × A18` | Deepens `M-1`, `M-4`, `M-5`): — `Ring All-Reduce` Compute–Comm Overlap Critical Batch, Unified `Gini–Rényi₂–Shannon–Per
*File*: `TheoryLab/NNSubRiemannian/M19OverlapGiniRenyiAndServing.lean` (263 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem dp_overlap_efficiency_law {M F B B_tok : ℝ} {N : ℕ}
    (hM : 0 < M) (hF : 0 < F) (hB : 0 < B) (hBt : 0 < B_tok) (hN : 2 ≤ N) :
    let B_crit := F / (3 * B)
    (B_crit ≤ B_tok →
      ringTime M N B < dpCompTime M B_tok F ∧
      dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N B) = 1) ∧
    (min 1 (B_tok / B_crit) ≤
      dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N B))

theorem gini_renyi_shannon_perplexity_law {K : ℕ} (hK : 1 ≤ K) :
    (∀ p : Fin K → ℝ, (∀ i, 0 < p i) → ∑ i : Fin K, p i = 1 →
      (brierLoss p p ≤ renyi2 p ∧ renyi2 p ≤ shannonEnt p ∧ shannonEnt p ≤ Real.log K) ∧
      (1 / (1 - brierLoss p p) = 1 / collProb p ∧
        1 / collProb p ≤ Real.exp (shannonEnt p) ∧ Real.exp (shannonEnt p) ≤ (K : ℝ))) ∧
    (let u : Fin K → ℝ := fun _ => 1 / (K : ℝ)
     brierLoss u u = 1 - 1 / (K : ℝ) ∧
     renyi2 u = Real.log K ∧
     shannonEnt u = Real.log K ∧
     Real.exp (shannonEnt u) = (K : ℝ))

theorem serving_kv_concurrency_law {M_gpu M_wt M_kv_base : ℝ}
    (hmem : M_wt < M_gpu) (hkvb : 0 < M_kv_base) :
    (∀ R : ℝ, 0 < R →
      M_wt + maxConcSeq M_gpu M_wt M_kv_base R * (M_kv_base / R) = M_gpu) ∧
    (∀ R : ℝ, maxConcSeq M_gpu M_wt M_kv_base R = R * maxConcSeq M_gpu M_wt M_kv_base 1) ∧
    (∀ R₁ R₂ : ℝ, R₁ < R₂ →
      maxConcSeq M_gpu M_wt M_kv_base R₁ < maxConcSeq M_gpu M_wt M_kv_base R₂) ∧
    (∀ (H_q H_kv b₀ b_q b_s : ℝ) (G : ℕ),
      0 < H_q → 0 < H_kv → 0 < b₀ → 0 < kvEffBits b_q b_s G →
      maxConcSeq M_gpu M_wt M_kv_base ((H_q / H_kv) * kvCompRatio b₀ b_q b_s G) =
        ((H_q * b₀) / (H_kv * kvEffBits b_q b_s G)) * maxConcSeq M_gpu M_wt M_kv_base 1)

theorem overlap_gini_serving_m19_witness :
    (ringTime 7 64 1 = 441 / 32 ∧ dpCompTime 7 400 1000 = 84 / 5 ∧
     ringTime 7 64 1 < dpCompTime 7 400 1000 ∧
     dpCompTime 7 400 1000 / max (dpCompTime 7 400 1000) (ringTime 7 64 1) = 1) ∧
    (let u : Fin 4 → ℝ := fun _ => 1 / 4
     brierLoss u u = 3 / 4 ∧ renyi2 u = Real.log 4 ∧ shannonEnt u = Real.log 4 ∧
     (3 / 4 : ℝ) ≤ Real.log 4) ∧
    (maxConcSeq 80 70 1 1 = 10 ∧
     maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) = 10240 / 33 ∧
     (310 : ℝ) < maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128))

```

### `M20` — M20 (`M15 × M17 × M18 × M19 × A18 × A19 × D15 × D19` | Deepens `M-1`, `M-4`, `M-5` — **20th `M` Milestone**): — `Megatron-LM` `TP` Critical Width & `3D Parallelism` (`DP × TP × PP`
*File*: `TheoryLab/NNSubRiemannian/M20TP3DPrefixAndMI.lean` (392 lines | 4 theorems, 0 lemmas, 7 defs)

```lean
theorem megatron_3d_parallel_efficiency
    {c_layer b_tok d F B_tp M B_dp B_tok : ℝ} {TP p m N_dp : ℕ}
    (hc : 0 < c_layer) (hb : 0 < b_tok) (hd : 0 < d) (hF : 0 < F) (hBtp : 0 < B_tp)
    (hTP : 2 ≤ TP) (hM : 0 < M) (hBdp : 0 < B_dp) (hBt : 0 < B_tok)
    (hNdp : 2 ≤ N_dp) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    let d_crit := 8 * F / (c_layer * B_tp)
    let η_TP := tpCompTime c_layer b_tok d F / max (tpCompTime c_layer b_tok d F) (tpCommTime b_tok d TP B_tp)
    let η_DP := dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N_dp B_dp)
    let η_3D := η_DP * pipeEff p m * η_TP
    (d_crit ≤ d → tpCommTime b_tok d TP B_tp < tpCompTime c_layer b_tok d F ∧ η_TP = 1) ∧
    (F / (3 * B_dp) ≤ B_tok → d_crit ≤ d →
      η_3D = pipeEff p m ∧ (1 : ℝ) / (p : ℝ) ≤ η_3D) ∧
    (0 < η_3D ∧ η_3D ≤ 1)

theorem prefix_cache_memory_and_prefill_law :
    (∀ α S : ℝ, 0 ≤ α → α < 1 → 1 ≤ S →
      prefixRatio α S = 1 - α * (1 - 1 / S) ∧
      0 < prefixRatio α S ∧
      prefixRatio α S ≤ 1 ∧
      (0 < α → 1 / prefixRatio α S < 1 / (1 - α))) ∧
    (∀ α S₁ S₂ : ℝ, 0 < α → 1 ≤ S₁ → S₁ < S₂ → prefixRatio α S₂ < prefixRatio α S₁) ∧
    (∀ (M_gpu M_wt M_kv_base R α : ℝ),
      M_wt < M_gpu → 0 < M_kv_base → 0 < R → 0 < α → α < 1 →
      let S_base := maxConcSeq M_gpu M_wt M_kv_base R
      let S_prefix := (S_base - α) / (1 - α)
      M_wt + (M_kv_base / R) * (α + S_prefix * (1 - α)) = M_gpu ∧
      (1 < S_base → S_base < S_prefix))

theorem mutual_info_kl_and_subadditivity :
    (∀ {K : ℕ} (q : Fin K → ℝ), finEnt q = shannonEnt q) ∧
    (∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → ∀ p : Fin m × Fin n → ℝ,
      (∀ ij, 0 < p ij) → ∑ ij : Fin m × Fin n, p ij = 1 →
      klDiv p (prodDist p) = finEnt (margX p) + finEnt (margY p) - finEnt p ∧
      0 ≤ klDiv p (prodDist p) ∧
      finEnt p ≤ finEnt (margX p) + finEnt (margY p) ∧
      (finEnt p = finEnt (margX p) + finEnt (margY p) ↔
        ∀ i j, p (i, j) = margX p i * margY p j))

theorem tp3d_prefix_mi_m20_witness :
    (8 * (960 : ℝ) / (24 * 1) = 320 ∧
     tpCommTime 16 512 8 1 < tpCompTime 24 16 512 960 ∧
     pipeEff 4 12 = 4 / 5) ∧
    (prefixRatio (3 / 4) 10 = 13 / 40 ∧
     (3 : ℝ) < 1 / prefixRatio (3 / 4) 10 ∧
     (maxConcSeq 80 70 1 1 - (3 / 4 : ℝ)) / (1 - 3 / 4) = 37) ∧
    (let p_corr : Fin 2 × Fin 2 → ℝ := fun ij => if ij.1 = ij.2 then 3 / 8 else 1 / 8
     let p_ind : Fin 2 × Fin 2 → ℝ := fun _ => 1 / 4
     0 < klDiv p_corr (prodDist p_corr) ∧
     klDiv p_ind (prodDist p_ind) = 0)

```

### `M21` — M21 (`M15 × M16 × M17 × M18 × M19 × M20 × A18 × D15 × D20` | Deepens `M-1`, `M-4`, `M-5`): — `Mutual Information` Data-Processing Inequality (`I(X; Z) ≤ I(X; Y)`), Unified `GQA × I
*File*: `TheoryLab/NNSubRiemannian/M21MIDPIAndUnifiedServing.lean` (312 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem mi_data_processing_ineq {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p : Fin m × Fin n → ℝ) (T : Fin n → Fin k → ℝ)
    (hp : ∀ ij, 0 < p ij) (hsp : ∑ ij : Fin m × Fin n, p ij = 1)
    (hT_pos : ∀ j l, 0 < T j l) (hT_row : ∀ j, ∑ l : Fin k, T j l = 1) :
    let pXZ : Fin m × Fin k → ℝ := markovPush (liftKernel T) p
    margX pXZ = margX p ∧
    markovPush (liftKernel T) (prodDist p) = prodDist pXZ ∧
    klDiv pXZ (prodDist pXZ) ≤ klDiv p (prodDist p) ∧
    (finEnt (margX pXZ) + finEnt (margY pXZ) - finEnt pXZ ≤
      finEnt (margX p) + finEnt (margY p) - finEnt p) ∧
    (finEnt (margX p) - klDiv p (prodDist p) ≤
      finEnt (margX pXZ) - klDiv pXZ (prodDist pXZ))

theorem serving_prefix_gqa_unified_law
    {M_gpu M_wt M_kv_base H_q H_kv b₀ b_q b_s α : ℝ} {G : ℕ}
    (hmem : M_wt < M_gpu) (hkvb : 0 < M_kv_base)
    (hq : 0 < H_q) (hkv : 0 < H_kv) (hb₀ : 0 < b₀)
    (heff : 0 < kvEffBits b_q b_s G) (hα0 : 0 < α) (hα1 : α < 1) :
    let R := (H_q / H_kv) * kvCompRatio b₀ b_q b_s G
    let S_base := maxConcSeq M_gpu M_wt M_kv_base 1
    let S_gqa_int4 := maxConcSeq M_gpu M_wt M_kv_base R
    let S_total := (S_gqa_int4 - α) / (1 - α)
    S_gqa_int4 = ((H_q * b₀) / (H_kv * kvEffBits b_q b_s G)) * S_base ∧
    M_wt + (M_kv_base / R) * (α + S_total * (1 - α)) = M_gpu ∧
    (1 < R → 1 < S_base → S_base < S_gqa_int4 ∧ S_gqa_int4 < S_total)

theorem spec_prefix_latency_law {w_p w_d α_p S α_d : ℝ} {γ : ℕ}
    (hwp : 0 < w_p) (hwd : 0 < w_d) (hwsum : w_p + w_d = 1)
    (hαp0 : 0 < α_p) (hαp1 : α_p < 1) (hS2 : 2 ≤ S)
    (hαd0 : 0 < α_d) (hαd1 : α_d < 1) (hγ1 : 1 ≤ γ) :
    (0 < specLat α_d γ ∧ specLat α_d γ < 1) ∧
    0 < w_p * prefixRatio α_p S + w_d * specLat α_d γ ∧
    w_p * prefixRatio α_p S + w_d * specLat α_d γ < 1 ∧
    w_p * prefixRatio α_p S + w_d * specLat α_d γ < w_p * prefixRatio α_p S + w_d ∧
    w_p * prefixRatio α_p S + w_d * specLat α_d γ < w_p + w_d * specLat α_d γ

theorem dpi_unified_serving_m21_witness :
    (let p_corr : Fin 2 × Fin 2 → ℝ := fun ij => if ij.1 = ij.2 then 3 / 8 else 1 / 8
     let T : Fin 2 → Fin 2 → ℝ := fun j l => if j = l then 3 / 4 else 1 / 4
     let pXZ := markovPush (liftKernel T) p_corr
     klDiv pXZ (prodDist pXZ) ≤ klDiv p_corr (prodDist p_corr)) ∧
    (let R := (64 / 8 : ℝ) * kvCompRatio 16 4 16 128
     let S_base := maxConcSeq 80 70 1 1
     let S_gqa_int4 := maxConcSeq 80 70 1 R
     let S_total := (S_gqa_int4 - 3 / 4) / (1 - 3 / 4)
     S_base = 10 ∧ S_gqa_int4 = 10240 / 33 ∧ S_total = 40861 / 33 ∧
     S_base < S_gqa_int4 ∧ S_gqa_int4 < S_total ∧ (1238 : ℝ) < S_total) ∧
    ((1 / 2 : ℝ) * prefixRatio (3 / 4) 10 + (1 / 2 : ℝ) * specLat (1 / 2) 2 = 251 / 560 ∧
     (1 / 2 : ℝ) * prefixRatio (3 / 4) 10 + (1 / 2 : ℝ) * specLat (1 / 2) 2 < 1 / 2)

```

### `M22` — M22 (`M15 × M16 × M17 × M18 × M19 × M20 × M21 × D15 × D18 × D21 × O20` | Deepens `M-1`, `M-4`, `M-5`): — Exact `LogSumExp–Entropy` Legendre Duality, Ensemble `Gini–Rényi₂–Shannon` 
*File*: `TheoryLab/NNSubRiemannian/M22LSEDualityAndEnsemble.lean` (324 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem lse_entropy_legendre_duality {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℝ) :
    ((∀ i, 0 < smaxVec z i) ∧ ∑ i : Fin K, smaxVec z i = 1) ∧
    (∀ p : Fin K → ℝ, (∀ i, 0 < p i) → ∑ i : Fin K, p i = 1 →
      lseVec z - (∑ i : Fin K, p i * z i + finEnt p) = klDiv p (smaxVec z) ∧
      ∑ i : Fin K, p i * z i + finEnt p ≤ lseVec z ∧
      (∑ i : Fin K, p i * z i + finEnt p = lseVec z ↔ p = smaxVec z))

theorem brier_ensemble_and_renyi_law {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    (w : Fin M → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hsw : ∑ s : Fin M, w s = 1)
    (q : Fin M → Fin K → ℝ) (hq_pos : ∀ s i, 0 < q s i) (hsq : ∀ s, ∑ i : Fin K, q s i = 1) :
    let qBar : Fin K → ℝ := fun i => ∑ s : Fin M, w s * q s i
    (collProb qBar = (∑ s : Fin M, w s * collProb (q s)) -
      ∑ s : Fin M, w s * ∑ i : Fin K, (q s i - qBar i) ^ 2) ∧
    (∑ s : Fin M, w s * brierLoss (q s) (q s) ≤ brierLoss qBar qBar ∧
      brierLoss qBar qBar ≤ renyi2 qBar ∧
      renyi2 qBar ≤ shannonEnt qBar ∧
      shannonEnt qBar ≤ Real.log K) ∧
    (1 / (∑ s : Fin M, w s * collProb (q s)) ≤ 1 / collProb qBar ∧
      1 / collProb qBar ≤ Real.exp (shannonEnt qBar) ∧
      Real.exp (shannonEnt qBar) ≤ (K : ℝ))

theorem unified_train_infer_scaling_law
    {c_layer b_tok d F B_tp M B_dp B_tok : ℝ} {TP p m N_dp : ℕ}
    {M_gpu M_wt M_kv_base H_q H_kv b₀ b_q b_s α : ℝ} {G : ℕ}
    (hc : 0 < c_layer) (hb : 0 < b_tok) (hd : 0 < d) (hF : 0 < F) (hBtp : 0 < B_tp)
    (hTP : 2 ≤ TP) (hM : 0 < M) (hBdp : 0 < B_dp) (hBt : 0 < B_tok)
    (hNdp : 2 ≤ N_dp) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hB_ge : F / (3 * B_dp) ≤ B_tok) (hd_ge : 8 * F / (c_layer * B_tp) ≤ d)
    (hmem : M_wt < M_gpu) (hkvb : 0 < M_kv_base)
    (hq : 0 < H_q) (hkv : 0 < H_kv) (hb₀ : 0 < b₀)
    (heff : 0 < kvEffBits b_q b_s G) (hα0 : 0 < α) (hα1 : α < 1)
    (hR1 : 1 < (H_q / H_kv) * kvCompRatio b₀ b_q b_s G)
    (hSb1 : 1 < maxConcSeq M_gpu M_wt M_kv_base 1) :
    let η_TP := tpCompTime c_layer b_tok d F / max (tpCompTime c_layer b_tok d F) (tpCommTime b_tok d TP B_tp)
    let η_DP := dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N_dp B_dp)
    let R := (H_q / H_kv) * kvCompRatio b₀ b_q b_s G
    let S_base := maxConcSeq M_gpu M_wt M_kv_base 1
    let S_gqa_int4 := maxConcSeq M_gpu M_wt M_kv_base R
    let S_total := (S_gqa_int4 - α) / (1 - α)
    (η_DP * pipeEff p m * η_TP = pipeEff p m ∧ (1 : ℝ) / (p : ℝ) ≤ η_DP * pipeEff p m * η_TP) ∧
    (S_base < S_gqa_int4 ∧ S_gqa_int4 < S_total) ∧
    M_wt + (M_kv_base / R) * (α + S_total * (1 - α)) = M_gpu

theorem lse_duality_ensemble_m22_witness :
    (let z : Fin 2 → ℝ := ![0, Real.log 2]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     lseVec z = Real.log 3 ∧ smaxVec z 0 = 1 / 3 ∧ smaxVec z 1 = 2 / 3 ∧
     0 < klDiv p (smaxVec z)) ∧
    (let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let q : Fin 2 → Fin 2 → ℝ := ![ ![3 / 4, 1 / 4], ![1 / 4, 3 / 4] ]
     let qBar : Fin 2 → ℝ := fun i => ∑ s : Fin 2, w s * q s i
     ∑ s : Fin 2, w s * collProb (q s) = 5 / 8 ∧ collProb qBar = 1 / 2 ∧
     ∑ s : Fin 2, w s * brierLoss (q s) (q s) = 3 / 8 ∧ brierLoss qBar qBar = 1 / 2) ∧
    (pipeEff 4 12 = 4 / 5 ∧
     maxConcSeq 80 70 1 1 < maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) ∧
     maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) <
       (maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) - 3 / 4) / (1 - 3 / 4))

```

### `M23` — M23 (`M17 × M19 × M20 × M21 × M22 × D22 × O23 × A22` | Deepens `M-1`, `M-4`, `M-5` — closes Round 14): — Macroscopic `Perplexity–Temperature` Scaling Law, Sharp `K`-ary `Pinsker/TV
*File*: `TheoryLab/NNSubRiemannian/M23PerplexityTempTVDriftAndUnified.lean` (533 lines | 5 theorems, 0 lemmas, 0 defs)

```lean
theorem boltzmann_perplexity_renyi_gap_ceiling {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℝ) (zMax : ℝ)
    {β : ℝ} (hβ : 0 < β) (hle : ∀ i : Fin K, z i ≤ zMax) (heq : ∃ i₀ : Fin K, z i₀ = zMax) :
    let pStar := smaxVec (fun i => β * z i)
    (brierLoss pStar pStar ≤ renyi2 pStar ∧
      renyi2 pStar ≤ shannonEnt pStar ∧
      shannonEnt pStar ≤ Real.log (K : ℝ)) ∧
    (1 / collProb pStar ≤ Real.exp (shannonEnt pStar) ∧
      (1 : ℝ) ≤ Real.exp (shannonEnt pStar) ∧
      Real.exp (shannonEnt pStar) ≤ (K : ℝ)) ∧
    ((1 : ℝ) ≤ Real.exp (β * (zMax - ∑ i : Fin K, pStar i * z i)) ∧
      Real.exp (β * (zMax - ∑ i : Fin K, pStar i * z i)) ≤ (K : ℝ))

theorem sharp_pinsker_tv_le_sqrt_kl_half {K : ℕ} (p q : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : Fin K, p i = 1) (hsq : ∑ i : Fin K, q i = 1) :
    2 * (tvDist p q) ^ 2 ≤ klDiv p q ∧
    tvDist p q ≤ Real.sqrt (klDiv p q / 2) ∧
    ∑ i : Fin K, |p i - q i| ≤ Real.sqrt (2 * klDiv p q)

theorem boltzmann_klprox_tv_drift {K : ℕ} (hK : 1 ≤ K) (q g g' : Fin K → ℝ) (η δ : ℝ)
    (hq : ∀ i, 0 < q i) (hη : 0 < η) (hdiff : ∀ i, |g i - g' i| ≤ δ) :
    let p := klProxDist q g η
    let p' := klProxDist q g' η
    0 ≤ tvDist p p' ∧
    2 * (tvDist p p') ^ 2 ≤ klDiv p p' ∧
    tvDist p p' ≤ Real.sqrt (η * δ) ∧
    ∑ i : Fin K, |p i - p' i| ≤ 2 * Real.sqrt (η * δ)

theorem unified_shift_mann_train_serve_law
    {d L : ℕ} {α_res C lam : ℝ}
    {c_layer b_tok d_model F B_tp M B_dp B_tok : ℝ} {TP p m N_dp : ℕ}
    {M_gpu M_wt M_kv_base H_q H_kv b₀ b_q b_s α_pre : ℝ} {G : ℕ}
    (hd : 1 ≤ d) (hC : 0 < C) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc : 0 < c_layer) (hb : 0 < b_tok) (hdm : 0 < d_model) (hF : 0 < F) (hBtp : 0 < B_tp)
    (hTP : 2 ≤ TP) (hM : 0 < M) (hBdp : 0 < B_dp) (hBt : 0 < B_tok)
    (hNdp : 2 ≤ N_dp) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hB_ge : F / (3 * B_dp) ≤ B_tok) (hd_ge : 8 * F / (c_layer * B_tp) ≤ d_model)
    (hmem : M_wt < M_gpu) (hkvb : 0 < M_kv_base)
    (hq : 0 < H_q) (hkv : 0 < H_kv) (hb₀ : 0 < b₀)
    (heff : 0 < kvEffBits b_q b_s G) (hα0 : 0 < α_pre) (hα1 : α_pre < 1)
    (hR1 : 1 < (H_q / H_kv) * kvCompRatio b₀ b_q b_s G)
    (hSb1 : 1 < maxConcSeq M_gpu M_wt M_kv_base 1) :
    let block : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x => resChain (fun _ => α_res) (fun _ => vecSoftplus) L (unitProj (centerVec x))
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x => (1 - lam) • x + lam • gradClip C (centerVec x)
    let η_TP := tpCompTime c_layer b_tok d_model F /
      max (tpCompTime c_layer b_tok d_model F) (tpCommTime b_tok d_model TP B_tp)
    let η_DP := dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N_dp B_dp)
    let R := (H_q / H_kv) * kvCompRatio b₀ b_q b_s G
    let S_base := maxConcSeq M_gpu M_wt M_kv_base 1
    let S_gqa_int4 := maxConcSeq M_gpu M_wt M_kv_base R
    let S_total := (S_gqa_int4 - α_pre) / (1 - α_pre)
    ((∀ x (c : ℝ), block (x + c • onesVec d) = block x) ∧
      (∀ x y, 1 ≤ ‖centerVec x‖ → 1 ≤ ‖centerVec y‖ →
        ‖block x - block y‖ ≤ (1 + |α_res|) ^ L * ‖x - y‖ ∧
        ‖block x - block y‖ ≤ Real.exp ((L : ℝ) * |α_res|) * ‖x - y‖)) ∧
    ((∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) ∧
      (∀ x xStar, ‖xStar‖ ≤ C → vecMean xStar = 0 → ‖T x - xStar‖ ≤ ‖x - xStar‖) ∧
      (∀ (t : ℕ) x, vecMean (T^[t] x) = (1 - lam) ^ t * vecMean x)) ∧
    ((η_DP * pipeEff p m * η_TP = pipeEff p m ∧ (1 : ℝ) / (p : ℝ) ≤ η_DP * pipeEff p m * η_TP) ∧
      (S_base < S_gqa_int4 ∧ S_gqa_int4 < S_total) ∧
      M_wt + (M_kv_base / R) * (α_pre + S_total * (1 - α_pre)) = M_gpu)

theorem perplexity_tv_unified_m23_witness :
    (let z : Fin 4 → ℝ := ![1, 2, 3, 5]
     let pStar := smaxVec (fun i => (10 : ℝ) * z i)
     ((1 : ℝ) ≤ Real.exp (shannonEnt pStar) ∧ Real.exp (shannonEnt pStar) ≤ 4) ∧
     (1 / collProb pStar ≤ Real.exp (shannonEnt pStar)) ∧
     ((1 : ℝ) ≤ Real.exp (10 * (5 - ∑ i : Fin 4, pStar i * z i)) ∧
       Real.exp (10 * (5 - ∑ i : Fin 4, pStar i * z i)) ≤ 4)) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     (tvDist (klProxDist q ![0, 0] (1 / 2)) (klProxDist q ![2, 2] (1 / 2)) ≤ 1 ∧
       ∑ i : Fin 2, |klProxDist q ![0, 0] (1 / 2) i - klProxDist q ![2, 2] (1 / 2) i| ≤ 2) ∧
     (tvDist (klProxDist q ![0, 0] (1 / 8)) (klProxDist q ![0, 2] (1 / 8)) ≤ 1 / 2 ∧
       klProxDist q ![0, 0] (1 / 8) ≠ klProxDist q ![0, 2] (1 / 8))) ∧
    (let e := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 3) := e ![1, 4, 7]
     let xStar : EuclideanSpace ℝ (Fin 3) := e ![-3, 0, 3]
     let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
       fun u => (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • gradClip 5 (centerVec u)
     (∀ u v : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖centerVec u‖ → 1 ≤ ‖centerVec v‖ →
       ‖resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj (centerVec u)) -
         resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj (centerVec v))‖ ≤
         (9 / 4 : ℝ) * ‖u - v‖) ∧
     (vecMean (T^[2] x) = 1 ∧ ‖T x - xStar‖ ≤ ‖x - xStar‖) ∧
     (pipeEff 4 12 = 4 / 5 ∧ (1 : ℝ) / 4 ≤ pipeEff 4 12 ∧
       maxConcSeq 80 70 1 1 < maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) ∧
       maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) <
         (maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) - 3 / 4) / (1 - 3 / 4)))

```

### `M24` — M24 (`M13 × M16 × M22 × M23 × D23 × O24 × A23` | Deepens `M-1`, `M-4`, `M-5` — closes Round 15): — Finite-Class `PAC` Generalization Sample Complexity, Sub-Gaussian `Best-of-N` Exp
*File*: `TheoryLab/NNSubRiemannian/M24PACSubGaussianBoNAndUnified.lean` (387 lines | 4 theorems, 0 lemmas, 0 defs)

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

### `M25` — M25 (`M22 × M23 × M24 × A24 × O25 × D24` | Deepens `M-1`, `M-4`, `M-5` — closes Round 16): — `PAC` Attention Score-Noise Sample Complexity, Logarithmic `Muon` Ball-Entry Scaling & 
*File*: `TheoryLab/NNSubRiemannian/M25PACAttnMuonEntryAndUnified.lean` (216 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem pac_attn_score_noise_sample_complexity {T d n K : ℕ}
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (p ξ : Fin K → ℝ) (η δ ε γ B : ℝ)
    (hq : ∀ j, 0 < q j) (hη : 0 < η) (hV : ∀ j, ‖V j‖ ≤ B)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ)
    (hε : 0 < ε) (hγ0 : 0 < γ) (_hγ1 : γ < 1)
    (hsamp : 2 * δ ^ 2 * Real.log (2 / γ) / ε ^ 2 ≤ (n : ℝ)) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin T → ℝ, (∀ j, |g j - g' j| ≤ |ξbar x|) →
        ‖(∑ j : Fin T, klProxDist q g η j • V j) -
          (∑ j : Fin T, klProxDist q g' η j • V j)‖ ≤
          2 * B * Real.sqrt (η * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ γ) ∧
    (1 - γ ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k))

theorem muon_log_ball_entry_scaling {m n : Type*} [Fintype m] [Fintype n]
    (W U : ℕ → Matrix m n ℝ) {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hR₀ : 1 / lam < R₀) (hε : 0 < ε) :
    ∀ t : ℕ, Real.log ((R₀ - 1 / lam) / ε) / (η * lam) ≤ (t : ℝ) →
      SpecLe (W t) (1 / lam + ε)

theorem unified_round16_stability_certificate
    {T d H K n : ℕ} {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z z' : Fin T → ℝ) (V V' : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T)
    (hz_past : ∀ j : Fin T, j ≤ i → z' j = z j) (hV_past : ∀ j : Fin T, j ≤ i → V' j = V j)
    (W U : ℕ → Matrix m₁ m₂ ℝ) {η lam R₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    {ε_rms R : ℝ} (hε_rms : 0 < ε_rms) (hR : 0 < R) (x_rms : E) (hx_rms : R ≤ ‖x_rms‖)
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hn : 1 ≤ n)
    (p : Fin K → ℝ) (ℓ : Fin H → Fin K → ℝ) (a b ε_pac δ_pac : ℝ)
    (hp : ∀ k, 0 < p k) (hsp : ∑ k : Fin K, p k = 1)
    (hab : a < b) (hℓ : ∀ h k, a ≤ ℓ h k ∧ ℓ h k ≤ b)
    (hε_pac : 0 < ε_pac) (hδ0 : 0 < δ_pac) (hδ1 : δ_pac < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H : ℝ)) + Real.log (1 / δ_pac)) / (2 * ε_pac ^ 2) ≤ (n : ℝ)) :
    (causalSmax z' i = causalSmax z i ∧ causalAttnOut z' V' i = causalAttnOut z V i) ∧
    (∀ t : ℕ, SpecLe (W t) (1 / lam)) ∧
    (ε_rms / (‖x_rms‖ ^ 2 + ε_rms) ≤ ε_rms / R ^ 2) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K =>
        ∃ h : Fin H, ε_pac ≤ |(∑ j : Fin n, ℓ h (x j)) / (n : ℝ) - ∑ k : Fin K, p k * ℓ h k|),
      ∏ j : Fin n, p (x j) ≤ δ_pac)

theorem pac_muon_unified_m25_witness :
    (2 * (1 : ℝ) ^ 2 * Real.log (2 / (1 / 10 : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤ (24 : ℝ)) ∧
    (Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 2)) ≤ (6 : ℝ)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     (1 / 4 : ℝ) / (‖x‖ ^ 2 + 1 / 4) ≤ (1 / 4 : ℝ) / (5 : ℝ) ^ 2)

```

### `M26` — M26 (`M24 × M25 × A25 × O26 × D25` | Deepens `M-1`, `M-4`, `M-5` — closes Round 17, 135th Lean file): — `PAC` `Multi-Head` Attention Sample Complexity, Logarithmic `Muon` `Pre-Norm
*File*: `TheoryLab/NNSubRiemannian/M26PACMHAScoreMuonEntryAndUnified.lean` (328 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem pac_mha_score_noise_sample_complexity {H T d_v d_o n K : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o)))
    (L : Fin H → ℝ) (p ξ : Fin K → ℝ) (η₀ δ ε γ B : ℝ)
    (hq : ∀ h j, 0 < q h j) (hη₀ : 0 < η₀) (hL_nn : ∀ h, 0 ≤ L h)
    (hWO : ∀ h u, ‖W_O h u‖ ≤ L h * ‖u‖) (hV : ∀ h j, ‖V h j‖ ≤ B)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ)
    (hε : 0 < ε) (hγ0 : 0 < γ) (_hγ1 : γ < 1)
    (hsamp : 2 * δ ^ 2 * Real.log (2 / γ) / ε ^ 2 ≤ (n : ℝ)) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin H → Fin T → ℝ, (∀ h j, |g h j - g' h j| ≤ |ξbar x|) →
        ‖(∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) η₀ j • V h j)) -
          (∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) η₀ j • V h j))‖ ≤
          2 * B * (∑ h : Fin H, L h) * Real.sqrt (η₀ * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ γ) ∧
    (1 - γ ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k))

theorem muon_prenorm_stack_log_entry_scaling {T d L : ℕ} {ε η lam R₀ ε_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (W_V U : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hW0 : ∀ ℓ, SpecLe (W_V ℓ 0) R₀) (hR₀ : 1 / lam < R₀) (hε_m : 0 < ε_m)
    (hU : ∀ ℓ t, SpecLe (U ℓ t) 1)
    (hstep : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η * lam) • W_V ℓ t + η • U ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    ∀ t : ℕ, Real.log ((R₀ - 1 / lam) / ε_m) / (η * lam) ≤ (t : ℝ) →
      ∀ i : Fin T,
        ‖prenormCausalStack ε (1 / (L : ℝ)) (z t) (V_step t) h₀ L i‖ ≤
          ‖h₀ i‖ + (1 / lam + ε_m)

theorem unified_round17_transformer_certificate
    {H T d_v d_o d L n K H_pac n_pac K_pac : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hH : 1 ≤ H) (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hH_pac : 1 ≤ H_pac) (hK_pac : 1 ≤ K_pac) (hn_pac : 1 ≤ n_pac)
    (z_mha : Fin H → Fin T → ℝ)
    (V_mha : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o))
    {L_tot B_mha : ℝ} (hL_tot : 0 ≤ L_tot)
    (hWO_cat : ∀ u, ‖W_O_cat u‖ ≤ L_tot * ‖u‖)
    (hV_mha : ∀ h j, ‖V_mha h j‖ ≤ B_mha)
    {ε_s η_m lam R₀ : ℝ}
    (hε_s : 0 < ε_s) (hη_m : 0 < η_m) (hlam : 0 < lam) (hηlam : η_m * lam ≤ 1)
    (W_V U : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hW0 : ∀ ℓ, SpecLe (W_V ℓ 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ ℓ t, SpecLe (U ℓ t) 1)
    (hstep : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η_m * lam) • W_V ℓ t + η_m • U ℓ t)
    (z_s : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z_s t ℓ u' i j = z_s t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d))
    (R_pos : ℤ → (E ≃ₗᵢ[ℝ] E))
    (hadd : ∀ a b : ℤ, ∀ x : E, R_pos a (R_pos b x) = R_pos (a + b) x)
    (hzero : ∀ x : E, R_pos 0 x = x)
    (q_pr : Fin T → ℝ) (V_r : Fin T → EuclideanSpace ℝ (Fin d_v))
    (pos : Fin T → ℤ) (q_r : E) (k_r : Fin T → E)
    (p_r ξ_r : Fin K → ℝ) (s_r η_r δ_r ε_r B_r : ℝ)
    (hq_pr : ∀ j, 0 < q_pr j) (hη_r : 0 < η_r) (hV_r : ∀ j, ‖V_r j‖ ≤ B_r)
    (hp_r : ∀ i, 0 < p_r i) (hsp_r : ∑ i : Fin K, p_r i = 1)
    (hδ_r : 0 < δ_r) (hξ_r : ∀ i : Fin K, -δ_r ≤ ξ_r i ∧ ξ_r i ≤ δ_r) (hε_r : 0 < ε_r)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_pac δ_pac : ℝ)
    (hp_pac : ∀ k, 0 < p_pac k) (hsp_pac : ∑ k : Fin K_pac, p_pac k = 1)
    (hab : a < b) (hℓ_pac : ∀ h k, a ≤ ℓ_pac h k ∧ ℓ_pac h k ≤ b)
    (hε_pac : 0 < ε_pac) (hδ0 : 0 < δ_pac) (hδ1 : δ_pac < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_pac)) /
      (2 * ε_pac ^ 2) ≤ (n_pac : ℝ)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let μ_r := ∑ i : Fin K, p_r i * ξ_r i
    let ξbar_r : (Fin n → Fin K) → ℝ := fun x => (∑ m : Fin n, ξ_r (x m)) / (n : ℝ)
    (‖W_O_cat (concatHeads z_mha V_mha)‖ ≤ L_tot * Real.sqrt (H : ℝ) * B_mha) ∧
    ((∀ t i, ‖prenormCausalStack ε_s (1 / (L : ℝ)) (z_s t) (V_step t) h₀ L i‖ ≤ ‖h₀ i‖ + 1 / lam) ∧
     (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i →
       prenormCausalStack ε_s (1 / (L : ℝ)) (z_s t) (V_step t) h₀' L j =
         prenormCausalStack ε_s (1 / (L : ℝ)) (z_s t) (V_step t) h₀ L j)) ∧
    ((∀ x : Fin n → Fin K, |ξbar_r x - μ_r| ≤ ε_r →
        ∀ (q' : E) (k' : Fin T → E),
          (∀ j, |s_r| * (‖q_r - q'‖ * ‖k_r j‖ + ‖q'‖ * ‖k_r j - k' j‖) ≤ |ξbar_r x|) →
          ∀ Δ : ℤ,
            let g : Fin T → ℝ := fun j =>
              s_r * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q_r) (R_pos (pos j + Δ) (k_r j))
            let g' : Fin T → ℝ := fun j =>
              s_r * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q') (R_pos (pos j + Δ) (k' j))
            ‖(∑ j : Fin T, klProxDist q_pr g η_r j • V_r j) -
              (∑ j : Fin T, klProxDist q_pr g' η_r j • V_r j)‖ ≤
              2 * B_r * Real.sqrt (η_r * (|μ_r| + ε_r))) ∧
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε_r ≤ |ξbar_r x - μ_r|),
          ∏ m : Fin n, p_r (x m) ≤ 2 * Real.exp (-(n : ℝ) * ε_r ^ 2 / (2 * δ_r ^ 2)))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n_pac → Fin K_pac =>
        ∃ h : Fin H_pac, ε_pac ≤ |(∑ j : Fin n_pac, ℓ_pac h (x j)) / (n_pac : ℝ) -
          ∑ k : Fin K_pac, p_pac k * ℓ_pac h k|),
      ∏ j : Fin n_pac, p_pac (x j) ≤ δ_pac)

theorem pac_mha_muon_unified_m26_witness :
    (2 * (1 : ℝ) ^ 2 * Real.log (2 / (1 / 10 : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤ (24 : ℝ)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let coeff : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => coeff t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     ∀ i : Fin 3, ‖prenormCausalStack (1 / 4) (1 / 4) (z 6) (V_step 6) h₀ 4 i‖ ≤ ‖h₀ i‖ + 5 / 2) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![2, 0]]
     let V : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![![e ![3, 4], e ![0, 5]], ![e ![-4, 3], e ![5, 0]]]
     let W_O_cat : EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
       { toFun

```

### `M27` — M27 (`M24 × M25 × M26 × A26 × O27 × D26` | Deepens `M-1`, `M-4`, `M-5` — closes Round 18, 139th Lean file): — `PAC` `MoE` Router Sample Complexity, Dual-Logarithmic `Muon` Full `At
*File*: `TheoryLab/NNSubRiemannian/M27PACMoEDualEntryAndUnified.lean` (332 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem pac_moe_router_noise_sample_complexity {E d n K : ℕ}
    (hE : 1 ≤ E) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin E → ℝ) (f : Fin E → EuclideanSpace ℝ (Fin d))
    (p ξ : Fin K → ℝ) (η δ ε γ B_e : ℝ)
    (hq : ∀ e, 0 < q e) (hη : 0 < η) (hF : ∀ e, ‖f e‖ ≤ B_e)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ)
    (hε : 0 < ε) (hγ0 : 0 < γ) (_hγ1 : γ < 1)
    (hsamp : 2 * δ ^ 2 * Real.log (2 / γ) / ε ^ 2 ≤ (n : ℝ)) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin E → ℝ, (∀ e, |g e - g' e| ≤ |ξbar x|) →
        ‖(∑ e : Fin E, klProxDist q g η e • f e) -
          (∑ e : Fin E, klProxDist q g' η e • f e)‖ ≤
          2 * B_e * Real.sqrt (η * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ γ) ∧
    (1 - γ ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k))

theorem muon_full_stack_dual_log_entry_scaling {T d L : ℕ}
    {ε η_a lam_a R_a ε_a η_m lam_m R_m ε_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ, SpecLe (W_V ℓ 0) R_a) (hRa : 1 / lam_a < R_a) (hε_a : 0 < ε_a)
    (hUV : ∀ ℓ t, SpecLe (U_V ℓ t) 1)
    (hstepV : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η_a * lam_a) • W_V ℓ t + η_a • U_V ℓ t)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : 1 / lam_m < R_m) (hε_m : 0 < ε_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    ∀ t : ℕ,
      max (Real.log ((R_a - 1 / lam_a) / ε_a) / (η_a * lam_a))
        (Real.log ((R_m - 1 / lam_m) / ε_m) / (η_m * lam_m)) ≤ (t : ℝ) →
      ∀ i : Fin T,
        ‖fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀ L i‖ ≤
          ‖h₀ i‖ + (1 / lam_a + ε_a) + (1 / lam_m + ε_m)

theorem unified_round18_full_llm_certificate
    {V T d L E n K H_pac n_pac K_pac : ℕ}
    (hV : 1 ≤ V) (hL : 1 ≤ L) (hE : 1 ≤ E) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hH_pac : 1 ≤ H_pac) (hK_pac : 1 ≤ K_pac) (hn_pac : 1 ≤ n_pac)
    (z_ce w_ce p_ce : Fin V → ℝ) {δ_ce : ℝ}
    (hdiff_ce : ∀ j, |z_ce j - w_ce j| ≤ δ_ce)
    (hp_ce_nn : ∀ i, 0 ≤ p_ce i) (hp_ce_sum : ∑ i, p_ce i = 1)
    {ε_s η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε_s : 0 < ε_s)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ, SpecLe (W_V ℓ 0) R_a) (hRa : R_a ≤ 1 / lam_a) (hUV : ∀ ℓ t, SpecLe (U_V ℓ t) 1)
    (hstepV : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η_a * lam_a) • W_V ℓ t + η_a • U_V ℓ t)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : R_m ≤ 1 / lam_m) (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (z_s : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z_s t ℓ u' i j = z_s t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d))
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ) {η_lm lam_lm R_lm ε_h : ℝ}
    (hη_lm : 0 < η_lm) (hlam_lm : 0 < lam_lm) (hηlam_lm : η_lm * lam_lm ≤ 1)
    (hWlm0 : SpecLe (W_lm 0) R_lm) (hRlm : R_lm ≤ 1 / lam_lm) (hUlm : ∀ t, SpecLe (U_lm t) 1)
    (hstep_lm : ∀ t, W_lm (t + 1) = (1 - η_lm * lam_lm) • W_lm t + η_lm • U_lm t)
    (h_lm h'_lm : EuclideanSpace ℝ (Fin d)) (hdiff_lm : ‖h_lm - h'_lm‖ ≤ ε_h)
    (q_e g_e : Fin E → ℝ) (f_e : Fin E → EuclideanSpace ℝ (Fin d))
    (p_e ξ_e : Fin K → ℝ) (η_e δ_e ε_e B_e : ℝ)
    (hq_e : ∀ e, 0 < q_e e) (hη_e : 0 < η_e) (hF_e : ∀ e, ‖f_e e‖ ≤ B_e)
    (hp_e : ∀ i, 0 < p_e i) (hsp_e : ∑ i : Fin K, p_e i = 1)
    (hδ_e : 0 < δ_e) (hξ_e : ∀ i : Fin K, -δ_e ≤ ξ_e i ∧ ξ_e i ≤ δ_e) (hε_e : 0 < ε_e)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_pac δ_pac : ℝ)
    (hp_pac : ∀ k, 0 < p_pac k) (hsp_pac : ∑ k : Fin K_pac, p_pac k = 1)
    (hab : a < b) (hℓ_pac : ∀ h k, a ≤ ℓ_pac h k ∧ ℓ_pac h k ≤ b)
    (hε_pac : 0 < ε_pac) (hδ0 : 0 < δ_pac) (hδ1 : δ_pac < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_pac)) /
      (2 * ε_pac ^ 2) ≤ (n_pac : ℝ)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    let μ_e := ∑ i : Fin K, p_e i * ξ_e i
    let ξbar_e : (Fin n → Fin K) → ℝ := fun x => (∑ m : Fin n, ξ_e (x m)) / (n : ℝ)
    |ceLoss p_ce z_ce - ceLoss p_ce w_ce| ≤ 2 * δ_ce ∧
    ((∀ t i, ‖fullBlockStack ε_s (1 / (L : ℝ)) (1 / (L : ℝ)) (z_s t) (V_step t) (mlp_step t) h₀ L i‖ ≤
        ‖h₀ i‖ + 1 / lam_a + 1 / lam_m) ∧
     (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i →
       fullBlockStack ε_s (1 / (L : ℝ)) (1 / (L : ℝ)) (z_s t) (V_step t) (mlp_step t) h₀' L j =
         fullBlockStack ε_s (1 / (L : ℝ)) (1 / (L : ℝ)) (z_s t) (V_step t) (mlp_step t) h₀ L j)) ∧
    (∀ t : ℕ, |ceLoss p_ce ((W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h_lm)) -
        ceLoss p_ce ((W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h'_lm))| ≤ 2 * ε_h / lam_lm) ∧
    (∀ x : Fin n → Fin K, |ξbar_e x - μ_e| ≤ ε_e →
      ∀ g' : Fin E → ℝ, (∀ e, |g_e e - g' e| ≤ |ξbar_e x|) →
        ‖(∑ e : Fin E, klProxDist q_e g_e η_e e • f_e e) -
          (∑ e : Fin E, klProxDist q_e g' η_e e • f_e e)‖ ≤
          2 * B_e * Real.sqrt (η_e * (|μ_e| + ε_e))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n_pac → Fin K_pac =>
        ∃ h : Fin H_pac, ε_pac ≤ |(∑ j : Fin n_pac, ℓ_pac h (x j)) / (n_pac : ℝ) -
          ∑ k : Fin K_pac, p_pac k * ℓ_pac h k|),
      ∏ j : Fin n_pac, p_pac (x j) ≤ δ_pac)

theorem pac_moe_muon_unified_m27_witness :
    (2 * (1 : ℝ) ^ 2 * Real.log (2 / (1 / 10 : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤ (24 : ℝ)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let cA : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let cM : ℕ → ℝ := fun t => (7 / 8 : ℝ) ^ t * 6 + (1 - (7 / 8 : ℝ) ^ t) * 4
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => cA t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => cM t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     ∀ i : Fin 3,
       ‖fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 12) (V_step 12) (mlp_step 12) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 7) ∧
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 1, 2, 3]
     let w : Fin 4 → ℝ := ![1 / 4, 3 / 4, 9 / 4, 11 / 4]
     |ceLoss p z - ceLoss p w| ≤ 1 / 2)

```

### `M28` — M28 (`M24 × M26 × M27 × A27 × O28 × D27` | Deepens `M-1`, `M-4`, `M-5` — closes Round 19, 143rd Lean file): — Dual-Logarithmic `Muon` Full `MHA + MLP` Entry-Time Scaling, `KL` LM-H
*File*: `TheoryLab/NNSubRiemannian/M28DualLogMHAKLEntryAndUnified.lean` (362 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_full_mha_mlp_dual_log_entry_scaling {H T d L : ℕ}
    {ε η_a lam_a R_a ε_a η_m lam_m R_m ε_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_a) (hRa : 1 / lam_a < R_a) (hε_a : 0 < ε_a)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_a * lam_a) • W_V ℓ hd t + η_a • U_V ℓ hd t)
    (W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : 1 / lam_m < R_m) (hε_m : 0 < ε_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (W_O : ℕ → Fin H → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (L_head : Fin H → ℝ) (hLh_nn : ∀ hd, 0 ≤ L_head hd)
    (hWO : ∀ ℓ hd u, ‖W_O ℓ hd u‖ ≤ L_head hd * ‖u‖)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) :
    let L_tot : ℝ := ∑ hd : Fin H, L_head hd
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    ∀ t : ℕ,
      max (Real.log ((R_a - 1 / lam_a) / ε_a) / (η_a * lam_a))
        (Real.log ((R_m - 1 / lam_m) / ε_m) / (η_m * lam_m)) ≤ (t : ℝ) →
      ∀ i : Fin T,
        ‖fullMHABlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) W_O (mlp_step t) h₀ L i‖ ≤
          ‖h₀ i‖ + L_tot * (1 / lam_a + ε_a) + (1 / lam_m + ε_m)

theorem muon_lm_head_softcap_kl_log_entry_scaling {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_lm ε_h c β : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam < R₀) (hε_lm : 0 < ε_lm)
    (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hc : 0 < c) (hβ : 0 < β)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    ∀ t : ℕ, Real.log ((R₀ - 1 / lam) / ε_lm) / (η * lam) ≤ (t : ℝ) →
      ceLoss p (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c ∧
      |ceLoss p (fun j => logitSoftcap27 c (z t j)) -
        ceLoss p (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h * (1 / lam + ε_lm) ∧
      |klDiv p (smaxVec (fun j => β * z t j)) -
        klDiv p (smaxVec (fun j => β * z' t j))| ≤ 2 * β * ε_h * (1 / lam + ε_lm)

theorem unified_round19_full_mha_gemma2_certificate
    {V H T d L H_pac n_pac K_pac : ℕ}
    (hV : 1 ≤ V) (hL : 1 ≤ L) (hH_pac : 1 ≤ H_pac) (hK_pac : 1 ≤ K_pac) (hn_pac : 1 ≤ n_pac)
    (z_ce w_ce p_ce : Fin V → ℝ) {c_sc δ_ce β_t : ℝ} (hc_sc : 0 < c_sc) (hβ_t : 0 < β_t)
    (hdiff_ce : ∀ j, |z_ce j - w_ce j| ≤ δ_ce)
    (hp_ce_nn : ∀ i, 0 ≤ p_ce i) (hp_ce_sum : ∑ i, p_ce i = 1)
    {ε_s η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε_s : 0 < ε_s)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_a) (hRa : R_a ≤ 1 / lam_a)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_a * lam_a) • W_V ℓ hd t + η_a • U_V ℓ hd t)
    (W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : R_m ≤ 1 / lam_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (W_O : ℕ → Fin H → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (L_head : Fin H → ℝ) (hLh_nn : ∀ hd, 0 ≤ L_head hd)
    (hWO : ∀ ℓ hd u, ‖W_O ℓ hd u‖ ≤ L_head hd * ‖u‖)
    (z_s : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z_s t ℓ u' i hd j = z_s t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d))
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ) {η_lm lam_lm R_lm ε_h : ℝ}
    (hη_lm : 0 < η_lm) (hlam_lm : 0 < lam_lm) (hηlam_lm : η_lm * lam_lm ≤ 1)
    (hWlm0 : SpecLe (W_lm 0) R_lm) (hRlm : R_lm ≤ 1 / lam_lm) (hUlm : ∀ t, SpecLe (U_lm t) 1)
    (hstep_lm : ∀ t, W_lm (t + 1) = (1 - η_lm * lam_lm) • W_lm t + η_lm • U_lm t)
    (h_lm h'_lm : EuclideanSpace ℝ (Fin d)) (hdiff_lm : ‖h_lm - h'_lm‖ ≤ ε_h)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_pac δ_pac : ℝ)
    (hp_pac : ∀ k, 0 < p_pac k) (hsp_pac : ∑ k : Fin K_pac, p_pac k = 1)
    (hab : a < b) (hℓ_pac : ∀ h k, a ≤ ℓ_pac h k ∧ ℓ_pac h k ≤ b)
    (hε_pac : 0 < ε_pac) (hδ0 : 0 < δ_pac) (hδ1 : δ_pac < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_pac)) /
      (2 * ε_pac ^ 2) ≤ (n_pac : ℝ)) :
    let L_tot : ℝ := ∑ hd : Fin H, L_head hd
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    (ceLoss p_ce (fun j => logitSoftcap27 c_sc (z_ce j)) ≤ Real.log (V : ℝ) + 2 * c_sc ∧
     |ceLoss p_ce (fun j => logitSoftcap27 c_sc (z_ce j)) -
       ceLoss p_ce (fun j => logitSoftcap27 c_sc (w_ce j))| ≤ 2 * δ_ce) ∧
    (ceLoss p_ce z_ce = finEnt p_ce + klDiv p_ce (smaxVec z_ce) ∧
     0 ≤ klDiv p_ce (smaxVec z_ce)) ∧
    ((∀ t i, ‖fullMHABlockStack ε_s (1 / (L : ℝ)) (1 / (L : ℝ)) (z_s t) (V_step t) W_O (mlp_step t) h₀ L i‖ ≤
        ‖h₀ i‖ + L_tot / lam_a + 1 / lam_m) ∧
     (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i →
       fullMHABlockStack ε_s (1 / (L : ℝ)) (1 / (L : ℝ)) (z_s t) (V_step t) W_O (mlp_step t) h₀' L j =
         fullMHABlockStack ε_s (1 / (L : ℝ)) (1 / (L : ℝ)) (z_s t) (V_step t) W_O (mlp_step t) h₀ L j)) ∧
    (∀ t : ℕ, |klDiv p_ce (smaxVec (fun j => β_t * (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h_lm) j)) -
        klDiv p_ce (smaxVec (fun j => β_t * (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h'_lm) j))| ≤
          2 * β_t * ε_h / lam_lm) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n_pac → Fin K_pac =>
        ∃ h : Fin H_pac, ε_pac ≤ |(∑ j : Fin n_pac, ℓ_pac h (x j)) / (n_pac : ℝ) -
          ∑ k : Fin K_pac, p_pac k * ℓ_pac h k|),
      ∏ j : Fin n_pac, p_pac (x j) ≤ δ_pac)

theorem mha_gemma2_unified_m28_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let cA : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let cM : ℕ → ℝ := fun t => (7 / 8 : ℝ) ^ t * 6 + (1 - (7 / 8 : ℝ) ^ t) * 4
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => cA t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ t => cM t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_O : ℕ → Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ _ => (1 / 2 : ℝ) • LinearMap.id
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     ∀ i : Fin 3,
       ‖fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z 12) (V_step 12) W_O (mlp_step 12) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 7) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     |klDiv p (smaxVec (fun j => 3 * z 6 j)) -
       klDiv p (smaxVec (fun j => 3 * z' 6 j))| ≤ 15 / 4)

```

### `M29` — M29 (`M24 × M26 × M28 × A28 × O29 × D28` | Deepens `M-1`, `M-4`, `M-5` — closes Round 20, 147th Lean file): — Quintuple-Logarithmic `Muon` `Concat-MHA + SwiGLU` Entry-Time Scaling,
*File*: `TheoryLab/NNSubRiemannian/M29QuintLogSwiGLUAndUnified.lean` (509 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_concat_mha_swiglu_quint_log_entry_scaling {H T d d_v d_ff L : ℕ}
    {ε η_o lam_o R_o ε_o η_v lam_v R_v ε_v η_g lam_g R_g ε_g
      η_u lam_u R_u ε_u η_d lam_d R_d ε_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : 1 / lam_o < R_o) (hε_o : 0 < ε_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_v) (hRv : 1 / lam_v < R_v) (hε_v : 0 < ε_v)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_v * lam_v) • W_V ℓ hd t + η_v • U_V ℓ hd t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : 1 / lam_g < R_g) (hε_g : 0 < ε_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : 1 / lam_u < R_u) (hε_u : 0 < ε_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : 1 / lam_d < R_d) (hε_d : 0 < ε_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let T_o := Real.log ((R_o - 1 / lam_o) / ε_o) / (η_o * lam_o)
    let T_v := Real.log ((R_v - 1 / lam_v) / ε_v) / (η_v * lam_v)
    let T_g := Real.log ((R_g - 1 / lam_g) / ε_g) / (η_g * lam_g)
    let T_u := Real.log ((R_u - 1 / lam_u) / ε_u) / (η_u * lam_u)
    let T_d := Real.log ((R_d - 1 / lam_d) / ε_d) / (η_d * lam_d)
    ∀ t : ℕ, max T_o (max T_v (max T_g (max T_u T_d))) ≤ (t : ℝ) →
      ∀ i : Fin T,
        ‖fullMHACatBlockStack ε α α (z t) (V_step t) (WO_step t) (mlp_step t) h₀ L i‖ ≤
          ‖h₀ i‖ + (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) +
            (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)

theorem muon_ls_lm_head_log_entry_scaling {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_lm ε_h α c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam < R₀) (hε_lm : 0 < ε_lm)
    (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let ps := smoothLabel α p
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    ∀ t : ℕ, Real.log ((R₀ - 1 / lam) / ε_lm) / (η * lam) ≤ (t : ℝ) →
      |ceLoss ps (z t) - ceLoss ps (z' t)| ≤ 2 * ε_h * (1 / lam + ε_lm) ∧
      |klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t))| ≤ 2 * ε_h * (1 / lam + ε_lm) ∧
      ceLoss ps (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c ∧
      |ceLoss ps (fun j => logitSoftcap27 c (z t j)) -
        ceLoss ps (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h * (1 / lam + ε_lm)

theorem unified_round20_llama_gemma2_ls_certificate
    {V H T d d_v d_ff L H_pac n_pac K_pac : ℕ}
    (hV : 1 ≤ V) (hL : 1 ≤ L) (hH_pac : 1 ≤ H_pac) (hK_pac : 1 ≤ K_pac) (hn_pac : 1 ≤ n_pac)
    (p_ce z_ce w_ce : Fin V → ℝ) {α_ls c_sc δ_ce : ℝ}
    (hα0 : 0 ≤ α_ls) (hα1 : α_ls ≤ 1) (hc_sc : 0 < c_sc)
    (hp_ce_nn : ∀ i, 0 ≤ p_ce i) (hp_ce_sum : ∑ i, p_ce i = 1)
    (hdiff_ce : ∀ j, |z_ce j - w_ce j| ≤ δ_ce)
    (z_att : ℕ → Fin T → ℝ) (i_q j_k : Fin T) (hi_q : 1 ≤ i_q.val) (hj_k : j_k ≤ i_q)
    {ε_s η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε_s : 0 < ε_s)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : R_o ≤ 1 / lam_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_v) (hRv : R_v ≤ 1 / lam_v)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_v * lam_v) • W_V ℓ hd t + η_v • U_V ℓ hd t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : R_g ≤ 1 / lam_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : R_u ≤ 1 / lam_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : R_d ≤ 1 / lam_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z_s : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z_s t ℓ u' i hd j = z_s t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d))
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ) {η_lm lam_lm R_lm ε_h : ℝ}
    (hη_lm : 0 < η_lm) (hlam_lm : 0 < lam_lm) (hηlam_lm : η_lm * lam_lm ≤ 1)
    (hWlm0 : SpecLe (W_lm 0) R_lm) (hRlm : R_lm ≤ 1 / lam_lm) (hUlm : ∀ t, SpecLe (U_lm t) 1)
    (hstep_lm : ∀ t, W_lm (t + 1) = (1 - η_lm * lam_lm) • W_lm t + η_lm • U_lm t)
    (h_lm h'_lm : EuclideanSpace ℝ (Fin d)) (hdiff_lm : ‖h_lm - h'_lm‖ ≤ ε_h)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_pac δ_pac : ℝ)
    (hp_pac : ∀ k, 0 < p_pac k) (hsp_pac : ∑ k : Fin K_pac, p_pac k = 1)
    (hab : a < b) (hℓ_pac : ∀ h k, a ≤ ℓ_pac h k ∧ ℓ_pac h k ≤ b)
    (hε_pac : 0 < ε_pac) (hδ0 : 0 < δ_pac) (hδ1 : δ_pac < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_pac)) /
      (2 * ε_pac ^ 2) ≤ (n_pac : ℝ)) :
    let ps := smoothLabel α_ls p_ce
    let α : ℝ := 1 / (L : ℝ)
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    (ceLoss ps z_ce = finEnt ps + klDiv ps (smaxVec z_ce) ∧
     0 ≤ klDiv ps (smaxVec z_ce) ∧
     |ceLoss ps z_ce - ceLoss ps w_ce| ≤ 2 * δ_ce ∧
     ceLoss ps (fun j => logitSoftcap27 c_sc (z_ce j)) ≤ Real.log (V : ℝ) + 2 * c_sc) ∧
    (∀ t : ℕ,
      causalSmax (fun k => logitSoftcap27 c_sc (z_att t k)) i_q j_k ≤
        Real.exp (2 * c_sc) / (Real.exp (2 * c_sc) + (i_q.val : ℝ)) ∧
      (i_q.val : ℝ) / (Real.exp (2 * c_sc) + (i_q.val : ℝ)) ≤
        1 - causalSmax (fun k => logitSoftcap27 c_sc (z_att t k)) i_q j_k) ∧
    ((∀ t i, ‖fullMHACatBlockStack ε_s α α (z_s t) (V_step t) (WO_step t) (mlp_step t) h₀ L i‖ ≤
        ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
     (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i →
       fullMHACatBlockStack ε_s α α (z_s t) (V_step t) (WO_step t) (mlp_step t) h₀' L j =
         fullMHACatBlockStack ε_s α α (z_s t) (V_step t) (WO_step t) (mlp_step t) h₀ L j)) ∧
    (∀ t : ℕ,
      |ceLoss ps ((W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h_lm)) -
        ceLoss ps ((W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h'_lm))| ≤ 2 * ε_h / lam_lm ∧
      |klDiv ps (smaxVec ((W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h_lm))) -
        klDiv ps (smaxVec ((W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h'_lm)))| ≤ 2 * ε_h / lam_lm) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n_pac → Fin K_pac =>
        ∃ h : Fin H_pac, ε_pac ≤ |(∑ j : Fin n_pac, ℓ_pac h (x j)) / (n_pac : ℝ) -
          ∑ k : Fin K_pac, p_pac k * ℓ_pac h k|),
      ∏ j : Fin n_pac, p_pac (x j) ≤ δ_pac)

theorem llama_gemma2_ls_m29_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let ps := smoothLabel (1 / 4) (![0, 0, 0, 1] : Fin 4 → ℝ)
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     |ceLoss ps (z 6) - ceLoss ps (z' 6)| ≤ 5 / 4 ∧
     |klDiv ps (smaxVec (z 6)) - klDiv ps (smaxVec (z' 6))| ≤ 5 / 4 ∧
     ceLoss ps (fun j => logitSoftcap27 2 (z 6 j)) ≤ Real.log 4 + 4) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_O0 : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 1 else 0
     let c1 : ℕ → ℝ := fun t => (1 / 2 : ℝ) ^ t * 2 + (1 - (1 / 2 : ℝ) ^ t) * 1
     let cD : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let rV : ℝ := 1 - 1 / (2 * Real.sqrt 2)
     let cV : ℕ → ℝ := fun t => rV ^ t * (2 * Real.sqrt 2) + (1 - rV ^ t) * Real.sqrt 2
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := fun _ t => c1 t • W_O0
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => cV t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ t => cD t • W_d0
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     ∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 12) (V_step 12) (WO_step 12) (mlp_step 12) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 69 / 8 + 3 * Real.sqrt 2 / 4)

```

### `M30` — M30 (`M24 × M29 × A29 × O30 × D29` | Deepens `M-1`, `M-4`, `M-5` — **30th `M` milestone, closes Round 21, 151st Lean file!**): — `O(log(1/ε)/(η α_z))` `Z-Loss` Centering Scaling, Q
*File*: `TheoryLab/NNSubRiemannian/M30ZLossLogGQAScalingAndUnified.lean` (454 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem zloss_centering_log_time_scaling {V : ℕ} (hV : 1 ≤ V) {α_z η ε_z : ℝ}
    (hα : 0 < α_z) (hη : 0 < η) (hηα : 2 * η * α_z ≤ 1) (hε_z : 0 < ε_z)
    (z : Fin V → ℝ) (hinit : ε_z < |lseVec z|)
    (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hstep : ∀ t : ℕ, c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))) :
    ∀ t : ℕ, Real.log (|lseVec z| / ε_z) / (2 * η * α_z) ≤ (t : ℝ) →
      |lseVec (fun j => z j + c t)| ≤ ε_z ∧
      zLoss α_z (fun j => z j + c t) ≤ α_z * ε_z ^ 2

theorem muon_gqa_swiglu_quint_log_entry_scaling {H H_kv T d d_v d_ff L : ℕ}
    (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d)
    (grp : Fin H → Fin H_kv)
    {ε η_o lam_o R_o ε_o η_v lam_v R_v ε_v η_g lam_g R_g ε_g
      η_u lam_u R_u ε_u η_d lam_d R_d ε_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : 1 / lam_o < R_o) (hε_o : 0 < ε_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : 1 / lam_v < R_v) (hε_v : 0 < ε_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : 1 / lam_g < R_g) (hε_g : 0 < ε_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : 1 / lam_u < R_u) (hε_u : 0 < ε_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : 1 / lam_d < R_d) (hε_d : 0 < ε_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let T_o := Real.log ((R_o - 1 / lam_o) / ε_o) / (η_o * lam_o)
    let T_v := Real.log ((R_v - 1 / lam_v) / ε_v) / (η_v * lam_v)
    let T_g := Real.log ((R_g - 1 / lam_g) / ε_g) / (η_g * lam_g)
    let T_u := Real.log ((R_u - 1 / lam_u) / ε_u) / (η_u * lam_u)
    let T_d := Real.log ((R_d - 1 / lam_d) / ε_d) / (η_d * lam_d)
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    ∀ t : ℕ, max T_o (max T_v (max T_g (max T_u T_d))) ≤ (t : ℝ) →
      ∀ i : Fin T,
        ‖fullMHACatBlockStack ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ L i‖ ≤
          ‖h₀ i‖ + (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) +
            (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)

theorem unified_round21_palm_olmo_llama3_certificate
    {V H H_kv T d d_v d_ff L H_pac n_pac K_pac : ℕ}
    (hV : 1 ≤ V) (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hH_pac : 1 ≤ H_pac) (hK_pac : 1 ≤ K_pac) (hn_pac : 1 ≤ n_pac)
    (grp : Fin H → Fin H_kv)
    (p_ce z_ce : Fin V → ℝ) {α_z : ℝ} (hα_z : 0 < α_z)
    (hp_ce_nn : ∀ i, 0 ≤ p_ce i) (hp_ce_sum : ∑ i, p_ce i = 1)
    {ε_s η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε_s : 0 < ε_s)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : R_o ≤ 1 / lam_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : R_v ≤ 1 / lam_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : R_g ≤ 1 / lam_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : R_u ≤ 1 / lam_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : R_d ≤ 1 / lam_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z_s : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z_s t ℓ u' i hd j = z_s t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d))
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ) {η_lm lam_lm R_lm R_h : ℝ}
    (hη_lm : 0 < η_lm) (hlam_lm : 0 < lam_lm) (hηlam_lm : η_lm * lam_lm ≤ 1)
    (hWlm0 : SpecLe (W_lm 0) R_lm) (hRlm : R_lm ≤ 1 / lam_lm) (hUlm : ∀ t, SpecLe (U_lm t) 1)
    (hstep_lm : ∀ t, W_lm (t + 1) = (1 - η_lm * lam_lm) • W_lm t + η_lm • U_lm t)
    (h_lm : EuclideanSpace ℝ (Fin d)) (hRh : ‖h_lm‖ ≤ R_h)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_pac δ_pac : ℝ)
    (hp_pac : ∀ k, 0 < p_pac k) (hsp_pac : ∑ k : Fin K_pac, p_pac k = 1)
    (hab : a < b) (hℓ_pac : ∀ h k, a ≤ ℓ_pac h k ∧ ℓ_pac h k ≤ b)
    (hε_pac : 0 < ε_pac) (hδ0 : 0 < δ_pac) (hδ1 : δ_pac < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_pac)) /
      (2 * ε_pac ^ 2) ≤ (n_pac : ℝ)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let z_lm : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h_lm)
    (zLoss α_z (fun j => z_ce j - lseVec z_ce) = 0 ∧
     ∑ j : Fin V, |smaxVec z_ce j - p_ce j| = 2 * tvDist (smaxVec z_ce) p_ce ∧
     2 * tvDist (smaxVec z_ce) p_ce ≤ 2 ∧
     ∑ j : Fin V, (smaxVec z_ce j - p_ce j) ^ 2 ≤ 2) ∧
    (∀ t : ℕ, |lseVec (z_lm t)| ≤ Real.log (V : ℝ) + R_h / lam_lm ∧
      ∑ j : Fin V, |(smaxVec (z_lm t) j - p_ce j) + 2 * α_z * lseVec (z_lm t) * smaxVec (z_lm t) j| ≤
        2 + 2 * α_z * |lseVec (z_lm t)|) ∧
    ((((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
     (∀ t i, ‖fullMHACatBlockStack ε_s α α (z_s t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ L i‖ ≤
        ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
     (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i →
       fullMHACatBlockStack ε_s α α (z_s t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀' L j =
         fullMHACatBlockStack ε_s α α (z_s t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ L j)) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n_pac → Fin K_pac =>
        ∃ h : Fin H_pac, ε_pac ≤ |(∑ j : Fin n_pac, ℓ_pac h (x j)) / (n_pac : ℝ) -
          ∑ k : Fin K_pac, p_pac k * ℓ_pac h k|),
      ∏ j : Fin n_pac, p_pac (x j) ≤ δ_pac)

theorem palm_olmo_llama3_m30_witness :
    (let z : Fin 4 → ℝ := ![2, 2, 2, 2]
     let c : ℕ → ℝ := Nat.rec 0 (fun _ ct => ct - (1 / 2 : ℝ) * (2 * (1 / 4 : ℝ) * (lseVec z + ct)))
     |lseVec (fun j => z j + c 12)| ≤ 1 / 2 ∧
     zLoss (1 / 4) (fun j => z j + c 12) ≤ 1 / 16) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 1 else 0
     let c1 : ℕ → ℝ := fun t => (1 / 2 : ℝ) ^ t * 2 + (1 - (1 / 2 : ℝ) ^ t) * 1
     let cD : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := fun _ t => c1 t • W_O0
     let W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => c1 t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ t => cD t • W_d0
     let V_kv_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 4 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     (((2 * 2 * 2 : ℕ) : ℝ) / ((4 * 2 * 2 : ℕ) : ℝ) = 1 / 2) ∧
     ∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 12) (gqaLift grp (V_kv_step 12)) (WO_step 12) (mlp_step 12) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 81 / 8)

```

### `M31` — M31 (`M24 × M30 × A30 × O31 × D30` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 22, 155th Lean file!**): — `O(log(2 α_z |lse z|)/(η α_z))` Convexification Scaling, Quintuple-Log 
*File*: `TheoryLab/NNSubRiemannian/M31ConvexifyLogSWAScalingAndUnified.lean` (476 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem zloss_convexify_log_time_scaling {V : ℕ} (hV : 1 ≤ V) {α_z η : ℝ}
    (hα : 0 < α_z) (hη : 0 < η) (hηα : 2 * η * α_z ≤ 1)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (z : Fin V → ℝ) (hinit : 1 < 2 * α_z * |lseVec z|)
    (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hstep : ∀ t : ℕ, c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))) :
    ∀ t : ℕ, Real.log (2 * α_z * |lseVec z|) / (2 * η * α_z) ≤ (t : ℝ) →
      ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (fun j => z j + c t) v + zLossHessQuad α_z (fun j => z j + c t) v

theorem muon_swa_gqa_swiglu_quint_log_entry_scaling {H H_kv T d d_v d_ff L : ℕ} (W : ℕ)
    (hT : 1 ≤ T) (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d)
    (grp : Fin H → Fin H_kv)
    {ε η_o lam_o R_o ε_o η_v lam_v R_v ε_v η_g lam_g R_g ε_g
      η_u lam_u R_u ε_u η_d lam_d R_d ε_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : 1 / lam_o < R_o) (hε_o : 0 < ε_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : 1 / lam_v < R_v) (hε_v : 0 < ε_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : 1 / lam_g < R_g) (hε_g : 0 < ε_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : 1 / lam_u < R_u) (hε_u : 0 < ε_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : 1 / lam_d < R_d) (hε_d : 0 < ε_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_window : ∀ t ℓ u u' i,
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let T_o := Real.log ((R_o - 1 / lam_o) / ε_o) / (η_o * lam_o)
    let T_v := Real.log ((R_v - 1 / lam_v) / ε_v) / (η_v * lam_v)
    let T_g := Real.log ((R_g - 1 / lam_g) / ε_g) / (η_g * lam_g)
    let T_u := Real.log ((R_u - 1 / lam_u) / ε_u) / (η_u * lam_u)
    let T_d := Real.log ((R_d - 1 / lam_d) / ε_d) / (η_d * lam_d)
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
      ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) ≤
      ((W + 1 : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    ∀ t : ℕ, max T_o (max T_v (max T_g (max T_u T_d))) ≤ (t : ℝ) →
      ∀ i : Fin T,
        ‖swaMHACatBlockStack W ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ L i‖ ≤
          ‖h₀ i‖ + (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) +
            (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)

theorem unified_round22_fisher_swa_gqa_certificate
    {V H H_kv T d d_v d_ff L H_pac n_pac K_pac : ℕ} (W : ℕ)
    (hV : 1 ≤ V) (hT : 1 ≤ T) (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hH_pac : 1 ≤ H_pac) (hK_pac : 1 ≤ K_pac) (hn_pac : 1 ≤ n_pac)
    (grp : Fin H → Fin H_kv)
    (p_ce z_ce v_ce : Fin V → ℝ) {α_z : ℝ} (hα_z : 0 < α_z)
    (hp_ce_nn : ∀ i, 0 ≤ p_ce i) (hp_ce_sum : ∑ i, p_ce i = 1)
    {ε_s η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε_s : 0 < ε_s)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : R_o ≤ 1 / lam_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : R_v ≤ 1 / lam_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : R_g ≤ 1 / lam_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : R_u ≤ 1 / lam_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : R_d ≤ 1 / lam_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z_s : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_window : ∀ t ℓ u u' i,
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z_s t ℓ u' i hd j = z_s t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d))
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ) {η_lm lam_lm R_lm R_h : ℝ}
    (hη_lm : 0 < η_lm) (hlam_lm : 0 < lam_lm) (hηlam_lm : η_lm * lam_lm ≤ 1)
    (hWlm0 : SpecLe (W_lm 0) R_lm) (hRlm : R_lm ≤ 1 / lam_lm) (hUlm : ∀ t, SpecLe (U_lm t) 1)
    (hstep_lm : ∀ t, W_lm (t + 1) = (1 - η_lm * lam_lm) • W_lm t + η_lm • U_lm t)
    (h_lm : EuclideanSpace ℝ (Fin d)) (hRh : ‖h_lm‖ ≤ R_h)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_pac δ_pac : ℝ)
    (hp_pac : ∀ k, 0 < p_pac k) (hsp_pac : ∑ k : Fin K_pac, p_pac k = 1)
    (hab : a < b) (hℓ_pac : ∀ h k, a ≤ ℓ_pac h k ∧ ℓ_pac h k ≤ b)
    (hε_pac : 0 < ε_pac) (hδ0 : 0 < δ_pac) (hδ1 : δ_pac < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_pac)) /
      (2 * ε_pac ^ 2) ≤ (n_pac : ℝ)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let z_lm : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h_lm)
    (0 ≤ ceFisherQuad z_ce v_ce ∧ ceFisherQuad z_ce v_ce ≤ (1 / 2) * ∑ i : Fin V, (v_ce i) ^ 2 ∧
     ceFisherQuad z_ce (fun _ => 1) = 0) ∧
    ((∀ t : ℕ, ∀ v : Fin V → ℝ,
       |ceFisherQuad (z_lm t) v + zLossHessQuad α_z (z_lm t) v| ≤
         ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + R_h / lam_lm)) * ∑ i : Fin V, (v i) ^ 2) ∧
     (2 * α_z * (Real.log (V : ℝ) + R_h / lam_lm) ≤ 1 →
       ∀ t : ℕ, ∀ v : Fin V → ℝ, 0 ≤ ceFisherQuad (z_lm t) v + zLossHessQuad α_z (z_lm t) v)) ∧
    ((((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
       ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
     (∀ t i, ‖swaMHACatBlockStack W ε_s α α (z_s t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ L i‖ ≤
        ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
     (∀ t K i, (∀ j : Fin T, (i.val ≤ j.val + K * W ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
       swaMHACatBlockStack W ε_s α α (z_s t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀' K i =
         swaMHACatBlockStack W ε_s α α (z_s t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ K i)) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n_pac → Fin K_pac =>
        ∃ h : Fin H_pac, ε_pac ≤ |(∑ j : Fin n_pac, ℓ_pac h (x j)) / (n_pac : ℝ) -
          ∑ k : Fin K_pac, p_pac k * ℓ_pac h k|),
      ∏ j : Fin n_pac, p_pac (x j) ≤ δ_pac)

theorem fisher_swa_gqa_m31_witness :
    (let z : Fin 2 → ℝ := ![-6, -6]
     let c : ℕ → ℝ := Nat.rec 0 (fun _ ct => ct - (1 / 2 : ℝ) * (2 * (1 / 4 : ℝ) * (lseVec z + ct)))
     ∀ v : Fin 2 → ℝ,
       0 ≤ ceFisherQuad (fun j => z j + c 4) v + zLossHessQuad (1 / 4) (fun j => z j + c 4) v) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 1 else 0
     let c1 : ℕ → ℝ := fun t => (1 / 2 : ℝ) ^ t * 2 + (1 - (1 / 2 : ℝ) ^ t) * 1
     let cD : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := fun _ t => c1 t • W_O0
     let W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => c1 t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ t => cD t • W_d0
     let V_kv_step : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 5 → Fin 4 → Fin 5 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     (((min 5 (1 + 1) * 2 * 2 : ℕ) : ℝ) / ((5 * 4 * 2 : ℕ) : ℝ) = 1 / 5) ∧
     ∀ i : Fin 5,
       ‖swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z 12) (gqaLift grp (V_kv_step 12)) (WO_step 12) (mlp_step 12) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 81 / 8)

```

### `M32` — M32 (`M24 × M31 × A31 × O32 × D31` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 23, 159th Lean file!**): — `O(log(…)/(η λ))` `β`-Scaled PSD Entry Scaling, Triple-Log `Q/K/V` Cont
*File*: `TheoryLab/NNSubRiemannian/M32TempPSDLogQKVAndUnified.lean` (400 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_temp_psd_log_time_scaling {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h β α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam < R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hβ : 0 < β) (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h)
    (hmargin : 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) < 1)
    (hinit : 1 - 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) <
      2 * α_z * β * R_h * (R₀ - 1 / lam)) :
    let m : ℝ := 1 - 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam)
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let zβ : ℕ → Fin V → ℝ := fun t k => β * z t k
    ∀ t : ℕ,
      Real.log ((2 * α_z * β * R_h * (R₀ - 1 / lam)) / m) / (η * lam) ≤ (t : ℝ) →
      ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k)

theorem muon_swa_qkv_triple_log_entry_scaling {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 ε_q η_k lam_k R_k0 ε_k η_v lam_v R_v0 ε_v R_x R_k δ_q : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q < R_q0) (hε_q : 0 < ε_q)
    (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k < R_k0) (hε_k : 0 < ε_k)
    (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v < R_v0) (hε_v : 0 < ε_v)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z : ℕ → Fin T → ℝ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (z t) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (u t j - μ t)) • V t j
    ∀ t : ℕ,
      max (Real.log ((R_q0 - 1 / lam_q) / ε_q) / (η_q * lam_q))
        (max (Real.log ((R_k0 - 1 / lam_k) / ε_k) / (η_k * lam_k))
          (Real.log ((R_v0 - 1 / lam_v) / ε_v) / (η_v * lam_v))) ≤ (t : ℝ) →
      ‖D t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / lam_v + ε_v) * (1 / lam_q + ε_q) * (1 / lam_k + ε_k) * δ_q

theorem unified_round23_swa_jac_temp_certificate
    {V d T d_k d_v H_pac K_pac n_pac : ℕ} (W : ℕ) (i : Fin T)
    (hV : 1 ≤ V) (hHpac : 1 ≤ H_pac) (hKpac : 1 ≤ K_pac) (hnpac : 1 ≤ n_pac)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η_lm lam_lm R_lm0 R_h β α_z : ℝ}
    (hη_lm : 0 < η_lm) (hlam_lm : 0 < lam_lm) (hηlam_lm : η_lm * lam_lm ≤ 1)
    (hWlm0 : SpecLe (W_lm 0) R_lm0) (hRlm0 : R_lm0 ≤ 1 / lam_lm)
    (hUlm : ∀ t, SpecLe (U_lm t) 1)
    (hstepLM : ∀ t, W_lm (t + 1) = (1 - η_lm * lam_lm) • W_lm t + η_lm • U_lm t)
    (hβ : 0 < β) (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ j : Fin V, p_tgt j = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h)
    (hthresh : 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam_lm) ≤ 1)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 R_x R_k δ_q : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z_attn : ℕ → Fin T → ℝ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k_attn x_attn : Fin T → EuclideanSpace ℝ (Fin d))
    (hk_attn : ∀ j ∈ swaWin W i, ‖k_attn j‖ ≤ R_k)
    (hx_attn : ∀ j ∈ swaWin W i, ‖x_attn j‖ ≤ R_x)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_p δ_p : ℝ)
    (hp_pac : ∀ j, 0 < p_pac j) (hsp_pac : ∑ j : Fin K_pac, p_pac j = 1)
    (hab : a < b) (hℓ_pac : ∀ hh j, a ≤ ℓ_pac hh j ∧ ℓ_pac hh j ≤ b)
    (hεp : 0 < ε_p) (hδp0 : 0 < δ_p) (hδp1 : δ_p < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_p)) /
      (2 * ε_p ^ 2) ≤ (n_pac : ℝ)) :
    let z_lm : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let zβ : ℕ → Fin V → ℝ := fun t j => β * z_lm t j
    let Win := swaWin W i
    let u_attn : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k_attn j))
    let p_a : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (z_attn t) i
    let μ_a : ℕ → ℝ := fun t => ∑ j ∈ Win, p_a t j * u_attn t j
    let V_a : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x_attn j)
    let D_a : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p_a t j * (u_attn t j - μ_a t)) • V_a t j
    let μ_p : Fin H_pac → ℝ := fun hh => ∑ j : Fin K_pac, p_pac j * ℓ_pac hh j
    let emp : Fin H_pac → (Fin n_pac → Fin K_pac) → ℝ :=
      fun hh xs => (∑ j : Fin n_pac, ℓ_pac hh (xs j)) / (n_pac : ℝ)
    let w : (Fin n_pac → Fin K_pac) → ℝ := fun xs => ∏ j : Fin n_pac, p_pac (xs j)
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      ceFisherQuad (zβ t) (fun m => β * v m) = β ^ 2 * ceFisherQuad (zβ t) v ∧
      0 ≤ β ^ 2 * ceFisherQuad (zβ t) v ∧
      β ^ 2 * ceFisherQuad (zβ t) v ≤ (β ^ 2 / 2) * ∑ m : Fin V, (v m) ^ 2) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      0 ≤ ceFisherQuad (zβ t) (fun m => β * v m) +
        zLossHessQuad α_z (zβ t) (fun m => β * v m)) ∧
    (∀ t : ℕ,
      |lseVec (zβ t)| ≤ Real.log (V : ℝ) + β * R_h / lam_lm) ∧
    (∀ t : ℕ,
      ‖D_a t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ)) /
        (Real.sqrt 2 * lam_v * lam_q * lam_k) * δ_q) ∧
    (∑ xs ∈ Finset.univ.filter (fun xs : Fin n_pac → Fin K_pac =>
        ∃ hh : Fin H_pac, ε_p ≤ |emp hh xs - μ_p hh|), w xs ≤ δ_p)

theorem swa_jac_temp_m32_witness :
    (let E := rectEmbedM32 4 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
       Nat.rec ((10 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let h : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0]
     let z2 : Fin 4 → ℝ := fun k => (2 : ℝ) * (W_lm 2).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h) k
     ∀ v : Fin 4 → ℝ,
       0 ≤ ceFisherQuad z2 (fun k => (2 : ℝ) * v k) +
         zLossHessQuad (1 / 16) z2 (fun k => (2 : ℝ) * v k)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedM32 3 2
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((2 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let z : ℕ → Fin 5 → ℝ := fun _ _ => 0
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let p : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (z t) 3
     let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
     ‖∑ j ∈ Win, (p 2 j * (u 2 j - μ 2)) • rectMatToEuclLin (W_Q 2) (x j)‖ ≤ 27 / 16)

```

### `M33` — M33 (`M24 × M32 × A32 × O33 × D32` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 24, 163rd Lean file!**): — `RMSNorm-ε → Muon` Log Entry Scaling, Triple-Log Soft-Capped `Q/K/V` `s
*File*: `TheoryLab/NNSubRiemannian/M33RMSNormLogSoftcapQKVAndUnified.lean` (370 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_rmsnorm_linear_log_entry_scaling {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε_w ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : 1 / lam < R₀) (hεw : 0 < ε_w)
    (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Drms
    ∀ t : ℕ,
      Real.log ((R₀ - 1 / lam) / ε_w) / (η * lam) ≤ (t : ℝ) →
      ‖Dlin t‖ ≤ (1 / lam + ε_w) * ‖v‖ / r ∧
      (1 / lam + ε_w) * ‖v‖ / r ≤ (1 / lam + ε_w) * ‖v‖ / Real.sqrt ε

theorem muon_softcap_swa_qkv_triple_log_entry_scaling {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 ε_q η_k lam_k R_k0 ε_k η_v lam_v R_v0 ε_v c R_x R_k δ_q κ : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q < R_q0) (hε_q : 0 < ε_q)
    (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k < R_k0) (hε_k : 0 < ε_k)
    (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v < R_v0) (hε_v : 0 < ε_v)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z : ℕ → Fin T → ℝ)
    (hκ : ∀ t : ℕ, ∀ j ∈ swaWin W i, 1 / Real.cosh (z t j / c) ^ 2 ≤ κ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let psc : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (fun m => logitSoftcap27 c (z t m)) i
    let w : ℕ → Fin T → ℝ := fun t j => (1 / Real.cosh (z t j / c) ^ 2) * u t j
    let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc t j * (w t j - μsc t)) • V t j
    ∀ t : ℕ,
      max (Real.log ((R_q0 - 1 / lam_q) / ε_q) / (η_q * lam_q))
        (max (Real.log ((R_k0 - 1 / lam_k) / ε_k) / (η_k * lam_k))
          (Real.log ((R_v0 - 1 / lam_v) / ε_v) / (η_v * lam_v))) ≤ (t : ℝ) →
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / lam_v + ε_v) * (1 / lam_q + ε_q) * (1 / lam_k + ε_k) * δ_q

theorem unified_round24_softcap_rmsnorm_certificate
    {T m d d_k d_v H_pac K_pac n_pac : ℕ} (W : ℕ) (i : Fin T)
    (hHpac : 1 ≤ H_pac) (hKpac : 1 ≤ K_pac) (hnpac : 1 ≤ n_pac)
    (W_rms U_rms : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η_r lam_r R_r0 ε_r : ℝ}
    (hη_r : 0 < η_r) (hlam_r : 0 < lam_r) (hηlam_r : η_r * lam_r ≤ 1)
    (hWr0 : SpecLe (W_rms 0) R_r0) (hRr0 : R_r0 ≤ 1 / lam_r) (hUr : ∀ t, SpecLe (U_rms t) 1)
    (hstepR : ∀ t, W_rms (t + 1) = (1 - η_r * lam_r) • W_rms t + η_r • U_rms t)
    (hεr : 0 < ε_r) (x_r v_r : EuclideanSpace ℝ (Fin d))
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 c R_x R_k δ_q κ : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z_attn : ℕ → Fin T → ℝ)
    (hκ : ∀ t : ℕ, ∀ j ∈ swaWin W i, 1 / Real.cosh (z_attn t j / c) ^ 2 ≤ κ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k_attn x_attn : Fin T → EuclideanSpace ℝ (Fin d))
    (hk_attn : ∀ j ∈ swaWin W i, ‖k_attn j‖ ≤ R_k)
    (hx_attn : ∀ j ∈ swaWin W i, ‖x_attn j‖ ≤ R_x)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_p δ_p : ℝ)
    (hp_pac : ∀ j, 0 < p_pac j) (hsp_pac : ∑ j : Fin K_pac, p_pac j = 1)
    (hab : a < b) (hℓ_pac : ∀ hh j, a ≤ ℓ_pac hh j ∧ ℓ_pac hh j ≤ b)
    (hεp : 0 < ε_p) (hδp0 : 0 < δ_p) (hδp1 : δ_p < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_p)) /
      (2 * ε_p ^ 2) ≤ (n_pac : ℝ)) :
    let r : ℝ := Real.sqrt (‖x_r‖ ^ 2 + ε_r)
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v_r - ((r ^ 2)⁻¹ * inner ℝ x_r v_r) • x_r)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W_rms t) Drms
    let Win := swaWin W i
    let u_a : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k_attn j))
    let psc : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (fun l => logitSoftcap27 c (z_attn t l)) i
    let w_a : ℕ → Fin T → ℝ := fun t j => (1 / Real.cosh (z_attn t j / c) ^ 2) * u_a t j
    let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w_a t j
    let V_a : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x_attn j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc t j * (w_a t j - μsc t)) • V_a t j
    let μ_p : Fin H_pac → ℝ := fun hh => ∑ j : Fin K_pac, p_pac j * ℓ_pac hh j
    let emp : Fin H_pac → (Fin n_pac → Fin K_pac) → ℝ :=
      fun hh xs => (∑ j : Fin n_pac, ℓ_pac hh (xs j)) / (n_pac : ℝ)
    let w_p : (Fin n_pac → Fin K_pac) → ℝ := fun xs => ∏ j : Fin n_pac, p_pac (xs j)
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v_r‖ / (lam_r * r) ∧ ‖Dlin t‖ ≤ ‖v_r‖ / (lam_r * Real.sqrt ε_r)) ∧
    (∀ t : ℕ,
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ)) /
        (Real.sqrt 2 * lam_v * lam_q * lam_k) * δ_q) ∧
    (∀ x0 : ℝ, 1 / Real.cosh x0 ^ 2 ≤ 4 * Real.exp (-2 * |x0|)) ∧
    (∀ t : ℕ, ∀ j : Fin T,
      psc t j ≤ Real.exp (2 * c) / (Real.exp (2 * c) + ((Win.card : ℝ) - 1))) ∧
    (∑ xs ∈ Finset.univ.filter (fun xs : Fin n_pac → Fin K_pac =>
        ∃ hh : Fin H_pac, ε_p ≤ |emp hh xs - μ_p hh|), w_p xs ≤ δ_p)

theorem softcap_rmsnorm_m33_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedM33
     let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((4 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * (1 / 2)) • W + (1 / 2 : ℝ) • E)
     let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
     let v_orth : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let D_orth := r⁻¹ • (v_orth - ((r ^ 2)⁻¹ * inner ℝ x v_orth) • x)
     ‖rectMatToEuclLin (W 6) D_orth‖ ≤ 5 / (2 * Real.sqrt 2)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedM33
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((2 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let z : ℕ → Fin 5 → ℝ := fun _ => ![0, 10, 10, 10, 0]
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let psc : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (fun m => logitSoftcap27 1 (z t m)) 3
     let w : ℕ → Fin 5 → ℝ := fun t j => (1 / Real.cosh (z t j / 1) ^ 2) * u t j
     let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
     ‖∑ j ∈ Win, (psc 2 j * (w 2 j - μsc 2)) • rectMatToEuclLin (W_Q 2) (x j)‖ ≤
       (27 / 4) * Real.exp (-20))

```

### `M34` — M34 (`M24 × M33 × A33 × O34 × D33` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 25, 167th Lean file!**): — Triple-Log `SwiGLU` Jacobian Entry Scaling, `Pre-Norm` `L`-Layer Log En
*File*: `TheoryLab/NNSubRiemannian/M34SwiGLUPreNormLogScalingAndUnified.lean` (491 lines | 5 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_swiglu_triple_log_entry_scaling {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g0 ε_g η_u lam_u R_u0 ε_u η_d lam_d R_d0 ε_d : ℝ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g0) (hRg0 : 1 / lam_g < R_g0) (hε_g : 0 < ε_g)
    (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u0) (hRu0 : 1 / lam_u < R_u0) (hε_u : 0 < ε_u)
    (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d0) (hRd0 : 1 / lam_d < R_d0) (hε_d : 0 < ε_d)
    (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (u v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t v k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t v k)))
    ∀ t : ℕ,
      max (Real.log ((R_g0 - 1 / lam_g) / ε_g) / (η_g * lam_g))
        (max (Real.log ((R_u0 - 1 / lam_u) / ε_u) / (η_u * lam_u))
          (Real.log ((R_d0 - 1 / lam_d) / ε_d) / (η_d * lam_d))) ≤ (t : ℝ) →
      ‖Dffn t‖ ≤ (9 / 4) * (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u) * ‖u‖ * ‖v‖

theorem muon_prenorm_stack_log_entry_scaling_m34 {m d L : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (G : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (D_F : ℕ → EuclideanSpace ℝ (Fin d))
    {η lam R₀ ε_w ε L_F : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : 1 / lam < R₀) (hεw : 0 < ε_w)
    (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (hLF : 0 ≤ L_F) (hL : 1 ≤ L)
    (x v : EuclideanSpace ℝ (Fin d))
    (hG_deriv : ∀ t : ℕ,
      HasDerivAt (fun s : ℝ => G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (D_F t) 0)
    (hG_bound : ∀ t : ℕ,
      ‖D_F t‖ ≤ L_F * ‖rectMatToEuclLin (W t)
        ((Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ •
          (v - ((Real.sqrt (‖x‖ ^ 2 + ε) ^ 2)⁻¹ * inner ℝ x v) • x))‖) :
    let α : ℝ := 1 / (L : ℝ)
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • D_F t
    let Be : ℝ := 1 / lam + ε_w
    ∀ t : ℕ,
      Real.log ((R₀ - 1 / lam) / ε_w) / (η * lam) ≤ (t : ℝ) →
      ‖Dblock t‖ ≤ (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) * ‖v‖ ∧
      (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (L_F * Be / Real.sqrt ε) ∧
      (∀ v_seq : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ ℓ < L, ‖v_seq (ℓ + 1)‖ ≤ (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) * ‖v_seq ℓ‖) →
        ‖v_seq L‖ ≤ Real.exp (L_F * Be / Real.sqrt ε) * ‖v_seq 0‖)

theorem muon_swiglu_prenorm_triple_log_entry_scaling {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g0 ε_g η_u lam_u R_u0 ε_u η_d lam_d R_d0 ε_d ε α : ℝ} {L : ℕ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g0) (hRg0 : 1 / lam_g < R_g0) (hε_g : 0 < ε_g)
    (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u0) (hRu0 : 1 / lam_u < R_u0) (hε_u : 0 < ε_u)
    (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d0) (hRd0 : 1 / lam_d < R_d0) (hε_d : 0 < ε_d)
    (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (hε : 0 < ε) (hL : 1 ≤ L) (x v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let u : EuclideanSpace ℝ (Fin d) := rmsNormEpsVec ε x
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t Drms k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t Drms k)))
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • Dffn t
    let Ke : ℝ := (9 / 4) * (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)
    ∀ t : ℕ,
      max (Real.log ((R_g0 - 1 / lam_g) / ε_g) / (η_g * lam_g))
        (max (Real.log ((R_u0 - 1 / lam_u) / ε_u) / (η_u * lam_u))
          (Real.log ((R_d0 - 1 / lam_d) / ε_d) / (η_d * lam_d))) ≤ (t : ℝ) →
      ‖Dblock t‖ ≤ (1 + |α| * Ke / r) * ‖v‖ ∧
      ‖Dblock t‖ ≤ (1 + |α| * Ke / Real.sqrt ε) * ‖v‖ ∧
      (1 + Ke / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (Ke / Real.sqrt ε)

theorem unified_round25_swiglu_prenorm_certificate
    {m d d_ff L H_pac K_pac n_pac : ℕ}
    (hHpac : 1 ≤ H_pac) (hKpac : 1 ≤ K_pac) (hnpac : 1 ≤ n_pac)
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d ε α : ℝ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g) (hRg : R_g ≤ 1 / lam_g) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u) (hRu : R_u ≤ 1 / lam_u) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d) (hRd : R_d ≤ 1 / lam_d) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (W_st U_st : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (G_st : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (D_F : ℕ → EuclideanSpace ℝ (Fin d))
    {η_s lam_s R_s L_F : ℝ}
    (hη_s : 0 < η_s) (hlam_s : 0 < lam_s) (hηlam_s : η_s * lam_s ≤ 1)
    (hWs0 : SpecLe (W_st 0) R_s) (hRs : R_s ≤ 1 / lam_s) (hUs : ∀ t, SpecLe (U_st t) 1)
    (hstepS : ∀ t, W_st (t + 1) = (1 - η_s * lam_s) • W_st t + η_s • U_st t)
    (hε : 0 < ε) (hLF : 0 ≤ L_F) (hL : 1 ≤ L) (x v : EuclideanSpace ℝ (Fin d))
    (hG_deriv : ∀ t : ℕ,
      HasDerivAt (fun s : ℝ => G_st t (rectMatToEuclLin (W_st t) (rmsNormEpsVec ε (x + s • v))))
        (D_F t) 0)
    (hG_bound : ∀ t : ℕ,
      ‖D_F t‖ ≤ L_F * ‖rectMatToEuclLin (W_st t)
        ((Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ •
          (v - ((Real.sqrt (‖x‖ ^ 2 + ε) ^ 2)⁻¹ * inner ℝ x v) • x))‖)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_p δ_p : ℝ)
    (hp_pac : ∀ j, 0 < p_pac j) (hsp_pac : ∑ j : Fin K_pac, p_pac j = 1)
    (hab : a < b) (hℓ_pac : ∀ hh j, a ≤ ℓ_pac hh j ∧ ℓ_pac hh j ≤ b)
    (hεp : 0 < ε_p) (hδp0 : 0 < δ_p) (hδp1 : δ_p < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_p)) /
      (2 * ε_p ^ 2) ≤ (n_pac : ℝ)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let u : EuclideanSpace ℝ (Fin d) := rmsNormEpsVec ε x
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn_dir : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t x k) * (Wg t v k) * (Wu t x k) +
          silu28 (Wg t x k) * (Wu t v k)))
    let Dffn_rms : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t Drms k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t Drms k)))
    let K : ℝ := (9 / 4) / (lam_d * lam_g * lam_u)
    let μ_p : Fin H_pac → ℝ := fun hh => ∑ j : Fin K_pac, p_pac j * ℓ_pac hh j
    let emp : Fin H_pac → (Fin n_pac → Fin K_pac) → ℝ :=
      fun hh xs => (∑ j : Fin n_pac, ℓ_pac hh (xs j)) / (n_pac : ℝ)
    let w_p : (Fin n_pac → Fin K_pac) → ℝ := fun xs => ∏ j : Fin n_pac, p_pac (xs j)
    (∀ s₁ s₂ : ℝ, |silu28 s₁ - silu28 s₂| ≤ (5 / 4) * |s₁ - s₂|) ∧
    (∀ t : ℕ, ‖Dffn_dir t‖ ≤ K * ‖x‖ * ‖v‖) ∧
    (∀ t : ℕ, ‖v + (1 / (L : ℝ)) • D_F t‖ ≤ (1 + L_F / ((L : ℝ) * lam_s * Real.sqrt ε)) * ‖v‖) ∧
    ((1 + L_F / ((L : ℝ) * lam_s * Real.sqrt ε)) ^ L ≤ Real.exp (L_F / (lam_s * Real.sqrt ε))) ∧
    (∀ t : ℕ, ‖v + α • Dffn_rms t‖ ≤ (1 + |α| * K / Real.sqrt ε) * ‖v‖) ∧
    ((1 + K / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (K / Real.sqrt ε)) ∧
    (∑ xs ∈ Finset.univ.filter (fun xs : Fin n_pac → Fin K_pac =>
        ∃ hh : Fin H_pac, ε_p ≤ |emp hh xs - μ_p hh|), w_p xs ≤ δ_p)

theorem swiglu_prenorm_m34_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let Wg : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • rectEmbed32M34
    let Wu : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • rectSwap32M34
    let Wd : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectProj23M34
    let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    (Wg 0 ≠ Wu 0 ∧ ¬ SpecLe (Wg 0) 1 ∧ ¬ SpecLe (Wd 0) 2) ∧
    (let Lwg := rectMatToEuclLin (Wg 2)
     let Lwu := rectMatToEuclLin (Wu 2)
     let Lwd := rectMatToEuclLin (Wd 2)
     let Dffn2 := Lwd (e3 (fun k =>
       siluDeriv33 (Lwg x k) * (Lwg v k) * (Lwu x k) + silu28 (Lwg x k) * (Lwu v k)))
     ‖Dffn2‖ ≤ 243 / 16) ∧
    (let Wl : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectEmbed32M34
     let G : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
       fun _ y => rectMatToEuclLin rectProj23M34 y
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     let D_F2 := G 2 (rectMatToEuclLin (Wl 2) Drms)
     ‖v + (1 / (4 : ℝ)) • D_F2‖ ≤ 7 / 4 ∧ (7 / 4 : ℝ) ^ 4 ≤ Real.exp 3) ∧
    (let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let u := rmsNormEpsVec 1 x
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     let Lwg := rectMatToEuclLin (Wg 2)
     let Lwu := rectMatToEuclLin (Wu 2)
     let Lwd := rectMatToEuclLin (Wd 2)
     let Dffn2 := Lwd (e3 (fun k =>
       siluDeriv33 (Lwg u k) * (Lwg Drms k) * (Lwu u k) + silu28 (Lwg u k) * (Lwu Drms k)))
     ‖v + (1 / (4 : ℝ)) • Dffn2‖ ≤ 307 / 64 ∧
     (1 + (243 / 64 : ℝ)) ^ 4 ≤ Real.exp (243 / 16))

```

### `M35` — M35 (`M24 × M34 × A34 × O35 × D34` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 26, 171st Lean file!**): — Dual- & Triple-Log `QK-Norm + RoPE + SWA` Entry Scaling, `NTK-Aware` `R
*File*: `TheoryLab/NNSubRiemannian/M35QKNormRoPELogScalingAndUnified.lean` (480 lines | 5 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_qknorm_logit_dual_log_entry_scaling {F d : ℕ}
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    {η_q lam_q R_q0 ε_q η_k lam_k R_k0 ε_k ε s : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q < R_q0) (hε_q : 0 < ε_q)
    (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k < R_k0) (hε_k : 0 < ε_k)
    (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hε : 0 < ε) (hs : 0 < s)
    (x_q x_k δ_q δ_k : EuclideanSpace ℝ (Fin d)) :
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let k : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) x_k
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let v : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) δ_k
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → ℝ := fun t => Real.sqrt (‖k t‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rk t)⁻¹ • (v t - (((rk t) ^ 2)⁻¹ * inner ℝ (k t) (v t)) • k t)
    let dz : ℕ → ℝ :=
      fun t => (inner ℝ (Dq t) (rmsNormEpsVec ε (k t)) +
        inner ℝ (rmsNormEpsVec ε (q t)) (Dk t)) / s
    ∀ t : ℕ,
      max (Real.log ((R_q0 - 1 / lam_q) / ε_q) / (η_q * lam_q))
        (Real.log ((R_k0 - 1 / lam_k) / ε_k) / (η_k * lam_k)) ≤ (t : ℝ) →
      |dz t| ≤ ((1 / lam_q + ε_q) * ‖δ_q‖ + (1 / lam_k + ε_k) * ‖δ_k‖) / (s * Real.sqrt ε)

theorem muon_qknorm_rope_swa_triple_log_entry_scaling {T F d d_v : ℕ} (W : ℕ) (i : Fin T)
    (ω : Fin F → ℝ) {ω_max ε s R_x δ_k_max : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 ε_q η_k lam_k R_k0 ε_k η_v lam_v R_v0 ε_v : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q < R_q0) (hε_q : 0 < ε_q)
    (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k < R_k0) (hε_k : 0 < ε_k)
    (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v < R_v0) (hε_v : 0 < ε_v)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos : Fin T → ℝ)
    (x_q δ_q : EuclideanSpace ℝ (Fin d))
    (x δ_k : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hδk : ∀ j ∈ swaWin W i, ‖δ_k j‖ ≤ δ_k_max) :
    let Win := swaWin W i
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let k : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (x j)
    let v : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (δ_k j)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → Fin T → ℝ := fun t j => Real.sqrt (‖k t j‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => (rk t j)⁻¹ • (v t j - (((rk t j) ^ 2)⁻¹ * inner ℝ (k t j) (v t j)) • k t j)
    let zt : ℕ → ℝ → Fin T → ℝ := fun t τ j =>
      inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t + τ • u t)))
        (rmsNormEpsVec ε (k t j + τ • v t j)) / s
    let dz : ℕ → Fin T → ℝ := fun t j =>
      (inner ℝ (ropeF ω (pos i - pos j) (Dq t)) (rmsNormEpsVec ε (k t j)) +
        inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t))) (Dk t j)) / s
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (zt t 0) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * dz t j
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (dz t j - μ t)) • V t j
    ∀ t : ℕ,
      max (Real.log ((R_q0 - 1 / lam_q) / ε_q) / (η_q * lam_q))
        (max (Real.log ((R_k0 - 1 / lam_k) / ε_k) / (η_k * lam_k))
          (Real.log ((R_v0 - 1 / lam_v) / ε_v) / (η_v * lam_v))) ≤ (t : ℝ) →
      ‖Dout t‖ ≤ (R_x * (1 / lam_v + ε_v) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (s * Real.sqrt (2 * ε))) * ((1 / lam_q + ε_q) * ‖δ_q‖ + (1 / lam_k + ε_k) * δ_k_max)

theorem rope_ntk_frequency_scaling_shift_law {F d : ℕ}
    (ω sf : Fin F → ℝ) {ω_max s_min ε s : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hsmin : 1 ≤ s_min) (hsf : ∀ f : Fin F, s_min ≤ sf f)
    (hε : 0 < ε) (hs : 0 < s)
    (W_Q W_K : Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (x_q x_k : EuclideanSpace ℝ (Fin d)) (Δ Δ' : ℝ) :
    let ω_sc : Fin F → ℝ := fun f => ω f / sf f
    |inner ℝ (ropeF ω_sc Δ (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
        (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s -
      inner ℝ (ropeF ω_sc Δ' (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
        (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s| ≤
      (ω_max / s_min) * |Δ - Δ'| / s ∧
    (|Δ - Δ'| ≤ s_min →
      |inner ℝ (ropeF ω_sc Δ (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s -
        inner ℝ (ropeF ω_sc Δ' (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s| ≤ ω_max / s)

theorem unified_round26_qknorm_rope_certificate
    {T F d d_v H_pac K_pac n_pac : ℕ} (W : ℕ) (i : Fin T)
    (hHpac : 1 ≤ H_pac) (hKpac : 1 ≤ K_pac) (hnpac : 1 ≤ n_pac)
    (ω : Fin F → ℝ) {ω_max ε s R_x δ_k_max α : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s) (hα : 0 < α)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos : Fin T → ℝ)
    (x_q δ_q : EuclideanSpace ℝ (Fin d))
    (x δ_k : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hδk : ∀ j ∈ swaWin W i, ‖δ_k j‖ ≤ δ_k_max)
    (q_rad k_rad : EuclideanSpace ℝ (Fin F × Fin 2)) (hq_ne : q_rad ≠ 0)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_p δ_p : ℝ)
    (hp_pac : ∀ j, 0 < p_pac j) (hsp_pac : ∑ j : Fin K_pac, p_pac j = 1)
    (hab : a < b) (hℓ_pac : ∀ hh j, a ≤ ℓ_pac hh j ∧ ℓ_pac hh j ≤ b)
    (hεp : 0 < ε_p) (hδp0 : 0 < δ_p) (hδp1 : δ_p < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_p)) /
      (2 * ε_p ^ 2) ≤ (n_pac : ℝ)) :
    let Win := swaWin W i
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let k : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (x j)
    let v : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (δ_k j)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → Fin T → ℝ := fun t j => Real.sqrt (‖k t j‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => (rk t j)⁻¹ • (v t j - (((rk t j) ^ 2)⁻¹ * inner ℝ (k t j) (v t j)) • k t j)
    let zt : ℕ → ℝ → Fin T → ℝ := fun t τ j =>
      inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t + τ • u t)))
        (rmsNormEpsVec ε (k t j + τ • v t j)) / s
    let dz : ℕ → Fin T → ℝ := fun t j =>
      (inner ℝ (ropeF ω (pos i - pos j) (Dq t)) (rmsNormEpsVec ε (k t j)) +
        inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t))) (Dk t j)) / s
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (zt t 0) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * dz t j
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (dz t j - μ t)) • V t j
    let qα := α • q_rad
    let rα := Real.sqrt (‖qα‖ ^ 2 + ε)
    let Dq_r := rα⁻¹ • (qα - ((rα ^ 2)⁻¹ * inner ℝ qα qα) • qα)
    let μ_p : Fin H_pac → ℝ := fun hh => ∑ j : Fin K_pac, p_pac j * ℓ_pac hh j
    let emp : Fin H_pac → (Fin n_pac → Fin K_pac) → ℝ :=
      fun hh xs => (∑ j : Fin n_pac, ℓ_pac hh (xs j)) / (n_pac : ℝ)
    let w_p : (Fin n_pac → Fin K_pac) → ℝ := fun xs => ∏ j : Fin n_pac, p_pac (xs j)
    (∀ t : ℕ, ‖Dout t‖ ≤ (R_x * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
      (s * lam_v * Real.sqrt (2 * ε))) * (‖δ_q‖ / lam_q + δ_k_max / lam_k)) ∧
    (∀ t : ℕ, ∀ Δ Δ' : ℝ,
      |inner ℝ (ropeF ω Δ (rmsNormEpsVec ε (q t))) (rmsNormEpsVec ε (k t i)) / s -
        inner ℝ (ropeF ω Δ' (rmsNormEpsVec ε (q t))) (rmsNormEpsVec ε (k t i)) / s| ≤
        ω_max * |Δ - Δ'| / s) ∧
    (|inner ℝ Dq_r (rmsNormEpsVec ε k_rad) / s| ≤ ε / (s * α ^ 2 * ‖q_rad‖ ^ 2)) ∧
    (∑ xs ∈ Finset.univ.filter (fun xs : Fin n_pac → Fin K_pac =>
        ∃ hh : Fin H_pac, ε_p ≤ |emp hh xs - μ_p hh|), w_p xs ≤ δ_p)

theorem qknorm_rope_m35_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let W_Q : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • matId12M35
    let W_K : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • matSwap12M35
    let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectEmbed32M35
    let ω : Fin 1 → ℝ := ![1]
    let x_q : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let δ_q : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
    let δ_k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
    let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let Win := swaWin (T := 5) 1 3
    (W_Q 0 ≠ W_K 0 ∧ ¬ SpecLe (W_Q 0) 1 ∧ ¬ SpecLe (W_V 0) 2) ∧
    (let q := rectMatToEuclLin (W_Q 2) x_q
     let u := rectMatToEuclLin (W_Q 2) δ_q
     let k := fun j => rectMatToEuclLin (W_K 2) (x j)
     let v := fun j => rectMatToEuclLin (W_K 2) (δ_k j)
     let V := fun j => rectMatToEuclLin (W_V 2) (x j)
     let rq := Real.sqrt (‖q‖ ^ 2 + 1)
     let rk := fun j => Real.sqrt (‖k j‖ ^ 2 + 1)
     let Dq := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
     let Dk := fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
     let z0 := fun j =>
       inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k j)) / Real.sqrt 2
     let dz := fun j =>
       (inner ℝ (ropeF ω (pos 3 - pos j) Dq) (rmsNormEpsVec 1 (k j)) +
         inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (Dk j)) / Real.sqrt 2
     let p := swaCausalSmax 1 z0 3
     let μ := ∑ j ∈ Win, p j * dz j
     ‖∑ j ∈ Win, (p j * (dz j - μ)) • V j‖ ≤ (9 / 2) * Real.sqrt 2) ∧
    (∀ Δ Δ' : ℝ, |Δ - Δ'| ≤ 4 →
      |inner ℝ (ropeF (fun f => ω f / 4) Δ (rmsNormEpsVec 1 (rectMatToEuclLin (W_Q 0) x_q)))
          (rmsNormEpsVec 1 (rectMatToEuclLin (W_K 0) (x 0))) / Real.sqrt 2 -
        inner ℝ (ropeF (fun f => ω f / 4) Δ' (rmsNormEpsVec 1 (rectMatToEuclLin (W_Q 0) x_q)))
          (rmsNormEpsVec 1 (rectMatToEuclLin (W_K 0) (x 0))) / Real.sqrt 2| ≤
        1 / Real.sqrt 2)

```

### `M36` — M36 (`M-6` | Level-2 Frontier: Random Matrix Theory & Spiked Spectral Phase Transition): — Rank-1 Spiked Perturbation Secular Law, Exact BBP-Type Outlier Threshold & Eigenvector Ov
*File*: `TheoryLab/NNSubRiemannian/M36SpikedRMTAndBBP.lean` (1440 lines | 6 theorems, 29 lemmas, 15 defs)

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

### `M37` — M37 (`M-7` | Level-2 Frontier: Information Theory, Bottleneck & Rate-Distortion): — Gaussian Rate-Distortion Reverse Water-Filling, Shannon Data-Processing Chain Rule — & Exact Inf
*File*: `TheoryLab/NNSubRiemannian/M37RateDistortionAndIB.lean` (611 lines | 4 theorems, 0 lemmas, 7 defs)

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

### `M38` — M38 (`M-8` | Level-2 Frontier: Mean-Field / Wasserstein Gradient Flow & Feature-Learning Bridges): — Entropic Boltzmann-Gibbs Global Optimality, Fenchel-Rockafellar Strong Duality,
*File*: `TheoryLab/NNSubRiemannian/M38MeanFieldEntropicAndMcKeanVlasov.lean` (768 lines | 5 theorems, 4 lemmas, 8 defs)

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

### `M39` — M39 (`M-9` | Level-2 Frontier: Test-Time Scaling, Reasoning Search & Generative Sample-Quality Laws): — Best-of-`N` vs. Verifier Tree Search Scaling, CoT Error vs. Self-Correction 
*File*: `TheoryLab/NNSubRiemannian/M39TestTimeScalingAndDiffusionKL.lean` (1510 lines | 5 theorems, 7 lemmas, 12 defs)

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

### `M40` — M40 (`M-6` | Level-2 Deepening toward `SOLID`: Random Matrix Theory & Free Probability Macro-Laws): — Wigner Semicircle / Catalan & Free Additive Convolution, Marchenko–Pastur / Na
*File*: `TheoryLab/NNSubRiemannian/M40FreeProbNarayanaWeylDK.lean` (2856 lines | 11 theorems, 7 lemmas, 18 defs)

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
