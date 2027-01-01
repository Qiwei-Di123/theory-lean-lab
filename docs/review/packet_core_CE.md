# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: Core Sub-Riemannian Base (`C01–C06`) & Closed Linear Matrix Geometry (`E01–E25`) Audit
> **Primary Audit Criteria**:
> - Audit the foundational rigor, assumption tightness, and reusability of `C01–C06`;
> - Assess which results from closed Pillar `E` genuinely anchor higher pillars and confirm no further pure linear matrix extensions are needed.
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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `93c15da`, committed `2027-01-01 19:06:04 +0000`)
- **Generated**: `2027-01-01 19:11 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 354 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `354` Lean files (`374,097` lines), **`2593`** public `theorem` declarations, **`1892`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=55 (Architecture) | `O`=64 (Optimizers) | `D`=57 (Dynamics & Generalization) | `M`=52 (Macro Effective Theory) | Base=95

---
## Pillar 1 (`C01–C06`) Exact Lean Theorem Signatures

### `C01` — C01: Matrix Factorization `Φ(W₁, W₂) = W₂ W₁` — Balance Conservation & Imbalance Invariance
*File*: `TheoryLab/NNSubRiemannian/C01MatrixFactorization.lean` (201 lines | 8 theorems, 0 lemmas, 6 defs)

**Definitions**: `realize`, `dRealize`, `frobInner`, `horizStep1`, `horizStep2`, `imbalance`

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

**Definitions**: `comm`, `anticomm`, `symPart`, `skewPart`, `gramSum`, `gaugeVec1`, `gaugeVec2`, `bracketFactor1`, `bracketFactor2`, `horizLieBracket1`, `horizLieBracket2`, `bracketMoment`, `sylvesterMap`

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

**Definitions**: `projW`, `scaleW`, `ntk2W`, `rmsNormToy`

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

**Definitions**: `radialSq`, `singularFiberMap`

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

**Definitions**: `lieBracket`, `horizProj`, `flowStep2`, `commLoop2`, `closedLoop2`, `HasTaylor2At`, `holonomyToy`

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

**Definitions**: `stdE`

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

## Pillar 2 (`E01–E25`, CLOSED) Index Summary

- **`E01`** (12 thms): E01: 2-Layer Nonlinear Network — Activation Curvature `σ''` & Holonomy
- **`E02`** (20 thms): E02: Discrete SGD & Mini-Batch Baker–Campbell–Hausdorff (BCH) Vertical Drift
- **`E03`** (30 thms): E03: Full Pre-Norm Transformer Block (`RMSNorm + Attention + SwiGLU + Residual`)
- **`E04`** (24 thms): E04: Real-Training Symmetry Breaking — Weight Decay, Differential LR, Rotational Equilibrium & `ε > 0` RMSNorm
- **`E05`** (24 thms): E05: Arbitrary-Depth `L`-Layer Linear Networks — Balance Conservation, Weight Decay, Differential LR & Balanced Gram-Power Closure
- **`E06`** (7 thms): E06: Converse Poincaré Lemma on Star-Shaped Open Sets — Closing Claim 3 (C06) into a Full `iff`
- **`E07`** (27 thms): E07: Optimizer-Dependent Rotational Equilibrium, Global Multi-Step Convergence & Radial/Balance Leakage
- **`E08`** (18 thms): E08: Exact Discrete Muon Geometry — Spectral-Norm `1/λ` Envelope, Anisotropic & 2-Step Balance Breaking, and 3-Way Optimizer Scaling Law
- **`E09`** (25 thms): E09: Arbitrary-Depth `L`-Layer Linear Holonomy — Moment-Map Adjoint, Tridiagonal Lyapunov System & Pure `∏ O(d_j)` Balanced Gauge Theorem
- **`E10`** (20 thms): E10: Arbitrary-Depth `L`-Layer Linear `S⁺ / S⁻` Orthogonal Duality, Zero-Holonomy Balanced Law & Isotropic SGD Depth Separation
- **`E11`** (18 thms): E11: Universal `L`-Layer Balanced Isotropic SGD U-Shaped Norm Profile & `L = 2` Geometric Self-Balancing
- **`E12`** (18 thms): E12: Factorization Mirror-Descent Trichotomy — Diagonal KL / Arcsinh / Tsallis vs. `SPD(2)` Bures-Wasserstein Obstruction
- **`E13`** (14 thms): E13: All-Depth `L ≥ 2` `SPD(2)` No-Mirror-Descent Theorem (Exact Codazzi Obstruction Formula)
- **`E14`** (14 thms): E14: Canonical All-Depth `SPD(2)` `L`-th Root, Scalar-Point Codazzi Flatness & Unconditional No-Mirror-Descent
- **`E15`** (11 thms): E15: Universal All-Depth `L ≥ 2`, All-Dimension `SPD(n)` (`n ≥ 2`) No-Mirror-Descent Theorem
- **`E16`** (17 thms): E16: Scalar-Imbalance `L = 2` Matrix Arcsinh Phase Transition & Global `Sym(n)` Nowhere-Mirror-Descent
- **`E17`** (16 thms): E17: Diagonal `L = 2` Arcsinh Q-Potential Implicit Bias (`ℓ₂ ↔ ℓ₁` Phase Transition) & Exact Matrix-vs-Spectral Daleckii-Krein `tanh δ / δ` Gap
- **`E18`** (17 thms): E18: Universal All-Depth `L ≥ 2` Daleckii-Krein Softening Ratio, Conjugate-Depth Duality & Complete `L = 2` Arcsinh Classification
- **`E19`** (13 thms): E19: Universal `SPD(n)` / `Sym(n)` Loewner Softening, Anisotropy Monotonicity of `ρ_L`, Exact Condition-Number Speedup & Eigenvector-Alignment ODE
- **`E20`** (22 thms): E20: Complete `Sym(n)` Arcsinh Loewner Sandwich, Global Isospectral Alignment-Time Speedup & Exact `L ≥ 1` Spectral-Cone Curvature
- **`E21`** (9 thms): E21: First-Principles 3D Cone Riemann Tensor, All-Depth Rank-1 Boundary Saturation (`K_link(L, 0⁺) ≡ 2`, `L² - 1` Concentration & `L = ∞` Spike) & `Sym(2)` Arcsinh Origin Curvature
- **`E22`** (7 thms): E22: Negative Sectional Curvature & Scalar Sign-Flip Phase Transition on Unbalanced `L = 2` `Sym(2)` Arcsinh & Direct `K_link(L, π/4⁻) = L²` Closure
- **`E23`** (7 thms): E23: Complete All-`Sym(2)` Unbalanced `L = 2` Arcsinh Riemann Tensor, Global Non-Scalar Negative Curvature Theorem (`K ≥ 0 ⇔ P = λ I₂`) & 3-Regime Rich-Limit Cone Trichotomy
- **`E24`** (13 thms): E24: Twin Indefinite `Sym(2)` Warped Cone, Universal `-1/3` Anti-Scalar Duality, — `L = 3` Real Matrix Pullback & Infinite-Depth `cothScaled` Boundary-Layer Soliton
- **`E25`** (5 thms): E25: All-Depth Balanced Indefinite Matrix Pullback, Infinite-Depth Curvature Convergence — (Outer `1 + sec²(2φ)` Collapse & Boundary-Layer Solitons), Unique Sign-Flip Threshold `s*
