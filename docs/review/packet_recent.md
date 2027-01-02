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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `9b27312`, committed `2027-01-02 13:44:24 +0000`)
- **Generated**: `2027-01-02 13:49 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 380 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `380` Lean files (`416,074` lines), **`2847`** public `theorem` declarations, **`2107`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=62 (Architecture) | `O`=70 (Optimizers) | `D`=63 (Dynamics & Generalization) | `M`=59 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `M55` — M55 (`M-2` | Dynamic Quadratic-Net Upgrade of `M53`): — Unconditional Global Forward-Time Picard–Lindelöf Well-Posedness, — Exact Row-Gram Orthogonality ODE, `O(d)`-Frame-Aligned D
*File*: `TheoryLab/NNSubRiemannian/M55QuadNetDynamicNFAAndWellPosed.lean` (1875 lines | 7 theorems, 8 lemmas, 6 defs)

**Definitions**: `QuadState`, `quadResMat`, `quadField`, `IsOrthMat`, `IsFrameAligned`, `IsRowFrameAligned`

```lean
theorem quad_regMSE_gf_exists_unique_forward {m d N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ) (st₀ : QuadState m d) :
    let E₀ := regMSE (powAct 2) lam X y st₀.1 st₀.2
    ∃ st : ℝ → QuadState m d,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt st (quadField lam X y (st t)) t) ∧
      (∀ t ≥ 0, regMSE (powAct 2) lam X y (st t).1 (st t).2 ≤ E₀) ∧
      (∀ t ≥ 0, ‖st t‖ ≤ Real.sqrt (2 * E₀ / lam)) ∧
      (∀ t ≥ 0, ∀ j : Fin m,
        degImb 2 (st t).1 (st t).2 j =
          Real.exp (-2 * lam * t) * degImb 2 st₀.1 st₀.2 j) ∧
      (∀ u : ℝ → QuadState m d, u 0 = st₀ →
        (∀ t ≥ 0, HasDerivWithinAt u (quadField lam X y (u t)) (Ici 0) t) →
        ∀ t ≥ 0, u t = st t)

theorem quad_gram_hasDerivAt {m d N : ℕ} {lam : ℝ}
    {X : Matrix (Fin d) (Fin N) ℝ} {y : Fin N → ℝ}
    {st : ℝ → QuadState m d} {t : ℝ}
    (hd : HasDerivAt st (quadField lam X y (st t)) t) (j₁ j₂ : Fin m) :
    HasDerivAt (fun s => ((st s).2 * ((st s).2)ᵀ) j₁ j₂)
      (((st t).1 j₁ + (st t).1 j₂) *
          ((st t).2 * quadResMat X y (st t).1 (st t).2 * ((st t).2)ᵀ) j₁ j₂ -
        2 * lam * ((st t).2 * ((st t).2)ᵀ) j₁ j₂) t

theorem quad_aligned_uncond_nfa_decay {m d N : ℕ} {lam C0 : ℝ} (hlam : 0 < lam)
    {X : Matrix (Fin d) (Fin N) ℝ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsFrameAligned X Q) (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    (y : Fin N → ℝ) {ι : Fin m → Fin d} {st₀ : QuadState m d}
    (hrow : IsRowFrameAligned st₀.2 Q ι)
    (hC0_nn : 0 ≤ C0) (hC0 : ∀ j : Fin m, |degImb 2 st₀.1 st₀.2 j| ≤ C0) :
    let E₀ := regMSE (powAct 2) lam X y st₀.1 st₀.2
    ∃ st : ℝ → QuadState m d,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt st (quadField lam X y (st t)) t) ∧
      (∀ t ≥ 0, ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ((st t).2 * ((st t).2)ᵀ) j₁ j₂ = 0) ∧
      (∀ t ≥ 0,
        frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (st t).1 (st t).2 X -
          featGram (st t).2 * featGram (st t).2 * featGram (st t).2) ≤
        Real.exp (-2 * lam * t) * (2 * E₀ / lam) ^ 2 * C0) ∧
      (∀ u : ℝ → QuadState m d, u 0 = st₀ →
        (∀ t ≥ 0, HasDerivWithinAt u (quadField lam X y (u t)) (Ici 0) t) →
        ∀ t ≥ 0, u t = st t)

theorem quad_orth_not_invariant_counterexample {lam : ℝ} (hlam : 0 < lam) :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let y : Fin 2 → ℝ := ![2, 0]
    let st₀ : QuadState 2 2 := (![1, 1], ![![1, 1], ![-1, 1]])
    (2 : ℝ)⁻¹ • (X * Xᵀ) = 1 ∧
    (st₀.2 * st₀.2ᵀ) 0 1 = 0 ∧
    (∀ j : Fin 2, degImb 2 st₀.1 st₀.2 j = 0) ∧
    ∃ st : ℝ → QuadState 2 2,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      HasDerivWithinAt (fun s => ((st s).2 * ((st s).2)ᵀ) 0 1) (-8) (Ici 0) 0 ∧
      ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ((st t).2 * ((st t).2)ᵀ) 0 1 < 0

theorem quad_dup_axis_nfa_law {m d N : ℕ} (hm : 0 < m)
    (α : ℝ) (w : Fin d → ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    (hbal : (∑ k : Fin d, w k ^ 2) = 2 * α ^ 2) :
    let a : Fin m → ℝ := fun _ => α
    let W : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun _ k => w k
    (2 : ℝ) • nlAGOP (powAct 2) a W X = (1 / (m : ℝ)) • (featGram W * featGram W * featGram W)

theorem quad_dup_axis_dynamic_nfa_decay {m d N : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin d) (Fin N) ℝ) (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    (y : Fin N → ℝ) (α₀ : ℝ) (w₀ : Fin d → ℝ) :
    let st₀ : QuadState m d := (fun _ => α₀, Matrix.of fun _ k => w₀ k)
    let E₀ := regMSE (powAct 2) lam X y st₀.1 st₀.2
    let c₀ := (∑ k : Fin d, w₀ k ^ 2) - 2 * α₀ ^ 2
    ∃ st : ℝ → QuadState m d,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ j : Fin m, (st t).1 j = (st t).1 ⟨0, hm⟩ ∧ (st t).2 j = (st t).2 ⟨0, hm⟩) ∧
      (∀ t ≥ 0,
        frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (st t).1 (st t).2 X -
          (1 / (m : ℝ)) • (featGram (st t).2 * featGram (st t).2 * featGram (st t).2)) ≤
        Real.exp (-2 * lam * t) * (2 * E₀ / lam) ^ 2 * |c₀|)

theorem m55_quad_dynamic_nfa_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let y1 : Fin 2 → ℝ := ![1, 2]
    let st1 : QuadState 2 2 := (![2, 0], ![![1, 0], ![0, 2]])
    let E1 := regMSE (powAct 2) 1 X y1 st1.1 st1.2
    (∃ st : ℝ → QuadState 2 2,
      st 0 = st1 ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField 1 X y1 (st t)) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ j₁ j₂ : Fin 2, j₁ ≠ j₂ → ((st t).2 * ((st t).2)ᵀ) j₁ j₂ = 0) ∧
      (∀ t ≥ 0,
        frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (st t).1 (st t).2 X -
          featGram (st t).2 * featGram (st t).2 * featGram (st t).2) ≤
        Real.exp (-2 * t) * (2 * E1) ^ 2 * 7)) ∧
    (∃ st : ℝ → QuadState 2 2,
      HasDerivWithinAt (fun s => ((st s).2 * ((st s).2)ᵀ) 0 1) (-8) (Ici 0) 0 ∧
      ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ((st t).2 * ((st t).2)ᵀ) 0 1 < 0) ∧
    (let a2 : Fin 2 → ℝ := fun _ => 1 / Real.sqrt 2
     let W2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ k => ![1, 0] k
     (2 : ℝ) • nlAGOP (powAct 2) a2 W2 X =
       (1 / 2 : ℝ) • (featGram W2 * featGram W2 * featGram W2) ∧
     (2 : ℝ) • nlAGOP (powAct 2) a2 W2 X ≠
       featGram W2 * featGram W2 * featGram W2)

```

### `A62` — A62 (`A-5` | Jointly Trained `E² + E`-Parameter Softmax-Gated MoE): — Exact Backprop, `E`-Column Gauge Conservation, All-`E = 2 K` Hyperbolic Conservation — `r² - E sinh²(δ/2) = co
*File*: `TheoryLab/NNSubRiemannian/A62JointSoftmaxGateMoE.lean` (1387 lines | 11 theorems, 6 lemmas, 10 defs)

**Definitions**: `softGate`, `softMoEOut`, `softMoELoss`, `softMoEGradW`, `softMoEGradWg`, `softMoEGDStep`, `IsBalSign`, `symWg`, `symW`, `symMoETraj`

```lean
theorem hasDerivAt_softMoELoss_w {E : ℕ} (hE : 0 < E)
    (Wg : Matrix (Fin E) (Fin E) ℝ) (w y : Fin E → ℝ) (e₀ : Fin E) :
    HasDerivAt (fun t : ℝ => softMoELoss Wg (Function.update w e₀ (w e₀ + t)) y)
      (softMoEGradW Wg w y e₀) 0

theorem hasDerivAt_softMoELoss_Wg {E : ℕ} (hE : 0 < E)
    (Wg : Matrix (Fin E) (Fin E) ℝ) (w y : Fin E → ℝ) (e₀ c₀ : Fin E) :
    HasDerivAt
      (fun t : ℝ => softMoELoss (Matrix.of fun e c => Wg e c + if e = e₀ ∧ c = c₀ then t else 0) w y)
      (softMoEGradWg Wg w y e₀ c₀) 0

theorem softMoEGradWg_col_sum_zero {E : ℕ} (hE : 0 < E)
    (Wg : Matrix (Fin E) (Fin E) ℝ) (w y : Fin E → ℝ) (c : Fin E) :
    ∑ e : Fin E, softMoEGradWg Wg w y e c = 0

theorem softMoEGDStep_col_sum_const {E : ℕ} (hE : 0 < E) (η : ℝ) (y : Fin E → ℝ)
    (st₀ : Matrix (Fin E) (Fin E) ℝ × (Fin E → ℝ)) (t : ℕ) (c : Fin E) :
    ∑ e : Fin E, ((softMoEGDStep η y)^[t] st₀).1 e c = ∑ e : Fin E, st₀.1 e c

theorem softMoEGDStep_dead_gate_saddle {E : ℕ} (_hE : 0 < E) (η : ℝ) {y : Fin E → ℝ}
    (hy0 : ∑ c : Fin E, y c = 0) :
    ∀ t : ℕ,
      (softMoEGDStep η y)^[t] (0, 0) = (0, 0) ∧
      softMoELoss (0 : Matrix (Fin E) (Fin E) ℝ) 0 y = (1 / (2 * (E : ℝ))) * ∑ c : Fin E, y c ^ 2

theorem symMoE_exact_reduction {K : ℕ} (hK : 0 < K) {s : Fin (2 * K) → ℝ} (hs : IsBalSign s)
    (a b r : ℝ) :
    let δ := a - b
    let m := Real.tanh (δ / 2)
    (∀ c e, softGate (symWg a b s) c e =
      if s e = s c then (1 + m) / (2 * (K : ℝ)) else (1 - m) / (2 * (K : ℝ))) ∧
    (∀ c, softMoEOut (symWg a b s) (symW r s) c = s c * r * m) ∧
    softMoELoss (symWg a b s) (symW r s) s = (1 / 2 : ℝ) * (r * m - 1) ^ 2

theorem symMoE_gd_step_exact {K : ℕ} (hK : 0 < K) {s : Fin (2 * K) → ℝ} (hs : IsBalSign s)
    (η a b r : ℝ) :
    let m := Real.tanh ((a - b) / 2)
    let da := η / (4 * (K : ℝ) ^ 2) * r * (1 - r * m) * (1 - m ^ 2)
    let dr := η / (2 * (K : ℝ)) * (1 - r * m) * m
    softMoEGDStep η s (symWg a b s, symW r s) =
      (symWg (a + da) (b - da) s, symW (r + dr) s)

theorem symMoE_hyperbolic_conservation_Icc {K : ℕ} (hK : 0 < K)
    {r δ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hr : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt r (1 / (2 * (K : ℝ)) * (1 - r t * Real.tanh (δ t / 2)) * Real.tanh (δ t / 2)) t)
    (hδ : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt δ (1 / (2 * (K : ℝ) ^ 2) * r t * (1 - r t * Real.tanh (δ t / 2)) *
        (1 - Real.tanh (δ t / 2) ^ 2)) t) :
    ∀ t ∈ Set.Icc 0 T,
      r t ^ 2 - 2 * (K : ℝ) * Real.sinh (δ t / 2) ^ 2 =
        r 0 ^ 2 - 2 * (K : ℝ) * Real.sinh (δ 0 / 2) ^ 2

theorem symMoE_zero_loss_confidence_scaling {K : ℕ} (hK : 0 < K) {r₀ r δ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hcons : r ^ 2 - 2 * (K : ℝ) * Real.sinh (δ / 2) ^ 2 = r₀ ^ 2)
    (hzero : r * Real.tanh (δ / 2) = 1) :
    let m := Real.tanh (δ / 2)
    1 / (2 * Real.sqrt (2 * (K : ℝ))) ≤ m ^ 2 ∧
    m ^ 2 ≤ 1 / Real.sqrt (2 * (K : ℝ)) ∧
    Real.sqrt (2 * (K : ℝ)) ≤ r ^ 2 ∧
    r ^ 2 ≤ 2 * Real.sqrt (2 * (K : ℝ))

theorem symMoE_uncond_gd_global_linear_conv {K : ℕ} (hK : 0 < K) {s : Fin (2 * K) → ℝ}
    (hs : IsBalSign s) {η r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hη : 0 < η) (hηle : η ≤ min (r₀ * (K : ℝ) / 32) ((K : ℝ) / 32)) :
    let st := symMoETraj K η r₀ 0
    let ρ := 1 - (1 / 120 : ℝ) * (η / (K : ℝ) ^ 2) * r₀ ^ 2
    0 < (st 1).2 ∧ 0 < Real.tanh ((st 1).2 / 2) ∧ 0 < ρ ∧ ρ < 1 ∧
    (∀ t : ℕ,
      (softMoEGDStep η s)^[t] (symWg 0 0 s, symW r₀ s) =
        (symWg ((st t).2 / 2) (-((st t).2 / 2)) s, symW (st t).1 s) ∧
      r₀ ≤ (st t).1 ∧ 0 ≤ (st t).2 ∧
      (st t).1 * Real.tanh ((st t).2 / 2) < 1 ∧
      Real.tanh ((st t).2 / 2) ≤ 9 / 10) ∧
    (∀ t : ℕ, 1 ≤ t →
      softMoELoss (symWg ((st t).2 / 2) (-((st t).2 / 2)) s) (symW (st t).1 s) s ≤
        ρ ^ (t - 1) * softMoELoss (symWg ((st 1).2 / 2) (-((st 1).2 / 2)) s) (symW (st 1).1 s) s) ∧
    Tendsto (fun t : ℕ =>
      softMoELoss ((softMoEGDStep η s)^[t] (symWg 0 0 s, symW r₀ s)).1
        ((softMoEGDStep η s)^[t] (symWg 0 0 s, symW r₀ s)).2 s) atTop (𝓝 0)

theorem a62_joint_softmax_moe_witness :
    let s1 : Fin (2 * 1) → ℝ := ![1, -1]
    let s2 : Fin (2 * 2) → ℝ := ![1, 1, -1, -1]
    (∀ t : ℕ, (softMoEGDStep (1 / 32) s1)^[t] (0, 0) = (0, 0) ∧
      softMoELoss (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 s1 = 1 / 2) ∧
    (∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
      r ^ 2 - 2 * (1 : ℝ) * Real.sinh (δ / 2) ^ 2 = 1 ∧
      r * Real.tanh (δ / 2) = 1 ∧
      1 / (2 * Real.sqrt 2) ≤ Real.tanh (δ / 2) ^ 2 ∧
      Real.tanh (δ / 2) ^ 2 ≤ 1 / Real.sqrt 2) ∧
    Tendsto (fun t : ℕ =>
      softMoELoss ((softMoEGDStep (1 / 32) s2)^[t] (symWg 0 0 s2, symW 1 s2)).1
        ((softMoEGDStep (1 / 32) s2)^[t] (symWg 0 0 s2, symW 1 s2)).2 s2) atTop (𝓝 0)

```

### `O66` — O66 (`O-5` × `O-3` | `O62 × O64 × O65 × M39`): — Unbounded-Gaussian (`stdGaussMeasure`) Kingma–Ba Bias-Corrected `AdamW`: — Zero-`Gs` `(-κ/λ, κ/λ)` Invariance vs. Positive-Probabil
*File*: `TheoryLab/NNSubRiemannian/O66GaussianUnboundedAdamW.lean` (1157 lines | 15 theorems, 11 lemmas, 4 defs)

**Definitions**: `flatIdx`, `adamwScalarDir`, `gaussBeta0Step`, `gaussBetaInfStep`

```lean
theorem bcAdamW_unbounded_ratio_bound {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1)
    (hsq : β₁ ^ 2 < β₂) (hεa : 0 < εa)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (ω : Fin T → Ω) (t : ℕ) (ht : t + 1 ≤ T) (i : Fin d) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    |bcMHat β₁ tr (t + 1) i / (Real.sqrt (bcVHat β₂ tr (t + 1) i) + εa)| <
      Real.sqrt (bcRatioSup β₁ β₂)

theorem bcAdamW_unbounded_box_invariant {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1)
    (hsq : β₁ ^ 2 < β₂) (hlam : 0 < lam) (hεa : 0 < εa)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| < Real.sqrt (bcRatioSup β₁ β₂) / lam)
    (ω : Fin T → Ω) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    ∀ t ≤ T, ∀ i, |(tr t).w i| < Real.sqrt (bcRatioSup β₁ β₂) / lam

theorem bcAdamW_equal_beta_unbounded_barrier_invariant {d : ℕ} {Ω : Type*} {T : ℕ}
    {β η lam εa : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hεa : 0 < εa)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| < 1 / lam)
    (ω : Fin T → Ω) :
    let tr := bcAdamWStochTraj β β η lam εa gSt w₀ ω
    ∀ t ≤ T, ∀ i, |(tr t).w i| < 1 / lam

theorem stdGaussMeasure_rect_pos {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    0 < (stdGaussMeasure k).real (Set.univ.pi fun i => Set.Icc (a i) (b i))

theorem bcAdamW_unequal_beta_gauss_escape_pos_prob {σ : ℝ} (hσ : 0 < σ) :
    let gSt : ℕ → (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ x _ => σ * x
    let tr : (Fin 2 → ℝ) → ℕ → AdamWState 1 :=
      bcAdamWStochTraj (1 / 10) (99 / 100) 1 1 (1 / 100) gSt (fun _ => 1 / 2)
    0 < (stdGaussMeasure 2).real {z : Fin 2 → ℝ | 1 < |(tr z 2).w 0|}

theorem stdGaussMeasure_any_abs_gt_le {k : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    (stdGaussMeasure k).real {z : Fin k → ℝ | ∃ j : Fin k, M < |z j|} ≤
      2 * (k : ℝ) * Real.exp (-M ^ 2 / 2)

theorem bcAdamW_gauss_hp_box_invariant {d T : ℕ}
    {β₁ β₂ η lam εa G σ M R : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1) (hsq : β₁ ^ 2 < β₂)
    (hlam : 0 < lam) (hεa : 0 < εa) (hG : 0 ≤ G) (hσ : 0 ≤ σ) (hM : 0 ≤ M)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    {g : (Fin d → ℝ) → Fin d → ℝ} {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| ≤ R)
    (hg_bd : ∀ w, (∀ i, |w i| ≤ R) → ∀ i, |g w i| ≤ G)
    (hR_gs : Real.sqrt (bcRatioSup β₁ β₂) * (G + σ * M) /
      (lam * ((G + σ * M) + Real.sqrt (bcRatioSup β₁ β₂) * εa)) ≤ R) :
    let gSt : ℕ → (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ := fun _ w ξ i => g w i + σ * ξ i
    let unpack : (Fin (T * d) → ℝ) → Fin T → Fin d → ℝ := fun z t i => z (flatIdx t i)
    let tr := fun z => bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ (unpack z)
    1 - 2 * ((T * d : ℕ) : ℝ) * Real.exp (-M ^ 2 / 2) ≤
      (stdGaussMeasure (T * d)).real {z : Fin (T * d) → ℝ |
        ∀ t ≤ T, ∀ i,
          |(tr z t).w i| ≤ R ∧
          |bcMHat β₁ (tr z) t i| ≤ G + σ * M ∧
          0 ≤ bcVHat β₂ (tr z) t i ∧ bcVHat β₂ (tr z) t i ≤ (G + σ * M) ^ 2}

theorem gaussBeta0Step_le_div_sigma {a σ εa : ℝ} (hεa : 0 < εa) (ha0 : 0 ≤ a) (haε : a ≤ εa)
    (hσ : 0 < σ) :
    gaussBeta0Step a σ εa ≤ 8 / Real.sqrt (2 * Real.pi) * (a / σ)

theorem tendsto_sigma_mul_gaussBetaInfStep (a εa : ℝ) :
    Tendsto (fun σ : ℝ => σ * gaussBetaInfStep a σ εa) atTop (𝓝 a)

theorem gaussBetaInf_eq_exists_unique {wStar lam εa σ : ℝ}
    (hwS : 0 < wStar) (hlam : 0 < lam) (hεa : 0 < εa) (_hσ : 0 ≤ σ) :
    ∃! w : ℝ, w ∈ Set.Ioo 0 wStar ∧ lam * w = gaussBetaInfStep (wStar - w) σ εa

theorem gaussBetaInf_eq_strictAnti_in_sigma {wStar lam εa σ₁ σ₂ w₁ w₂ : ℝ}
    (hlam : 0 < lam) (hεa : 0 < εa) (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ < σ₂)
    (hw₁ : w₁ ∈ Set.Ioo 0 wStar) (hw₂ : w₂ ∈ Set.Ioo 0 wStar)
    (heq₁ : lam * w₁ = gaussBetaInfStep (wStar - w₁) σ₁ εa)
    (heq₂ : lam * w₂ = gaussBetaInfStep (wStar - w₂) σ₂ εa) :
    w₂ < w₁

theorem gaussBetaInf_eq_sandwich {wStar lam εa σ w : ℝ}
    (hwS : 0 < wStar) (hlam : 0 < lam) (hεa : 0 < εa) (hσ : 0 ≤ σ)
    (hw : w ∈ Set.Ioo 0 wStar)
    (heq : lam * w = gaussBetaInfStep (wStar - w) σ εa) :
    wStar / (1 + lam * (wStar + σ + εa)) ≤ w ∧ w ≤ wStar / (1 + lam * (σ + εa))

theorem bcAdamW_beta_window_tracking {β δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 ≤ δ)
    (g : ℕ → ℝ) (t : ℕ)
    (hlip : ∀ s < t, |g (s + 1) - g s| ≤ δ) :
    |emaM β g (t + 1) / (1 - β ^ (t + 1)) - g t| ≤ β / (1 - β) * δ

theorem bcAdamW_fixed_step_beta_to_one_freeze :
    let g : ℕ → ℝ := fun j => if j = 0 then 1 else 0
    (∀ β ∈ Set.Ico (0 : ℝ) 1, emaM β g 2 / (1 - β ^ 2) = β / (1 + β)) ∧
    Tendsto (fun β : ℝ => emaM β g 2 / (1 - β ^ 2)) (𝓝[<] 1) (𝓝 (1 / 2))

theorem o66_gaussian_unbounded_adamw_witness :
    (∀ (gSt : ℕ → (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ) (ω : Fin 5 → ℝ) (t : ℕ), t ≤ 5 →
      |(bcAdamWStochTraj (9 / 10) (9 / 10) 1 1 (1 / 100) gSt (fun _ => 1 / 2) ω t).w 0| < 1) ∧
    (0 < (stdGaussMeasure 2).real {z : Fin 2 → ℝ |
      1 < |(bcAdamWStochTraj (d

```

### `D61` — D61 (`D-2` | Multi-Layer Upgrade of `D60`): — Arbitrary-Depth `L ≥ 1` Full-Matrix `(W_Q, W_K, W_V, W_M)` Residual Attention + MLP: — Exact `4 L d²` Backprop, `2 L` `C01` Conservati
*File*: `TheoryLab/NNSubRiemannian/D61MultiLayerResidualAttnMLPGD.lean` (3642 lines | 12 theorems, 51 lemmas, 36 defs)

**Definitions**: `vecNormSq`, `vecNorm`, `matFrobSq`, `matFrob`, `outerMat`, `ResMatState`, `ResMatState`, `matInner`, `resLayerNormSq`, `resLayerNorm`, `resStateNormSq`, `resStateNorm`, `resStateInner`, `resMatBlock`, `resMatNet`, `resStepVec`, `resMatRepVec`, `resSeq`, ... (+18 more)

```lean
theorem resMatBlock_balanced_exact {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ)
    (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (i : Fin (2 * K)) :
    resMatBlock γ WQ WK WV WM (fun l => s l • v) i =
      s i • resStepVec γ WQ WK WV WM v

theorem resMatNet_balanced_exact {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ) :
    ∀ (L : ℕ) (st : ResMatState L d) (v : Fin d → ℝ) (i : Fin (2 * K)),
      resMatNet γ L st (fun l => s l • v) i = s i • resMatRepVec γ L st v

theorem resMatNetLoss_balanced_eq {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ) (L : ℕ)
    (st : ResMatState L d) (v ystar : Fin d → ℝ) :
    resMatNetLoss γ L s st v ystar =
      (1 / 2 : ℝ) * vecNormSq (resMatRepVec γ L st v - ystar)

theorem hasDerivAt_resMatNetLoss_dir {K L d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ)
    (st dst : ResMatState L d) (v ystar : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • dst) v ystar)
      (resStateInner (resMatGrad γ st v ystar) dst) 0

theorem hasDerivAt_resMatNetLoss_all_grads {K L d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ)
    (st : ResMatState L d) (v ystar : Fin d → ℝ) (ℓ0 : Fin L) (a b : Fin d) :
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • singleStateEntry ℓ0 0 a b) v ystar)
      ((resMatGrad γ st v ystar).WQ ℓ0 a b) 0 ∧
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • singleStateEntry ℓ0 1 a b) v ystar)
      ((resMatGrad γ st v ystar).WK ℓ0 a b) 0 ∧
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • singleStateEntry ℓ0 2 a b) v ystar)
      ((resMatGrad γ st v ystar).WV ℓ0 a b) 0 ∧
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • singleStateEntry ℓ0 3 a b) v ystar)
      ((resMatGrad γ st v ystar).WM ℓ0 a b) 0

theorem resMatLayer_both_imbalances_const_Icc {d : ℕ} (γ : ℝ)
    {WQ WK WV WM : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {c τ : ℝ → ℝ} {u g : ℝ → Fin d → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hWQ : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WQ s a b)
      (-(γ * c t * ((WK t).mulVec (u t)) a * u t b)) t)
    (hWK : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WK s a b)
      (-(γ * c t * ((WQ t).mulVec (u t)) a * u t b)) t)
    (hWM : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WM s a b)
      (-(γ * τ t * g t a * ((WV t).mulVec (u t)) b)) t)
    (hWV : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WV s a b)
      (-(γ * τ t * ((1 + WM t)ᵀ.mulVec (g t)) a * u t b)) t) :
    ∀ t ∈ Set.Icc 0 T,
      WQ t * (WQ t)ᵀ - WK t * (WK t)ᵀ = WQ 0 * (WQ 0)ᵀ - WK 0 * (WK 0)ᵀ ∧
      (1 + WM t)ᵀ * (1 + WM t) - WV t * (WV t)ᵀ =
        (1 + WM 0)ᵀ * (1 + WM 0) - WV 0 * (WV 0)ᵀ

theorem d60_matNet_multi_zero_WV_trap {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) :
    ∀ (L : ℕ) (WQ WK WV WM : Fin L → Matrix (Fin d) (Fin d) ℝ)
      (v ystar : Fin d → ℝ) {ℓ₁ ℓ₂ : Fin L}
      (hne : ℓ₁ ≠ ℓ₂) (h1 : WV ℓ₁ = 0) (h2 : WV ℓ₂ = 0),
      matRepVec L WQ WK WV WM v = 0 ∧
      matNetLoss L s WQ WK WV WM v ystar = (1 / 2 : ℝ) * vecNormSq ystar ∧
      (∀ (ℓ0 : Fin L) (slot : Fin 4) (a b : Fin d),
        let p := singleStateEntry ℓ0 slot a b
        ∀ t : ℝ,
          matNetLoss L s (fun ℓ => WQ ℓ + t • p.WQ ℓ) (fun ℓ => WK ℓ + t • p.WK ℓ)
            (fun ℓ => WV ℓ + t • p.WV ℓ) (fun ℓ => WM ℓ + t • p.WM ℓ) v ystar =
          (1 / 2 : ℝ) * vecNormSq ystar)

theorem resMatGD_dead_attention_trap {K L d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ η : ℝ)
    (st₀ : ResMatState L d) (v ystar : Fin d → ℝ)
    (hV0 : ∀ ℓ : Fin L, st₀.WV ℓ = 0)
    (hβ0 : ∀ ℓ : Fin L, dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v) = 0) :
    ∀ t : ℕ,
      (resMatGDStep γ η v ystar)^[t] st₀ = st₀ ∧
      resMatNetLoss γ L s st₀ v ystar = (1 / 2 : ℝ) * vecNormSq (v - ystar)

theorem resMatNetLoss_pl_on_ball {K L d : ℕ} (hK : 0 < K) (hL : 0 < L)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    {st₀ st : ResMatState L d} {v ystar : Fin d → ℝ} {β_min M₀ : ℝ}
    (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hv : v ≠ 0)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hβ0 : ∀ ℓ : Fin L, β_min ≤ dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v))
    (hball : InResBall st₀ (d61R β_min M₀ (vecNorm v)) st) :
    let γ := 1 / Real.sqrt (L : ℝ)
    2 * d61Mu β_min (vecNorm v) * resMatNetLoss γ L s st v ystar ≤
      resStateNormSq (resMatGrad γ st v ystar)

theorem resMatGrad_lipschitz_on_ball {L d : ℕ} (hL : 0 < L)
    {st₀ st₁ st₂ : ResMatState L d} {v ystar : Fin d → ℝ} {β_min M₀ : ℝ}
    (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hv : v ≠ 0)
    (hy : vecNorm ystar ≤ 2 * vecNorm v)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hβ0 : ∀ ℓ : Fin L, β_min ≤ dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v))
    (h1 : InResBall st₀ (d61R β_min M₀ (vecNorm v)) st₁)
    (h2 : InResBall st₀ (d61R β_min M₀ (vecNorm v)) st₂) :
    let γ := 1 / Real.sqrt (L : ℝ)
    resStateNorm (resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar) ≤
      d61Lsm M₀ (vecNorm v) * resStateNorm (st₁ - st₂)

theorem resMatGD_zero_init_global_linear_conv {K L d : ℕ} (hK : 0 < K) (hL : 0 < L)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (st₀ : ResMatState L d) (v ystar : Fin d → ℝ) (β_min M₀ : ℝ)
    (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hv : v ≠ 0)
    (hV0 : ∀ ℓ : Fin L, st₀.WV ℓ = 0) (hM0 : ∀ ℓ : Fin L, st₀.WM ℓ = 0)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hβ0 : ∀ ℓ : Fin L, β_min ≤ dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v))
    (hystar : vecNorm (v - ystar) ≤ d61Delta0 β_min M₀ (vecNorm v)) :
    let γ := 1 / Real.sqrt (L : ℝ)
    let μ := d61Mu β_min (vecNorm v)
    let Lsm := d61Lsm M₀ (vecNorm v)
    let r := d61R β_min M₀ (vecNorm v)
    ∀ η : ℝ, 0 < η → η ≤ min (1 / Lsm) (1 / μ) →
      (∀ t : ℕ,
        let st := (resMatGDStep γ η v ystar)^[t] st₀
        InResBall st₀ r st ∧
        resMatNetLoss γ L s st v ystar ≤ (1 - η * μ) ^ t * resMatNetLoss γ L s st₀ v ystar) ∧
      Tendsto (fun t : ℕ =>
        resMatNetLoss γ L s ((resMatGDStep γ η v ystar)^[t] st₀) v ystar) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ =>
        let h := resMatNet γ L ((resMatGDStep γ η v ystar)^[t] st₀) (fun i => s i • v)
        (1 / (2 * (K : ℝ))) * ∑ i : Fin (2 * K),
          dotProduct (h i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h j)
            (h i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h j))
        atTop (𝓝 (vecNormSq ystar))

theorem d61_multilayer_res_attn_mlp_witness :
    let s : Fin (2 * 2) → ℝ := ![1, -1, 1, -1]
    let v : Fin 2 → ℝ := ![1, 0]
    let δ₀ : ℝ := d61Delta0 1 (Real.sqrt 2) 1
    let ystar : Fin 2 → ℝ := ![1, δ₀ / 2]
    let μ : ℝ := d61Mu 1 1
    let Lsm : ℝ := d61Lsm (Real.sqrt 2) 1
    (0 < δ₀ ∧ dotProduct (v - ystar) v = 0 ∧ 1 < vecNormSq ystar) ∧
    (∀ η : ℝ, 0 < η → η ≤ min (1 / Lsm) (1 / μ) →
      Tendsto (fun t : ℕ =>
        resMatNetLoss (1 / Real.sqrt (2 : ℝ)) 2 s
          ((resMatGDStep (1 / Real.sqrt (2 : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) v ystar) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ =>
        let h := resMatNet (1 / Real.sqrt (2 : ℝ)) 2
          ((resMatGDStep (1 / Real.sqrt (2 : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) (fun i => s i • v)
        (1 / (2 * (2 : ℝ))) * ∑ i : Fin (2 * 2),
          dotProduct (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j)
            (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j))
        atTop (𝓝 (vecNormSq ystar))) ∧
    (∀ η : ℝ, 0 < η → η ≤ min (1 / Lsm) (1 / μ) →
      Tendsto (fun t : ℕ =>
        resMatNetLoss (1 / Real.sqrt (3 : ℝ)) 3 s
          ((resMatGDStep (1 / Real.sqrt (3 : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) v ystar) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ =>
        let h := resMatNet (1 / Real.sqrt (3 : ℝ)) 3
          ((resMatGDStep (1 / Real.sqrt (3 : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) (fun i => s i • v)
        (1 / (2 * (2 : ℝ))) * ∑ i : Fin (2 * 2),
          dotProduct (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j)
            (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j))
        atTop (𝓝 (vecNormSq ystar))) ∧
    (matNetLoss 2 s (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ => 1)
        (fun _ => 0) (fun _ => 0) v ![0, 1] = 1 / 2 ∧
      (∀ (ℓ0 : Fin 2) (slot : Fin 4) (a b : Fin 2) (t : ℝ),
        let p := singleStateEntry ℓ0 slot a b
        matNetLoss 2 s
          (fun ℓ => (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • p.WQ ℓ)
          (fun ℓ => 1 + t • p.WK ℓ) (fun ℓ => 0 + t • p.WV ℓ)
          (fun ℓ => 0 + t • p.WM ℓ) v ![0, 1] = 1 / 2)) ∧
    (let WQ_dead : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
     let WK_dead : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![1, 0]]
     ∀ (η : ℝ) (t : ℕ),
       (resMatGDStep (1 / Real.sqrt (2 : ℝ)) η v ![0, 1])^[t]
         (⟨fun _ => WQ_dead, fun _ => WK_dead, fun _ => 0, fun _ => 0⟩ : ResMatState 2 2) =
       ⟨fun _ => WQ_dead, fun _ => WK_dead, fun _ => 0, fun _ => 0⟩)

```

### `M54` — M54 (`M-2` | Multi-Neuron Upgrade of `M53`): — Exact Arbitrary-`(m, d, p)` Gaussian Population `AGOP`, — Odd-Degree Mean-Gradient Cross-Term Obstruction, and — Universal Centered-D
*File*: `TheoryLab/NNSubRiemannian/M54MultiNeuronDegreePPopAGOP.lean` (1138 lines | 10 theorems, 1 lemmas, 4 defs)

**Definitions**: `rowVec`, `powActMultiPopMeanGrad`, `powActMultiPopAGOP`, `powActMultiPopGradCov`

```lean
theorem integral_stdGauss_dot_pow {d : ℕ} (hd : 1 ≤ d) (q : ℕ) (u : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ => (dotVec u x) ^ q) (stdGaussMeasure d) ∧
    ∫ x : Fin d → ℝ, (dotVec u x) ^ q ∂stdGaussMeasure d =
      if Even q then (sqNormVec u) ^ (q / 2) * (oddDoubleFact (q / 2) : ℝ) else 0

theorem integral_stdGauss_two_dot_pow {d : ℕ} (hd : 1 ≤ d) (q : ℕ) (u v : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ => (dotVec u x) ^ q * (dotVec v x) ^ q) (stdGaussMeasure d) ∧
    ∫ x : Fin d → ℝ, (dotVec u x) ^ q * (dotVec v x) ^ q ∂stdGaussMeasure d =
      ∑ t ∈ Finset.range (q / 2 + 1),
        (q.choose (2 * t) : ℝ) * (oddDoubleFact (q - t) : ℝ) * (oddDoubleFact t : ℝ) *
          (dotVec u v) ^ (q - 2 * t) *
          (sqNormVec u * sqNormVec v - (dotVec u v) ^ 2) ^ t

theorem powActMultiPopMeanGrad_eq {m d p : ℕ} (hd : 1 ≤ d) (_hp : 1 ≤ p)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (k : Fin d) :
    powActMultiPopMeanGrad p a W k =
      if Even (p - 1) then
        ((oddDoubleFact ((p - 1) / 2) : ℝ) / (Nat.factorial (p - 1) : ℝ)) *
          ∑ j : Fin m, a j * (sqNormVec (rowVec W j)) ^ ((p - 1) / 2) * W j k
      else 0

theorem powActMultiPopAGOP_eq_sum {m d p : ℕ} (hd : 1 ≤ d)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (k₁ k₂ : Fin d) :
    powActMultiPopAGOP p a W k₁ k₂ =
      ((Nat.factorial (p - 1) : ℝ) ^ 2)⁻¹ *
      ∑ j : Fin m, ∑ l : Fin m,
        a j * a l * W j k₁ * W l k₂ *
        ∑ t ∈ Finset.range ((p - 1) / 2 + 1),
          ((p - 1).choose (2 * t) : ℝ) * (oddDoubleFact (p - 1 - t) : ℝ) * (oddDoubleFact t : ℝ) *
            (dotVec (rowVec W j) (rowVec W l)) ^ (p - 1 - 2 * t) *
            (sqNormVec (rowVec W j) * sqNormVec (rowVec W l) -
              (dotVec (rowVec W j) (rowVec W l)) ^ 2) ^ t

theorem powActMulti_quad_popAGOP_eq {m d : ℕ} (hd : 1 ≤ d)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    powActMultiPopAGOP 2 a W = Wᵀ * (Matrix.diagonal a * (W * Wᵀ) * Matrix.diagonal a) * W

theorem powActMulti_cubic_popAGOP_eq {m d : ℕ} (hd : 1 ≤ d)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    powActMultiPopAGOP 3 a W =
      rank1Mat (powActMultiPopMeanGrad 3 a W) +
      (1 / 2 : ℝ) • Matrix.of fun k₁ k₂ =>
        ∑ j : Fin m, ∑ l : Fin m,
          a j * a l * (dotVec (rowVec W j) (rowVec W l)) ^ 2 * W j k₁ * W l k₂

theorem featGram_pow_of_orth {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → dotVec (rowVec W j₁) (rowVec W j₂) = 0) :
    ∀ n : ℕ, 1 ≤ n →
      (featGram W) ^ n = ∑ j : Fin m, (sqNormVec (rowVec W j)) ^ (n - 1) • rank1Mat (rowVec W j)

theorem powActMulti_orth_bal_popAGOP_even {m d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    (heven : Even p) (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → dotVec (rowVec W j₁) (rowVec W j₂) = 0)
    (hbal : ∀ j : Fin m, degImb p a W j = 0) :
    powActMultiPopMeanGrad p a W = 0 ∧
    powActMultiPopAGOP p a W =
      ((oddDoubleFact (p - 1) : ℝ) / ((p : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2))) •
        ((featGram W) ^ (p + 1)) ∧
    powActMultiPopGradCov p a W = powActMultiPopAGOP p a W

theorem powActMulti_orth_bal_popGradCov_odd {m d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    (hodd : Odd p) (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → dotVec (rowVec W j₁) (rowVec W j₂) = 0)
    (hbal : ∀ j : Fin m, degImb p a W j = 0) :
    powActMultiPopGradCov p a W =
      (((oddDoubleFact (p - 1) : ℝ) - (oddDoubleFact ((p - 1) / 2) : ℝ) ^ 2) /
        ((p : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2))) •
      ((featGram W) ^ (p + 1))

theorem m54_multi_neuron_degree_p_witness :
    let W3 : Matrix (Fin 2) (Fin 2) ℝ := ![![Real.sqrt 3, 0], ![0, Real.sqrt 3]]
    let W4 : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 2]]
    (powActMultiPopGradCov 3 ![1, 1] W3 = (1 / 6 : ℝ) • ((featGram W3) ^ 4) ∧
      powActMultiPopGradCov 3 ![1, 1] W3 0 0 = 27 / 2 ∧
      powActMultiPopAGOP 3 ![1, 1] W3 0 1 = 27 / 4 ∧
      powActMultiPopAGOP 3 ![1, 1] W3 ≠ (1 / 4 : ℝ) • ((featGram W3) ^ 4)) ∧
    (powActMultiPopGradCov 3 ![1, -1] W3 = (1 / 6 : ℝ) • ((featGram W3) ^ 4) ∧
      powActMultiPopAGOP 3 ![1, -1] W3 0 1 = -(27 / 4)) ∧
    (powActMultiPopMeanGrad 4 ![1, 1] W4 = 0 ∧
      powActMultiPopAGOP 4 ![1, 1] W4 = (5 / 48 : ℝ) • ((featGram W4) ^ 5) ∧
      powActMultiPopAGOP 4 ![1, 1] W4 0 0 = 320 / 3 ∧
      powActMultiPopAGOP 4 ![1, 1] W4 0 1 = 0)

```

### `A61` — A61 (`A-5` | General Top-`k` & Sign-Update Upgrade of `A60`): — Sharp `0 < γ < β` Global Convergence of Sign-Update Top-1 MoE, — General Top-`k` (`1 ≤ k < E`) Optimal-Transport Dua
*File*: `TheoryLab/NNSubRiemannian/A61TopKOTAndSignMoEPhaseTransition.lean` (1706 lines | 12 theorems, 10 lemmas, 10 defs)

**Definitions**: `maxVec`, `minVec`, `reachVals`, `signRank`, `IsTopKRoute`, `topKEmpLoad`, `topKLoadErr`, `topKPotential`, `topKPropBiasStep`, `topKSignBiasStep`

```lean
theorem cluster_sign_moe_global_conv {E : ℕ} [NeZero E] (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ0 : 0 < γ) (hγ_lt : γ < β)
    (hη0 : 0 < η) (hη_hi : η < 2 * (E : ℝ))
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (b₀ w₀ : Fin E → ℝ) :
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    let Tmax : ℕ := E * E * (Nat.floor ((maxVec b₀ - minVec b₀) / γ) + 1)
    ∃ Tesc : ℕ, Tesc ≤ Tmax ∧
      (∀ t : ℕ, ∀ e : Fin E, minVec b₀ ≤ (step^[t] (b₀, w₀)).1 e ∧
        (step^[t] (b₀, w₀)).1 e ≤ maxVec b₀) ∧
      (∀ t ≥ Tesc,
        (step^[t] (b₀, w₀)).1 = (step^[Tesc] (b₀, w₀)).1 ∧
        (∀ e : Fin E, loadErr (route (step^[t] (b₀, w₀)).1) e = 0) ∧
        (∀ c : Fin E, route (step^[t] (b₀, w₀)).1 c = c) ∧
        clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2 =
          (1 - η / (E : ℝ)) ^ (2 * (t - Tesc)) *
            clusterTaskLoss (route (step^[Tesc] (b₀, w₀)).1) (step^[Tesc] (b₀, w₀)).2) ∧
      Tendsto (fun t => clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2)
        atTop (𝓝 0) ∧
      (∀ e : Fin E, Tendsto (fun t => (step^[t] (b₀, w₀)).2 e) atTop (𝓝 (altTarget e)))

theorem cluster_sign_moe_two_cycle_all_E {E : ℕ} (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ : β < γ)
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (w₀ : Fin E → ℝ) :
    let bA : Fin E → ℝ := fun e => if e.val = 0 then 0 else if e.val = 1 then γ else γ - β / 2
    let bB : Fin E → ℝ := fun e => if e.val = 1 then 0 else if e.val = 0 then γ else γ - β / 2
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    ∀ k : ℕ,
      (step^[2 * k] (bA, w₀)).1 = bA ∧
      (step^[2 * k + 1] (bA, w₀)).1 = bB ∧
      (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k] (bA, w₀)).1) (step^[2 * k] (bA, w₀)).2 ∧
      (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k + 1] (bA, w₀)).1) (step^[2 * k + 1] (bA, w₀)).2

theorem cluster_sign_moe_boundary_tie_two_cycle {E : ℕ} [NeZero E] (hE : 2 ≤ E)
    {β η : ℝ} (hβ : 0 < β) (w₀ : Fin E → ℝ) :
    let bA : Fin E → ℝ := fun e => if e.val = 0 then 0 else if e.val = 1 then β else β / 2
    let bB : Fin E → ℝ := fun e => if e.val = 1 then 0 else if e.val = 0 then β else β / 2
    ∃ route : (Fin E → ℝ) → Fin E → Fin E,
      (∀ b, IsTop1Route (clusterAff β) b (route b)) ∧
      let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
        fun ⟨b, w⟩ => (signBiasStep β (route b) b, clusterExpertStep η (route b) w)
      ∀ k : ℕ,
        (step^[2 * k] (bA, w₀)).1 = bA ∧
        (step^[2 * k + 1] (bA, w₀)).1 = bB ∧
        (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k] (bA, w₀)).1) (step^[2 * k] (bA, w₀)).2 ∧
        (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k + 1] (bA, w₀)).1) (step^[2 * k + 1] (bA, w₀)).2

theorem topKLoadErr_normSq_le {N E k : ℕ} (hN : 0 < N) (hE : 0 < E)
    {r : Fin N → Finset (Fin E)} (hcard : ∀ i : Fin N, (r i).card = k) :
    vNormSq (topKLoadErr k r) ≤ (k : ℝ) * (1 - (k : ℝ) / (E : ℝ))

theorem topKPotential_subgradient {N E k : ℕ} (hk : k ≤ E)
    {s : Fin N → Fin E → ℝ} {b b' : Fin E → ℝ} {r : Fin N → Finset (Fin E)}
    (hr : IsTopKRoute k s b r) :
    topKPotential k hk s b + ∑ e : Fin E, topKLoadErr k r e * (b' e - b e) ≤
      topKPotential k hk s b'

theorem topKPotential_prop_subgrad_rate {N E k : ℕ} (hN : 0 < N) (hE : 0 < E) (hk : k ≤ E)
    {γ : ℝ} (hγ : 0 < γ)
    (s : Fin N → Fin E → ℝ) (b : ℕ → Fin E → ℝ) (r : ℕ → Fin N → Finset (Fin E))
    (hr : ∀ t, IsTopKRoute k s (b t) (r t))
    (hstep : ∀ t, b (t + 1) = topKPropBiasStep k γ (r t) (b t))
    (bStar : Fin E → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (topKPotential k hk s (b t) - topKPotential k hk s bStar) ≤
      (vNormSq (fun e => b 0 e - bStar e) +
        (T : ℝ) * γ ^ 2 * ((k : ℝ) * (1 - (k : ℝ) / (E : ℝ)))) / (2 * γ)

theorem topK_complement_duality {N E k : ℕ} (hN : 0 < N) (hE : 0 < E) (hk : k ≤ E)
    (s : Fin N → Fin E → ℝ) (b : Fin E → ℝ) (r : Fin N → Finset (Fin E)) :
    (IsTopKRoute k s b r ↔
      IsTopKRoute (E - k) (fun i e => -s i e) (fun e => -b e) (fun i => (r i)ᶜ)) ∧
    (∀ e : Fin E, topKLoadErr (E - k) (fun i => (r i)ᶜ) e = -topKLoadErr k r e) ∧
    (topKPotential (E - k) (Nat.sub_le E k) (fun i e => -s i e) (fun e => -b e) =
      topKPotential k hk s b - (1 / (N : ℝ)) * ∑ i : Fin N, ∑ e : Fin E, s i e)

theorem cluster_topk_k1_unique_balanced {E : ℕ} {β : ℝ}
    {b : Fin E → ℝ} (hspan : ∀ e₁ e₂ : Fin E, b e₁ - b e₂ < β)
    {r : Fin E → Finset (Fin E)} (hr : IsTopKRoute 1 (clusterAff β) b r) :
    (∀ c : Fin E, r c = {c}) ∧ (∀ e : Fin E, topKLoadErr 1 r e = 0)

theorem cluster_topk_injective_imbalance_exact {E k : ℕ}
    (hk2 : 2 ≤ k) (hkE : k < E) {β : ℝ}
    {b : Fin E → ℝ} (hinj : Function.Injective b)
    (hspan : ∀ e₁ e₂ : Fin E, b e₁ - b e₂ < β)
    {r : Fin E → Finset (Fin E)} (hr : IsTopKRoute k (clusterAff β) b r) :
    vNormSq (topKLoadErr k r) =
      (((k - 1 : ℕ) : ℝ) * ((E - k : ℕ) : ℝ) * ((E - 1 : ℕ) : ℝ)) / (E : ℝ) ^ 2 ∧
    0 < vNormSq (topKLoadErr k r)

theorem cluster_topk_injective_no_fixed_point {E k : ℕ}
    (hk2 : 2 ≤ k) (hkE : k < E) {β γ : ℝ} (hγ : γ ≠ 0)
    {b : Fin E → ℝ} (hinj : Function.Injective b)
    (hspan : ∀ e₁ e₂ : Fin E, b e₁ - b e₂ < β)
    {r : Fin E → Finset (Fin E)} (hr : IsTopKRoute k (clusterAff β) b r) :
    topKPropBiasStep k γ r b ≠ b ∧ topKSignBiasStep k γ r b ≠ b

theorem cluster_topk_equal_bias_cyclic_balanced {E k : ℕ} (hE : 0 < E) (hk1 : 1 ≤ k) (hkE : k ≤ E)
    {β : ℝ} (hβ : 0 ≤ β) (c₀ : ℝ) :
    let r : Fin E → Finset (Fin E) := fun c =>
      (Finset.range k).image fun j : ℕ => ⟨(c.val + j) % E, Nat.mod_lt _ hE⟩
    IsTopKRoute k (clusterAff β) (fun _ => c₀) r ∧
    (∀ e : Fin E, topKLoadErr k r e = 0)

theorem a61_topk_ot_and_sign_phase_transition_witness :
    let r3 := clusterCanonRoute (E := 3) 1
    let r4 := clusterCanonRoute (E := 4) 1
    let bA3 : Fin 3 → ℝ := ![0, 3 / 2, 3 / 2]
    let stepConv3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (1 / 2) (r3 b) b, clusterExpertStep (3 / 2) (r3 b) w)
    let bA4 : Fin 4 → ℝ := fun e => if e.val = 0 then 0 else if e.val = 1 then 5 / 4 else 3 / 4
    let stepCyc4 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (5 / 4) (r4 b) b, clusterExpertStep 1 (r4 b) w)
    Tendsto (fun t => clusterTaskLoss (r3 (stepConv3^[t] (bA3, 0)).1) (stepConv3^[t] (bA3, 0)).2)
      atTop (𝓝 0) ∧
    (∃ route : (Fin 3 → ℝ) → Fin 3 → Fin 3,
      (∀ b, IsTop1Route (clusterAff 1) b (route b)) ∧
      let stepB : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
        fun ⟨b, w⟩ => (signBiasStep 1 (route b) b, clusterExpertStep 1 (route b) w)
      ∀ k : ℕ, (1 / 3 : ℝ) ≤ clusterTaskLoss
        (route (stepB^[2 * k] (fun e => if e.val = 0 then 0 else if e.val = 1 then 1 else 1 / 2, 0)).1)
        (stepB^[2 * k] (fun e => if e.val = 0 then 0 else if e.val = 1 then 1 else 1 / 2, 0)).2) ∧
    (∀ k : ℕ, (1 / 4 : ℝ) ≤ clusterTaskLoss (r4 (stepCyc4^[2 * k] (bA4, 0)).1)
      (stepCyc4^[2 * k] (bA4, 0)).2) ∧
    (∀ r : Fin 4 → Finset (Fin 4),
      IsTopKRoute 2 (clusterAff 1) ![3 / 10, 2 / 10, 1 / 10, 0] r →
      vNormSq (topKLoadErr 2 r) = 3 / 8) ∧
    (∃ rEq : Fin 4 → Finset (Fin 4),
      IsTopKRoute 2 (clusterAff 1) (fun _ => (0 : ℝ)) rEq ∧
      ∀ e : Fin 4, topKLoadErr 2 rEq e = 0)

```
