# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: Full-Project Audit (Foundational Theory Library + Real-Paper Synthesis Track)
> **Primary Audit Criteria**:
> - Evaluate the ENTIRE project holistically: do the foundational tracks (`C / E / A / O / D / M`) AND the real-paper synthesis track (`PAPERS_ATLAS`, `P01+` audits, general `B`-pool theorems) form a genuinely coherent, reusable mathematical theory of deep learning, or a fragmented set of disconnected lemmas?
> - Audit both (a) foundational modules/coverage (flagging boilerplate, over-strong toy assumptions, or inflated SOLID boxes) AND (b) every audited paper's Positive/Adversarial claims and Evidence Tags (`EXACT_INSTANCE`, `CONDITIONAL_TRANSFER`, `COUNTEREXAMPLE`, `EMPIRICAL_HYPOTHESIS`, `ANALOGY`) for overstatement or invalid theorem transfer;
> - Audit the exact Lean 4 theorem statements included below (all paper-motivated promoted modules + newest foundational modules) for vacuousness, hidden hypotheses, or gaps relative to the prose claims;
> - Identify the 3 highest-leverage blind spots across the whole project and propose 3 sharp next conjectures (or structural refactors).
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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `88d7797`, committed `2027-01-02 10:29:35 +0000`)
- **Generated**: `2027-01-02 10:35 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 375 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `375` Lean files (`406,875` lines), **`2792`** public `theorem` declarations, **`2030`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=61 (Architecture) | `O`=69 (Optimizers) | `D`=62 (Dynamics & Generalization) | `M`=57 (Macro Effective Theory) | Base=95

---
## Current Framework & Frontier Map (`FRAMEWORK.md`, compacted for context budget)

# Topic 01: Neural Network Sub-Riemannian Geometry & Holonomy Drift

> Origin: Distilled from the user's mathematical exploration (`Discuss neural network mathematical essence`).

## 1. Core Setting
A neural network architecture specifies a realization map from continuous parameters to functions:
$$\Phi : \Theta \subseteq \mathbb{R}^P \to \mathcal{F}(X, Y)$$
Under gradient evolution for an arbitrary loss $\mathcal{L}_t$ with costate / functional gradient $u(t) = -\nabla_f \mathcal{L}_t(f) \in L^2(\mu)^*$, parameter evolution is a **driftless control-affine system**:
$$\dot\theta(t) = D\Phi(\theta(t))^* u(t) =: X_{u(t)}(\theta(t)), \qquad y(t) = \Phi(\theta(t)).$$

## 2. Decomposition & Vertical Second-Order Coupling Tensor
At any regular parameter $\theta \in \Theta$:
- **Vertical fiber (gauge / internal representation space)**: $V_\theta := \ker D\Phi(\theta)$
- **Horizontal distribution (instantaneous gradient directions)**: $H_\theta := \operatorname{im} D\Phi(\theta)^* = V_\theta^\perp$
- **NTK / 2nd-order kernel**: $K_\theta^{(2)}(a, b) := \langle X_a(\theta), X_b(\theta) \rangle_\Theta$
- For $h_a(\theta) = \langle a, \Phi(\theta) \rangle$, define the **vertical second-order coupling tensor**:
$$S_\theta(a, b) := P_{V_\theta}\big((\nabla^2 h_a(\theta)) X_b(\theta)\big) = S_\theta^+(a, b) + S_\theta^-(a, b)$$
where $S_\theta^+$ is symmetric in $(a, b)$ and $S_\theta^-$ is skew-symmetric in $(a, b)$.

## 3. Core Theoretical Claims to Test & Verify in Lean 4
1. **Closure / Riemannian Submersion**: On a connected regular fiber component, gradient flow closes locally on $M = \Phi(\Theta)$ iff $S_\theta^+ \equiv 0$ (note: non-trivial closure can still hold when extended by conserved initialization state such as imbalance $C$).
2. **Holonomy & 2nd-Order Feature Learning (Projected onto Output Fiber)**: Vertical Lie bracket $P_V[X_u, X_v] = -2 S_\theta^-(u, v)$, and the full kernel Lie derivative obeys
   $$DK_\theta[[X_u, X_v]](a, b) = -4\,\langle S_\theta^+(a, b), S_\theta^-(u, v)\rangle_\Theta + DK_\theta[P_H[X_u, X_v]](a, b)$$
   (`C05.fderiv_ntk2_lieBracket_decomp`). **Critical qualification**: the pure holonomy shift $-4\,\delta A\,\langle S_\theta^+, S_\theta^-\rangle_\Theta$ governs *function-space-closed loops* (or updates projected back onto the same output fiber $\Pi : \theta \mapsto \mathcal{F}_0$); without cancelling $P_H[X_u, X_v]$, total drift and vertical holonomy can even have opposite signs (e.g., $\Phi(a,u,v)=(a\tanh u, a\tanh(u+v))$ gives $-3/4$ vs. $+9/13$; target of flagship `A58`).
3. **Mirror Descent / Hessian Geometry Obstruction**: On closed invertible regions ($g = (K^{(2)})^{-1}$), $P_H[X_u, X_v] \equiv 0 \iff g = \nabla^2 \psi$ (static mirror-descent potential exists).
4. **2-Layer Matrix Factorization ($\Phi(W_1, W_2) = W_2 W_1$) Trichotomy**: Exact Lyapunov equation $\{M_s, W_1 W_1^\top + W_2^\top W_2\} = [C, M_a]$ with imbalance $C = W_1 W_1^\top - W_2^\top W_2$, separating diagonal linear, balanced ($C = cI_r$), and unbalanced ($C \neq cI_r$) regimes.
5. **RMSNorm / LayerNorm Radial Fiber Theorem**: Radial vertical direction $V_{\text{rad}} = (W, 0)$ satisfies $\langle V_{\text{rad}}, S^+ \rangle = -K_W^{(2)}$ and $\langle V_{\text{rad}}, S^- \rangle \equiv 0$.

## 4. Guardrails for Formalization
- Start with finite-dimensional real Euclidean / matrix settings (`Fin n`, `Matrix`, `EuclideanSpace`) where every derivative and inner product is completely rigorous and checkable in Mathlib4 without axiomatizing infinite-dimensional manifolds.
- Never hide smoothness, full-rank, or invertibility assumptions — make every required hypothesis explicit in both Lean and `DIGEST.md`.
- **No Castles in the Air (Grounding Guardrail)**: Every new conjecture must correspond to a genuine neural-network component, optimization mechanism, or observable phenomenon, and serve as a reusable primitive for building rigorous counterparts to real ML papers later. Always include concrete finite-dimensional witnesses (and sharp counterexamples when regularity assumptions fail).

## 5. Five-Pillar Foundation Roadmap & Prefix Convention (Balanced Theory Library)
To keep each foundational pillar cleanly separated and easy to navigate, every module uses a dedicated prefix by pillar:

| Prefix | Pillar / Scope | Modules |
| :--- | :--- | :--- |
| **`C`** | **Pillar 1 — General Sub-Riemannian Base** (Core) | `C01–C06` (+ historical `E06`) |
| **`E`** | **Pillar 2 — Pure Linear Matrix Factorization Geometry** (**CLOSED**) | `E01–E25` (sealed at `E25`) |
| **`A`** | **Pillar 4 — Nonlinear & Core Architecture Primitives** (Architecture) | `A01` (Softmax/QK-Norm), `A02` (Multi-Neuron), `A03` (ResNet), `A04` (Cross-Entropy), `A05` (RoPE), ... |
| **`O`** | **Pillar 3 — Stateful / Non-Euclidean Optimizers & Large-Step Stability** (Optimizer) | `O01` (Momentum/AdamW), `O02` (Finsler/Muon), `O03` (EoS), ... |
| **`D`** | **Pillar 5 — Long-Time Dynamics Tools** (Dynamics) | `D01` (Staircase & Grokking), `D02` (Lazy vs. Rich), `D03` (Spherical Alignment & Rank Collapse), `D04` (PL / LR Schedules & WSD Noise Floor), ... |
| **`M`** | **Macroscopic Effective Theory & Natural Assumptions** (Post-NTK / Post-Mean-Field) | `M01` (Finite-Width Modular Operator Geometry), `M02` (Representation-Space Gram Closure & NFA), `M03` (Fast-Slow Two-Timescale Fiber Dynamics), `M04` (Structured Data Scaling Laws & SNR Separation), ... |
| **`P`** | **Real-Paper Counterparts** (Paper, reserved) | `P01, P02, ...` (rigorous counterparts to user-supplied ML papers) |

### Post-Review Focused Policy & Physical 3-Shelf Directory Layout (`2026-12-28` Reset & Number Reclamation)
Following the external system audit (`topics/01_nn_subriemannian/reviews/2026-12-28_system_audit.md`), unimportant boilerplate and off-axis classical-math modules have been **physically moved out of `TheoryLab/NNSubRiemannian/` and stripped of `A/O/D/M` numbers**, rolling back the active sequence numbers contiguously (full old→new map in `docs/review/renumber_map.json`):

1. **🎯 Shelf 1 — Core ML Theory Spine (`TheoryLab/NNSubRiemannian/`)**:
   - `C01–C06` (Core Base), `E01–E25` (Sealed Linear Matrix Geometry), and compacted Core tracks:
     - **`A01–A34`** (next flagship: **`A35`**, rolled back from `A58`)
     - **`O01–O36`** (next flagship: **`O37`**, rolled back from `O58`)
     - **`D01–D34`** (next flagship: **`D35`**, rolled back from `D58`)
     - **`M01–M28`** (next flagship: **`M29`**, rolled back from `M57`)
2. **📚 Shelf 2 — Supporting Math & Systems Library (`TheoryLab/Support/`, 41 unnumbered files)**:
   - Systems/serving accounting (`SpecRooflinePPL`, `TP3DPrefixAndMI`, etc.) + broad classical-math/CS utilities (`BooleanFourierHypercontractivityAndArrow`, `SauerShelahGoldenThompsonAndBvN`, `LaSalleMehlerJacksonNoether`, etc.). Importable whenever needed, but **no `A/O/D/M` sequence numbers** and **NOT** counted as core ML milestones.
3. **📦 Shelf 3 — Archived Boilerplate Stretch (`TheoryLab/Archive/`, 47 files `Arc_*`)**:
   - Rounds 16–27 repetitive Jacobian/Muon/PAC/exp/log wrapper stretch. Retained only for Lean import compatibility; collapsed in catalog & review packets.

**Immutable Identifier & 3-Shelf Policy (Updated `2026-12-30` Post-R2 Audit)**:
- **FREEZE NUMBER RECLAMATION PERMANENTLY**: Once an `A / O / D / M` identifier is assigned, it is **immutable forever**. Moving a module to `TheoryLab/Support/` or `TheoryLab/Archive/` changes its shelf status only — NEVER recycle an old ID (historical aliases stay recorded in `docs/review/renumber_map.json`).
- **Dual-Axis Evidence Gate**: Every milestone records both **Mathematical completion** (`IDENTITY` | `CONDITIONAL` | `CONCRETE_INSTANCE` | `FULL_TARGET` | `REFUTED`) and **Paper correspondence** (`EXACT_INSTANCE` | `CONDITIONAL_TRANSFER` | `COUNTEREXAMPLE` | `EMPIRICAL_HYPOTHESIS` | `ANALOGY`).
- **FREEZE unrelated Level-2 frontier categories** until at least one end-to-end theorem crosses architecture → true backpropagated derivatives → optimizer → statistical/generalization observables (`D-ORDER-OBS`, `A-ATTN-TRUE-PL`, `M-SAMPLE-POLAR`).
- **Strict `SOLID` Gate**: Separate *algebraic/primitive solidity* from *behavioral/trained-network solidity*. Never mark a behavioral capability `✅ SOLID` while relying on gradient proxies, assumed PL/coercivity inequalities, or 1D/toy witnesses.

### Pillar Summaries
1. **Pillar 1 (`C`)**: *Established* for Euclidean gradient flow; generalized to non-Euclidean steepest descent in `O02` and finite-width operator norms in `M01`.
2. **Pillar 2 (`E01–E25`)**: **CLOSED / SEALED**. Do **NOT** queue further pure linear matrix-cone or curvature extensions (`E26+`) unless directly required to close a lemma in another pillar.
3. **Pillar 4 (`A01–A05+`) — Nonlinear & Core Architecture Primitives**:
   - `A01`: Softmax Information Geometry & Attention Coupling (Fisher-Rao, log-sum-exp, entropy collapse vs. QK-Norm lower bounds).
   - `A02`: Multi-Neuron Nonlinear Competition (`m ≥ 2` cross-neuron `S⁺/S⁻`, symmetry-breaking bifurcation, feature specialization).
   - `A03`: Deep Residual Chains / ResNet Propagation & Branch-Scaling Geometry (`1/√L` vs. `1/L`, non-degenerate NTK, bounded signal propagation vs. product networks).
   - `A04`: Softmax Cross-Entropy Loss Geometry (sharp `1/2` smoothness, `2M(1-M)` sharpness collapse, label smoothing finite optimum vs. one-hot unbounded norm growth).
   - `A05`: RoPE Rotary Position Embedding (`SO(2)^F` relative-position gauge, infinite-context QK-Norm lock, Dirichlet `O(1/F)` decay, conformal `W_Qᵀ W_K` symmetry breaking).
4. **Pillar 3 (`O01–O03`) — Stateful Optimizers, Non-Euclidean Geometry & Large-Step Stability**:
   - `O01`: Heavy-Ball Momentum & Stateful EMA AdamW Equilibrium Dynamics (2nd-order imbalance ODE, Noether angular momentum, alternating-noise attenuation).
   - `O02`: Non-Euclidean Steepest-Descent Sub-Riemannian Framework (Muon / Finsler / `ℓ_∞` base & artificial conditioning speedup).
   - `O03`: Large-Step Stability & Edge of Stability (EoS) Self-Stabilization Boundary.
5. **Pillar 5 (`D01–D04`) — Long-Time Dynamics Tools**:
   - `D01`: Global-in-time ODE bounds: saddle escape timescales (staircase learning) and slow-manifold drift along zero-loss fibers (late-stage implicit regularization / Grokking counterpart).
   - `D02`: Global Lazy-vs-Rich phase transition: universal `arcsinh` escape time, uniform `O(y_*³ / α⁴)` NTK trajectory bound, and global parameter travel `‖Δθ(∞)‖²` dichotomy.
   - `D03`: Global spherical feature alignment (`e^{-2Δt}` Rayleigh-Oja capture on RMSNorm sphere) and pure-attention exponential rank collapse (`e^{-2Tmt}` flip side of `A01` QK-Norm).
   - `D04`: Global non-convex PL convergence, discrete LR schedule convergence-vs-stagnation (`∑ η_k = ∞` vs. `< ∞`), and WSD Stable-phase noise floor vs. exact `O(1/n)` Decay-phase telescoping.
6. **Macroscopic Effective Theory Layer (`M01–M04`) — Post-NTK / Post-Mean-Field Natural Assumptions**:
   - `M01`: Finite-width intrinsic RMS-to-RMS operator geometry (proving NTK is a Euclidean metric artifact, `μP` = finite-width modular operator scaling, and width-and-depth-independent modular composition bounds).
   - `M02`: Representation-space / Gram-matrix order-parameter closure (exact width-independent closed ODE for `(P, M₁, M₂)`, exact Neural Feature Ansatz `M₁² - Pᵀ P = W₁ᵀ C W₁`, yielding `M₁² = AGOP` **when** `C = 0` — note converse requires full row rank of `W₁`, as shown by `W₁ = diag(1,0), W₂ = I₂` — and low-rank data subspace invariance).
   - `M03`: Fast-horizontal / slow-vertical two-timescale singular perturbation (global `O(ε)` adiabatic trapping tube and Tikhonov slow-manifold shadowing over `O(1/ε)` slow time).
   - `M04`: Structured data geometry (first-principles two-sided Neural Scaling Law `c_lo t^{-(b-1)/a} ≤ L_M(t) ≤ c_hi t^{-(b-1)/a}` for power-law spectral data and spiked signal-before-noise early-stopping window).

## 6. Capability Coverage Matrix (True Maturity Tracker)

> **Rule**: Do NOT judge pillar progress by file count. Every active track (`A`, `O`, `D`, `M`) is tracked by 5 core foundational capabilities:
> - `✅ SOLID`: Proved in general / high-dimensional / nonlinear form; ready to directly support real ML paper counterparts (`P01+`).
> - `🟡 PROTOTYPE`: Currently verified only in 1D, linear, diagonal, or symmetric toy regimes; requires a real upgrade before marking `✅ SOLID`.
> - `⬜ MISSING`: Genuinely uncovered foundational capability (highest priority).

| ID | Pillar | Core Foundational Capability | Status | Current Modules & Remaining Gap |
| :--- | :---: | :--- | :---: | :--- |
| **`A-1`** | `A` | Softmax, Cross-Entropy & QK-Norm Attention Geometry | ✅ SOLID primitive (🟡 PROTOTYPE trained behavior) | `A01, A04, A08, A11, A43` — Fisher-Rao, sharp `1/2` CE smoothness, sharp constant-`1` softmax `ℓ₁` Lipschitz (`A43`), QK-Norm bounds, label smoothing vs. margin growth, FlashAttention monoid, Gemma-2 soft-capping; traine… |
| **`A-2`** | `A` | Positional Encoding & Relative Gauge (`RoPE`) | ✅ SOLID algebra (🟡 PROTOTYPE behavioral) | `A05, A09, A12, A13` — `SO(2)^F` invariance, QK-Norm position-uniform (non-`T`-uniform) floor, arithmetic-frequency Dirichlet decay, conformal breaking for bilinear forms *between* rotations `qᵀ R_mᵀ M R_n k` (standard p… |
| **`A-3`** | `A` | Deep Residual + Pre-Norm / Post-Norm Propagation | 🟡 PROTOTYPE | `A03, A06, A08–A10, A13–A15, A36, A39, A41, A43, A44, A45, A46` — deterministic envelopes, `A36` linear ResNet GD, `A39`/`A41` `tanh` + `RMSNorm_ε` finite-step GD, `A43` multi-token self-attention perturbation bounds, `A… |
| **`A-4`** | `A` | Gated MLPs (`SwiGLU`/`GEGLU`) & Multi-Neuron Nonlinearity | 🟡 PROTOTYPE | `A02, A07, A11, A14, A15, D35, A38, A48, A49, A53, A54, A55, A56, A57, A58, A59` — activation identities, symmetric bifurcations, `D35` Stage 1+2 trained 2-layer `z tanh z` (`SiLU(2z) - z`) feature specialization on XOR (`2`-phase GD, `d ≥ D₀`), `A38` antipodal `SwiGLU` bilinear pairing, exact `SiLU` Euler residual, non-homogeneous readout–value `e^{-2λt}` balance decay, gate–value Euler excess ODE & decoupled `k`-feature paired `SwiGLU` specialization, AND **`A48`** (unpaired `(m, d, N)` `SwiGLU`, bilinear WD floor `c(λ) > 0`, conditional selection `≥ 1/8` / raw `≥ 1/4`, basin `{L < 1/8}` GF conv & EoS curvature `∂²L/∂c² ≥ s`), AND **`A49` (`327` files, `4,093` decls, `8072/8072` jobs, `13s` build, CI `53087620336`, `0` errors, `0` `sorry`, `9/9` axioms clean)**: exact `s ≤ 0 ⇒ L(p, s) > 1/8` barrier for all `p ∈ ℝ`, wrong-sign anti-aligned `a = -t = c, s₀ ≤ 0` permanent trap (`L > 1/8` forever), right-sign Phase-0 escape from exact `s₀ = 0` (`∀ c₀ > 0, v₀ ≤ 1` → `s → +∞, L → 0`, removing `A48`'s `L(0) < 1/8` restriction!), & `s = 0, s = -1` witness; AND **`A53`** (`343` files, `4,348` decls, `8088/8088` jobs, `13s` build, CI `53147028389`, `0` errors, `0` `sorry`, `16/16` axioms clean): exact `condSelGradC = c silu(s)(c² α(s) - 1)` factorization & exact `O55.balG(η silu(s))` isomorphism, exact optimal Hessian `2 silu(s)` & `1/η` EoS threshold `iff`, loss floor `(1/4)/(1+e^{5/(2η)})` (`s ≥ 2, silu s ≤ 1/η`), `O55` subcritical global conv (`1/2 < η silu s ≤ 1`), super-EoS non-conv & exact closed-form period-2 readout EoS limit cycle (`1 < η silu s`, witness `s = 2: η = 1/2 conv vs η = 3/5 period-2`), & 1-step `s₀ = 0` Phase-0 escape vs wrong-sign trap; **`A54`** (`347` files, `4,411` decls, `8092/8092` jobs, `13s` build, CI `53159201732`, `0` errors, `0` warnings in `A54`, `0` `sorry`, `14/14` axioms clean): `A53 × O58` non-vacuous `∃ s > 0, η silu s = μ`, `η silu s = 2` full 3-branch horseshoe & all minimal periods `p ≥ 1` (`c₀ > 0`), sub-escape `17/10` Period-3 & `> 2` peak blowup; exact chain-rule `signedCondSelGradS(optU s, s) = -(1/2)e^{2s}/(1+e^{2s})² < 0`, affine sign law `c² ≤ optU s ⇒ ∂L/∂s < 0`, universal `condSel` & `negCondSel` no-stationary-point laws (`c ≠ 0`), coupled 2D non-convergence to any finite `(c*, s*)`, forced strict overshoot `c_t² > optU s_t` on every positive periodic orbit, wrong-sign 1-step jump `η = 1/2, (2, -1) → s₁ > 0` (breaking `A49` continuous trap), & 2-step sustained Phase-0 climb (`0 < c₀ ≤ 1, 0 < η ≤ 1`); **`A55` (`351` files, `4,475` decls, `8096/8096` jobs, `12s` build, CI `53172992120`, `0` errors, `0` `sorry`, `13/13` axioms clean, `MINOR_DIFF`)**: universal `∀ c s, negCondSelLoss c s > 1/8` (`≥ 1/4` for `s ≥ 0`), global `|siluDeriv z| ≤ 2` & `c²/4 ≤ negCondSelGradS` on `[0, 1]`, all-`η > 0` discrete `s = 0` overshoot (`c₀² = -optU s₀, s₀ < 0 → s₁ > 0, L₁ > 1/4`) + 2-step bounce back to `s₂ < 0` (`0 < η ≤ 8`), sharp `(2, -1)` threshold `η_c ∈ (0, 1/2)` `iff`, unbounded small-`η` trap on `|c| ≤ B, s ∈ (-∞, -δ]`, & conditional right-sign finite-time crossing of arbitrary `silu s_T > M` (under `c_t² ≤ optU s_t`); **`A56` (`355` files, `4,519` decls, `8100/8100` jobs, `104s` build, CI `53193048814`, `0` errors, `0` `sorry`, `21/21` axioms clean, `MINOR_DIFF`)**: exact `α'(s)/α(s) > 1/s` (`s ≥ 1`), `A53` period-2 Vieta sum `y₁(y₁-1)+y₂(y₂-1) = (ζ-1)/ζ² > 0` reversing cycle-averaged gate drift (`s ≥ 1, 2 s e^{-2s} ≤ (ζ-1)/ζ²`), exact 2D ridge `H_cs > 0` lifting `λ_max > H_cc = 2 silu s` (`s = 2, η = 11/20` counterexample), & Banach-attracting (`ρ = 97/100`) coupled 2D period-2 EoS limit cycle on `B₀ = closedBall (0.63356, 1.94455) (1/500)` at `η = 3/5` (`η silu s > 1, L > 1/100` at both points); **`A57` (`359` files, `4,580` decls, `8104/8104` jobs, `46s` build, CI `53211990290`, `0` errors, `0` warnings, `0` `sorry`, `10/10` axioms clean, `MINOR_DIFF`)**: discharges `A55`'s trajectory assumption `∀ t, c_t² ≤ optU s_t` — exact `α'(s)/α(s) ≤ 3/(2s)` & MVT ratio bound, exponentially tight forward-invariant two-sided ridge tube `|c² α(s) - 1| ≤ 1/(2(1+e^{2s}))` for ALL `η > 0, s ≥ 3, η silu s ≤ 3/4` (zero small-`η` restriction!), unconditional finite-time crossing **`3/4 < η silu s_T`** (`T ≤ ⌈(s_hi-s₀)·8(1+e^{2 s_hi})/η⌉₊ + 1`), & `s₀ = 3, c₀ = √(optU 3), 0… |
| **`A-5`** | `A` | Causal / Multi-Head Attention, MoE Routing & SSM Duality | 🟡 PROTOTYPE | `A07–A09, A12–A15, A57, A37, A40, A42, A47, A50, A51, A52, A60, A61` — structural equivalences, LTI SSM identities, `A37` non-commuting selective-SSM/DeltaNet + pure-aux MoE, `A40` coupled task+aux MoE joint training, `A… |
| **`O-1`** | `O` | Non-Euclidean Steepest Descent & Layerwise Modular Duality (`Muon`/Finsler) | ✅ SOLID exact-oracle (🟡 PROTOTYPE practical optimizer) | `O02, O04, O07, O11–O13, O15, M01, O41, O44, O45, O46, O47, O48, A45, O51, O61` — Finsler/polar dualities, finite-width `√(m/n)` Muon scaling, `O41` aligned multi-step `Muon`, `O44` non-convex Momentum-`Muon` & `2×2` Pau… |
| **`O-2`** | `O` | Large-Step Stability, EoS (`2/η`, Momentum `2(1+β)/η`) & Self-Stabilization | 🟡 PROTOTYPE | `O03, O06, O09–O11, O13–O15, O39, O43, O52, O54, O55, O57, O58` — scalar spectral thresholds, 2D self-stabilization, `O39` full-matrix rotating-curvature EoS `L(x,S)=½ xᵀ S x`, AND `O43` (`282` files, **`3,124` decls**!) exact `2×2` Jury `iff`, arbitrary-angle `ω` rotating-eigenbasis EoS monotonicity in `|cos ω|` (minimized at `ω = π/2`, recovering static `2/η` at `ω = 0`), arbitrary-`d` orthogonal signed cyclic-shift rotating-curvature exact monodromy stability `iff` & `d`-step super-EoS deadbeat (`λ_{i₀} = 1, η = 1`), and exact `ℝ^d × ℝ^d` multi-step bilinear `L(a,b)=½(⟪a,b⟫-z)²` macro/hyperbolic closure (unconditional `z = 0, 0 < η S₀ < 4` self-stabilization `r_t → 0` & `S_∞ ≤ 2/η` if `∀ t, r_t ≠ 0`, sharp `4/η` boundary, and `z ≥ 0` hyperbolic EoS under `η² r_t² ≤ c < 2` with `z = 1` blowup counterexample), **`O52` (`324` files, `4,070` decls, `8069/8069` jobs, `60s` build, CI `53080433307`, `0` errors, `0` warnings, `0` `sorry`, `13/13` axioms clean)**: general non-cyclic `O(d)` rotating-curvature geometric-mean necessity (`∏ |1 - η λ_i| < 1`), `‖M^m‖_F² < 1` sufficiency, dense `SO(3)` super-EoS convergence (`941/1152 < 1`) vs `rot₁₂(π/2)` counterexample (`3/32 < 1` yet `(9/4)^k → ∞`), `u = η S - 2 - 2 η² z r` exact shifted-EoS identity & **100% unconditional `z > 0` self-stabilization** (`0 < η z ≤ 1/2`, allowing `η S₀` up to `5/2 > 2`), `η z > 1` impossibility of nonzero residual convergence, & closed-form balanced period-2 cycle (`9 - 2(μ+1)² ∈ (-1,1) ↔ μ < √5 - 1`, `23/72` & `25/36` witness), AND **`O54` (`332` files, `4,172` decls, `8077/8077` jobs, `55s` build, CI `53107809856`, `0` errors, `0` `sorry`, `6/6` axioms clean)**: exact 2-variable `(A, B)` polynomial macro reduction of `bilinearVecIter` (`∀ d, η, z`), full `2d`-dimensional nonlinear period-2 local attraction basin for `1 < η z < √5 - 1` (allowing unbalanced `C₀ ≠ 0` & non-collinear starts, geometric contraction & `B_t, C_t → 0`, `d = 2` witness `S_{2k} → 8/9, S_{2k+1} → 1/2`), and global balanced strict-Lyapunov self-stabilization for `0 < η z ≤ 4/5` (allowing `η S₀` up to `18/5 = 3.6 > 2`, witness `S₀ = 72/25 → S_t → 8/5`); AND **`O55` (`334` files, `4,199` decls, `8079/8079` jobs, `85s` build, CI `53119494750`, `0` errors, `0` warnings, `0` `sorry`, `14/14` axioms clean)**: exact 2-step `balG` factorization & `A' B' = (1 - R²)² A B` product Lyapunov law, closing `0 < η z ≤ 1` balanced self-stabilization (incl. exact critical `η z = 1`, `S₀ = 3.8 → S_t → 2`) and `0 < η z < 1` unbalanced convergence inside the explicit invariant box (`z = 9/10, C₀ ≠ 0, S₀ = 2.2 → L_t → 0`); AND **`O57`** (`342` files, `4,332` decls, `8087/8087` jobs, `20s` build, CI `53145384920`, `0` errors, `0` `sorry`, `14/14` axioms clean): exact residual multiplier `R' = R(1 - 2(A+B) + R(A-B))`, universal `S_∞ ≤ 2/η` ceiling & `M_μ` stability `iff` (`B < (1-μ)/2`), critical `η z = 1` forced spontaneous balancing (`B_t → 0, A_t → 1, C_t → 0, S_t → 2/η`), `η z > 1` zero-loss non-convergence (incl. unbalanced), perturbed `balG` `liminf`/`limsup` convergence + 2-piece invariant `p`-box permitting `B₀ > (1-μ)/2, η S₀ > 2` (witnesses: `η = z = 1, S₀ = 2.22 → C_t → 0, S_t → 2` & `z = 9/10, B₀ = 7/100 > 1/20, S₀ = 2.54 → 4-step drop → B_∞ < 1/20, S_∞ < 2`), period-2 `B`-multiplier `(3-2μ)²` / `μ > √5-1` doubling instability, & anti-balanced `a₀ = -b₀` runaway (`B₀ > max(0, 2-ηz)`); AND **`O58`** (`346` files, `8091/8091` jobs, `13s` build, CI `53157273359`, `0` errors, `0` warnings in `O58`, `0` `sorry`, `29/29` axioms clean): exact `4(1+μ)³ - 27(2+μ) = (μ - 2)(2μ + 5)²` escape boundary (`0 < μ ≤ 2` invariant `[0, 2+μ]`, `A₀ > 2+μ` & `μ > 2` peak blowup), `μ = 2` full 3-branch horseshoe on `[0, 4]` (all `s : ℕ → Fin 3`, all periodic words & all minimal periods `p ≥ 1`, `≥ 2` prefix-branch divergence), sub-escape `μ = 17/10 < 2` Period-3 orbit inside `[0, 2.916]`, & universal 2D unbalanced two-sided super-exponential blowup wedges (`|R₀| ≥ max(4, 2μ) ∧ R₀² ≥ 16 max(A₀, B₀)` ⇒ `|R_t| ≥ 4^{2^t}, L_t, S_t → +∞`, non-collinear `0.9005` / `0.8995` witnesses, + conditional cubic `2A + 2 ≤ B`); open: transition zone between `p`-boxes & blowup wedges, global unbalanced `η z > 1` attractors, & general non-cy… |
| **`O-3`** | `O` | High-D Adaptive Preconditioning (`Adam` under Block-Heterogeneous Curvature) | 🟡 PROTOTYPE | `O01, O05, O10, O12, O14, O38, O42, O53, O60, O62, O63, O64, O65` — diagonal blocks + `O38` universal flat-eigenmode collapse & RMSProp convergence; `O42` (`278` files, **`3,023` decls**, `0` warnings!) coupled stateful `(x_t, m_t, v_t)` **Adam** global linear convergence on arbitrary non-commuting SPD quadratics; `O53` (`328` files, `4,131` decls, `8073/8073` jobs, `49s` build, CI `53094622444`, `0` errors, `0` `sorry`, `38/38` axioms clean): `ε = 0` SignGD universal `O(η²)` absorbing ball for **ALL `η > 0`** on non-commuting SPD quadratics + `H₅` exact period-2 cycle (`f = η²/4`), RKK (2018) non-delayed Adam wrong-way drift vs. `AMSGrad` rescue, and global non-convex stochastic delayed-`AMSGrad` convergence; **`O60` (`354` files, `4,498` decls, `8099/8099` jobs, `53s` build, CI `53185229992`, `0` errors, `0` warnings in `O60`, `0` `sorry`, `9/9` axioms clean, `MINOR_DIFF`)**: non-delayed **bias-corrected** stochastic `AMSGrad` global non-convex convergence (`∀ d, n, T ≥ 1`, zero `σ²` penalty from non-delayedness or `1 - β^(t+1)` bias correction, exact `O(1/√T)` tuned rate), Kingma–Ba bias-corrected RKK 3-cycle wrong-way drift (`x_{3k} ≥ k/10 → +∞`) vs. exact `AMSGrad` rescue (`vh_t = 9, x_{3k} = -10k/31`), & `2 - cos x₀ - cos x₁` (`σ² = 1/4`) witness (`≤ 1120/T + 1/10`); **`O62` (`362` files, `4,636` decls, `8107/8107` jobs, `68s` build, CI `53227618163`, `0` errors, `0` warnings, `0` info, `0` `sorry`, `15/15` axioms clean, `MINOR_DIFF`)**: Kingma–Ba bias-corrected deterministic `AdamW` zero-`hη_init` global convergence on `RMSNorm_ε`, `β₁ = β₂` `ε_a`-free `(-1/λ, 1/λ)` invariance, & `β₁ ≠ β₂` spike/escape counterexample; **`O63` (`366` files, `4,688` decls, `8111/8111` jobs, `58s` build, CI `53248376426`, `0` errors, `0` warnings, `0` info, `0` `sorry`, `7/7` axioms clean, `MINOR_DIFF`)**: exact `(ε_a λ)`-strong convexity of `adamwPsi` (convex `L` ⇒ `(ε_a λ)`-PL & QG), box-local `μ`-PL last-iterate linear convergence of full stateful bias-corrected `AdamW` (`Φ - Φ_*`, `errM`, `errV` ≤ `ρ^t` w/o global bounded-grad, `hη_init`, or `β₁² < β₂`), unbounded `2×2` SPD quadratic & non-convex `1 + ½ w₀² + ½ sin(2 w₀)` (`L''(π/4) = -1`) witnesses, & non-PL `1 + cos w₀` saddle counterexample; **`O64` (`370` files, `4,741` decls, `8115/8115` jobs, `166s` build, CI `53266089922`, `0` errors, `0` warnings, `0` `sorry`, `10/10` axioms clean, `MINOR_DIFF`)**: stochastic equal-`β` Kingma–Ba bias-corrected `AdamW` on finite-support `O61.expProd` — `1 - bcGamma β t ≤ (1 - β) + 1/(t+1)`, pathwise `E_cap`-free box invariance (`0 < η ≤ 1/λ`), last-iterate `O((1 - β) σ²) + O((1 - β)(Gs + G)² σ² + σ⁴)` variance–bias rate (`0` floor at `σ = 0`), `β = 0` skewed-noise persistent bias (`𝔼[w_T] ≤ -1/13, 𝔼[L(w_T)] ≥ 1/338`), & symmetric-noise `ξ = ±3` limit equilibrium shift (`w_σ* < 1/4 < 1/3 < w_0*`); AND **`O65` (`374` files, `4,813` decls, `8119/8119` jobs, `132s` build, CI `53280098564`, `0` errors, `0` warnings, `0` `sorry`, `21/21` axioms clean, `MINOR_DIFF`)**: closes `O64`'s `β₁ = β₂` restriction — exact `β₁² ⋚ β₂` trichotomy (`β₁² < β₂` uniform `bcRatioSup`, `β₁² = β₂` linear `≥ ((1-β₁)/(1+β₁))(t+1)`, `β₁² > β₂` exp `≥ ((1-β₁)²/(1-β₂))(β₁²/β₂)^t`, trailing-impulse limit `(1-β₁)²/(1-β₂)`), sharp `κ Gs/(Gs + κ ε_a)` (`10/11 < 1` at `(0.9, 0.999)`) pathwise `E_cap`-free box invariance, decoupled `(1-β₁) σ²` vs `(1-β₂)(Gs+G)² σ² + σ⁴` `expProd` last-iterate rate (`0` floor at `σ = 0`), & `(0.9, 0.999)` witness (`|w_t| ≤ 11/12`, `σ = 0` `(1-η/288)^1000` contraction, impulse limit `10`); open: continuous/unbounded noise, formal `β → 1⁻` trajectory limit, unbounded-gradient nonlinear `Adam`, & `ε = 0` stochastic `AMSGrad`. |
| **`O-4`** | `O` | Mini-Batch Stochasticity, Noise Covariance & Critical Batch Size | 🟡 PROTOTYPE | `E02, D04, O05, O13, O14, O27, O37, O49, O50, O56, O59` — `O37` Stage 1+2 proves finite-step momentum-SGD anisotropic covariance transport & fiber tracking discharged on a 3-parameter learned-rotation witness; **`O49`**… |
| **`O-5`** | `O` | Discrete Weight Decay + Normalization Coupled Dynamics (`AdamW` Effective LR) | 🟡 PROTOTYPE | `E04, E07, O01, O08–O10, O15, O40, O45, D43, D44, O46, O62, O63, O64, O65` — `ε = 0` scale invariance, `O40` self-consistent `ε > 0` `RMSNorm_ε` leakage, `O45` fixed-geometry shaped-WD envelopes + operator-ball (`17/16`)… |
| **`D-1`** | `D` | Saddle Escape, Staircase Learning & Lazy-vs-Rich Phase Transition | 🟡 PROTOTYPE | `D01, D02, D06–D08, D14, D35, D38, D40, D41, D50, D52, D53, D55, D56, D57, D58, D59` — independent modes, 1D/linear trajectories, `D35` Stage 1+2 XOR, `D38` `K = 2` staircase from `(0, 0)`, `D40` arbitrary-`K` staircase geometry & sublevel global geometric GD, `D41` (`283` files, **`3,133` decls**!) exact all-`K` adjacent balance-difference law `w_i g_i - w_{i+1} g_{i+1} = (α_i - p_i) p_i` & end-to-end `K = 3` coupled discrete GD from exact zero `(0, 0, 0)`, **`D50` (`330` files, `4,156` decls, `8075/8075` jobs, `8.0s` build, CI `53100279780`, `0` errors, `0` `sorry`, `11/11` axioms clean)**: universal `K`-independent balance-PL (`c²/(2 B²) L ≤ ‖∇L‖₂²`, identical `25/288` across `K = 4, 8, 20`), all-`K` active-front floor (`g_r ≥ c(1 - c)`), conditional all-`K` `C¹` GF `O(K)` capture (`T ≤ 64 B² L(0)`) & `K`-independent `e^{-(t-T)/(8 B²)}` decay → `w_i → 1` (assuming `0 ≤ w_i ≤ B` & weak tail `p_r < 1/2 ⇒ ∀ m ≥ r, p_m ≤ 1`), exact `w(0) = 0` causal ordering `w_{i+1}² ≤ w_i²` & `|p_m| ≤ 1 + √K`; **`D52` (`341` files, `4,318` decls, `8086/8086` jobs, `8.3s` build, CI `53140034690`, `0` errors, `0` warnings, `0` `sorry`, `9/9` axioms clean)**: reusable `C¹` first-exit barrier, exact all-`K` discrete-GD… |
| **`D-2`** | `D` | Spherical Alignment, Token Rank Collapse & Counter-Balance (incl. Causal) | 🟡 PROTOTYPE | `D03, A06, A07, D11, D13, D37, D60` — Rayleigh-Oja, Dobrushin contraction, `α = 1/L` floor, Simplex ETF & `D37` discrete coupled Attn+Residual-MLP collapse/co-expansive/depth-independent `1/L` bounds, real data-dependent… |
| **`D-3`** | `D` | Non-Convex PL Convergence & Learning-Rate Schedules (`WSD` / Decay) | 🟡 PROTOTYPE behavior (✅ SOLID recurrence library) | `D04, D08–D11, D13, D14` — conditional PL decay (assuming `L'(t) ≤ -2μ L(t)`), summable-step stagnation (under total normalized budget `< 1`), WSD noise floor & exact `O(1/n)` / linear cooldown variance recurrences; disc… |
| **`D-4`** | `D` | **Generalization, Train-vs-Test Risk, Benign Overfitting & Double Descent** | 🟡 PROTOTYPE | `D05, D07–D09, D12–D14, D35, D36, D39, D42, D47, D48, D49, D51, D54` — linear min-norm interpolation, model soups, Gibbs identities, `D35` Stage 1+2 XOR population risk, `D36` dynamic Grokking separation, `D39` isotropic… |
| **`D-5`** | `D` | Slow-Manifold Fiber Drift & Grokking Beyond 1D | 🟡 PROTOTYPE | `D01, O06, O07, D09, D10, D12, O37, D36, D43AttnGrok, D45, D46` — `O37` Stage 1+2 proves stochastic anisotropic momentum-SGD fiber drift & `√(η log η⁻¹)` tracking on a 3-parameter learned-rotation witness (`S⁺ ≡ 0`, pure… |
| **`M-1`** | `M` | Finite-Width Intrinsic Operator Geometry & Width/Depth Scaling (`μP`) | 🟡 PROTOTYPE | `M01, M11, M30, M33, M35, M37, M37Mahalanobis, M37WidePolarGeneral, M39, M39-R` — dimensionally consistent modular bounds (`M01` isotropic-update scaling — note rank-1 `xxᵀ/n` gives `O(1)` feature change at unit Frobeniu… |
| **`M-2`** | `M` | Representation-Space / Gram Closure & NFA (`M₁² = AGOP`) Beyond Linear | 🟡 PROTOTYPE | `M02, M05, M11, M31, M36, M53` — exact linear closure (`C = 0 → M₁² = AGOP`, converse needs full row rank), nonlinear `σ''` obstruction, `M31` dynamic WD control, **`M36`** coercive energy bounds, exact cross-pattern imb… |
| **`M-3`** | `M` | Multi-Timescale Fast-Slow Singular Perturbation & Adiabatic Fiber Reduction | ✅ SOLID conditional + 1 witness (🟡 PROTOTYPE architecture transfer) | `M03, M07, O37, D46` — Hilbert-space adiabatic trapping tube & `O(1/ε)` Tikhonov shadowing plus `O37` Stage 2 finite-step stochastic momentum-SGD fiber tracking discharged on a 3-parameter learned-rotation witness, AND `… |
| **`M-4`** | `M` | Data–Capacity–Compute Macro Scaling Laws (`N, D, C` & Sample Complexity) | 🟡 PROTOTYPE | `M04, D05, M08–M10, M12, M13, M32, M42, M43` — scaling laws from prescribed spectra, `M32` 1D Haar/Sobolev emergence + systems overhead, **`M42` (`329` files, `4,145` decls, CI `53098636089`, `0` warnings)**: constructiv… |
| **`M-5`** | `M` | In-Context Learning (ICL) & Compositional / Hierarchical Data Structure | 🟡 PROTOTYPE | `M06, M08–M10, M13, M14, M29, M34, M38, M40, M44, M45, M46, M47, M48, M49, M50, M51, M52` — constructed ICL circuits, static depth separations, `M29` shared-prompt linear-attention meta-GD (`iclPopRisk < d/4 < d/2`), `M34` (`280` files, `3,077` decls) fresh-prompt **1-layer nonlinear softmax attention** associative-retrieval discovery, `M38` (`301` files, `3,523` decls) **2-layer causal induction heads** (1-layer barrier, `S_d` invariance, 3-stage emergence, global conv), `M40` (`321` files, `3,994` decls, `8066/8066` jobs, `137s` build, CI `53063943380`, `0` errors, `0` `sorry`, `33/33` axioms clean): multi-lag positional attention `a : Fin m → ℝ` (`a₀ ≥ a_Δ ⇒ g_W < 0, g_B < 0, g₀ < 0, g₀ < g_Δ`), sharp distractor counterexample (`a = ![0, log 10, 0] ⇒ g₂ < 0`), `C01` arbitrary-rank factored imbalance conservation, rank-1 factored zero-init saddle vs. asymmetric 3-stage global convergence (`100%` Top-1 for `t ≥ 2`, `mlPopCE → 0` via monotone `δ₃` margin), and duplicate-token Bayes floor `binEntropy π + KL` with `p > r` Top-1 transition, AND **`M44` (`336` files, `4,235` decls, `8081/8081` jobs, `10s` build, CI `53126168320`, `0` errors, `0` warnings, `0` `sorry`, `12/12` axioms clean)**: dynamic duplicate-token logit GD (`0 < η < 8`, global conv `δ_t → log(p/r)`, finite-time Top-1 flip), sharp balanced `η = 8` period-2 EoS cycle (`η > 8`), `C01` factored `(α, w)` hyperbola conservation, and `M > 0` distractor orthogonal split / no finite min / symmetric `O(1/t)` suppression for all `η > 0`; AND **`M45` (`340` files, `4,309` decls, `8085/8085` jobs, `37s` build, CI `53138047601`, `0` errors, `0` `sorry`, `11/11` axioms clean)**: exact 2D `(a₁, a₂)` gradients & `(1/2)`-smoothness, global coupled asymmetric `p ≠ r, M > 0` GD conv & `O(1/(t+1))` margin/excess-risk rate for all `0 < η ≤ 2` & all `(a₁⁰, a₂⁰) ∈ ℝ²`, general `η_c = 2/(π(1-π))` EoS linear instability, & `factoredDup_zero_init_saddle`, AND **`M46`** (`344` files, `4,361` decls, `8089/8089` jobs, `40s` build, CI `53151472038`, `0` errors, `0` `sorry`, `13/13` axioms clean): exported `O(1/(t+1)²)` margin KL rate, sharp global asymmetric `p ≠ r` period-2 EoS `iff` (`η > 2/(π(1-π))`), `C01 × E12` factored arcsinh ODE `δ' = -√(c²+4δ²)(σ(δ)-π)` & global GF conv, balanced `Θ(log(1/r₀))` delay vs. unbalanced `O(1/|c|)` zero-saddle escape, discrete imbalance contraction `(1-(ηg)²)`, & factored balanced EoS `η_c = 1/(δ* π(1-π))` (`η = 6 < 32/3`) vs. global conv, **`M47`** (`348` files, `4,415` decls, `8093/8093` jobs, `7.7s` build, CI `53160991658`, `0` errors, `0` warnings in `M47`, `0` `sorry`, `4/4` axioms clean): global factored balanced period-2 EoS limit-cycle existence for all `0 < r < p` & `η > 1/(δ* π(1-π))` (`0 < x₁ < √δ* < x₂`, both losses `> binEntropy π`), exact factored-vs-unfactored EoS window for `p/r > e^{1/2}` (`p=3, r=1, η=6` witness), & conditional discrete imbalance non-increase envelope (`|η g_t| ≤ ρ < 1`), **`M48` (`352` files, `4,483` decls, `8097/8097` jobs, `9.2s` build, CI `53174742421`, `0` errors, `0` warnings in `M48`, `0` `sorry`, `8/8` axioms clean, `MINOR_DIFF`)**: odd sign-flip symmetry `f(-x) = -f(x)`, exact sub-threshold local stability `iff` (`|f'(√δ*)| < 1 ↔ η < η_c`) & super-attracting `η = 1/(2 δ* π(1-π))`, `D52`-reusing 2-branch horseshoe (`∀ σ : ℕ → Bool`), ALL minimal periods `k ≥ 1` (`0 < x ≤ x_hi`), pairwise-distinct Period-3 & `≥ b - a` branch divergence (`p=3, r=1, η=20` witness & `∀ 0 < r < p` `η ≥ η_chaos`), conditional `C01` geometric imbalance decay `(1 - c²)^t → 0` (`0 < c ≤ |η g_t| ≤ ρ < 1`), & super-critical `(η g)² > 2` sign-flip amplification (`4 → -21`); AND **`M49` (`356` files, `4,533` decls, `8101/8101` jobs, `109s` build, CI `53197386371`, `0` errors, `0` `sorry`, `14/14` axioms clean, `MINOR_DIFF`)**: exact 45° `(u, v) = (α+w, α-w)` decoupling (`u'=(1-ηg)u, v'=(1+ηg)v`), global anti-balanced trap (`0 < η < 2/π`, `α₀=-w₀ → (0,0)`), universal zero strict unbalanced period-2 orbits (`∀ η ≠ 0`) & `(ηg_t)² < 2` forced balancing for all periods `k ≥ 1`, hyperbola EoS threshold `|λ_⊥| < 1 ↔ 0 < η ∧ η < η_c(c)` (`c ≠ 0 ⇒ η_c(c) < η_c(0)`, `η_c → 0`), exact diagonal transverse multiplier `λ_v = (1-(ηg₁)²)(1-(ηg₂)²) = 1 + 2η² g₁ g₂`, local 2D Banach-attracting period-2 orbit (`p=3, r=1, η=11/2`, `ρ=7/10`, `α_t-w_t → 0`), & transverse symmetry-breaking saddle (`p=10, r=1, η=8`, `|λ_u|<1/2` yet `λ_v<-3/2`); AND **`M50` (`360` files, `4,590` decls, `8105/8105` jobs, `149s` build, CI `53219264344`, `0` errors, `0` warnings, `0` `sorry`, `10/10` axioms clean, `MINOR_DIFF`)**: exact `(δ, S, c)` closure, universal zero-logit escape (`δ₁ = η(π-1/2)(α₀+w₀)² > 0`), global step ordering `1/π < η_* < η_c(0)`, unconditional global 2D self-balancing convergence for all `0 < η ≤ 1/π` & `α₀+w₀ ≠ 0` (`|c_{t+1}| ≤ |c_t|`, `dupLogitCE → binEntropy π`), dynamic EoS cap `η ≤ η_c(c*)` under sharp `∀ t, α_t w_t ≠ δ*` (`(1000, log 3 / 1000)` fixed-point counterexample, `c* > 10^5, η_c(c*) < 1`), and exact critical imbalance blowup cone at `η_* = 1/√(π(1-π))` for `π > (5+√5)/10` (same-step-size separation at `p=3, r=1, η_*=4/√3`: `(1,1)` converges vs `(25,-5)` blows up with `dupLogitCE(δ_{2k}) → +∞`); AND **`M51` (`364` files, `4,661` decls, `8109/8109` jobs, `69s` build, CI `53240982793`, `0` errors, `0` `sorry`, `6/6` axioms clean, `MINOR_DIFF`)**: universal `√2/π` imbalance contraction (`0 < η ≤ √2/π ⇒ |c_{t+1}| ≤ |c_t|`, strict off `c_t = 0` & `δ_t = δ*`), sharp anti-balanced `2/π` dichotomy (`η = 2/π → (0,0)` vs `η > 2/π` geometric blowup), general period-`(k+1)` `(-)(+)^k` balance algebra (`μ_k² = (x²-1)(1-y²)^k`) & `∀ x > √2` large-`k` blowup cone (`√2/π_k < η_k < 2/π_k < η_*`), & same-parameter `p=5, r=1, η=2` 3-basin trichotomy (`(5/4,5/4)` conv, `(10,-10)` collapse, wedge `3/5 ≤ |u₀|/|v₀| ≤ 4/5` `(59/54)^t` blowup for `|u₀| ≥ U₀`); AND **`M52` (`368` files, `4,702` decls, `8113/8113` jobs, `27s` build, CI `53257554298`, `0` errors, `0` warnings, `0` info, `0` `sorry`, `7/7` axioms clean, `MINOR_DIFF`)**: closes `1/π < η ≤ √2/π` — universal explicit box invariance `max(|u_t|, |v_t| ) ≤ B`, near-balanced monotone step lemma (`0 ≤ d < log(p/r), v² ≤ 1/25`), complete global dichotomy for ALL `0 < η ≤ √2/π` (`∃ t₀, u_{t₀} = 0 → (0, 0)` vs global convergence `α_t w_t → log(p/r), dupLogitCE → binEntropy… |

### 6.2 Level 2+ Deep & Unexplored Frontiers (Open-Ended — Freely Extensible to `X-10+`!)

> **Free-Exploration Mandate**: The 20 Level-1 boxes above were only the first-pass foundation. Below are **16 brand-new Level-2 frontiers** spanning major untouched areas of modern deep learning theory (`⬜ OPEN`).
> - Explore freely across these frontiers (always rotating `{A, O, D, M}` and obeying the **Anti-Boilerplate Rule** in `AGENTS.md` — NO repetitive `Jacobian → Muon → exp-rate → log cert` wrapper loops!).
> - **Self-Expanding Map**: If free exploration discovers an exciting, fundamental direction not yet listed below, **append a new row (`A-10+`, `O-10+`, `D-10+`, `M-10+`)** directly into this table!

| ID | Pillar | Deep Frontier Territory | Status | Suggested Core Questions & Theoretical Targets |
| :--- | :---: | :--- | :---: | :--- |
| **`A-6`** | `A` | Expressivity, Circuit Complexity & Formal-Language Separations | 🟡 PROTOTYPE | `A37, A42` — permutation-invariant pooling blindness, bounded-logit softmax `O(M e^B / T)` dilution, `ℤ₂`/`ℤ_k`/`S₃` matrix SSM tracking; AND `A42` (200th Lean file!) constant-width 2-layer causal uniform-attention + `<B… |
| **`A-7`** | `A` | Generative Model & Continuous-Time Flow Architectures | 🟡 PROTOTYPE | `A36, A40` — exact CFM Pythagorean unbiasedness & gradient identity, Benamou-Brenier straight-line uniqueness in any complete real inner product space `E`, 1-step Reflow double-deficit contraction, `L¹` vs `L²` separatio… |
| **`A-8`** | `A` | Equivariant, Geometric, Graph & Multimodal Architectures | 🟡 PROTOTYPE | `A38, A41` — exact DeepSets `S_n`-equivariance iff (`W = a I + b 1 1ᵀ`, `n² → 2` parameters, all `n ≥ 2`), finite-group Reynolds averaging projection & composition closure, doubly-stochastic GNN exponential consensus & D… |
| **`A-9`** | `A` | Test-Time Compute, Looped / Universal Transformers & Adaptive Depth | 🟡 PROTOTYPE | `A39, A43` — general complete-normed-space DEQ Banach fixed point, geometric convergence & sharp observable residual certificate `‖z-z*‖ ≤ ‖f z - z‖/(1-L)`, exact Neumann telescoping / `L^K/(1-L)` truncation, `HasFDerivA… |
| **`O-6`** | `O` | SDE / Fokker-Planck & Continuous-vs-Discrete Stochastic Dynamics | 🟡 PROTOTYPE | `O39, O43` — exact arbitrary-`n` non-commuting discrete-SGD Lyapunov solution `η Σ̃_{ij}/(λ_i+λ_j-η λ_i λ_j)`, uniqueness, PSD/SPD preservation, geometric convergence, basis-free spectral wrapper, `HasDerivAt` stationary… |
| **`O-7`** | `O` | Second-Order, Natural Gradient, K-FAC & Spectral Preconditioning | 🟡 PROTOTYPE | `O38, O42` — exact Fisher-Rao pullback SPD & inverse `J⁻¹ Gθ⁻¹ J⁻ᵀ`, contravariant natural-gradient transform & pushforward reparametrization invariance, exact 1-step `G`-quadratic solve, Gauss-Newton vs. full-Hessian de… |
| **`O-8`** | `O` | RL, Post-Training & Preference Optimization Geometry | 🟡 PROTOTYPE | `O37, O41` — exact finite-horizon & discounted Performance-Difference Lemma, exact symmetric-KL mirror policy ascent (`KL+KL = η ΔJ`), Donsker-Varadhan optimality, & exact Goodhart reward-hacking covariance/collapse dich… |
| **`O-9`** | `O` | Non-Convex Saddle Escape, Perturbed GD & Distributed Optimization | 🟡 PROTOTYPE | `O40, O44` — orthogonal-eigenbasis strict-saddle trap vs PGD minimal-time exponential escape `T = ⌈log(R/r)/log(1+ηγ)⌉₊` & unconditional loss drop, inner-product-space DiLoCo/Local-SGD exact client-drift `D_H = (1-(1-ηλ)… |
| **`D-6`** | `D` | True Multi-Step Nonlinear Feature Learning & Circuit Formation | 🟡 PROTOTYPE | `D38, D42` — arbitrary-width 2-layer quadratic XOR Noether conservation, `D₄` manifold, cubic-logistic `Θ(1/r₀)` escape, `k`-sparse parity `L² ≥ 1`, 4-neuron ReLU XOR, & all-`p ≥ 3` width-`3(p-1)` `ℤ_p` Fourier circuit;… |
| **`D-7`** | `D` | Distribution Shift, OOD Generalization, Calibration & Spurious Shortcuts | 🟡 PROTOTYPE | `D39, D43` — Gaussian spurious-shortcut exact `2×2` ERM (`w_s* = 0 ↔ ρ = 0 ∨ v_c = 0`), `HasDerivAt` initial simplicity bias (`|ρ| μ_s > μ_c`), exact group-risk gap & unique global Group-DRO minimax `(μ_c/(μ_c² + v_c), 0)` strictly beating ERM; hard & soft entropy-regularized Group-DRO simplex duality (`q_τ` uniqueness + log-sum-exp sandwich); covar… |
| **`D-8`** | `D` | Self-Supervised, Contrastive & Predictive Representation Dynamics | 🟡 PROTOTYPE | `D36, D41` — exact InfoNCE alignment-uniformity split, regular Simplex ETF global minimizer & `finrank < K - 1` collapse impossibility + existence in `ℝ^K`, symmetric no-stopgrad exponential collapse, BYOL universal Noet… |
| **`D-9`** | `D` | Multi-Agent, Self-Play & Game-Theoretic Training Dynamics | 🟡 PROTOTYPE | `D37, D40` — bilinear min-max 5-way separation (Sim-GDA blowup, continuous Hamiltonian, Alt-GDA shadow invariant, Extragradient `1/L` transition, Proximal-Point) & Matching Pennies Nash; AND `D40` arbitrary finite `M`-player exact potential games (Lyapunov descent, `≤ (Φ_max-Φ_min)/δ` & `< |S|` termination, pure Nash existence), elementary Hoeffding's lemma (`η²/8`) + Hedge/MWU exact KL-Bregman regret `√(T log n / 2)` & Freund–Schapire minimax convergence, complete finite-alphabet Pinsker's inequality, continuous-time bipartite/skew replicator KL conservation, discrete MWU strict outward KL drift vs. global Mirror-Prox KL decrease (`|A_{ij}| ≤ L, η L < 1`), and exact all-`η > 0` linearized OMWU Matching Pennies phase diagram (`iff η < 1/√3`, critical damping `η* = 1/2`, boundary `1/√3` period-6). Gap: general non-convex-non-concave games, nonlinear global OM… |
| **`M-6`** | `M` | Random Matrix Theory (RMT) & Free Probability Macro-Laws | 🟡 PROTOTYPE | `M36, M40` — exact finite-D additive/multiplicative rank-1 secular equations, orthogonal invariance, Cauchy interlacing, BBP phase transition (`θ_c = √γ`, `λ_out = (1+θ)(1+γ/θ)`, overlap `(1-γ/θ²)/(1+γ/θ)`), AND `M40` Ca… |
| **`M-7`** | `M` | Information Theory, Bottleneck, Compression & Rate-Distortion | 🟡 PROTOTYPE | `M37, M41` — exact Gaussian reverse water-filling optimality/uniqueness/pruning cutoff, finite-alphabet Shannon Data-Processing chain rule (`I(X;Y)-I(X;Z)=I(X;Y| Z)≥0` with sufficiency iff), & Gaussian Information Bottleneck 2nd-order phase transition (`β_c = 1/ρ²`); AND `M41` non-Gaussian finite-alphabet Blahut–Arimoto exact double-KL descent, Csiszár–Tusnády `O(1/T)` (`≤ log n… |
| **`M-8`** | `M` | Mean-Field / Wasserstein Gradient Flow & Feature-Learning Bridges | 🟡 PROTOTYPE | `M38, M42` — exact Gibbs inequality (allowing boundary zeros), Fenchel-Rockafellar duality gap `F_τ(μ)-D(λ) = ½‖r-λ‖² + τ KL(μ‖G_λ)`, Boltzmann-Gibbs global optimality & strict uniqueness, Fisher-Rao birth-death dissipat… |
| **`M-9`** | `M` | Test-Time Scaling, Reasoning Search & Generative Sample-Quality Laws | 🟡 PROTOTYPE | `M39, M43` — exact Best-of-`N` exponential lower bound `N ≥ (1 - η) p^{-H}` & log-factor bound vs oracle PRM quasi-linear `B H = O((H/p) log(H/η))`, exact equal-budget pointwise dominance (`prmSuccess ≥ bonSuccess`, stri… |
| **`M-10`** | `M` | Algorithmic Statistical Learning Theory (PAC-Bayes, Rademacher & Conformal) | 🟡 PROTOTYPE | `M44` (207th Lean file!) — exact finite-alphabet Donsker–Varadhan variational inequality (allowing boundary zeros `Q k = 0`) & unique Gibbs maximizer `Q* ∝ P e^f`, Catoni/McAllester PAC-Bayes generalization bound with ex… |
| **`A-10`** | `A` | Mechanistic Interpretability, Superposition & Concept Erasure (`SAE` / `LEACE`) | 🟡 PROTOTYPE | `A44` (208th Lean file!) — exact Welch sum-of-squares identity & tight-frame `iff` (`C = (m/d) I_d`), mutual coherence Welch bound `μ ≥ √((m-d)/(d(m-1)))` `iff` ETF, zero-loss `1`-sparse superposition for nonpositive-int… |
| **`D-10`** | `D` | Deep Signal Propagation, Edge of Chaos & Dynamical Isometry | 🟡 PROTOTYPE | `D44` (209th Lean file, **0 warnings**!) — exact ReLU variance 3-way phase transition at He `σ_w² = 2`, general bounded odd-smooth (`tanh`-like) IVT variance dichotomy, exact Cho–Saul arc-cosine `ReLU` correlation map `g… |
| **`O-10`** | `O` | Online Convex Optimization, FTRL & Universal Regret | 🟡 PROTOTYPE | `O45` (210th Lean file!) — Kalai–Vempala BTL lemma (zero convexity, arbitrary `X : Type u`), exact FTRL master lemma, arbitrary inner-product-space `E` constrained convex `L₂`-FTRL & exact unconstrained `L₂`-FTRL = OGD c… |
| **`M-11`** | `M` | Differential Privacy, Rényi DP Composition & Algorithmic Stability | 🟡 PROTOTYPE | `M45` (211th Lean file, **0 warnings**!) — exact two-sided Laplace `ε`-DP & strict finite-`α` Laplace RDP `< Δ/b`, exact `d`-D Gaussian completed-square identity & closed-form `α Δ₂²/(2σ²)` (`k²` group scaling), finite-alphabet `(ε, δ)`-DP randomized post-processing invariance & `k`-group pure `ε`-DP scaling, exact adaptive sequential RDP composition (`P₁ ▷ P₂`, proving `rdpMoment ≥ 1`), full finite-alphabet event-Hölder inequality & Mironov (2017) RDP → `(ε, δ)`-DP conversion, exact optimal order `α* = 1 + √(log(1/δ)/ρ)` tuning, DP-SGD privacy–utility trade-off bridging `O45` (`D G (1/√T + 2√(2 d log(1/δ))/(n ε))`), exact Bousquet–Elisseeff (2002) ghost-sample stability identity & `|𝔼[gen]| ≤ β`, Dwork et al. (2015) on-average DP generalization upper bound (`≤ (e^ε-1) 𝔼[R̂] + δ ≤ e^ε-1+δ`), and Hardt–Recht–Singer (2016) convex non-expansiveness & `μ`-SC contraction (`1 - η μ L/(L+μ)`) + uniform-in-`T` recur… |
| **`A-11`** | `A` | Approximation Theory, Barron Spaces & Depth-Rate Separations | 🟡 PROTOTYPE | `A45` (212th Lean file!) — exact finite-alphabet Maurey–Barron variance identity & dimension-free `O(1/m)` existence in any real inner product space `E`, Rahimi–Recht kernel Monte Carlo bound, exact Bessel Kolmogorov `m`… |
| **`D-11`** | `D` | Reversible Markov Mixing, Cheeger's Inequality & Cutoff Phenomena | 🟡 PROTOTYPE | `D45` (213th Lean file!) — self-adjointness, Dirichlet–Laplacian identity, Jensen `L²` contraction, 3-line lazy-chain variance contraction `(1 - γ/2)`, multi-step `χ²` & TV exponential mixing (`≤ e^{-γt/2} χ²(μ₀‖π)`, `2 TV ≤ √χ²`), eigenfunction TV mixing-time lower bound `≥ ½ λ^t`, complete unconditional discrete Cheeger inequality `Φ²/2 ≤ γ ≤ 2Φ` on any finite reversible Markov chain (finite median shift, `g⁺/g⁻` splitting, inductive discrete co-area formula on `|{x | 0 < g x}|`, and Cauchy–Schwarz), exact coupling inequality `TV(μ, ν) ≤ ∑_{x ≠ y} Γ x y`, exact `d`-hypercube lazy random walk Walsh eigenfunctions `(1 - |S| /d)`, exact Parseval `χ²` formula, and rigorous Aldous–Diaconis `½ d log d` TV cutoff window (upper tail `χ² ≤ exp(e^{-c}) - 1`, lower tail `TV ≥ 1 - 8 e^{-c}` via `Z = ∑ (-1)^{x_j}`). Gap: non-reversible Markov chains /… |
| **`O-11`** | `O` | Acceleration, Composite FISTA & Black-Box Complexity Lower Bounds | 🟡 PROTOTYPE | `O46` (214th Lean file, **0 warnings**!) — exact Beck–Teboulle (`t_{k+1}²-t_{k+1}=t_k²`) & simple `t_k=(k+2)/2` sequences, composite 3-point prox-gradient inequality (no smoothness on `g`) & smooth `g=0` optimality, Tsen… |
| **`M-12`** | `M` | Causal Inference, Structural Equations, Instrumental Variables & Invariant Prediction | 🟡 PROTOTYPE | `M46` (215th Lean file, **0 warnings**!) — exact finite-alphabet discrete SCM back-door adjustment, unconfoundedness sufficiency & Simpson's paradox necessary dependence, exact Pearl front-door identification (eliminatin… |
| **`A-12`** | `A` | Modern Hopfield Networks, Dense Associative Memory & Attention Equivalence | 🟡 PROTOTYPE | `A46` (216th Lean file, **0 warnings**!) — continuous Ramsauer et al. (2021) Hopfield energy in ANY real inner product space `E`, exact Fréchet derivative `ξ - X softmax(β Xᵀ ξ)` (stationary iff Transformer self-attentio… |
| **`D-12`** | `D` | Statistical-Physics Phase Transitions, Mean-Field Ising & Critical Slowing Down | 🟡 PROTOTYPE | `D46` (217th Lean file, **0 warnings**!) — exact Curie–Weiss free-energy 1st/2nd derivatives, mean-field self-consistency `f'(m) = 0 ↔ m = tanh(β(J m + h))`, exact non-asymptotic finite-`N` partition-function sandwich `(N+1)⁻¹ exp(-β N f(m_k)) ≤ Z_N ≤ (N+1) exp(-β N fMin)` (pure binomial-mode proof, NO Stirling!), paramagnetic (`β J ≤ 1`) vs. ferromagnetic (`β J > 1`) pitchfork bifurcation into unique `±m* ∈ (0, 1)`, exact Landau critical exponents (`β = 1/2` with amplitude `√3`: `3t/(1+36t/5) ≤ (m*)² ≤ 3t`, `δ = 3` critical isotherm, `γ = 1` Curie–Weiss susceptibility `1/(T - J)`, quartic `f''''(0) = 2 β⁻¹`), metastable hysteresis spinodal `h_sp = J m_sp - β⁻¹ artanh m_sp > 0` (bistability for `|h| < h_sp` vs. uniqueness for `|h| > h_sp`), and exact Glauber ODE trichotomy (subcritical `e^{-(1-κ)t}`, critical **`Θ(1/√t)`** slowing down, supercritical origin repulsion & negative attractor eigenvalue). Gap: finite-dimensional lattice Ising (Peierls… |
| **`O-12`** | `O` | Monotone Operators, Splitting, ADMM & Primal–Dual Optimization | 🟡 PROTOTYPE | `O47` (218th Lean file!) — 4-way equivalence of firm non-expansiveness (`2T-I` non-expansive, `½`-averaged, Pythagorean inequality) & `I-T` closure in any real inner product space `E`; single-valuedness & firm non-expans… |
| **`M-13`** | `M` | Statistical Estimation, Minimax Lower Bounds & Shrinkage Dominance | 🟡 PROTOTYPE | `M47` (219th Lean file!) — exact finite-alphabet `TV` overlap/union identities, Le Cam two-point minimax lower bound (all randomized tests) & exact Neyman–Pearson sharpness, unified Bhattacharyya proof of Bretagnolle–Hub… |
| **`A-13`** | `A` | Spectral Graph Theory, Expanders & Electrical Flows | 🟡 PROTOTYPE | `A47` (220th Lean file!) — sharp two-sided Expander Mixing Lemma `|e(S,T) - (d/n)|S||T|| ≤ λ √(|S||T|(1-|S|/n)(1-|T|/n))` with `λ = max(λ₂, |λ_min| )` (4th-root polarization, correcting loose `λ₂` claim + `K_{3,3}` bipartite counterexample!), one-sided `S = T` EML using only `λ₂`, Hoffman independent-set ratio bound `α(G) ≤ n(-λ_min)/(d-λ_min)` & loopless trace boun… |
| **`D-13`** | `D` | Contraction Theory, Planar Non-Oscillation & Kuramoto Synchronization | 🟡 PROTOTYPE | `D47` (221st Lean file!) — Lohmiller–Slotine segment Jacobian-to-monotonicity bridge & exponential contraction `‖x(t)-y(t)‖² ≤ e^{-2ct}‖x(0)-y(0)‖²` in ANY real inner product space `E`, global equilibrium uniqueness, sharp ISS perturbation tube `e^{-ct}‖x₀-y₀‖ + (D/c)(1-e^{-ct})` (via `√(‖w‖²+ε)` limit), Banach Poincaré-map periodic entrainment, Bendixson–Dulac line-integral vanishing (taking Green's identity explicitly); arbitrary-`N` Kuramoto mean-phase drift `ω̄`, gradient-flow dissipation `V̇ = -∑ θ̇_i²`, identical-frequency order-parameter growth `d(r²)/dt = (2/(NK)) ∑ (θ̇_i-ω₀)² ≥ 0`, acute-hemisphere exponential `phaseVar` collapse `e^{-2K(sin δ/(π-δ))t}`; exact `N = 2` Adler reduction & bifurcation at `K_c = |Δω| ` (`±√(K²-Δω²)`, saddle-node `0`, Weierstrass tangent half-angle FTC beating period `2π/√(Δω²-K²)`), plus 2D skew, `N = 3` splay (`r² = 0`), and `N = 2` witnesses. Gap: 2D Green's theorem on simply connected Jordan domai… |
| **`O-13`** | `O` | Constrained Optimization, KKT, Self-Concordant Barriers & Frank–Wolfe | 🟡 PROTOTYPE | `O48` (222nd Lean file, **0 warnings**!) — zero-convexity KKT saddle-point equivalence & global strong duality (+ convex first-order sufficiency in any `E`); Han–Mangasarian exact `ℓ₁` penalty (`ρ ≥ max λ*` optimality, `ρ > max λ*` strict feasibility of every minimizer); universal quadratic `ℓ₂` non-exactness for any finite `ρ` whenever `D_v f(x*) < 0` + universal `4(∑ λ_i*²)/ρ²` violation bound + 1D separation (`ρ < a` unbounded vs `a/(μ+ρ)`); Nesterov–Nemirovski 1D self-concordance (`-log x` equality, sum closure, polyhedral barrier rays in any `E`), Dikin ellipsoid `‖y-x‖_x < 1`, Hessian sandwich `H/(1+r)² ≤ f''(t) ≤ H/(1-r)²`, exact damped-Newton decrease `ω(λ) = λ - log(1+λ) ≥ λ²/(2(1+λ))`, full-Newton quadratic contraction `λ²(1+λ)/(1-λ) ≤ (λ/(1-λ))²` (`< λ` for `0 < λ < (3-√5)/2`), central-path `m μ` duality gap & `0 ≤ μ₁ < μ₂` monotonicity; Frank–Wolfe observable gap, `2 L D²/(T+2)` rate in any `E`, exact `|supp_T| ≤ T + 1` vertex sparsity, and Jaggi (2013) universal `1/(4(T+1))` simplex lower bound (`d ≥ 2(T+1)`). Gap: full multi-D matrix-Hessian self-concordant Newton step & away-step linear FW convergence on polytopes. |
| **`M-14`** | `M` | Martingales, Optional Stopping, Ville/E-Values & Sharp Concentration | 🟡 PROTOTYPE | `M48` (223rd Lean file!) — finite partition filtration (zero-atom safe), unconditional tower law, Doob Optional Stopping (`S_τ ≤ S_0`, `M_τ = M_0`, `S_0 ≤ S_τ`), **Ville maximal supermartingale inequality** `P(∃ t ≤ T, E… |
| **`A-14`** | `A` | Harmonic Analysis, Circulant/CNN Equivariance, Uncertainty, Aliasing & Haar/FNO | 🟡 PROTOTYPE | `A49` (224th Lean file, **2,001 verified declarations milestone!**) — exact `ZMod N` unitary DFT/IDFT inversion, Plancherel/Parseval, Convolution Theorem, two-sided spectral norm envelope & eigenmode sharpness, and exact **`CNN iff Circulant`** (`L ∘ shift1 = shift1 ∘ L ↔ ∃ h, L = circConv h`, collapsing `N² → N`); exact **Donoho–Stark uncertainty** `N ≤ |supp x| · |supp x̂| `, AM-GM `2√N`, & tightness on every divisor Dirac comb `N = m d`; exact stride-`s` spectral folding, unified single-rep-per-coset Shannon–Nyquist recovery (low-pass, symmetric, bandpass), `s ≥ 2` orthogonal aliasing col… |
| **`D-14`** | `D` | Ergodic Theory, Koopman/Weyl, Robbins–Monro `O(1/t)` & TD(0) Dichotomy | 🟡 PROTOTYPE | `D49` (225th Lean file!) — Poincaré recurrence (`1 ≤ k ≤ |Ω|`), exact **Kac's Lemma** orbit-saturation sum `∑_{x ∈ A} firstRet e A x = |Orbit(A)|` & ergodic mean return time `|Ω| / |A| = 1 / μ(A)`; finite-dimensional real inner-product-space **Von Neumann / Koopman Mean Ergodic Theorem** (`E = ker(U - id) ⊕ range(U - id)`, exact `O(1/N)` decay `≤ 2 ‖h‖ / N → 0` for every linear isometry `U`) & **Weyl Equidistribution Dichotomy** (irrational `≤ 1/(N|sin(π k α)| ) → 0` vs. rational `k = q` constant `1`); exact **`O(1/t)` Robbins–Monro rate** (`η_t = α/(t + t₀)`, `2 c α > 1`, `2 c α ≤ t₀`) & general `η_t → 0, ∑ η_t = ∞` convergence; finite stationary Markov-chain **on-policy TD(0… |
| **`O-14`** | `O` | Conic/LP Duality, Zero-Sum Minimax, Submodular `(1 - 1/e)` & Adversarial `ℓ_p`–`ℓ_q` Duality | 🟡 PROTOTYPE | `O50` (226th Lean file, **2,028 verified declarations!**) — self-contained compact convex-hull strict separation in ANY real inner product space `E` (zero completeness needed!), Carathéodory conic decomposition, closedne… |
| **`M-15`** | `M` | High-Dimensional Sparsity, Compressed Sensing (`NSP iff` / `RIP`), Lasso Fast Rate & Nuclear-Norm SVT | 🟡 PROTOTYPE | `M50` (227th Lean file, **2,048 verified declarations!**) — exact Basis Pursuit `s`-sparse recovery **`iff` strict `s`-NSP** (all `A : Fin m → Fin d → ℝ`, all `s`), robust `ℓ₁` bound `2(1+ρ)/(1-ρ) ‖x - x_S‖₁` under `(ρ, s)`-NSP, RIP orthogonality `|⟪A u, A v⟫| ≤ δ_{2s} ‖u‖₂ ‖v‖₂`, and exact **Candès (2008) `δ_{2s} < √2 - 1` → `(δ √2 / (1 - δ), s)`-NSP → exact recovery** (pure `Finset` top-`s` block decomposition!); exact 1D soft-thresholding optimality/uniqueness/`|S_τ(z) - z| ≤ τ`, Lasso KKT sufficiency & strict-dual-feasibility zero forcing, basic cone inequality `‖X h‖₂² + λ ‖h_{Sᶜ}‖₁ ≤ 3 λ ‖h_S‖₁`, RE fast rates **`9 s λ² / κ` & `12 s λ / κ`**, exact **Zhao–Yu (2006) / Wainwright (2009)** primal-dual witness unique signed-support recovery & invertibility-free noiseless necessity `|∑_{S} w_k z_k| ≤ 1`; exact real symmetric **von Neumann trace inequality**, dual attainment, basis-independent `‖svtSym τ M‖_*`, & unique global **SVT optimality** for `½ ‖X - M‖_F² + τ ‖X‖_*`; plus `δ = 2/5`, pure-integer `X = ![![1,… |
| **`A-15`** | `A` | Hamiltonian / Symplectic Neural Nets, Continuous Adjoint ODEs & Invertible Normalizing Flows | 🟡 PROTOTYPE | `A50` (228th Lean file, **2,080 verified declarations!**) — canonical `2d × 2d` `sympJ` (`Jᵀ = -J, J² = -1, det J = 1`), exact Hamiltonian energy conservation, symplectic 2-form & fundamental-matrix invariance `Φᵀ J Φ = J`, `C²` Schwarz-symmetry Liouville `div(X_H) = 0`, & arbitrary-`(N, D)` `N`-body conservation of `H`, `P_α`, and all `L_{αβ}`; arbitrary-`d` kick-drift-kick Störmer–Verlet/leapfrog `HasFDerivAt` Jacobian (`det = 1`, `IsSymplectic`, `kickJac_isSymplectic_iff` symmetry necessity, exact inverse & momentum-flip time reversibility), general-`ω` harmonic oscillator exact shadow Hamiltonian `½(p² + ω²(1 - h²ω²/4)q²)`, uniform two-sided bound (`|h|ω < 2`), secular drift (`hω = 2`), eigenvector blowup (`|h|ω > 2`), vs. explicit Euler exact `(1 + h²ω²)^t H₀ → +∞` (`det = 1 + h²ω²`); sign-audited Neural-ODE continuous adjoint `d/dt ⟨a, δx⟩ = +⟨a, J_θ δθ⟩` (fixing `-` typo; `-∫_T^0` backward form) & exact `K`-step residual-Euler backprop equivalence; RealNVP closed-form two-sided inverse, block-triangular `HasFDerivAt` Jacobian (`det = ∏ exp s_j > 0`, `log |det| = ∑ s_j`), NICE `s ≡ 0` volume preservation, & `L`-layer `Equiv.Perm` change-of-variables log-likelihood; plus `ω = 1, h = 1` (`[3/8, 2/3]` vs `512`), 2-step adjoint (`5/4`), 4D RealNVP (`exp(-1)`), & 2-body 2D circular… |
| **`D-15`** | `D` | Dissipative Chaos, Lorenz Absorbing Ball, Hopf Bifurcations, Lotka–Volterra & SIR/SIS `R₀ = 1` | 🟡 PROTOTYPE | `D50` (229th Lean file, **2,086 verified declarations, 0 warnings!**) — contrasting `A50`'s Liouville `div = 0` with Lorenz (1963) exact constant negative divergence `-(σ + 1 + β) < 0` & exponential volume decay, global… |
| **`O-15`** | `O` | Optimal Control, Discrete LQR/DARE, Kalman–LQR Duality, Pontryagin `sp(2n)` & `H_∞` Game Riccati | 🟡 PROTOTYPE | `O51` (230th Lean file, **2,119 verified declarations!** — completes Tier-15 quartet!) — arbitrary-`(n, m)` discrete LQR Bellman completing-the-square & unique feedback optimality, exact Joseph/Lyapunov form `riccatiStep… |
| **`M-16`** | `M` | Coding Bounds, Reed–Solomon MDS, Bell–CHSH Tsirelson `2√2` & Quantum Information | 🟡 PROTOTYPE | `M51` (231st Lean file, **2,143 verified declarations!** — opens Tier-16!) — exact `q`-ary Hamming metric, sphere/ball volume `∑_{j≤t} C(n,j)(q-1)^j`, sphere-packing Hamming bound (`|C| · V(q,n,t) ≤ q^n`), Singleton bound (`|C| ≤ q^{n-d+1}`), binary Plotkin bound (`n < 2d ⇒ |C|(2d - n) ≤ 2d`), greedy Gilbert–Varshamov existence (`q^n ≤ |C| · V(q,n,d-1)`), & Reed–Solomon MDS exact Singleton attainment over ANY finite field `K` (`α : Fin n → K` injective, `1 ≤ k ≤ n`); classical LHV Bell–CHSH `≤ 2`, arbitrary-`d` complex Hermitian Landau–Tsirelson identity `S² = 4I - [A₀,A₁][B₀,B₁]` & exact SOS certificate `2√2 I - S = (1/√2)(M₀ᴴ M₀ + M₁ᴴ M₁)` proving `|⟨ψ, S ψ⟩.re| ≤ 2√2`, & exact 2-qubit Pauli/Bell `|Φ⁺⟩` violation **`2√2 > 2`** (via `ℤ → ℂ` `RingHom.mapMatrix` lifts); Wootters–Zurek No-Cloning (`⟨ψ, φ⟩ = 0 ∨ 1`), arbitrary-`d` Robertson–Schrödinger uncertainty principle, exact Helstrom minimum-error discrimination with positive spectral projector attainment (even dropping PSD on `ρ₀, ρ₁`), & exact pure-state Fuchs–van de Graaf `½ tr||ψ⟩⟨ψ|-|φ⟩⟨φ|| = √(1 - |⟨ψ, φ⟩|²)` (explicitly handling `ψ ⊥ φ`); plus `[7,4,3]_2` Hamming perfection (`16·8=128`), Plotkin-tight `n=3, d=2, |C|=4`, `[3,2,2]_3` RS-MDS, & `|0⟩, | +⟩` witnesses. Gap: CSS/stabilizer quantum error-correcting codes, continuous/mixed-state Uhlmann fidelity & Fuchs–van de Graaf inequalities, and LP (Delsarte) coding bounds (**binary linear-code MacWilliams duality clos… |
| **`A-16`** | `A` | Boolean Walsh–Fourier Analysis, Bonami–Beckner Hypercontractivity & Arrow's Impossibility Theorem | 🟡 PROTOTYPE | `A51` (232nd Lean file, **2,178 verified declarations!**) — exact `Fin n → Bool` Walsh–Fourier basis, multiplication law, orthonormality, inversion, Plancherel, Parseval, variance, coordinate derivative `D_i`, exact Bool… |
| **`D-16`** | `D` | Branching Processes, Queueing Networks (`M/M/1`/`M/M/c`/Burke), Eigen Error Threshold & Braess Paradox | 🟡 PROTOTYPE | `D51` (233rd Lean file, **2,205 verified declarations!**) — exact finite-support Galton–Watson `pgf` (1st/2nd derivs, strict convexity when `∃ k ≥ 2, p k > 0`), sharp extinction threshold (`m < 1 ∨ (m = 1 ∧ p 1 < 1) ⇒ q_… |
| **`O-16`** | `O` | Mechanism Design (VCG/Myerson/Bulow–Klemperer), Gale–Shapley Stable Matching, DRO (`χ²`/`TV`/`W₁`) & Rado–Edmonds Matroid Greedy `iff` | 🟡 PROTOTYPE | `O52` (234th Lean file, **2,210 verified declarations!** — completes Tier-16 quartet `{M-16, A-16, D-16, O-16}`!) — exact VCG DSIC, IR (**capturing missing hypothesis `0 ≤ t ωP`!**), & nonnegative Clarke-pivot payments o… |
| **`M-17`** | `M` | Extremal Combinatorics, Probabilistic Method & Polynomial Method (Turán/Mantel, LYM/Sperner, EKR, Ramsey, LLL & Schwartz–Zippel) | 🟡 PROTOTYPE | `M52` (235th Lean file, **2,235 verified declarations!** — opens Tier-17!) — full **Turán's Theorem** (`K_{r+1}`-free ⇒ `e(G) ≤ e(T(n, r))`, all `n, r ≥ 1`, via `K_r`-removal induction), exact quadratic variance identity `2 e(T(n,r)) + ∑ a_i² = n²`, classical real bound `(1 - 1/r) n²/2`, & **Mantel's Theorem** (`e(G) ≤ n²/4`, `T(n, 2)` tightness); exact **LYM inequality** (`∑ 1/C(n, |A|) ≤ 1` via maximal-chain permutation counting) & **Sperner's Theorem** (`|ℱ| ≤ C(n, ⌊n/2⌋)` + middle-layer tightness); exact **Erdős–Ko–Rado** (`k ≥ 1, n ≥ 2k`, `|ℱ| ≤ C(n-1, k-1)` via Katona cyclic-arc pairing + star attainment); exact **Ramsey `R(3, 3) = 6`** (`IsRamsey33 n ↔ 6 ≤ n` via pigeonhole + `C₅`) & **Erdős (1947) probabilistic bound** (`C(n, k)·2 < 2^{C(k,2)}` ⇒ `R(k, k) >… |
| **`A-17`** | `A` | RKHS/Kernel Geometry, Zaslavsky ReLU Regions, Tropical Equivalence & JL/Achlioptas Embeddings | 🟡 PROTOTYPE | `A52` (236th Lean file, **2,263 verified declarations!**) — self-contained **Schur Hadamard-product PSD theorem** (`A, B ⪰ 0 ⇒ A ⊙ B ⪰ 0`), Hadamard-power & entrywise `exp(c K)` PSD closure, **Gaussian RBF kernel** PSD for all `γ ≥ 0`, **Aronszajn Finite-Sample Representer Theorem** in ANY real inner product space `H` (via self-contained `gsProj`, zero completeness), exact **KRR** `(K + λ I)⁻¹ y` optimality & prediction uniqueness (`λ > 0`), & **finite Bochner's theorem on `ZMod N`**; exact **Buck/Zaslavsky hyperplane-arrangement bound** `|signVecs m d H| ≤ ∑_{j=0}^d C(m, j)` (all `m, d`, NO general position!), 1D tightness `m + 1`, & depth-`L` tent `2^L + 1` alternating `0/1` extrema; exact **Zhang–Naitzat–Lim (2018) tropical max-plus rational equivalence** (bidirectional `ReLUNet d ↔ P - Q`, convexity & `≤ |terms|` affine-piece covering); exact `cosh u ≤ exp(u²/2)` & Rademacher sub-Gaussian MGF, Achlioptas projection unbiasedness & exact variance `(2/k)(‖x‖₂⁴ - ∑ x_j⁴) ≤ (2/k)‖x‖₂⁴`, & Chebyshev JL `(1 ± ε)` existence (`k ε² > N(N-1)`); plus 3×3 RBF PSD, 2D 3-line `7`, `|x|` tropical split, & `d=2, k=4` variance `1 < 2` witnesses. Gap: multi-layer Montúfar composition upper bound, universal `s₄ < s₂²` theorem, Chernoff-based `O(ε⁻² log N)` JL bound, & infinite-D continuous Bochner/RKHS. |
| **`D-17`** | `D` | Li–Yorke Period-3 Chaos, Derrida REM Freezing, Harris–FKG/Russo Percolation & Abelian Sandpile / Moran Dynamics | 🟡 PROTOTYPE | `D52` (237th Lean file, **2,280 verified declarations!**) — full **Li–Yorke (1975) "Period Three Implies Chaos"** (self-contained `Covers`/`pullback_covers`/`chain_pullback`, both cyclic orderings via `x ↦ -x` conjugacy,… |
| **`O-17`** | `O` | Adversarial Bandits (`EXP3`), Variance-Reduced `SVRG`, Zeroth-Order Smoothing & Prophet/Secretary Optimal Stopping | 🟡 PROTOTYPE | `O53` (238th Lean file, **2,288 verified declarations!** — completes Tier-17 quartet `{M-17, A-17, D-17, O-17}`!) — closes `O-10`'s bandit gap with full-trajectory recursive finite-tree **`EXP3`** (`≤ (log K)/η + η K T /… |
| **`M-18`** | `M` | VC Growth (`Pajor`/`Sauer–Shelah`/NFL), Full `n × n` Golden–Thompson, Matrix Hoeffding & Birkhoff–von Neumann Polytope | 🟡 PROTOTYPE | `M53` (239th Lean file, **2,333 verified declarations!** — opens Tier-18!) — **Pajor's Lemma** (`|ℋ| ≤ |shatteredSets ℋ| `), **Sauer–Shelah–Perles** (`∑_{j≤d} C(n, j)`), `(e n / d)^d` bound, exact tightness, & exact **VC No-Free-Lunch** (`≥ 1/4` over all `2^{2m}` labelings for any deterministic learner on `Fin (2m)`); full `n × n` real sym… |
| **`A-18`** | `A` | Simplicial Hodge Decomposition, Finite-Group `G`-CNN Reps, Forman/Ollivier–Ricci Curvature & SSM Kalman Controllability | 🟡 PROTOTYPE | `A54` (240th Lean file, **2,344 verified declarations!**) — 3-term simplicial **Hodge Decomposition** (`Δ₁ = B₁ᵀ B₁ + B₂ B₂ᵀ` symmetric PSD, `L_down L_up = 0 = L_up L_down`, `ker Δ₁ = ker B₁ ∩ ker B₂ᵀ`, unique orthogonal `x = u + v + h` + Pythagorean norm, 3-term & arbitrary `L`-term **Euler–Poincaré**); arbitrary finite-group `G` **Weyl unitarization, Maschke's Theorem, complex Schur's Lemma, Schur matrix-element/character orthogonality & exact `G`-CNN equivariant layer dimension** `(1/|G| ) ∑_g χ_σ(g) conj(χ_ρ(g))` via idempotent trace; triangle-augmented **Forman–Ricci** (`K_n = n`, triangle-free `≤ 0`, `K_d+K_d` bridge `4-2d` vs intra-clique `d-1`), weak Kantorovich duality, **Discrete Bonnet–Myers** `d… |
| **`D-18`** | `D` | Fluctuation Theorems (`Crooks`/`Jarzynski`/`TUR`), 1D/2D Ising & Wilson–Fisher RG, Fekete/Renewal/Kingman & BKT / LV Competition | 🟡 PROTOTYPE | `D54` (241st Lean file, **2,350 verified declarations!**) — finite path-space **Crooks Fluctuation Theorem** (`σ_F` vs `σ_R`), **IFT** `𝔼[e^{-σ_F}] = 1`, **2nd Law** `iff`, full `K`-step path-space **Jarzynski Equality**… |
| **`O-18`** | `O` | Conjugate Gradient (`A45` Chebyshev Rate), Randomized Kaczmarz & Alternating Projections, Huber/Median/Geom-Median Breakdown & Blackwell / Regret Matching | 🟡 PROTOTYPE | `O54` (242nd Lean file, **2,355 verified declarations!** — completes Tier-18 quartet `{M-18, A-18, D-18, O-18}`!) — Hestenes–Stiefel **CG** exact orthogonality/`A`-conjugacy, exact `A`-norm Krylov optimality (`deg q ≤ k, q(0)=1`), exact finite termination in `≤ |distinct eigenvalues|` (and `≤ n`) steps, & cross-pillar **`A45.chebPoly` sharp Chebyshev rate** `2((√κ-1)/(√κ+1))^t`; Strohmer–Vershynin (2009) **Randomized Kaczmarz** exact Pythagorean step, Cauchy–Schwarz factor nonnegativity, row-space preservation, & `T`-step `(1-lam_min/‖A‖_F²)^T` rate (incl. rank-deficient consistent systems), plus **Von Neumann alternating projections** in ANY real inner product space `E` with sharp Friedrichs-angle `c_F^{2t-1}` for `(P_N ∘ P_M)^[t] x` & `c_F^{2t}` for `(P_M ∘ P_N)^[t] u` (`u ∈ M`, catching exact starting-order nuance!); **Huber loss** `C¹` derivative (incl. knots `±δ`), self-contained MVT global convexity, `δ`-Lip, `1`-smooth, finite-sample **mean `1/n` vs median `⌊(n+1)/2⌋/n` breakdown** (all `n ≥ 1` odd/even via inductive `list_filter_length_eq_fin_card`), & **Geometric Median** `(2|G|/(2|G| -n)) R` resilience in ANY real seminormed space; sharp-constant-1 **`D/√T` Blackwell approachability** (bounded convex sets & convex cones in ANY `E`) & **Hart–Mas-Colell Regret Matching** `L√(d/T)` external regret on `(… |
| **`M-19`** | `M` | Covering–Packing / `volume` Ball Bounds & Dudley Chaining, Ford–Fulkerson Max-Flow Min-Cut & Dilworth/Mirsky, Berlekamp–Welch RS Decoding & Shamir `(t, n)` Secret Sharing, and Gumbel–Max / Gaussian EPI–De Bruijn–Stam | 🟡 PROTOTYPE | `M54` (243rd Lean file, **2,359 verified declarations!** — opens Tier-19!) — arbitrary pseudo-metric `M(2ε) ≤ N(ε) ≤ N_int(ε) ≤ M(ε)`, true `MeasureTheory.volume` unit-ball bounds `(1/ε)^d ≤ N(ε, B₂^d) ≤ N_int(ε, B₂^d) ≤ (1+2/ε)^d` on `EuclideanSpace ℝ (Fin d)`, finite sub-Gaussian maximal inequality `σ √(2 log |S|)` (all `σ ≥ 0`), full multi-scale finite **Dudley chaining** (tree + metric `ε_k`-cover corollary, closing `M-10`'s finite chaining gap!), GEV max-stability (Gumbel/Fréchet/Weibull), & exact continuous `MeasureTheory.integral` **Gumbel–Max Softmax** + LSE Gumbel-max CDF; real weak duality + full **Ford–Fulkerson Max-Flow Min-Cut** & integrality (incl. nonnegative `fPos : ℕ` conversion), **Mirsky**, & **Dilworth** (Galvin 1994, disjoint nonempty chains); extending `M51` RS-MDS: **Berlekamp–Welch (1986)** key-equation existence/uniqueness (`Q' = E' P`, `Q' / E' = P`) over ANY field `K` (`1 ≤ k, k + 2t ≤ n`) + **Shamir `(t, n)` secret sharing** over ANY finite field `K` (Lagrange reconstruction, `(t-1)`-share bijection, exact `|K|^(t-1-|T|)` uniform fibers for all `|T| ≤ t-1`); exact 1D **Gaussian EPI**, **De Bruijn**, **1D heat equation** `∂_v g = ½ ∂_x² g`, `∫ (-y/v)² g = 1/v`, exact **Stam** equality & variational Cauchy–Schwarz bound; plus `B₂²` (`4..25`), `4`-node flow=cut=`3`, `[5,2,4]_7` RS, `(2,3)` Shamir/`ZMod 5`, `softmax(0, log 3) = (1/4, 3/4)`, & `(3, 1)` EPI/Stam witnesses. Gap: infinite-process continuous Dudley entropy integrals, non-Gaussian score-projection Stam proof (`s_{X+Y} = 𝔼[s_X | X+Y]`), & list decoding (Guruswami–Sudan) beyond `(n-k)/2`. |
| **`A-19`** | `A` | Cellular Sheaf Laplacians & Anti-Oversmoothing, 1-Lipschitz Orthogonal Layers (`Cayley`/`Householder QR`/`GroupSort`), Tensor Decomposition (`HOSVD`/`W`-Tensor/Strassen) & Parseval Frames / Naimark Dilation | 🟡 PROTOTYPE | `A55` (244th Lean file, **2,363 verified declarations!**) — arbitrary finite directed-graph **cellular sheaf Laplacian** `L_ℱ = δ_ℱᵀ δ_ℱ` (symmetric PSD, exact Dirichlet energy, `ker L_ℱ = H⁰`), spectral discrete diffusion convergence (`0 < η, η λ_max < 2`), & cycle `C_n` (`n ≥ 3`) monodromy `iff` separating twisted anti-oversmoothing (`ker = {0}`) vs untwisted (`1 ∈ ker`); real **Cayley transform** `Q(A) = (1-A)(1+A)⁻¹` (`1+A` & `1+Q` invertible, `Q ∈ O(n)`, exact involution, `HasDerivAt` tangent gradient `-2(1+A)⁻¹H(1+A)⁻¹`), Householder reflections & full inductive `m × n` real **QR factorization**, & **GroupSort/MaxMin** exact `ℓ₂` isometry / `ℓ₂`,`ℓ_∞` 1-Lip / `|x| ` representation; `d`-mode **HOSVD/Tucker** Pythagorean bound (`≤ √d · ε`), `2×2×2` **`W`-tensor border rank `≤ 2` vs CP rank `≥ 3`** separation, & exact **Strassen `2×2`** over ANY `CommRing R` (`7^k < 8^k`); finite rea… |
| **`D-19`** | `D` | Birkhoff–Hilbert Projective Contraction & Perron–Frobenius, Turing (1952) Instability, SFT Entropy / Artin–Mazur Zeta & Generalized SBC `r ≥ 3` / Heavy-Ball ODEs | 🟡 PROTOTYPE | `D55` (245th Lean file, **2,368 verified declarations!**) — Hilbert projective pseudometric axioms on `ℝ_{>0}^n` (`n ≥ 1`), **Birkhoff sharp contraction** `d_H(Ax, Ay) ≤ tanh(Δ(A)/4) d_H(x, y)` (`0 ≤ κ < 1`), self-contai… |
| **`O-19`** | `O` | Sherman–Morrison–Woodbury & BFGS Quasi-Newton, Sinkhorn–Knopp Existence (`M42` Closed!), Nesterov–Polyak Cubic Newton & Khachiyan Ellipsoid | 🟡 PROTOTYPE | `O55` (246th Lean file, **2,373 verified declarations!** — completes Tier-19 quartet `{M-19, A-19, D-19, O-19}`!) — universal **Woodbury & rank-1 Sherman–Morrison + Matrix Determinant Lemma** over ANY field `K`; **BFGS**… |
| **`M-20`** | `M` | Shearer–Han / Loomis–Whitney Entropy & Projection Bounds, Complete Rényi Divergence Theory & DPI (`M45` Closed!), Kiefer–Wolfowitz Equivalence (`M55 × O55`), and Kirchhoff Matrix-Tree & Cayley `n^{n-2}` | 🟡 PROTOTYPE | `M55` (247th Lean file, **2,378 verified declarations!** — opens Tier-20!) — arbitrary finite joint distribution `p : (Fin n → α) → ℝ` & `k`-fold cover **Shearer's entropy lemma**, **Han's inequality**, zero-prob-safe subadditivity & independence `iff`, generalized **Box Theorem**, & **Loomis–Whitney** `|A|^{n-1} ≤ ∏ |π_{-i}(A)| `; **complete Rényi divergence** closing `M45`'s RDP DPI & `α ∈ (0, 1)` gaps (`D_α ≥ 0, = 0 ↔ p = q`, monotonicity across `(0,1) ∪ {1} ∪ (1,∞)`, `α → 1` KL & `α → +∞` `D_∞` limits, `α = 1/2` Bhattacharyya & `α = 2` `χ²`… |
| **`A-20`** | `A` | Hyperbolic / Poincaré Ball & Gromov `2 log 2`-Hyperbolicity, Converse Cayley `O(n) \ {-1} → so(n)` (`A55` Closed!) + Rodrigues & Quaternion `S³ → SO(3)`, Stiefel/Grassmannian (`A56 × C01`), & Chebyshev Minimax / Christoffel–Darboux | 🟡 PROTOTYPE | `A56` (248th Lean file, **2,383 verified declarations!**) — Minkowski `lorentzInner`, hyperboloid `ℍ^d`, reversed CS, explicit Lorentz boost, full metric axioms (incl. triangle inequality), exact stereographic isometry `ℍ^d ↔ 𝔹^d` recovering Poincaré distance, exact hyperbolic Ptolemy via Euclidean inversion, **Gromov `2 log 2`-hyperbolicity of `ℍ^d` for ALL `d`** vs `0`-hyperbolic star trees vs `ℝ²` impossibility for ALL `δ ≥ 0`; reuses `A55.cayley` to close **`A55`'s converse-Cayley gap**, Lie isomorphism `(ℝ³, ×) ≃ so(3)`, Rodrigues `SO(3)` formula, & unit quaternion `S³ → SO(3)` double cover (exact kernel `{±1}`, fiber `{±q}`, Rodrigues bridge); Stiefel `St(n, p)` tangent projection & rectangular Polar/Procrustes optimality (unique when `S` SPD), Grassmannian `Gr(n, p)` `O(p)` gauge equivalence, chordal metric `d_Gr² = p - ‖Uᵀ V‖_F² ∈ [0, p]` with triangle inequality, & **`A56 × C01`** vertical-horizontal splitting; `T_n(cos θ) = cos(n θ)`, full **Chebyshev monic minimax & uniqueness** (ALL `n ≥ 1`), exterior growth extremality `|p(y)| ≤ |T_n(y)| `, exact **Christoffel–Darboux** telescoping & confluent identities (simple real roots), & discrete Chebyshev–Gauss orthogonality (ALL `N ≥ 1, i, j < N`); plus `x = 1/2` in `𝔹¹`, `90°` `z`-rotation quaternion, `Gr(3,1)`,… |
| **`D-20`** | `D` | Burgers Shocks / Lax–Kružkov Entropy / Harten TVD, Bendixson–Dulac / Van der Pol `r* = 2` / Hyperbolic Shadowing, Measure-Theoretic Poincaré–Hopf–Rotation (`D56 × D54`), & Fisher / ESS / Wright–Fisher / Kimura / Peskun MCMC (`D56 × D45`) | 🟡 PROTOTYPE | `D56` (249th Lean file, **2,388 verified declarations!**) — Burgers characteristic blowup `t* = -1/m` vs `m ≥ 0` smoothness, exact Rankine–Hugoniot speed `iff`, Lax entropy `iff uR < uL` (any strictly convex `C¹` flux),… |
| **`O-20`** | `O` | Multi-D Self-Concordant Newton & Analytic Center (`O48` Closed!), Bregman OMD / Exponentiated Gradient (`O56 × D40`), Chambolle–Pock PDHG (`O-12` Closed!), & Birkhoff Assignment Integrality (`O56 × M53`) — **250th Lean File!** | 🟡 PROTOTYPE | `O56` (250th Lean file milestone, **2,393 verified declarations!** — completes Tier-20 quartet `{M-20, A-20, D-20, O-20}`!) — multi-D matrix-Hessian Dikin Loewner sandwich `(1-r)² H(x) ⪯ H(x+v) ⪯ (1-r)⁻² H(x)` (all `w`), zero-spectral 3-line difference bound, damped-Newton decrease `≤ -ω(λ) ≤ -λ²/(2(1+λ))` (reusing `O48`), full-Newton quadratic contraction `λ⁺ ≤ (λ/(1-λ))²` (`< λ` for `0 < λ < (3-√5)/2`), polyhedral log-barrier multilinear SC `|D³| ≤ 2 ‖v‖_H ‖w‖_H²`, SPD Hessian & strict analytic-center uniqueness; arbitrary-`E` Bregman 3-point identity, Pythagorean projection, universal `μ`-SC OMD regret & `O(1/√T)` batch mirror descent, & **`O56 × D40`** simplex Exponentiated Gradient `G_∞ √(2 T log d)` strictly beating `L₂`-OGD `G_∞ √(2 d T)` (all `d ≥ 2`, via `D40.finite_pinsker`); closing `O-12`'s explicit gap: arbitrary `(E, F)` Chambolle–Pock PDHG metric coercivity (`τ σ L² < 1`) vs failure (`τ σ L² > 1`), exact `θ = 1` telescoping & ergodic `O(1/T)` Lagrangian gap, & linear convergence under `(μ_g, μ_{f*})` SC (`1 + τ μ_g`, `1 + σ μ_f`); **`O56 × M53`** Monge–Kantorovich weak duality & CS `iff`, zero-integrality-gap Birkhoff permutation attainment (reusing `M53.birkhoff_von_neumann`), & Hungarian dual update gain `δ(|S| - |T|)`; plus 4 witnesses. Gap: full matrix-Hessian IFT analytic-center existence, continuous-time mirror-flow ODE limits, and full augmenting-path termination loop for the Hungarian algorithm. |
| **`M-21`** | `M` | MacWilliams Coding Duality (`M-16` Closed!), Alon Combinatorial Nullstellensatz / Chevalley–Warning / Cauchy–Davenport (`M-17` Closed!), Le Cam / Poisson Stein / `stdGaussN` Laurent–Massart `χ²_d`, & Efron–Stein / Paley–Zygmund / Bhatia–Davis | 🟡 PROTOTYPE | `M56` (251st Lean file, **2,414 verified declarations!** — opens Tier-21!) — arbitrary binary linear codes `|C|·|C⊥|=2^n`, `(C⊥)⊥=C`, exact **MacWilliams identity** `W_{C⊥}(x,y)=(1/|C|)W_C(x+y,x-y)`, self-dual invariance & **`M51.HasMinDist`** parity-check iff; **Alon (1999) Combinatorial Nullstellensatz** (any field `K`, `deg f ≤ ∑ t_i`), **Chevalley–Warning** (any finite field `F`, + second-zero corollary), & **Cauchy–Davenport** `min p (|A|+|B|-1) ≤ |A+B| `; **Poisson Stein** iff, **Le Cam** `TV(∑Ber(p_i), Poi(λ)) ≤ ∑ p_i²` (all `n`, `p_i∈[0,1]`), & true `MeasureTheory` `d`-D Gaussian `stdGaussN d` **Laurent–Massart `χ²_d` sub-gamma CGF & `e^{-x}` tails** (`1 ≤ d` lower-t… |
| **`A-21`** | `A` | Tustin SSM / Lyapunov / `H₂` / Hankel (`A57 × A54`), Lovász `ϑ` & Exact `Θ(C₅) = √5` (`A57 × A47`), Tropp OMP `ERC` & Khatri–Rao / Kruskal `R = 2` (`A57 × A44`), & `fwht` / Cooley–Tukey FFT (`A57 × A49`) | 🟡 PROTOTYPE | `A57` (252nd Lean file, **2,418 verified declarations!** — opens Tier-21 pillar `A`!) — scalar/matrix bilinear Tustin transform (`Re(s) < 0 ↔ ‖z‖ < 1`, continuous↔discrete Lyapunov `iff`), 2nd-order Jury/Schur–Cohn `iff`, discrete Lyapunov series/uniqueness/PSD/`H₂` Parseval norm (reusing `A54.ctrlGramian`), Hankel similarity invariance & 1D balanced truncation `≤ 2 σ_H`; finite-graph Lovász sandwich `α(G) ≤ ϑ(u, c) ≤ χ̄(G)`, strong-product submultiplicativity, Lovász–Hoffman spectral bound (`0 ≤ d`, reusing `A47`), and exact **Shannon capacity `Θ(C₅) = √5`** (`α(C₅) = 2, α(C₅ ⊠ C₅) = 5, α(C₅^⊠(2k)) = 5^k, IsGreatest`); Tropp (2004) OMP `ERC < 1` strict step-wise selection, coherence bridge `(2|S| - 1) μ < 1 → IsUnit(det G_S) ∧ ERC < 1` (reusing `A44.gramEntry`, closing `A44` greedy gap!), Khatri–Rao Kruskal rank `min R (k_A + k_B - 1) ≤ kRank(A ⊙ B)` & exact `R = 2` CP-tensor uniqueness over ANY field `K`; Sylves… |
| **`D-21`** | `D` | Barbalat/LaSalle/Chetaev & Global Damped Pendulum, OU Fokker–Planck Hermite/Mehler, Jackson Product-Form & Ehrenfest (`D57 × D45`), & Euler–Lagrange/Noether/Kepler + Roughgarden–Tardos `4/3` PoA (`D57 × D51`) | 🟡 PROTOTYPE | `D57` (253rd Lean file, **2,422 verified declarations!** — opens Tier-21 pillar `D`!) — Barbalat's lemma + bounded-deriv corollary, LaSalle Invariance Principle in any `MetricSpace E` (`∀ y ∈ K, φ 0 y = y` semiflow ident… |

---

## Module Catalog (3-Shelf Organization — Boilerplate Collapsed)

### 🎯 Shelf 1 — Core ML Theory Spine & Flagship Research Theorems

#### Pillar 1 (`C`) — Core Sub-Riemannian Base (6 core modules)
- **`C01`** (8 thms): C01: Matrix Factorization `Φ(W₁, W₂) = W₂ W₁` — Balance Conservation & Imbalance Invariance
- **`C02`** (20 thms): C02: Matrix Factorization `Φ(W₁, W₂) = W₂ W₁` — Exact Lyapunov Holonomy Equation
- **`C03`** (10 thms): C03: RMSNorm / 0-Homogeneous Radial Vertical Fiber Identity
- **`C04`** (12 thms): C04: Proposition 1 — Function-Space Closure / Riemannian Submersion
- **`C05`** (13 thms): C05: Proposition 2 — Horizontal Curvature & Infinitesimal Holonomy Shift
- **`C06`** (8 thms): C06: Proposition 3 — Mirror Descent / Hessian Integrability Obstruction

#### Pillar 4 (`A`) — Nonlinear & Architecture Primitives (61 core modules)
- **`A01`** (15 thms): A01 (Pillar 4.1): Softmax Information Geometry & Attention Coupling
- **`A02`** (8 thms): A02 (Pillar 4.2): Multi-Neuron Nonlinear Competition & Feature Specialization (`m ≥ 2`)
- **`A03`** (10 thms): A03 (Pillar 4.3): Deep Residual Chains (ResNet Propagation & Branch-Scaling Geometry)
- **`A04`** (6 thms): A04 (Pillar 4.4): Softmax Cross-Entropy Loss Geometry, Sharp Smoothness & Implicit Margin Bias
- **`A05`** (5 thms): A05 (Pillar 4.5): Rotary Position Embedding (RoPE) Geometry, QK-Norm Lock & Conformal Symmetry Breaking
- **`A06`** (16 thms): A06 (`A03 × D03 × A02` | Upgrades `A-3` & `D-2`): Pre-Norm vs. Post-Norm Deep Residual Propagation & Attention…
- **`A07`** (11 thms): A07 (Pillar 4 | Fills `A-5` Causal/Multi-Head/MoE/SSM Duality + Upgrades `A-4` SwiGLU): — Gated MLPs, Causal A…
- **`A08`** (7 thms): A08 (`A01 × A03 × A07 × C03` | Deepens `A-1`, `A-3`, `A-5`): — Online Softmax (`FlashAttention`) Tiling Associ…
- **`A09`** (10 thms): A09 (`A03 × A05 × A07 × A08` | Deepens `A-2`, `A-3`, `A-5`): — Grouped-Query Attention (`GQA`) Rank/KV-Cache B…
- **`A10`** (4 thms): A10 (`A03 × A06 × C01 × M01` | Deepens `A-3`, `A-4`, `A-5`): — `LoRA` Low-Rank Adapter Geometry, `rsLoRA` (`α/…
- **`A11`** (6 thms): A11 (`A01 × A04 × A07 × M11` | Deepens `A-1`, `A-4`, `A-5`): — Gemma-2 Logit Soft-Capping Geometry, `μP` `1/d_…
- **`A12`** (5 thms): A12 (`A01 × A04 × A05 × A07 × A09 × M12` | Deepens `A-2`, `A-5`, `M-4`): — `ALiBi` Exponential Decay, Weight-T…
- **`A13`** (4 thms): A13 (`A03 × A05 × A09 × A12` | Deepens `A-2`, `A-3`, `A-5`): — DeepSeek `MLA` Absorption & KV Compression, `NT…
- **`A14`** (4 thms): A14 (`A01 × A03 × A06 × A09 × A13` | Deepens `A-1`, `A-3`, `A-4`, `A-5`): — Sliding-Window Attention (`SWA`) K…
- **`A15`** (4 thms): A15 (`A02 × A03 × A06 × A07 × A11 × A14 × M12` | Deepens `A-3`, `A-4`, `A-5`): — Mixture-of-Depths FLOP Ratio,…
- **`A16`** (5 thms): A16 (`A01 × A03 × A07 × A08 × A14 × D03` | Deepens `A-1`, `A-3`, `A-4`, `A-5`): — Normed-Space Attention Dobru…
- **`A17`** (4 thms): A17 (`A01 × A03 × A05 × A11 × A13 × A15 × A16` | Deepens `A-1`, `A-2`, `A-3`, `A-5` — **100th Lean File!**): —…
- **`A18`** (4 thms): A18 (`A03 × A09 × A13 × A14 × A15 × A16 × M16` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5`): — Hilbert Unit-Sp…
- **`A19`** (4 thms): A19 (`A03 × A05 × A10 × A15 × A17 × A18 × O19` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5`): — `LayerNorm` Mea…
- **`A20`** (4 thms): A20 (`A01 × A03 × A05 × A10 × A15 × A17 × A18 × A19` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **20th `A` …
- **`A21`** (4 thms): A21 (`A03 × A05 × A09 × A10 × A15 × A17 × A18 × A19 × A20 × O21` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5`):…
- **`A22`** (4 thms): A22 (`A01 × A04 × A06 × A17 × A18 × A19 × A20 × A21 × M22` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **120…
- **`A23`** (4 thms): A23 (`A01 × A04 × A15 × A18 × A19 × A21 × A22 × M22 × M23` | Deepens `A-1`, `A-3`, `A-4`, `A-5` — opens Round …
- **`A24`** (5 thms): A36 (`A-7` | Level-2 Frontier: Generative Flow Matching & Rectified Flow Geometry): — Conditional Flow Matchin…
- **`A25`** (4 thms): A37 (`A-6` | Level-2 Frontier): Permutation-Invariant Attention vs. Recurrent State-Tracking Separation
- **`A26`** (6 thms): A38 (`A-8` | Level-2 Frontier: Equivariant, Geometric, Graph & Multimodal Architectures): — DeepSets `S_n` Equ…
- **`A27`** (5 thms): A39 (`A-9` | Level-2 Frontier: Test-Time Compute, Looped / Universal Transformers & Adaptive Depth): — DEQ Fix…
- **`A28`** (4 thms): A40 (`A-7` | Level-2 Deepening toward `SOLID`: Generative Models & Continuous-Time Flows): — Exact Tweedie For…
- **`A29`** (4 thms): A41 (`A-8` | Level-2 Deepening toward `SOLID`: Equivariant, Geometric, Graph & Multimodal Architectures): — `S…
- **`A30`** (4 thms): A42 (`A-6` | Level-2 Deepening): Dyck-1 / `a^n b^n` vs. Finite-State Automata, Associative Recall & `IP₂` Lind…
- **`A31`** (4 thms): A43 (`A-9` | Level-2 Deepening): Contractive DEQ Parameter Sensitivity, — Anchored vs. Collapsing Looped Atten…
- **`A32`** (4 thms): A44 (`A-10` | New Level-2 Frontier: Mechanistic Interpretability, Superposition & Concept Erasure): — Welch Bo…
- **`A33`** (4 thms): A45 (`A-11` | New Level-2 Frontier: Approximation Theory, Barron Spaces & Depth-Rate Separations): — Maurey–Ba…
- **`A34`** (6 thms): A46 (`A-12` | NEW Level-2 Frontier: Modern Hopfield Networks, Dense Associative Memory & Attention Equivalence…
- **`A35`** (10 thms): A35 (P0 Flagship #1, Stage 1): Training-Order Variance from Vertical Holonomy
- **`A36`** (12 thms): A36 (`A-3` | `A03 × A06 × E05 × E08`): — Trained Deep Residual Stack Signal & Gradient Conditioning Along Grad…
- **`A37`** (14 thms): A37 (`A-5` | `A07 × E08`): — Non-Commuting Selective-SSM (Mamba/DeltaNet) Stability & Learned Softmax MoE Rout…
- **`A38`** (8 thms): A38 (`A-4` | `A11 × M31`): — SwiGLU Exact Gate–Value Balance, SiLU Euler Asymmetry & Multi-Feature Specializat…
- **`A39`** (17 thms): A39 (`A-3` | `A06 × A36 × O40`): — Real `RMSNorm_ε` Pre-Norm vs. Post-Norm Gradient-Vanishing Dichotomy & Curs…
- **`A40`** (12 thms): A40 (`A-5` | `A07 × A37`): — Coupled Task + Load-Balancing MoE Joint Training Trajectories, — Exact `λ_crit` P…
- **`A41`** (10 thms): A41 (`A-3` | `A39 × M31`): — Trained Zero-Bias `tanh` + Real `RMSNorm_ε` Pre-Norm vs. Post-Norm Finite-Step GD…
- **`A42`** (16 thms): A42 (`A-5` | `A07 × A40`): Multi-Token Input-Dependent Soft-Mixture MoE — & Data-Dependent Selective-SSM (Mamb…
- **`A43`** (13 thms): A43 (`A-3` | `A39 × A41`): — Multi-Token Self-Attention Transformer Pre-Norm vs. Post-Norm `RMSNorm_ε` Conditi…
- **`A44`** (13 thms): A44 (`A-3` | `A39 × A41 × A43`): — Exact Backpropagation PL, Multi-Step Joint `(B_t, W_t)` Pre-Norm Self-Atten…
- **`A45`** (6 thms): A45 (`A-ATTN-TRUE-PL` | `A43 × A39 × C04 × O07 × O45`): — Aggregate Token-Frame Conditioning & Finite-Step Asy…
- **`A46`** (6 thms): A46 (`A-3` | `A39 × A41 × A43 × A44`): — Arbitrary-Dimension Large-Logit Post-Norm Self-Attention Contraction,…
- **`A47`** (14 thms): A47 (`A-5` | `C01 × A07 × A42`): — Coupled Multi-Channel Matrix Selective-SSM `(α, W_B, W_C)` & Sparse Top-1 M…
- **`A48`** (23 thms): A48 (`A-4` | `A38 × D-1 × O-2`): — Unpaired SwiGLU Conditional Feature Selection, Norm-vs-Leakage Separation, …
- **`A49`** (7 thms): A49 (`A-4` | `A48`): — `SwiGLU` Conditional-Selection Sign-Asymmetry Dichotomy, — Phase-0 Escape from `s₀ = 0`…
- **`A50`** (6 thms): A50 (`A-5` | `A42 × A47`): — Unconditional `w₀ = 1` Selective-SSM Phase-0 Wiener Shrinkage Into the `Ω((8/5)^{…
- **`A51`** (9 thms): A51 (`A-5` | `A42 × A50`): — Jointly Evolving 4-Parameter Coupled Soft-Gate MoE `(r₀, β, w₀, w₁)`, — Global Di…
- **`A52`** (5 thms): A52 (`A-5` | `A51`): — Off-Manifold Asymmetric Coupled Soft-Gate MoE (`r₀ ∈ ℝ, w₀ + w₁ ≠ 0`): — Global Discret…
- **`A53`** (13 thms): A53 (`A-4` | `A48 × A49 × O52 × O55`): — Discrete-GD `SwiGLU` Exact `balG` Isomorphism, Exact `1 / η` Edge-of-…
- **`A54`** (13 thms): A54 (`A-4` | `A48 × A49 × A53 × O58`): — `SwiGLU` `η silu(s) = 2` Full 3-Branch Horseshoe & Sub-Escape Period-…
- **`A55`** (7 thms): A55 (`A-4` | `A48 × A49 × A53 × A54`): — Wrong-Sign `SwiGLU` Universal `1/8` Barrier, All-`η` Discrete `s = 0`…
- **`A56`** (9 thms): A56 (`A-4` | `A48 × A53 × A54 × A55`): — Coupled 2D `SwiGLU` Period-2 Vieta Gate-Drift Reversal, Off-Diagonal …
- **`A57`** (7 thms): A57 (`A-4` | `A53 × A54 × A55 × A56`): — Unconditional Coupled 2D `SwiGLU` Ridge-Tube Invariance & Finite-Time…
- **`A58`** (7 thms): A58 (`A-4` | `A48 × A49 × A53 × A56 × A57`): — End-to-End Unconditional Coupled 2D `SwiGLU` Phase-0 (`s₀ = 0`)…
- **`A59`** (3 thms): A59 (`A-4` | `A48 × A53 × A56 × A58`): — True 2D `SwiGLU` `Θ(1 / s³)` Sub-`1` EoS Ceiling & Strictly Attractin…
- **`A60`** (12 thms): A60 (`A-5` | General `E`-Expert Upgrade of `A50`): — Optimal-Transport Dual Potential for Arbitrary Top-1 MoE …
- **`A61`** (12 thms): A61 (`A-5` | General Top-`k` & Sign-Update Upgrade of `A60`): — Sharp `0 < γ < β` Global Convergence of Sign-U…

#### Pillar 3 (`O`) — Optimizers & Stochastic Dynamics (69 core modules)
- **`O01`** (9 thms): O01 (Pillar 3.1): Heavy-Ball Momentum & Stateful EMA AdamW Equilibrium Dynamics
- **`O02`** (7 thms): O02 (Pillar 3.2): Non-Euclidean Steepest-Descent Sub-Riemannian Geometry (Muon / Finsler Base)
- **`O03`** (5 thms): O03 (Pillar 3.3): Large-Step Stability & Edge of Stability (EoS) Self-Stabilization Boundary
- **`O04`** (11 thms): O04 (Pillar 3.4): Newton-Schulz Polynomial Polar Orthogonalization (Real-World Muon Geometry)
- **`O05`** (6 thms): O05 (Pillar 3 | Fills `O-3` High-D Adaptive Preconditioning + `O-4` Critical Batch Size): — Block-Heterogeneou…
- **`O06`** (6 thms): O06 (Cross-Pillar `O01 × O03 × D04 × M03` | Upgrades `O-2` & `D-5`): — Heavy-Ball Momentum Edge of Stability (…
- **`O07`** (7 thms): O07 (`O × M01` | Upgrades `O-1 → ✅`): Modular-Norm Steepest Descent & Heterogeneous Layerwise Duality
- **`O08`** (13 thms): O08 (`O01 × E04 × E07 × D04` | Upgrades `O-5 → ✅`): Discrete-Time Coupled `AdamW` + RMSNorm Effective Learning…
- **`O09`** (6 thms): O09 (`O03 × O06 × O08 × D04` | Deepens `O-2`, `O-5`): — Smooth Cosine LR Schedule Laws & Nonlinear Coupled EoS…
- **`O10`** (7 thms): O10 (`O01 × O05 × O08 × O06` | Deepens `O-2`, `O-3`, `O-5`): — Exact `Adam` Bias-Correction Factor, Coupled-`L…
- **`O11`** (5 thms): O11 (`O01 × O02 × O06 × O10` | Deepens `O-1`, `O-2`, `O-4`): — `Lion` Sign-Momentum Absorbing Box, `Nesterov` …
- **`O12`** (4 thms): O12 (`O01 × O02 × O05 × O11` | Deepens `O-1`, `O-3`, `O-4`): — `Adafactor` Factored Preconditioner Exactness, …
- **`O13`** (4 thms): O13 (`O02 × O03 × O04 × O05 × O12` | Deepens `O-1`, `O-2`, `O-3`, `O-4`): — Shampoo Rank-1 Polar Collapse, Lin…
- **`O14`** (4 thms): O14 (`O01 × O05 × O10 × O11 × D04 × D11` | Deepens `O-1`, `O-2`, `O-3`, `O-4`): — `Polyak–Ruppert` Optimal Var…
- **`O15`** (4 thms): O15 (`O02 × O03 × O05 × O11 × O12 × O14` | Deepens `O-1`, `O-2`, `O-3`, `O-5`): — `SignSGD` `ℓ_∞` Duality, `He…
- **`O16`** (5 thms): O16 (`O01 × O06 × O10 × O11 × D09` | Deepens `O-2`, `O-3`, `O-4`, `O-5`): — `LAMB` Layerwise Trust Ratio, `EMA…
- **`O17`** (4 thms): O17 (`O01 × O03 × O08 × O10 × O14 × O15 × O16` | Deepens `O-1`, `O-2`, `O-3`, `O-4`): — Hilbert-Space `L`-Smoo…
- **`O18`** (4 thms): O18 (`O01 × O04 × O05 × O12 × O15 × O16 × O17` | Deepens `O-1`, `O-2`, `O-3`, `O-5`): — Hilbert `Gradient Clip…
- **`O19`** (5 thms): O19 (`O01 × O04 × O15 × O16 × O17 × O18 × D16` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Hilbert Firm No…
- **`O20`** (4 thms): O20 (`O01 × O02 × O15 × O17 × O18 × O19 × D15 × D16` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Hilbert C…
- **`O21`** (4 thms): O21 (`O01 × O02 × O04 × O15 × O17 × O18 × O19 × O20 × A20` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Hil…
- **`O22`** (4 thms): O22 (`O01 × O02 × O15 × O17 × O18 × O19 × O20 × O21 × A21` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Hil…
- **`O23`** (4 thms): O23 (`O01 × O02 × O15 × O17 × O18 × O19 × O20 × O21 × O22 × A22 × M22` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `…
- **`O24`** (4 thms): O24 (`O02 × O04 × O15 × O20 × O23 × A23 × D21 × M23` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — `PPO` Cli…
- **`O25`** (5 thms): O37 (`O-8` | Level-2 Frontier: RL Policy-Gradient, Trust-Region Monotonic Improvement & Reward Hacking): — Exa…
- **`O26`** (4 thms): O38 (`O-7` | Level-2 Frontier): Fisher-Rao Natural Gradient Invariance, Gauss-Newton vs. Hessian PSD Gap & K-F…
- **`O27`** (7 thms): O39 (`O-6` | Level-2 Frontier: SDE / Fokker-Planck & Continuous-vs-Discrete Stochastic Dynamics): — Anisotropi…
- **`O28`** (6 thms): O40 (`O-9` | Level-2 Frontier: Non-Convex Saddle Escape, Perturbed GD & Distributed Optimization): — Strict-Sa…
- **`O29`** (4 thms): O41 (`O-8` | Level-2 Deepening toward `SOLID`: RL, Post-Training & Preference Optimization Geometry): — Off-Po…
- **`O30`** (4 thms): O42 (`O-7` | Level-2 Deepening toward `SOLID`: Second-Order, Natural Gradient, K-FAC & Spectral — Precondition…
- **`O31`** (4 thms): O43 (`O-6` | Level-2 Deepening): Euler–Maruyama OU Variance Bias, Double-Well Kramers/Metropolis — Detailed-Ba…
- **`O32`** (4 thms): O44 (`O-9` | Level-2 Deepening toward `✅ SOLID`): Hessian-Lipschitz Coupled Saddle Escape, — Heterogeneous Non…
- **`O33`** (4 thms): O45 (`O-10` | New Level-2 Frontier: Online Convex Optimization, FTRL & Universal Regret): — BTL/FTRL Master Le…
- **`O34`** (4 thms): O46 (`O-11` | NEW Level-2 Frontier: Acceleration, Composite FISTA & Black-Box Complexity Lower Bounds)
- **`O35`** (5 thms): O47 (`O-12` | NEW Level-2 Frontier: Monotone Operators, Splitting, ADMM & Primal–Dual Optimization)
- **`O36`** (4 thms): O48 (`O-13` | NEW Level-2 Frontier: Constrained Optimization, KKT, Self-Concordant Barriers & Frank–Wolfe)
- **`O37`** (16 thms): O37 (P0 Flagship #2, Stage 1): Anisotropic Label-Noise Fiber Drift & Holonomy Activation
- **`O38`** (6 thms): O38 (`O-3` | `O01 × O05 × E08`): — Non-Commuting Curvature Under Stateful Adaptive Preconditioning (`RMSProp` …
- **`O39`** (12 thms): O39 (`O-2` | `O03 × E08`): — High-Dimensional Edge of Stability: Rotating Eigenspaces, Re-Stabilization Island…
- **`O40`** (15 thms): O40 (`O-5` | `E04 × E07 × O08`): — Self-Consistent `ε > 0` RMSNorm Leakage, Weight-Decay Bifurcation & Coupled…
- **`O41`** (11 thms): O41 (`O-1` | `O02 × O07 × E08`): — Coupled Multi-Step `Muon` Trajectories: Spectral Stationarity, `O(m) × O(n)…
- **`O42`** (12 thms): O42 (`O-3` | `O01 × O05 × E08 × O38`): — Coupled Stateful `(x_t, m_t, v_t)` Adam Global Linear Convergence, — …
- **`O43`** (13 thms): O43 (`O-2` | `O03 × O39 × C01`): — General-Angle & Arbitrary-`d` Rotating-Eigenspace EoS Phase Diagrams — and …
- **`O44`** (9 thms): O44 (`O-1` | `O07 × E08 × O41`): — Momentum-`Muon` Non-Convex Stationarity, Non-Aligned `[A, R₀] ≠ 0` Global C…
- **`O45`** (21 thms): O45 (`O-1` | `O02 × O07 × O15 × O41 × E07`): — Asymmetric Preconditioned Polar Operators, Noise-Whitening Uniq…
- **`O46`** (16 thms): O46 (`O-5` | `O40 × O42 × E04`): — Exact `AdamW` Implicit Regularizer, Global Nonlinear Stateful `(w_t, m_t, v…
- **`O46`** (7 thms): O46 (`O46-R` | `O41 × O44 × O45 × E07` | Motivated by `P01`): — Wide Asymmetric Polar Descent: Nonconvex Coerc…
- **`O46`** (1 thms): O46-R Final Closure (`O46WidePolarMatrixAe.lean` | Reuses Immutable ID `O46`): — Unconditional General `m × n`…
- **`O46`** (2 thms): O46-R Final Closure (`O46WidePolarMatrixAeConv.lean` | Reuses Immutable ID `O46`): — Non-Principal Saddle Excl…
- **`O46`** (3 thms): O46-R Closure (`O46WidePolarOneByNAe.lean` | Reuses Immutable ID `O46`): — Unconditional Lebesgue-a.e. Top-Mod…
- **`O47`** (11 thms): O47 (`O-1` | `O02 × O05 × O15 × O41 × O44 × O45`): — Non-Aligned `(a, b)` Asymmetric Polar Dynamics, Hidden Ly…
- **`O48`** (8 thms): O48 (`C × O` | `C01 × C05 × E07 × O26 × O37 × O45`): — Gauge-Covariant Two-Sided Polar Balance Preservation on…
- **`O49`** (21 thms): O49 (`O-4` | `O05 × D04 × O37`): — Non-Quadratic Critical Batch Size Under Trajectory-Dependent Sampling — (Wi…
- **`O50`** (6 thms): O50 (`O-4` | `O49 × D04 × O37`): — Stateful Random-Reshuffling (RR) Epochs: Exact Permutation-Prefix Variance,…
- **`O51`** (21 thms): O51 (`O-1` | `O04 × O07 × E08 × O44 × O45 × O47`): — Finite-Iteration Newton–Schulz Non-Commuting Asymmetric M…
- **`O52`** (12 thms): O52 (`O-2` | `O03 × O39 × O43`): — General Non-Cyclic `O(d)` Rotating-Eigenspace EoS Bounds, — Unconditional `…
- **`O53`** (8 thms): O53 (`O-3` | `O42 × O38`): — `ε = 0` SignGD Non-Commuting Absorbing Ball & Period-2 Cycle, — Reddi–Kale–Kumar …
- **`O54`** (5 thms): O54 (`O-2` | `O43 × O52`): — Full `2d`-Dimensional Nonlinear Period-2 Local Attraction Basin (`1 < η z < √5 - …
- **`O55`** (8 thms): O55 (`O-2` | `O52 × O54`): — Complete Subcritical & Critical Balanced Self-Stabilization (`0 < η z ≤ 1`, `η S₀…
- **`O56`** (13 thms): O56 (`O-4` | `O49 × O50`): — Optimal Importance Sampling & Non-Convex `μ`-PL `SVRG` Global Linear Convergence …
- **`O57`** (11 thms): O57 (`O-2` | `O52 × O54 × O55`): — Unbalanced Bilinear EoS Sharp Phase Diagram: — Universal `S_∞ ≤ 2 / η` Ceil…
- **`O58`** (18 thms): O58 (`O-2` | `O52 × O54 × O55 × O57`): — Bilinear EoS Global Escape Threshold (`η z = 2`), Full 3-Branch Horse…
- **`O59`** (10 thms): O59 (`O-4` | `O56 × O49`): — Optimal Importance-Sampling `PAGE` (`O(n + √n L̄ / ε)` Non-Convex Stationary & — …
- **`O60`** (5 thms): O60 (`O-3` | `O53` upgrade): — Non-Delayed Bias-Corrected Stochastic `AMSGrad` Global Non-Convex Convergence, …
- **`O61`** (11 thms): O61 (`O-1` | `O44 × O51` upgrade): — Stochastic & Deterministic Momentum Finite-`NS_k` Non-Convex `Muon` Conve…
- **`O62`** (8 thms): O62 (`O-5` × `O-3` | `O46 × O60`): — Kingma–Ba Bias-Corrected Stateful `AdamW`: Zero-Init-Bias Global Converge…
- **`O63`** (6 thms): O63 (`O-5` × `O-3` | `O46 × O62`): — Last-Iterate Linear Convergence of Kingma–Ba Bias-Corrected Stateful `Ada…
- **`O64`** (6 thms): O64 (`O-5` × `O-3` | `O61 × O62 × O63`): — Stochastic Kingma–Ba Bias-Corrected `AdamW`: Unconditional `β₁ = β₂…
- **`O65`** (8 thms): O65 (`O-5` × `O-3` | `O62 × O63 × O64`): — Unequal-`(β₁, β₂)` Stochastic Kingma–Ba Bias-Corrected `AdamW`: — E…

#### Pillar 5 (`D`) — Long-Time Dynamics & Generalization (62 core modules)
- **`D01`** (8 thms): D01: Long-Time Dynamics — Saddle Escape Timescales & Zero-Loss Fiber Drift (Grokking)
- **`D02`** (5 thms): D02 (Pillar 5.2): Global Lazy-vs-Rich Phase Transition & Uniform NTK Trajectory Bounds
- **`D03`** (6 thms): D03 (Pillar 5.3): Spherical Feature Alignment (Rayleigh-Oja) & Attention Rank Collapse
- **`D04`** (5 thms): D04 (Pillar 5.4): Long-Time Learning-Rate Schedules, PL Convergence & WSD Noise Floor
- **`D05`** (9 thms): D05 (`D × M04` | Fills `D-4` Generalization + Upgrades `M-4` Scaling Laws): — Minimum-Norm Interpolation, Beni…
- **`D06`** (4 thms): D06 (`D01 × D02` | Upgrades `D-1 → ✅`): Multi-Mode Staircase Learning, Sequential Plateaus & Multi-Mode Rich-v…
- **`D07`** (4 thms): D07 (`D01 × D02 × D05 × O08` | Deepens `D-1`, `D-4`, `D-5`): — Multi-Mode Uniform-in-Time NTK Trajectory Error…
- **`D08`** (5 thms): D08 (`D01 × D04 × M04 × D05` | Deepens `D-1`, `D-3`, `D-5`): — Multi-Mode Depth-`L` Power-Law Staircase Hierar…
- **`D09`** (6 thms): D09 (`D04 × D05 × O01 × M04` | Deepens `D-3`, `D-4`, `D-5`): — `SWA` vs. `EMA` Variance-Reduction Crossover & …
- **`D10`** (4 thms): D10 (`D04 × D09 × O03 × O06` | Deepens `D-1`, `D-3`, `D-5`): — Discrete Ornstein–Uhlenbeck (`OU`) Fluctuation–…
- **`D11`** (4 thms): D11 (`D03 × D04 × D09 × O12` | Deepens `D-2`, `D-3`, `D-5`): — Neural Collapse Simplex `ETF`, Cosine Schedule …
- **`D12`** (4 thms): D12 (`D01 × D05 × A04 × M02` | Deepens `D-1`, `D-4`, `D-5`): — Catastrophic Forgetting Exact Law, `EWC` Fisher…
- **`D13`** (4 thms): D13 (`D01 × D04 × A01 × A04 × M13` | Deepens `D-2`, `D-3`, `D-4`): — `DPO` Optimal Gibbs Policy & `Z`-Cancella…
- **`D14`** (4 thms): D14 (`D01 × D04 × D06 × D11 × O14` | Deepens `D-1`, `D-3`, `D-4`, `D-5`): — Linear Cooldown Variance Law, Spec…
- **`D15`** (5 thms): D15 (`D04 × D13 × A01 × A04 × M14 × M15` | Deepens `D-2`, `D-3`, `D-4`): — Discrete KL Data Processing Inequal…
- **`D16`** (3 thms): D16 (`D04 × D13 × D15 × A01 × O17` | Deepens `D-1`, `D-3`, `D-4`, `D-5`): — Hilbert Strong-Convexity ⇒ `PL` Li…
- **`D17`** (4 thms): D17 (`D04 × D05 × D13 × D15 × A04 × O18` | Deepens `D-1`, `D-3`, `D-4`, `D-5`): — Strictly Proper Cross-Entrop…
- **`D18`** (3 thms): D18 (`D01 × D04 × D15 × D16 × D17 × O19 × M16 × M17` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — Strictly …
- **`D19`** (4 thms): D19 (`D15 × D16 × D17 × D18 × M16 × M17 × M18` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — Joint Convexity…
- **`D20`** (4 thms): D20 (`D15 × D16 × D17 × D18 × D19 × M17 × M20 × O21` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **20th `D` …
- **`D21`** (4 thms): D21 (`D15 × D18 × D19 × D20 × O20 × O21 × O22 × M20` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — `KL` Mirr…
- **`D22`** (4 thms): D22 (`D15 × D18 × D20 × D21 × O20 × O22 × O23 × A22 × M22` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — Per…
- **`D23`** (4 thms): D23 (`D13 × D15 × D21 × D22 × A23 × O24 × M22 × M23` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — Exact Dis…
- **`D24`** (5 thms): D36 (`D-8` | Level-2 Frontier: Self-Supervised / Contrastive Learning & BYOL Anti-Collapse): — Hyperspherical …
- **`D25`** (8 thms): D37 (`D-9` | Level-2 Frontier: Multi-Agent, Self-Play & Game-Theoretic Training Dynamics): — Bilinear Min-Max …
- **`D26`** (5 thms): D38 (`D-6` | Level-2 Frontier: True Multi-Step Nonlinear Feature Learning & Circuit Formation): — 2-Layer Quad…
- **`D27`** (5 thms): D39 (`D-7` | Level-2 Frontier: Distribution Shift, OOD Generalization, Calibration & Spurious Shortcuts): — Sp…
- **`D28`** (6 thms): D40 (`D-9` | Level-2 Deepening toward `SOLID`: Multi-Agent & Game-Theoretic Training Dynamics): — Exact Potent…
- **`D29`** (4 thms): D41 (`D-8` | Level-2 Deepening toward `SOLID`: Self-Supervised, Contrastive & Predictive — Representation Dyna…
- **`D30`** (4 thms): D42 (`D-6` | Level-2 Deepening): Exact Infinite-Width ReLU `TV¹` Representer Theorem, Homogeneous ReLU Noether…
- **`D31`** (4 thms): D43 (`D-7` | Level-2 Deepening toward `✅ SOLID`): Nonlinear Logistic Spurious-Shortcut — Equilibrium & Dynamic…
- **`D32`** (4 thms): D44 (`D-10` | New Level-2 Frontier: Deep Signal Propagation, Edge of Chaos & Dynamical Isometry): — Edge-of-Ch…
- **`D33`** (4 thms): D45 (`D-11` | New Level-2 Frontier: Reversible Markov Mixing, Cheeger's Inequality & Cutoff Phenomena): — Diri…
- **`D34`** (4 thms): D46 (`D-12` | NEW Level-2 Frontier: Statistical-Physics Phase Transitions, Curie–Weiss Mean-Field Ising, Landa…
- **`D35`** (19 thms): D35 (P1 Flagship #3, Stage 1): Initial Tangent-Space XOR Hardness & Gated-Tanh Signal Alignment
- **`D36`** (12 thms): D36 (`D-5`, `D-4` | `D01 × D30 × E04`): — End-to-End Two-Stage Dynamical Grokking Transition Under Full-Batch …
- **`D37`** (17 thms): D37 (`D-2` | `D03 × A06`): — Coupled Multi-Layer Attention + Residual MLP Token Rank Dynamics, Softmax Cubic C…
- **`D38`** (12 thms): D38 (`D-1` | `D01 × D08 × M31`): — Coupled Hierarchical Staircase Learning on `Bool^d` vs. Pure Leap-`K` Parit…
- **`D39`** (24 thms): D39 (`D-4` | `D05 × D09 × M16` | High-Dimensional Isotropic Ridge & Ridgeless Double Descent)
- **`D40`** (11 thms): D40 (`D-1` | `D38`): — General-`K` Coupled Hierarchical Staircase Geometry: — Unique Critical Point on `[0, ∞)…
- **`D41`** (9 thms): D41 (`D-1` | `D38 × D40`): — Exact General-`K` Staircase Balance Identity & End-to-End `K = 3` — Simultaneous …
- **`D42`** (13 thms): D42 (`D-4` | `D39 × M16 × D09`): — Anisotropic `Σ ≠ I_p` High-Dimensional Ridge & Ridgeless Double Descent — v…
- **`D43`** (10 thms): D43 (`D-5` | `D36 × M34`): — Coupled Softmax-Attention vs. Lookup-Memorizer Grokking Transition & — Universal …
- **`D43`** (6 thms): D43 (`D43-R` | `O15 × O41 × O45 × O39` | Motivated by `P01`): — Sharp Two-Sided Operator-Norm Amplification Un…
- **`D44`** (7 thms): D44 (`D × O` | `O15 × E07 × O41 × O45 × M31`): — Anisotropic Shaped Weight Decay as Implicit Spectral Filterin…
- **`D45`** (4 thms): D45 Stage 1 (`D-5` | `D43`): — Finite-Step `λ > 0` Delayed-Plateau Memorization & Phase-3 Decay Tail — on the …
- **`D45`** (3 thms): D45 Stage 2 (`D-5` | `D43 × D45 Stage 1`): — Autonomous End-to-End 3-Phase Grokking Closure on the Full `(N + …
- **`D46`** (3 thms): D-ORDER-OBS (`D46`, Flagship Cross-Pillar Unification P0+): — Unprojected Epoch-Order Holonomy & Measurable He…
- **`D47`** (14 thms): D47 (`D-4` | `D42 × D39`): — General Anisotropic Signal-Prior Double Descent, Exact Optimal-Ridge Phase Separa…
- **`D48`** (11 thms): D48 (`D-4` | `D47 × M37` | Reuses `M56`): — Finite-Sample Gaussian Wishart Operator-Norm Concentration & — End…
- **`D49`** (6 thms): D49 (`D-4` | `D47 × D48`): — Random-Design Gaussian Label-Noise Cross-Term Concentration, — End-to-End Noisy R…
- **`D50`** (8 thms): D50 (`D-1` | `D38 × D40 × D41`): — Universal `K`-Independent Staircase Balance-PL Inequality, — All-`K` Front-…
- **`D51`** (11 thms): D51 (`D-4` | `D47 × D48 × D49`): — Finite-Sample Bartlett–Long–Lugosi–Tsigler (2020) `λ = 0` Benign Overfittin…
- **`D52`** (4 thms): D52 (`D-1` | `D38 × D40 × D41 × D50`): — All-`K` Exact Sequential-Unlocking Discrete GD, Sharp `w₀ ≤ (1 + √K)/…
- **`D53`** (6 thms): D53 (`D-1` | `D40 × D50 × D52`): — Truly Zero-Hypothesis All-`K` Nonnegativity, `K`-Independent Sublevel Expon…
- **`D54`** (9 thms): D54 (`D-4` | `D47 × D48 × D49 × D51`): — Full-Signal (`β₂ ≠ 0`) Finite-Sample BLT Benign Overfitting & — Match…
- **`D55`** (6 thms): D55 (`D-1` | `D40 × D41 × D50 × D52 × D53`): — All-`K` Zero-Hypothesis Global Staircase Gradient-Flow Converge…
- **`D56`** (7 thms): D56 (`D-1` | `D40 × D41 × D50 × D53 × D55`): — Unconditional All-`K` Staircase Global Forward-Time Picard–Lind…
- **`D57`** (14 thms): D57 (`D-1` | `D38 × D40 × D41 × D50 × D53 × D55 × D56`): — Exact Hessian/Mirror-Descent Bregman Entropy Lyapun…
- **`D58`** (11 thms): D58 (`D-1` | `D38 × D40 × D41 × D50 × D52 × D56 × D57`): — Unconditional All-`K`, All-`α > 0`, All-`w₀ ≥ 0` Di…
- **`D59`** (18 thms): D59 (`D-1` | `D38 × D41 × D50 × D58`): — Exact All-`K` Closed-Form `K`-Staircase Hessian Eigensystem (`H(1) = …
- **`D60`** (10 thms): D60 (`D-2` | `D03 × D37 × C01`): — Multi-Layer Full-Matrix `(W_Q, W_K, W_V, W_M)` Coupled Softmax-Attention + …

#### Macro Layer (`M`) — Macroscopic Effective Theory (57 core modules)
- **`M01`** (6 thms): M01 (Macroscopic Effective Theory 1): Finite-Width Intrinsic RMS-to-RMS Operator Geometry
- **`M02`** (4 thms): M02 (Macroscopic Effective Theory 2): Representation-Space / Gram-Matrix Order-Parameter Closure
- **`M03`** (3 thms): M03 (Macroscopic Effective Theory 3): Fast-Horizontal / Slow-Vertical Two-Timescale Fiber Dynamics
- **`M04`** (4 thms): M04 (Macroscopic Effective Theory 4): Structured Data Geometry — Neural Scaling Laws & Signal-vs-Noise Separat…
- **`M05`** (7 thms): M05 (`M02 × A02`): Nonlinear Representation-Space Closure Residual & Feature-Kernel Alignment
- **`M06`** (9 thms): M06 (Cross-Pillar `M × D` | Fills `M-5` In-Context Learning & Compositional Hierarchy): — Linear/Softmax Atten…
- **`M07`** (5 thms): M07 (`M03 × D01 × C01` | Upgrades `M-3 → ✅`): High-Dimensional Hilbert/Matrix Fast-Slow Singular Perturbation …
- **`M08`** (6 thms): M08 (`M04 × M06 × D05 × D04` | Deepens `M-4`, `M-5`): — Multi-Epoch Data Reuse Saturation Law & Meta-GD Learna…
- **`M09`** (5 thms): M09 (`M06 × M08 × D04 × D05` | Deepens `M-4`, `M-5`): — Finite-Context `Θ(1/n)` In-Context Learning Scaling La…
- **`M10`** (5 thms): M10 (`M04 × M08 × M09 × A07` | Deepens `M-4`, `M-5`): — Fixed-FLOP `(N(R), R)` Multi-Epoch Chinchilla Frontier…
- **`M11`** (5 thms): M11 (`M01 × M02 × M05 × A10` | Deepens `M-1`, `M-2`, `M-3`): — `μP` vs. `NTK` vs. `SP` `abc`-Parametrization L…
- **`M12`** (3 thms): M12 (`M04 × M10 × A07` | Deepens `M-4`, `A-5`): — Asymmetric Chinchilla `IsoFLOP` Power Laws & Sparse `MoE` Ac…
- **`M13`** (4 thms): M13 (`M04 × M12 × A01 × A04 × A12` | Deepens `M-4`, `M-5`, `A-1`): — Inference-Aware Overtraining Scaling (Lla…
- **`M14`** (4 thms): M14 (`M04 × M13 × A01 × A04 × D13` | Deepens `M-4`, `M-5`, `A-1`, `D-4`): — `GRPO` Group-Relative Advantage In…
- **`M15`** (4 thms): M24 (`M13 × M16 × M22 × M23 × D23 × O24 × A23` | Deepens `M-1`, `M-4`, `M-5` — closes Round 15): — Finite-Clas…
- **`M16`** (6 thms): M36 (`M-6` | Level-2 Frontier: Random Matrix Theory & Spiked Spectral Phase Transition): — Rank-1 Spiked Pertu…
- **`M17`** (4 thms): M37 (`M-7` | Level-2 Frontier: Information Theory, Bottleneck & Rate-Distortion): — Gaussian Rate-Distortion R…
- **`M18`** (5 thms): M38 (`M-8` | Level-2 Frontier: Mean-Field / Wasserstein Gradient Flow & Feature-Learning Bridges): — Entropic …
- **`M19`** (5 thms): M39 (`M-9` | Level-2 Frontier: Test-Time Scaling, Reasoning Search & Generative Sample-Quality Laws): — Best-o…
- **`M20`** (11 thms): M40 (`M-6` | Level-2 Deepening toward `SOLID`: Random Matrix Theory & Free Probability Macro-Laws): — Wigner S…
- **`M21`** (6 thms): M41 (`M-7` | Level-2 Deepening toward `SOLID`: Information Theory, Compression & Rate-Distortion): — Blahut–Ar…
- **`M22`** (4 thms): M42 (`M-8` | Level-2 Deepening toward `✅ SOLID`: Mean-Field / Wasserstein Gradient Flow): — Entropic Optimal T…
- **`M23`** (4 thms): M43 (`M-9` | Level-2 Deepening): Condorcet Majority Vote & Branching-Tree Phase Transition, — UCB1 / PUCT MCTS…
- **`M24`** (4 thms): M44 (`M-10` | New Level-2 Frontier: Algorithmic Statistical Learning Theory): — PAC-Bayes Donsker–Varadhan / G…
- **`M25`** (4 thms): M45 (`M-11` | New Level-2 Frontier: Differential Privacy, Rényi DP Composition & Algorithmic Stability): — Lap…
- **`M26`** (4 thms): M46 (`M-12` | NEW Level-2 Frontier: Causal Inference, Structural Equations, Instrumental Variables & Invariant…
- **`M27`** (4 thms): M47 (`M-13` | NEW Level-2 Frontier: Statistical Estimation, Minimax Lower Bounds & Shrinkage Dominance)
- **`M28`** (4 thms): M48 (`M-14` | NEW Level-2 Frontier: Martingales, Ville/E-Values & Sharp Concentration)
- **`M29`** (7 thms): M29 (`M-5` | `M06 × M08 × Support.RademacherMatrixConc`): — Finite-Sample Meta-GD Discovery of In-Context Line…
- **`M30`** (4 thms): M30 (`M-1` | `M01 × M02 × E08`): — Multi-Step Finite-Width `μP` Macroscopic Closure, Exact Width Transfer & No…
- **`M31`** (9 thms): M31 (`M-2` | `M05 × E08`): — Dynamic Nonlinear NFA / AGOP Closure Control, Mixed Active+Dead ReLU Extinction &…
- **`M32`** (14 thms): M32 (`M-4` | `M04`): — First-Principles Spectral Emergence & Systems-Overhead Distortion for Neural Scaling La…
- **`M33`** (10 thms): M33 (`M-1` | `M01 × M30` | Unconditional Nonlinear `NTK` Convergence & `μP` Coupling Limit)
- **`M34`** (23 thms): M34 (`M-5` | `M29 × M31 × Support.BooleanFourierHypercontractivityAndArrow × Support.ProductAzuma`): — Fresh-P…
- **`M35`** (15 thms): M35 (`M-1` | `M33 × M34`): Random-Init `λ_min(K(0))` & Output Concentration, — Unconditional High-Probability …
- **`M36`** (15 thms): M36 (`M-2` | `M05 × M31`): — Coercive Regularized-MSE Energy Bounds, ReLU Kink-Crossing Trajectories & Post-Cr…
- **`M37`** (13 thms): M37 (`M × A` | `M01 × A15 × A39 × O07` | Motivated by `P01`): — Data-Weighted Mahalanobis Modular Norm, Two-Si…
- **`M37`** (11 thms): M37-R Closure (`M37WidePolarGaussianLaw.lean` | Reuses Immutable ID `M37`): — Genuine Mathlib Gaussian Random-…
- **`M37`** (4 thms): M37 Full-Target Generalization (`M37WidePolarGeneralTarget.lean` | Reuses Immutable ID `M37`): — General `1 ≤ …
- **`M37`** (10 thms): M37 (`M37-R` | `M01 × O05 × O07 × O45` | Motivated by `P01`): — Rectangularity-Dependent Optimal Asymmetric Pr…
- **`M38`** (15 thms): M38 (`M-5` | `M29 × M34 × A44`): — Two-Layer Causal Induction Heads: Sharp 1-Layer Impossibility, Exact `S_d` …
- **`M39`** (4 thms): M39-R (`M-1` | `M39 × M37-R × O46` | Motivated by `P01`): — Unconditional General `(m, n)` Same-Batch Covarian…
- **`M39`** (14 thms): M39 (`M-SAMPLE-POLAR` | `M37 × O45 × O07 × D42` | Motivated by `P01`): — Same-Batch Covariance Estimation Brea…
- **`M40`** (14 thms): M40 (`M-5` | `M38 × C01`): — Multi-Lag Causal Induction Heads, Factored `(Q₂, K₂, W_O, W_V)` `C01` Balance & —…
- **`M41`** (6 thms): M41 (`M-1` | `D48 × M39-R`): — Random-Batch Gaussian Wishart Polar Shrinkage Concentration, — Unconditional Hi…
- **`M42`** (12 thms): M42 (`M-4` | `M32 × M04`): — `d`-Dimensional Periodic Sobolev/Matérn Scaling (`(2s - d)/(2α)` Curse of Dimensi…
- **`M43`** (4 thms): M43 (`M-4` | `M32 × M42`): — Exact Discrete 1D ReLU Neural-Net NTK `a = 4` Eigenvalue Law (`Θ(m^{-4})` via Cou…
- **`M44`** (10 thms): M44 (`M-5` | `M40 × C01 × A04 × O03`): — Dynamic Duplicate-Token Conflicting-Target Induction-Head GD: — Finit…
- **`M45`** (6 thms): M45 (`M-5` | `M44 × M40 × O03`): — Coupled 2-Variable `(a₁, a₂)` Asymmetric (`p ≠ r`) Distractor-Bearing Dupli…
- **`M46`** (12 thms): M46 (`M-5` | `M44 × M45 × C01 × E12 × O-2`): — Factored Conflicting-Target Induction-Head Dynamics (`C01` Hype…
- **`M47`** (4 thms): M47 (`M-5` | `M46 × C01 × O-2`): — Global Period-2 EoS Limit Cycle Existence for Factored Conflicting-Target I…
- **`M48`** (7 thms): M48 (`M-5` | `M46 × M47 × D-17 × C01`): — Factored Induction-Head Sub-Threshold Attraction `iff`, Full 2-Branc…
- **`M49`** (9 thms): M49 (`M-5` | `M46 × M47 × M48 × C01 × E12 × O-2`): — Exact 2D Unbalanced Factored Induction-Head Dynamics: 45°…
- **`M50`** (10 thms): M50 (`M-5` | `M46 × M49 × C01 × O-2`): — Unconditional Global 2D Self-Balancing Convergence (`0 < η ≤ 1 / π`),…
- **`M51`** (6 thms): M51 (`M-5` | `M46 × M49 × M50 × O-2`): — Sharp `η = √2 / π` Imbalance-Decay Boundary, General Period-`(k+1)` `…
- **`M52`** (7 thms): M52 (`M-5` | `M46 × M49 × M50 × M51 × O-2`): — Complete Global Convergence & Exact `p / r = √2` Off-Manifold C…
- **`M53`** (18 thms): M53 (`M-2` | `M05 × M31 × M36 × D48`): — Exact AGOP Dispersion Decomposition, Degree-`p` `1 : p` Neuron Balanc…

### 📚 Shelf 2 — Supporting Math & Systems Library (46 unnumbered Support + 25 sealed `E` modules)
- `TheoryLab/Support/` (46 unnumbered files: systems/serving accounting & classical math/CS utilities) + sealed linear matrix geometry `E01–E25` (25 files). Retained for `import` reuse (e.g., `BooleanFourierHypercontractivityAndArrow`, `SauerShelahGoldenThompsonAndBvN`); stripped of `A/O/D/M` numbers.

### 📦 Shelf 3 — Archived Boilerplate Stretch (`TheoryLab/Archive/`, 47 files — Collapsed)
- Rounds 16–27 repetitive Jacobian/Muon/PAC/exp/log wrapper stretch moved out of `NNSubRiemannian/` and stripped of active sequence numbers. Kept compiled for import compatibility only.


---

## Real-Paper Synthesis Atlas & General Theorem Pool (`PAPERS_ATLAS.md`)

# Real-Paper Synthesis Atlas (`theory-lean-lab`)

> Living map linking real ML papers into our verified `C / A / O / D / M` mathematical coordinate system — uncovering shared hidden mechanisms, exact obstructions, and cross-paper connections.
> **Mandatory Dual-Axis Evidence Policy** (`AGENTS.md`): every milestone carries BOTH:
> - **Mathematical completion**: `IDENTITY` | `CONDITIONAL` | `CONCRETE_INSTANCE` | `FULL_TARGET` | `REFUTED`
> - **Paper correspondence**: `EXACT_INSTANCE` | `CONDITIONAL_TRANSFER` | `COUNTEREXAMPLE` | `EMPIRICAL_HYPOTHESIS` | `ANALOGY`

## Audited Papers

| # | Paper | Core Mathematical Essence | Key Library Bridges | Honest Verified Scope (Post-R2 Audit) | Report |
| :---: | :--- | :--- | :--- | :--- | :---: |
| **P01** | **Toner** (*Improving Muon and AdamW with Input Geometry*, [arXiv:2612.47176v1](https://arxiv.org/abs/2612.47176v1)) | Idealized asymmetric right-preconditioned polar descent $D_{a,b} = \operatorname{polar}(M C^{-a}) C^{-b}$ + shaped WD $-\eta\lambda W R_b^2$. Practical Algorithm 1 adds online covariance EMA, Nesterov momentum, damping $\epsilon$, and Newton–Schulz normalization. | `O02`, `O07`, `O15`, `O38`, `O41`, `O44`, **`O45`**, **`M37`**, **`D43`**, **`O46`**, `E07` | **All three Post-R2 reopened obligations (`D43-R`, `O46-R`, `M37-R`) are now `FULL_TARGET`**: (1) [`FULL_TARGET` / `EXACT_INSTANCE`] weighted monotonicity, arbitrary-dim Frobenius monotonicity iff $H^{-1}R = \alpha I$, and sharp Kantorovich alignment + extremizer (`O45`); (2) [`FULL_TARGET` / `COUNTEREXAMPLE` to universal operator-ball invariance] shaped WD breaks operator-norm ($\sqrt{17}/4$) and Frobenius ($\sqrt{17/8}$) balls, with sharp non-commuting moving operator-norm amplification $\Theta(\sqrt{\Gamma\log(1+T/\Gamma)})$ for all $\Gamma \ge 1, \tau \in (0,1), T \ge 2$ with $\operatorname{tr}(R_t^2)=n$ (`O45`, `D43-R`, CI `52939340026`); (3) [`FULL_TARGET` / `EXACT_INSTANCE`] general `1 ≤ m < n` wide & `1 ≤ n ≤ m` tall/square `stdGaussMeasure` theorem with exact `IsRectPolar`, Kantorovich $f'(b)=0$, dominated-convergence $g'<0$ & `StrictAnti g`, strict overshooting $a^*>b$, unconditional fixed-step comparative statics, LR-opt batch-size no-go, and unique tall/square optimum $a=b$ (`M37WidePolarGeneralTarget`, CI `52992979698`); (4) [`FULL_TARGET` / `EXACT_INSTANCE`] general `0 < m ≤ n` Lebesgue-a.e. principal-subspace convergence, nonconvex even Lyapunov, sharp top-$m$ floor, and stationary classification (`O46WidePolarMatrixAeConv`, CI `52980652257`). | [P01_Toner_2612.47176.md](papers/P01_Toner_2612.47176.md) |

## General Theorem Pool (`B` Pool — Paper-Independent Theorems)

> **Admission Rule**: Only theorems that remain clean, general mathematical statements after erasing the motivating paper's name enter this pool. Statuses strictly follow the Dual-Axis Evidence Policy (no item is marked `FULL_TARGET` while missing existence, statistical expectation bridge, converse, or measure-zero obligations).

| ID | Target Pillar | General Mathematical Statement | Motivated By | Math Status |
| :---: | :---: | :--- | :---: | :---: |
| **B01** | `O` (`O45`) | **Asymmetric Polar Weighted Monotonicity, Arbitrary-Dim Frobenius Dichotomy & Sharp Kantorovich Alignment**: For commuting $H, R \succ 0$ ($T = H^{-1}R$): (i) universal positive alignment $\langle M, P R\rangle_F = \operatorname{tr}(T S) \ge 0$; (ii) weighted monotonicity $\langle M_1 - M_2, (D(M_1)-D(M_2))T^{-1}\rangle_F \ge 0$; (iii) Frobenius-monotone in ANY dimension $m, n \ge 1$ **iff $T = \alpha I$** (on support-polar relations and canonical rank-1 selections); (iv) sharp alignment sandwich $\frac{2\sqrt{\ell u}}{\ell+u}\|M R\|_* \le \langle M, D(M)\rangle_F \le \|M R\|_*$ with explicit rank-1 extremizer attaining equality. | `P01` | `FULL_TARGET` (support-polar relation; canonical compact-SVD function interface separated in P1) |
| **B02** | `O / D` (`O45`, `D43`) | **Fixed-Geometry & Moving Shaped Weight Decay Envelopes + Sharp Operator Amplification**: (i) Fixed-geometry per-eigenmode inverse envelope $\|(W_t R) q_i\|_2 \le s/\lambda$ ($d_i \le 1$), homogeneous divergence ($d_i > 2$), operator-norm ($\sqrt{17}/4$) and Frobenius-ball ($\sqrt{17/8}$) counterexamples, and 2nd-moment recursion fixed point (`O45`); (ii) non-commuting moving shaped-WD sharp two-sided operator-norm amplification $\sqrt{2\Gamma\log(1+T/\Gamma)}$ upper bound AND trace-normalized $\operatorname{tr}(R_t^2)=n$ all-$T\ge 2$ matching lower bound (`D43-R`). | `P01` | `FULL_TARGET` (`D43-R`, CI `52939340026`) |
| **B03** | `O` (`O45`) | **Power Whitening Under Proportional Covariance**: For non-scalar $C = Q\operatorname{diag}(c)Q^\top \succ 0$ and $\tau > 0$, $H_a(\tau C)H_a = \tau I_n \iff a = 1/2$ (supporting spectral lemma; full Gaussian regression retains $+C^{1/2}ee^\top C^{1/2}$). | `P01` | `IDENTITY` (supporting spectral lemma) |
| **B04** | `C / O` (`O45`) | **Two-Layer Balance Breaking & Universal Second-Order Necessity**: Ordinary Muon breaks general 2-layer balance at 1st order ($S = \operatorname{diag}(2, 1)$); one-sided right-preconditioning breaks balance at 2nd order even at $W_1 = W_2 = I_2$; universal 2nd-order preservation at $I_2$ over all orthogonal $U$ holds **iff $R_1^2 = R_2^2 = c I$** (`O45`). | `P01` | `FULL_TARGET` (`O45`) |
| **B05** | `M` (`M37`) | **Wide-Matrix Projector Derivative, Kantorovich Zero-Derivative Shortcut & Full Gaussian Risk No-Go**: Pointwise projector identity $\frac{d}{da}\operatorname{tr}(C^{1-2b}\Pi_a) = -\sum_{i,j}(c_i^{1-2b}-c_j^{1-2b})(\log c_i - \log c_j)(Q^\top \Pi_a Q)_{ij}^2 \le 0$, uniform dominated-convergence bound, Kantorovich $f'(b) = 0$ shortcut, AND unconditional `stdGaussMeasure` instantiation for arbitrary `1 ≤ m < n` wide & `1 ≤ n ≤ m` tall/square shapes with exact `IsRectPolar` (`M37WidePolarGeneralTarget`, CI `52992979698`). | `P01` | `FULL_TARGET` (`M37-R`, CI `52992979698`) |
| **B06** | `O` (`O46`) | **Wide Asymmetric Polar Nonconvex Even Lyapunov, Sharp Top-$m$ Energy Floor, Stationary Classification & General `m × n` a.e. Convergence**: Nonconvex coercive even Lyapunov $V(Z) = \frac{1}{2}\|Z B^{1/2}\|_F^2 - c\|Z K^{1/2}\|_*$, universal $Z_t + Z_{t+1} \to 0$, sharp wide lower bound $V(Z) \ge -\frac{c^2}{2}\sum_{i=1}^m \mu_i^\downarrow$, stationary two-cycle classification, AND unconditional `0 < m ≤ n` Lebesgue-a.e. principal-subspace convergence (`O46WidePolarMatrixAeConv`, CI `52980652257`). | `P01` | `FULL_TARGET` (`O46-R`, CI `52980652257`) |

## Emerging Cross-Paper & Unification Threads
1. **End-to-End Unification Priorities (Referee R2)**: `D-ORDER-OBS` (unprojected epoch-order $S^-$ drift → held-out risk gap $0$ vs $2$), `A-ATTN-TRUE-PL` (true backprop Jacobian PL + `O45` finite-step attention training), `M-SAMPLE-POLAR` (same-batch covariance $S = \frac{1}{N}XX^\top$ breaking the batch-size no-go via posterior spectral shrinkage).
2. **Asymmetric Spectral Preconditioning & Wide-Matrix Projector Geometry**: `P01 (Toner)` ↔ `O07` ↔ `O45` ↔ `M37` ↔ `O46` ↔ `O47`.
3. **Moving Non-Commuting Preconditioned Weight Decay**: `P01 (Toner shaped WD)` ↔ `O15 / E07` ↔ `O45` ↔ `D43` ↔ `D44`.
4. **Across-Token Mean Spikes vs. Within-Token Normalization**: `P01 Appendix E.1` (across-token $\bar x\bar x^\top$, unablated rank-1 deflation) vs. `A15` (within-token RMSNorm vs. LayerNorm).

### Cloud `auto-explore` Verified Extensions (Merged Alongside `main`)
- **`M37Mahalanobis`** (`🟢 VERIFIED` in `M37MahalanobisModularAndRank1Spike.lean`): Data-weighted Mahalanobis modular norm, two-sided Finsler duality & `O(d_in)` rank-1 Pre-RMSNorm spike deflation.
- **`O48GaugeCovariant`** (`🟢 VERIFIED` in `O48GaugeCovariantFiberBalance.lean`): Gauge-covariant two-sided polar balance preservation, `I_n` one-sided impossibility & `B04(ii)` non-stationary gauge-connection drift.
- **`O47AsymPolarPareto`** (`🟢 VERIFIED` in `O47AsymmetricPolarParetoAndCycles.lean`): Non-aligned `m × n` metric reduction, hidden Lyapunov no-limit-cycle theorem, global convergence, `O(η²)` absorbing ball, period-2 cycles & `(1/2, b)` vs `(b, b)` Pareto frontier.
- **`D44SpectralFilter`** (`🟢 VERIFIED` in `D44AnisotropicWDFiltering.lean`): Spiked-covariance shaped-WD `(σ²/c̄)^b` suppression, `O41` cancellation `iff ηλ < ε²`, universal stability floor `s √(η/λ)` & early `t = 1` inflation vs late `t = 30` SNR reversal.

---

## Audited Paper Report: `P01_Toner_2612.47176.md`

# Paper Audit #01 — *Toner: Improving Muon and AdamW with Input Geometry* (Post-R2 Calibrated Audit)

- **Paper**: Mohamad Amin Mohamadi, Kaiyue Wen, Tianhao Wang, Zhiyuan Li — *Toner: Improving Muon and AdamW with Input Geometry* ([arXiv:2612.47176v1](https://arxiv.org/abs/2612.47176v1), PDF: [2612.47176v1.pdf](https://arxiv.org/pdf/2612.47176v1))
- **Paper Type**: Empirical & heuristic-derivation optimizer paper (explicitly separates idealized fixed-coordinate polar derivations from practical Algorithm 1 with online covariance EMA, Nesterov momentum, damping $\epsilon$, and normalized Newton–Schulz outer factors; credits GO-MUON for matched weighted spectral steepest descent; acknowledges wide-matrix projector dependence in Appendix A.1 and open batch-size mechanism).
- **Referee Audits Applied**: Revised per [2026-12-30_p01_toner_audit.md](../reviews/2026-12-30_p01_toner_audit.md) and [2026-12-30_full_project_audit_r2.md](../reviews/2026-12-30_full_project_audit_r2.md) — enforcing the **Dual-Axis Evidence Policy** (`Math Status`: `IDENTITY` | `CONDITIONAL` | `CONCRETE_INSTANCE` | `FULL_TARGET` | `REFUTED` × `Paper Tag`: `EXACT_INSTANCE` | `CONDITIONAL_TRANSFER` | `COUNTEREXAMPLE` | `EMPIRICAL_HYPOTHESIS` | `ANALOGY`).
- **Overarching Verdict**: **There is currently no verified contradiction of Toner's central theoretical statements.** Our Lean-verified results are extensions of its idealized fixed-geometry polar model and exact counterexamples to stronger claims or surrogate interpretations introduced during analysis.
- **Library Anchors**: `O02 / O07 / O41 / O44 / O45` (Finsler Duality, Multi-Step Muon & Asymmetric Polar Geometry), `O15 / E07` (Decoupled WD Envelopes & Orthogonal-Scaled Balance), `O38` (Frozen Diagonal Preconditioning Obstruction), `M37`, `D43`, `O46`.

---

## 1. Positive Mathematical Audit (Verified Structure & Honest Scope)

1. **Matched Weighted Spectral Steepest Descent ($a = b$, fixed SPD $R$) [`FULL_TARGET` | `EXACT_INSTANCE` of `O07` / GO-MUON]**:
   - Under a fixed right coordinate pullback $\tilde W = W R^{-1}$ ($R = C^{-b}$), a unit spectral-norm step in $\tilde W$ (`SpecLe ΔW̃ 1`) maps to $\Delta W = \Delta \tilde W R$, i.e. $\|\Delta W R^{-1}\|_{\mathrm{op}} \le 1$, and any support polar factor $P$ of $M R$ (`IsRectPolar (M * R) P S`) maximizes $\langle M, \Delta W\rangle_F$ over $\|\Delta W R^{-1}\|_{\mathrm{op}} \le 1$ (exact value $\operatorname{tr}(S) = \|M R\|_*$).
   - *Precision note*: `IsRectPolar` models the support-polar relation (allowing arbitrary contractive nullspace completions on $\ker(M R)$); Toner uses the canonical zero-completion compact-SVD polar map (approximated by finite Newton–Schulz iterations).
2. **Universal Positive Alignment, Weighted Monotonicity & Sharp Kantorovich Sandwich ($a \neq b$, fixed commuting SPD $H, R$) [`FULL_TARGET` | `EXACT_INSTANCE` of `O45`]**:
   - For **arbitrary shapes $(m, n)$ and ranks**, writing $M H = P S$ and $T = H^{-1} R = Q \operatorname{diag}(d_b/d_a) Q^\top \succ 0$:
     $$\langle M,\; P R \rangle_F = \operatorname{tr}(T S) = \sum_{i=1}^n \frac{d_{b,i}}{d_{a,i}} (Q^\top S Q)_{ii} \ge 0 \qquad (> 0 \text{ whenever } M \neq 0).$$
     *(This is positive alignment with the supplied momentum matrix $M$, NOT automatically finite-step loss descent when $M_t \neq \nabla L(W_t)$.)*
   - **Weighted Monotonicity**: Because $D(M) T^{-1} = \operatorname{polar}(M H) H \in \partial \|M H\|_*$, $D$ is monotone in the fixed Hilbert inner product $\langle A, B\rangle_{T^{-1}} = \operatorname{tr}(A^\top B T^{-1})$ for all $(m, n)$.
   - **Sharp Kantorovich Alignment Factor**: With $\ell = \lambda_{\min}(T)$ and $u = \lambda_{\max}(T)$,
     $$\frac{2\sqrt{\ell u}}{\ell + u} \|M R\|_* \;\le\; \langle M,\; D(M)\rangle_F \;\le\; \|M R\|_*,$$
     attained with exact equality by the rank-1 extremizer $M H = w z^\top$ with $z = \sqrt{\frac{u}{\ell+u}} v_\ell + \sqrt{\frac{\ell}{\ell+u}} v_u$ (`O45.asymmetric_polar_kantorovich_sharp_witness`).
3. **Power Whitening Under Proportional Exogenous Noise (`a = 1/2`) [`IDENTITY` | `CONDITIONAL_TRANSFER` of `O45`]**:
   - Supporting spectral lemma: for non-scalar $C \succ 0$ and $\tau > 0$ with zero damping $\epsilon = 0$, $H_a (\tau C) H_a = \tau I \iff a = 1/2$.
   - *Caveat*: In Gaussian linear regression $g = x(x^\top e - \varepsilon)$, $\operatorname{Cov}(g) = (e^\top C e + \sigma_\varepsilon^2) C + C e e^\top C$ retains an unwhitened rank-1 term $C^{1/2} e e^\top C^{1/2}$ away from $e = 0$, and damping $\epsilon > 0$ makes $H_{1/2} C H_{1/2}$ non-isotropic.

---

## 2. Adversarial & Structural Mathematical Audit (Corrected Scope & Counterexamples)

### 2.1 Arbitrary-Dimensional Frobenius Non-Monotonicity (`O45`) [`FULL_TARGET` | `EXACT_INSTANCE` on ideal map — structural observation, not a refutation of Toner]
- For fixed commuting $H, R \succ 0$ and $T = H^{-1} R$, $M \mapsto D(M) = \operatorname{polar}(M H) R$ is **Frobenius-monotone iff $T = \alpha I$** in every dimension $m, n \ge 1$ (`O45.asymmetric_polar_frob_monotone_iff`, rational witness $-11/5$ at $(1/2, 1/8)$).
- *Scope*: Rules out a standard-Frobenius support-oracle / LMO interpretation for $a \neq b$; does NOT contradict Toner (which never claims Frobenius monotonicity) and does NOT prevent $T^{-1}$-weighted monotonicity or deterministic quadratic conjugacy $Y_t = E_t C^b$.

### 2.2 Fixed-Geometry & Moving Shaped Weight Decay (`O45`, `D43`) [`CONDITIONAL` | `EXACT_INSTANCE` / `COUNTEREXAMPLE` / `EMPIRICAL_HYPOTHESIS`]
- **Fixed-geometry eigenmode envelope (`CONDITIONAL` | `EXACT_INSTANCE` in `O45`)**: Under fixed geometry, bounded forcing $\|O_t\|_{\mathrm{op}} \le 1$, per-mode initialization $\|(W_0 R) q_i\|_2 \le s/\lambda$, and $0 < d_i = \eta\lambda r_i^2 \le 1$, each eigenmode satisfies $\|(W_t R) q_i\|_2 \le s/\lambda$ (`O45.anisotropic_shaped_wd_inverse_ball`); for $d_i > 2$ and nonzero initial mode, homogeneous iterates diverge (`O45.anisotropic_shaped_wd_tendsto_atTop`). Note: the oscillatory regime $1 < d_i < 2$ (limiting radius $\frac{\eta s r_i}{2 - d_i}$) is noted algebraically but not part of `anisotropic_shaped_wd_inverse_ball`.
- **Refutation of universal operator-norm & Frobenius-ball invariance (`CONCRETE_INSTANCE` | `COUNTEREXAMPLE` to universal bounded-forcing ball claims, NOT against Toner's empirical method)**:
  - *Operator norm*: At $A = \operatorname{diag}(1, 1/2), X_0 = (0, 0)$, two unit-norm steps produce $\|X_2\|_{\mathrm{op}} = \sqrt{17}/4 > 1$ (`O45.shaped_wd_operator_norm_exceeds_one_witness`).
  - *Frobenius ball*: Even starting inside the Frobenius ball $\|X_0\|_F^2 = 2$ (without per-eigenmode initialization), $A = \operatorname{diag}(1, 1/4), X_0 = (0, \sqrt{2}), O_0 = (-1, 0)$ yields $\|X_1\|_F^2 = 17/8 > 2$ (`O45.shaped_wd_frob_ball_not_invariant_witness`).
- **Moving non-commuting operator-norm amplification (`CONDITIONAL` | `EXACT_INSTANCE` on forced recurrence in `D43`)**:
  - **Upper bound (`FULL_TARGET`)**: For arbitrary dimensions $(m, n)$, horizon $T \ge 1$, non-commuting SPD contractions $0 \prec A_t \preceq I$ with $A_{t+1} \preceq \gamma_t A_t$ ($\prod \gamma_t \le \Gamma$) and $\|O_t\|_{\mathrm{op}} \le 1$, $\|F_T A_{T-1}^{1/2}\|_{\mathrm{op}} \le \sqrt{2\Gamma\log(1 + T/\Gamma)}$ (`D43.moving_shaped_wd_upper_bound`).
  - **Matching explicit matrix lower bound (`CONDITIONAL` on dyadic horizons & unnormalized trace)**: `D43.moving_shaped_wd_lower_bound` constructs an explicit admissible $1\times L$ matrix schedule $(M_t, O_t, F_t)$ satisfying every upper-bound hypothesis and attaining $\|F_T A_{T-1}^{1/2}\|_{\mathrm{op}} \ge \frac{e^{-4}}{4\sqrt{3}}\sqrt{\Gamma\log(1 + T/\Gamma)}$ for all $\Gamma \ge 1, L \ge 1$ (trace normalization $\operatorname{tr}(R_t^2) = n$ and non-dyadic $T$ padding remain open; frozen $\Gamma = 1$ logarithmic path-length scaling connects to Gupta–Balakrishnan–Ramdas JMLR 2021).
- **Second-moment recursion & variance cancellation (`IDENTITY` | `CONDITIONAL_TRANSFER` in `O45`)**: Under exogenous martingale-difference forcing with conditional second moment $v_i$, the recursion $E_{t+1} = (1 - d_i)^2 E_t + \eta^2 s^2 r_i^2 v_i$ (`O45.shaped_wd_martingale_variance_recursion`) has fixed point $\frac{\eta s^2 v_i}{\lambda(2 - d_i)} = \frac{\eta s^2 v_i}{2\lambda}(1 + \frac{d_i}{2} + O(d_i^2))$ (leading-order $r_i^2$ cancellation at small $d_i$, growth and blowup as $d_i \uparrow 2$). Full probability-space stochastic process derivation is not formalized.
- **Stronger Figure 3 exclusion calculation (`EMPIRICAL_HYPOTHESIS`)**: For Toner's normalized damped power $r_i^2 = \frac{(c_i/\bar c + \epsilon)^{-2b}}{n^{-1}\sum_j (c_j/\bar c + \epsilon)^{-2b}}$, Jensen's inequality gives $r_{\max}^2 \le \min\{n, ((1+\epsilon)/\epsilon)^{2b}\}$. At $b = 1/2, \epsilon = 10^{-3}$, $r_{\max}^2 \le 1001$, so even at the **highest tested** 512K learning rate ($\eta = 0.035355, \lambda = 0.05$), $\eta\lambda r_{\max}^2 < 1.77 < 2$ across **all** layer widths (including wide down-projections). Hence pure homogeneous shaped-WD divergence at $b = 1/2$ is excluded in the exact normalized-factor model at all three tested 512K learning rates.

### 2.3 Frozen Diagonal Component of `AdamT` (`CONDITIONAL` | `CONDITIONAL_TRANSFER` of `O38`)
- On a 1-row quadratic $G = e C$ with frozen diagonal denominator $D$ and $H = C^{-1/4}$ (excluding momentum, decay, damping, and direction-dependent Frobenius normalization), the linear operator is similar to $D^{-1/2} C^{1/2} D^{-1/2}$. Thus `O38.flat_eigenmode_diag_precond_lower` shows only that on exact flat-eigenvector $C$, the frozen diagonal factor cannot reduce the *remaining* condition number below $\sqrt{\kappa(C)}$, while dense $H$ does achieve a genuine square-root improvement over $\kappa(C)$.

### 2.4 Two-Layer Balance Breaking & Universal Second-Order Necessity (`FULL_TARGET` | `COUNTEREXAMPLE` to naive balance preservation in `O45`)
- `E07.muon_polar_preserves_balance` holds only for scalar-orthogonal factors $W_1 = r_0 Q_1, W_2 = r_0 Q_2$.
- Ordinary unpreconditioned Muon already breaks general balance at 1st order at $W_1 = W_2 = \operatorname{diag}(2, 1)$ (`O45.ordinary_muon_breaks_general_balance_2x2`).
- One-sided anisotropic right-preconditioning breaks balance at 2nd order even at $W_1 = W_2 = I_2$ (`O45.one_sided_right_precond_breaks_balance_2x2`), and universal 2nd-order balance preservation at $I_2$ over all orthogonal $U$ holds **iff $R_1^2 = R_2^2 = c I$** (`O45.two_sided_right_precond_balance_necessary_iff`).

### 2.5 Wide-Matrix Projector Calculus & Separable Batch No-Go (`M37`, PARTIAL)
- **What IS verified (`CONDITIONAL` | `CONDITIONAL_TRANSFER`)**: Exact deterministic projector tangent derivative $\Pi'(a_0) = -(\Pi L(I-\Pi) + (I-\Pi) L \Pi)$, pointwise curvature-cost derivative $g'(a) = -\sum_{i,j}(c_i^{1-2b} - c_j^{1-2b})(\log c_i - \log c_j)(Q^\top \Pi_a Q)_{ij}^2 \le 0$ (strict `< 0` iff $b < 1/2$ and $\Pi_a$ couples distinct eigenspaces; exact zero counterexample at $m=1, n=2, C=\operatorname{diag}(4,1), N=(1,0)$), uniform dominated-convergence bound, Kantorovich $f'(b) = 0$ shortcut, and abstract separable-risk batch-size no-go (`M37.lr_optimized_batch_size_nogo`, exact for the abstract separable functional, NOT a refutation of Toner's empirical batch sweep).
- **What is REOPENED**: Constructing the Gaussian random-matrix law $N = (X + \tau Z / \sqrt{B})/\sqrt{1 + \tau^2/B}$ in Mathlib `MeasureTheory`, proving a.s. full rank / eigenspace mixing, and identifying expected post-step risk with `oneStepRisk`. Meanwhile, **same-batch covariance coupling** (`M-SAMPLE-POLAR` in `CONJECTURES.md`) provides a first-principles mechanism that *breaks* the separable batch-size no-go!

### 2.6 Wide Asymmetric Polar Two-Cycle Dynamics (`O46`, PARTIAL)
- **What IS verified (`CONDITIONAL` | `EXACT_INSTANCE` on idealized zero-target model)**:
  - **Nonconvex** coercive even Lyapunov potential $V(Z) = \frac{1}{2}\|Z B^{1/2}\|_F^2 - c\|Z K^{1/2}\|_*$ (explicitly proved nonconvex in 1D; the convex even function is $g(Z) = \frac{1}{2}\|Z\Lambda^{1/2}\|_F^2 + c\|Z K^{1/2}\|_*$) yielding universal asymptotic sign reversal $Z_t + Z_{t+1} \to 0$ for all $(m, n)$ (`O46.wide_polar_lyapunov_descent_and_sign_reversal`).
  - **Sharp wide energy floor** $V(Z) \ge -\frac{c^2}{2}\sum_{i=1}^m \mu_i^\downarrow$ (`m ≤ n`) and **complete stationary two-cycle classification** (`S = c Pᵀ P M` symmetric forces `Pᵀ P` to commute with `M` and be an orthogonal projector of rank $\le m$, uniquely minimized on the top-$m$ right subspace when $\mu_m^\downarrow > \mu_{m+1}^\downarrow$).
  - **Conditional $1\times n$ convergence** to the top-mode two-cycle for every trajectory satisfying $\forall t, Y_t(0) \neq 0$, PLUS the explicit **1-step top-mode extinction counterexample** ($\Lambda = \frac{1}{2}I, K = \operatorname{diag}(2, 1), c = 1, Y_0 = (\sqrt{15}/2, 1) \implies Y_1 = (0, 1/4)$), proving $Y_0(0) \neq 0$ alone does NOT guarantee top-mode selection!
- **What is REOPENED**: General $m \ge 2$ matrix a.e. principal-subspace convergence (measure-zero rank-loss preimages + nonprincipal saddle avoidance).

### 2.7 Across-Token Mean Spike (`EMPIRICAL_HYPOTHESIS`)
- Appendix E.1 reports $(q_1^\top \bar x)^2 / c_1 = 96.3\%–98.4\%$ at the end of the $4\times$ Marin 130M Muon run (across-token vector mean $\bar x$, distinct from `A15`'s within-token scalar mean). This empirical measurement is separated from the unablated hypothesis that rank-1 mean deflation reproduces Toner's gains.

---

## 3. Exact Framework-Grounded Support & Attack Matrix (Dual-Axis Tagged)

| Direction | Math Status | Paper Tag | Module & Exact Theorem | Exact Scoped Mathematical Verdict |
| :---: | :---: | :---: | :--- | :--- |
| **SUPPORT** | `FULL_TARGET` | `EXACT_INSTANCE` | `O07.rect_polar_vonNeumann_duality` | Matched ($a=b$) fixed-geometry exact support-polar maximality over $\|\Delta W R^{-1}\|_{\mathrm{op}} \le 1$ (Toner credits GO-MUON). |
| **SUPPORT** | `FULL_TARGET` | `EXACT_INSTANCE` | `O45.asymmetric_polar_universal_descent`, `weighted_monotonicity`, `kantorovich_alignment` + `sharp_witness` | Arbitrary-shape positive momentum alignment (not finite-step loss descent), $T^{-1}$-weighted monotonicity, and sharp Kantorovich factor $\frac{2\sqrt{\ell u}}{\ell+u}\|M R\|_*$ with attained rank-1 extremizer. |
| **SUPPORT** | `IDENTITY` | `CONDITIONAL_TRANSFER` | `O45.right_precond_noise_whitening_unique` | Proportional exogenous noise ($\tau > 0, \epsilon = 0$) whitened iff $a = 1/2$ (supporting spectral lemma; fails away from $e=0$ due to $+Cee^\top C$). |
| **SUPPORT** | `CONDITIONAL` | `CONDITIONAL_TRANSFER` | `M37.wide_projector_curvature_cost_hasDerivAt` & `wide_risk_minimizer_strictly_gt_b` | Deterministic projector derivative $< 0$ when $b < 1/2$ and distinct eigenspaces mix; Gaussian statistical bridge reopened. |
| **OBSERVATION** | `FULL_TARGET` | `EXACT_INSTANCE` | `O45.asymmetric_polar_frob_monotone_iff` | Ideal map is Frobenius-monotone iff $H^{-1}R = \alpha I$ in all dims (structural observation; Toner does not claim Frobenius monotonicity). |
| **CAUTION** | `CONCRETE_INSTANCE` | `COUNTEREXAMPLE` | `O45.shaped_wd_operator_norm_exceeds_one_witness` & `frob_ball_not_invariant_witness` | Refutes universal operator-norm ($\sqrt{17}/4 > 1$) and Frobenius-ball ($\sqrt{17/8} > \sqrt{2}$) invariance under bounded forcing (not against Toner's empirical method). |
| **CAUTION** | `CONDITIONAL` | `EXACT_INSTANCE` | `D43.moving_shaped_wd_upper_bound` & `moving_shaped_wd_lower_bound` | Sharp non-commuting moving operator-norm amplification $\Theta(\sqrt{\Gamma\log(1+T/\Gamma)})$ (upper + explicit dyadic-horizon matrix lower bound; trace-normalized $\operatorname{tr}(R_t^2)=n$ pending). |
| **CAUTION** | `IDENTITY` | `CONDITIONAL_TRANSFER` | `O45.shaped_wd_martingale_variance_recursion` & `stationary_variance_cancellation` | Second-moment recursion fixed point $\frac{\eta s^2 v_i}{\lambda(2 - d_i)}$ cancels $r_i^2$ at leading order in $d_i$ and diverges as $d_i \uparrow 2$ (probability-space construction pending). |
| **CAUTION** | `CONDITIONAL` | `CONDITIONAL_TRANSFER` | `O38.flat_eigenmode_diag_precond_lower` | Frozen diagonal part of `AdamT` cannot reduce the remaining $\sqrt{\kappa(C)}$ condition number on flat-eigenvector $C$ (excludes momentum, decay, damping, Frobenius normalization). |
| **CAUTION** | `FULL_TARGET` | `COUNTEREXAMPLE` | `O45.ordinary_muon_breaks_general_balance_2x2`, `one_sided_right_precond_breaks_balance_2x2`, `two_sided_right_precond_balance_necessary_iff` | Ordinary Muon breaks general balance at 1st order; one-sided right-preconditioning breaks balance at 2nd order even at $I_2$; universal 2nd-order preservation at $I_2$ forces $R_1^2 = R_2^2 = c I$. |
| **CAUTION** | `IDENTITY` | `CONDITIONAL_TRANSFER` | `M37.lr_optimized_batch_size_nogo` | Exact for the abstract separable risk functional; conditional for a Gaussian optimizer; NOT an attack on Toner's empirical finite-grid sweep (see `M-SAMPLE-POLAR` for same-batch mechanism). |
| **OPEN** | `CONDITIONAL` | `EXACT_INSTANCE` | `O46.wide_polar_lyapunov_descent_and_sign_reversal` & `wide_polar_1xn_zero_hit_counterexample` | Idealized zero-target dynamics satisfy universal $Z_t + Z_{t+1} \to 0$, sharp top-$m$ energy floor, and conditional $1\times n$ convergence (with 1-step extinction counterexample $Y_0 = (\sqrt{15}/2, 1)$); general $m\ge 2$ a.e. selection reopened. |


---

## Exact Stripped Lean 4 Theorem Signatures (10 Paper-Motivated Modules + 2 Latest Foundational Modules)

### `D43` — D43 (`D43-R` | `O15 × O41 × O45 × O39` | Motivated by `P01`): — Sharp Two-Sided Operator-Norm Amplification Under Non-Commuting Moving Shaped Weight Decay
*File*: `TheoryLab/NNSubRiemannian/D43MovingShapedWDAmplification.lean` (1680 lines | 6 theorems, 0 lemmas, 2 defs)

**Definitions**: `SPDContraction`, `backVec`

```lean
theorem loewner_inv_of_loewner {n : ℕ} (X Y : SPDContraction n) {γ : ℝ} (hγ : 0 ≤ γ)
    (hloew : ∀ u : Fin n → ℝ, dotProduct u (X.A.mulVec u) ≤ γ * dotProduct u (Y.A.mulVec u)) :
    ∀ v : Fin n → ℝ, dotProduct v (Y.Ainv.mulVec v) ≤ γ * dotProduct v (X.Ainv.mulVec v)

theorem moving_shaped_wd_upper_bound {m n T : ℕ} (hT : 1 ≤ T)
    (M : ℕ → SPDContraction n)
    (F O : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (γ : ℕ → ℝ) {Γ : ℝ} (hΓ : 1 ≤ Γ)
    (hγ_ge : ∀ t, 1 ≤ γ t)
    (hγ_prod : ∏ t ∈ Finset.range (T - 1), γ t ≤ Γ)
    (hvar : ∀ t < T - 1, ∀ u : Fin n → ℝ,
      dotProduct u ((M (t + 1)).A.mulVec u) ≤ γ t * dotProduct u ((M t).A.mulVec u))
    (hO : ∀ t, SpecLe (O t) 1)
    (hF0 : F 0 = 0)
    (hFstep : ∀ t, F (t + 1) = F t * (1 - (M t).A) - O t * (M t).As) :
    SpecLe (F T * (M (T - 1)).As) (Real.sqrt (2 * Γ * Real.log (1 + (T : ℝ) / Γ)))

theorem moving_shaped_wd_lower_bound {Γ : ℝ} (hΓ : 1 ≤ Γ) (L : ℕ) (hL : 1 ≤ L) :
    let G := Nat.ceil Γ
    let T := G * (2 ^ L - 1) + 1
    let a : Fin L → ℝ := fun j => (2 : ℝ) ^ (-(j.val + 1 : ℤ))
    let c_mode : Fin L → ℝ := fun j =>
      ∑ k ∈ Finset.Ico (G * (2 ^ j.val - 1) + 1) (G * (2 ^ (j.val + 1) - 1) + 1),
        (a j / Real.sqrt Γ) * (1 - a j) * (1 - a j / Γ) ^ (k - 1)
    (∀ j : Fin L, (Real.exp (-4) / 4) * Real.sqrt Γ ≤ c_mode j) ∧
    (Real.exp (-4) / (4 * Real.sqrt 3)) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ)) ≤
      ∑ j : Fin L, c_mode j ^ 2

theorem moving_shaped_wd_lower_bound_matrix_realization {Γ : ℝ} (hΓ : 1 ≤ Γ) (L : ℕ) (hL : 1 ≤ L) :
    let G := Nat.ceil Γ
    let T := G * (2 ^ L - 1) + 1
    ∃ (M : ℕ → SPDContraction L) (F O : ℕ → Matrix (Fin 1) (Fin L) ℝ)
      (γ : ℕ → ℝ) (v : Fin L → ℝ),
      (∀ t, 1 ≤ γ t) ∧
      (∏ t ∈ Finset.range (T - 1), γ t ≤ Γ) ∧
      (∀ t < T - 1, ∀ u : Fin L → ℝ,
        dotProduct u ((M (t + 1)).A.mulVec u) ≤ γ t * dotProduct u ((M t).A.mulVec u)) ∧
      (∀ t, SpecLe (O t) 1) ∧
      F 0 = 0 ∧
      (∀ t, F (t + 1) = F t * (1 - (M t).A) - O t * (M t).As) ∧
      dotProduct v v = 1 ∧
      (Real.exp (-4) / (4 * Real.sqrt 3)) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ)) ≤
        dotProduct ((F T * (M (T - 1)).As).mulVec v) ((F T * (M (T - 1)).As).mulVec v)

theorem moving_shaped_wd_lower_bound_all_T_trace_normalized
    {Γ τ : ℝ} (hΓ : 1 ≤ Γ) (hτ0 : 0 < τ) (hτ1 : τ < 1) {T : ℕ} (hT : 2 ≤ T) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (M : ℕ → SPDContraction n) (R : ℕ → Matrix (Fin n) (Fin n) ℝ)
      (F O : ℕ → Matrix (Fin 1) (Fin n) ℝ) (γ : ℕ → ℝ) (v : Fin n → ℝ),
      (∀ t, (R t)ᵀ = R t) ∧
      (∀ t, ∀ u : Fin n → ℝ, u ≠ 0 → 0 < dotProduct u ((R t).mulVec u)) ∧
      (∀ t, (M t).A = τ • (R t * R t)) ∧
      (∀ t, Matrix.trace (R t * R t) = (n : ℝ)) ∧
      (∀ t, 1 ≤ γ t) ∧
      (∏ t ∈ Finset.range (T - 1), γ t ≤ Γ) ∧
      (∀ t < T - 1, ∀ u : Fin n → ℝ,
        dotProduct u ((M (t + 1)).A.mulVec u) ≤ γ t * dotProduct u ((M t).A.mulVec u)) ∧
      (∀ t, SpecLe (O t) 1) ∧
      F 0 = 0 ∧
      (∀ t, F (t + 1) = F t * (1 - (M t).A) - O t * (M t).As) ∧
      dotProduct v v = 1 ∧
      (Real.exp (-4) / 8) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ)) ≤
        dotProduct ((F T * (M (T - 1)).As).mulVec v) ((F T * (M (T - 1)).As).mulVec v)

theorem d43_trace_normalized_non_dyadic_witness :
    ∃ (n : ℕ) (_ : 1 ≤ n) (M : ℕ → SPDContraction n) (R : ℕ → Matrix (Fin n) (Fin n) ℝ)
      (F O : ℕ → Matrix (Fin 1) (Fin n) ℝ) (γ : ℕ → ℝ) (v : Fin n → ℝ),
      (∀ t, (M t).A = (1 / 4 : ℝ) • (R t * R t)) ∧
      (∀ t, Matrix.trace (R t * R t) = (n : ℝ)) ∧
      (Real.exp (-4) / 8) ^ 2 * (2 * Real.log (1 + 5 / 2)) ≤
        dotProduct ((F 5 * (M 4).As).mulVec v) ((F 5 * (M 4).As).mulVec v) ∧
      SpecLe (F 5 * (M 4).As) (Real.sqrt (2 * 2 * Real.log (1 + 5 / 2)))

```

### `D44` — D44 (`D × O` | `O15 × E07 × O41 × O45 × M31`): — Anisotropic Shaped Weight Decay as Implicit Spectral Filtering, — Exact `O41` Tail-Amplification Compensation & Early-vs.-Late SNR 
*File*: `TheoryLab/NNSubRiemannian/D44AnisotropicWDFiltering.lean` (687 lines | 7 theorems, 1 lemmas, 3 defs)

**Definitions**: `rankOne`, `modeNorm`, `specFilter`

```lean
theorem spikedCov_eq_sum_add_proj {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (sigEig : Fin n → ℝ) (σ2 : ℝ)
    (hQ1 : Q * Qᵀ = 1) :
    let q : Fin n → (Fin n → ℝ) := fun i j => Q j i
    orthDiag Q (fun i => if i ∈ S then sigEig i else σ2) =
      (∑ i ∈ S, (sigEig i - σ2) • rankOne (q i)) + σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem shaped_wd_monotone_cap_iff {σ2 cBar η lam b : ℝ}
    (hσ : 0 < σ2) (hσc : σ2 < cBar) (hη : 0 < η) (hlam : 0 < lam) :
    let rNoise := (σ2 / cBar) ^ (-b)
    rNoise = (cBar / σ2) ^ b ∧
    (η * lam * rNoise ^ 2 < 1 ↔ b < Real.log (1 / (η * lam)) / (2 * Real.log (cBar / σ2))) ∧
    (η * lam * rNoise ^ 2 ≤ 1 ↔ b ≤ Real.log (1 / (η * lam)) / (2 * Real.log (cBar / σ2))) ∧
    (0 ≤ b → ∀ ci : ℝ, σ2 ≤ ci →
      η * lam * ((ci / cBar) ^ (-b)) ^ 2 ≤ η * lam * rNoise ^ 2)

theorem shaped_wd_noise_suppression_and_snr {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (c : Fin n → ℝ)
    (W O : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {σ2 cBar b η lam s : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hσ : 0 < σ2) (hσc : σ2 < cBar) (hb : 0 < b)
    (hη : 0 < η) (hlam : 0 < lam) (hs : 0 ≤ s)
    (hc_pos : ∀ i, 0 < c i)
    (hnoise : ∀ i, i ∉ S → c i = σ2)
    (hcap : η * lam * (cBar / σ2) ^ (2 * b) ≤ 1)
    (hO : ∀ t, SpecLe (O t) 1)
    (hstep : ∀ t,
      let r : Fin n → ℝ := fun i => (c i / cBar) ^ (-b)
      W (t + 1) =
        W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)) - (η * s) • (O t * orthDiag Q r))
    (hinit : ∀ i, i ∉ S →
      vecNorm2 ((W 0 * orthDiag Q (fun j => (c j / cBar) ^ (-b))).mulVec (fun k => Q k i)) ≤ s / lam) :
    let q : Fin n → (Fin n → ℝ) := fun i j => Q j i
    let r : Fin n → ℝ := fun i => (c i / cBar) ^ (-b)
    (∀ i, i ∉ S → ∀ t : ℕ,
      vecNorm2 ((W t).mulVec (q i)) ≤ (s / lam) * (σ2 / cBar) ^ b ∧
      (0 < s → (s / lam) * (σ2 / cBar) ^ b < s / lam)) ∧
    (∀ t : ℕ,
      (∑ i ∈ Sᶜ, vecNorm2 ((W t).mulVec (q i)) ^ 2) ≤
        (Sᶜ.card : ℝ) * (s / lam) ^ 2 * (σ2 / cBar) ^ (2 * b) ∧
      (∑ i ∈ Sᶜ, σ2 * vecNorm2 ((W t).mulVec (q i)) ^ 2) ≤
        (Sᶜ.card : ℝ) * σ2 * (s / lam) ^ 2 * (σ2 / cBar) ^ (2 * b)) ∧
    (0 < s → ∀ i ∈ S, ∀ j, j ∉ S → σ2 < c i →
      (s / (lam * r i)) / (s / (lam * r j)) = (c i / σ2) ^ b ∧
      1 < (c i / σ2) ^ b ∧
      (Real.sqrt (c i) * (s / (lam * r i))) / (Real.sqrt σ2 * (s / (lam * r j))) =
        (c i / σ2) ^ (b + 1 / 2))

theorem shaped_wd_compensates_muon_tail_amplification {n : ℕ} (hn : 2 ≤ n)
    {ε σ2 cBar b η lam s : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hσ : 0 < σ2) (hσc : σ2 < cBar)
    (hη : 0 < η) (hlam : 0 < lam) (hs : 0 ≤ s) :
    let g : Fin n → ℝ := fun i => if i.val = 0 then 1 else ε
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal g
    (∀ i : Fin n, i.val ≠ 0 →
      1 / ε ≤ (η • (1 : Matrix (Fin n) (Fin n) ℝ)) i i / (η • ((frobNorm G)⁻¹ • G)) i i) ∧
    ((σ2 / cBar) ^ b ≤ ε ↔ Real.log (1 / ε) / Real.log (cBar / σ2) ≤ b) ∧
    (Real.log (1 / ε) / Real.log (cBar / σ2) < Real.log (1 / (η * lam)) / (2 * Real.log (cBar / σ2)) ↔
      η * lam < ε ^ 2) ∧
    (∀ r : ℝ, 0 < r → η * lam * r ^ 2 ≤ 1 → s * Real.sqrt (η / lam) ≤ s / (lam * r)) ∧
    (∀ r : ℝ, 0 < r → η * lam * r ^ 2 ≤ 2 → s * Real.sqrt (η / (2 * lam)) ≤ s / (lam * r))

theorem shaped_wd_early_inflation_vs_late_suppression
    {η lam s r rSig rNoise : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hs : 0 < s) :
    let a := η * lam
    (1 < r →
      modeNorm a s lam r 1 = η * s * r ∧
      modeNorm a s lam 1 1 < modeNorm a s lam r 1 ∧
      modeNorm a s lam r 1 / modeNorm a s lam 1 1 = r) ∧
    (1 < r → a * r ^ 2 ≤ 1 → ∀ t : ℕ,
      Real.log (r / (r - 1)) / a < (t : ℝ) →
      modeNorm a s lam r t < modeNorm a s lam 1 t) ∧
    (0 < rSig → rSig < 1 → 1 < rNoise → a * rNoise ^ 2 ≤ 1 →
      modeNorm a s lam rSig 1 / modeNorm a s lam rNoise 1 = rSig / rNoise ∧
      modeNorm a s lam rSig 1 / modeNorm a s lam rNoise 1 < 1 ∧
      ∀ t : ℕ, Real.log (rNoise / (rNoise - rSig)) / (a * rSig ^ 2) < (t : ℝ) →
        modeNorm a s lam rNoise t < modeNorm a s lam rSig t)

theorem shaped_wd_spectral_filter_and_subspace_invariance {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W O : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {cBar b η lam s : ℝ} (hQ2 : Qᵀ * Q = 1) (hcBar : 0 < cBar) (hb : 0 < b)
    (hstep : ∀ t, W (t + 1) =
      W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)) - (η * s) • (O t * orthDiag Q r)) :
    (∀ c, 0 < c → c < cBar → specFilter cBar b c < 1) ∧
    (specFilter cBar b cBar = 1) ∧
    (∀ c, cBar < c → 1 < specFilter cBar b c) ∧
    (∀ c₁ c₂, 0 < c₁ → c₁ < c₂ →
      specFilter cBar b c₁ < specFilter cBar b c₂ ∧
      specFilter cBar b c₂ / specFilter cBar b c₁ = (c₂ / c₁) ^ b) ∧
    (∀ j : Fin n,
      let q : Fin n → ℝ := fun k => Q k j
      (W 0).mulVec q = 0 → (∀ t, (O t).mulVec q = 0) → ∀ t : ℕ, (W t).mulVec q = 0)

theorem d44_anisotropic_wd_filtering_witness :
    let σ2 : ℝ := 1
    let cBar : ℝ := 4
    let cSig : ℝ := 16
    let b : ℝ := 1 / 2
    let η : ℝ := 1 / 16
    let lam : ℝ := 1
    let s : ℝ := 1
    let ε : ℝ := 1 / 2
    let rSig := (cSig / cBar) ^ (-b)
    let rNoise := (σ2 / cBar) ^ (-b)
    (rSig = 1 / 2 ∧ rNoise = 2 ∧ η * lam * rNoise ^ 2 = 1 / 4) ∧
    (η * lam < ε ^ 2 ∧ (σ2 / cBar) ^ b = 1 / 2 ∧ (σ2 / cBar) ^ b ≤ ε) ∧
    (s / (lam * rNoise) = 1 / 2 ∧ s / (lam * rSig) = 2 ∧
      (s / (lam * rSig)) / (s / (lam * rNoise)) = 4 ∧
      (Real.sqrt cSig * (s / (lam * rSig))) / (Real.sqrt σ2 * (s / (lam * rNoise))) = 16 ∧
      s * Real.sqrt (η / lam) = 1 / 4) ∧
    (modeNorm (η * lam) s lam rNoise 1 = 1 / 8 ∧
      modeNorm (η * lam) s lam 1 1 = 1 / 16 ∧
      modeNorm (η * lam) s lam rSig 1 / modeNorm (η * lam) s lam rNoise 1 = 1 / 4 ∧
      modeNorm (η * lam) s lam rNoise 30 < modeNorm (η * lam) s lam 1 30 ∧
      modeNorm (η * lam) s lam rNoise 30 < modeNorm (η * lam) s lam rSig 30)

```

### `M37` — M37 (`M × A` | `M01 × A15 × A39 × O07` | Motivated by `P01`): — Data-Weighted Mahalanobis Modular Norm, Two-Sided Finsler Duality — & Rank-1 Pre-RMSNorm Spike Separation
*File*: `TheoryLab/NNSubRiemannian/M37MahalanobisModularAndRank1Spike.lean` (1174 lines | 13 theorems, 14 lemmas, 5 defs)

**Definitions**: `mahalSq`, `DataOpLe`, `spikeCov`, `rank1Deflation`, `rank1DeflationUnit`

```lean
theorem dataOpLe_iff_mahal {m n : ℕ}
    {S_out_inv : Matrix (Fin m) (Fin m) ℝ}
    {S_in S_in_inv : Matrix (Fin n) (Fin n) ℝ}
    (W : Matrix (Fin m) (Fin n) ℝ) {c : ℝ}
    (hSout_sym : S_out_invᵀ = S_out_inv)
    (hSin_sym : S_in_invᵀ = S_in_inv)
    (hLR : S_in * S_in_inv = 1) (hRL : S_in_inv * S_in = 1) :
    DataOpLe S_out_inv S_in W c ↔
      0 ≤ c ∧ ∀ x : Fin n → ℝ,
        mahalSq (S_out_inv * S_out_inv) (W.mulVec x) ≤
          c ^ 2 * mahalSq (S_in_inv * S_in_inv) x

theorem dataOpLe_iff_directional_cov {m n : ℕ}
    {S_in : Matrix (Fin n) (Fin n) ℝ} (W : Matrix (Fin m) (Fin n) ℝ) {c : ℝ}
    (hSin_sym : S_inᵀ = S_in) :
    SpecLe (W * S_in) c ↔
      0 ≤ c ∧ ∀ u : Fin m → ℝ,
        dotProduct u ((W * (S_in * S_in) * Wᵀ).mulVec u) ≤ c ^ 2 * dotProduct u u

theorem dataOpLe_eq_rmsOpLe {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (W : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} :
    DataOpLe ((Real.sqrt (m : ℝ))⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
      (Real.sqrt (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) W c ↔
      RmsOpLe W c

theorem mahalanobis_deep_perturbation_bound {dims : ℕ → ℕ}
    (S Sinv : ∀ k : ℕ, Matrix (Fin (dims k)) (Fin (dims k)) ℝ)
    (hLR : ∀ k, S k * Sinv k = 1) (hRL : ∀ k, Sinv k * S k = 1)
    (W ΔW : ∀ k : ℕ, Matrix (Fin (dims (k + 1))) (Fin (dims k)) ℝ) {δ : ℝ}
    (hW : ∀ k, DataOpLe (Sinv (k + 1)) (S k) (W k) 1)
    (hΔW : ∀ k, DataOpLe (Sinv (k + 1)) (S k) (ΔW k) δ) :
    ∀ L : ℕ,
      DataOpLe (Sinv L) (S 0) (modProd W L) 1 ∧
      DataOpLe (Sinv L) (S 0) (modProd (fun k => W k + ΔW k) L - modProd W L)
        ((1 + δ) ^ L - 1) ∧
      (∀ η : ℝ, 0 ≤ η → 1 ≤ L → δ = η / (L : ℝ) →
        DataOpLe (Sinv L) (S 0) (modProd (fun k => W k + ΔW k) L - modProd W L)
          (Real.exp η - 1))

theorem dataOpLe_dual_pairing {m n : ℕ}
    {S_out S_out_inv : Matrix (Fin m) (Fin m) ℝ}
    {S_in S_in_inv : Matrix (Fin n) (Fin n) ℝ}
    {M P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hSout_sym : S_outᵀ = S_out) (hSin_inv_sym : S_in_invᵀ = S_in_inv)
    (hOutLR : S_out * S_out_inv = 1) (hOutRL : S_out_inv * S_out = 1)
    (hInLR : S_in * S_in_inv = 1) (hInRL : S_in_inv * S_in = 1)
    (hpol : IsRectPolar (S_out * M * S_in_inv) P S) :
    let Vstar := S_out * P * S_in_inv
    DataOpLe S_out_inv S_in Vstar 1 ∧
    frobInner M Vstar = Matrix.trace S ∧
    (∀ {c : ℝ}, 0 ≤ c → ∀ V : Matrix (Fin m) (Fin n) ℝ,
      DataOpLe S_out_inv S_in V c → frobInner M V ≤ c * Matrix.trace S)

theorem pre_rmsnorm_mean_spike_split {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    let u : Fin d → ℝ := fun _ => (Real.sqrt (d : ℝ))⁻¹
    let x_perp : Fin d → ℝ := x - (dotProduct u x) • u
    dotProduct u u = 1 ∧
    dotProduct u x_perp = 0 ∧
    (dotProduct u x) ^ 2 = (d : ℝ) * lnMean x ^ 2 ∧
    dotProduct x_perp x_perp = (d : ℝ) * lnVar x ∧
    dotProduct x x = (d : ℝ) * (lnVar x + lnMean x ^ 2)

theorem spikeCov_action_and_cond {n : ℕ} {σ μ : ℝ} {u v : Fin n → ℝ}
    (hσ : 0 < σ) (hμ : 0 ≤ μ) (hu : dotProduct u u = 1) (huv : dotProduct u v = 0) :
    (spikeCov σ μ u).mulVec u = (σ ^ 2 + μ ^ 2) • u ∧
    (spikeCov σ μ u).mulVec v = σ ^ 2 • v ∧
    μ / σ < Real.sqrt (σ ^ 2 + μ ^ 2) / σ

theorem rank1Deflation_eq_orthDiag_pow {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ1 : Q * Qᵀ = 1)
    (i₀ : Fin n) (u : Fin n → ℝ) (hcol : ∀ j, Q j i₀ = u j)
    {σ μ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    let c : Fin n → ℝ := fun i => if i = i₀ then σ ^ 2 + μ ^ 2 else σ ^ 2
    orthDiag Q c = spikeCov σ μ u ∧
    orthDiag Q (fun i => (c i) ^ (-a)) = rank1Deflation σ μ a u ∧
    rank1Deflation σ μ a u = σ ^ (-2 * a) • rank1DeflationUnit σ μ a u

theorem mul_rank1Deflation_apply {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (σ μ a : ℝ) (u : Fin n → ℝ) :
    M * rank1Deflation σ μ a u =
      σ ^ (-2 * a) • M +
        ((σ ^ 2 + μ ^ 2) ^ (-a) - σ ^ (-2 * a)) • Matrix.vecMulVec (M.mulVec u) u

theorem rank1Deflation_mul_and_whitening_unique {n : ℕ} {σ μ : ℝ}
    {u : Fin n → ℝ} (hσ : 0 < σ) (hu : dotProduct u u = 1) :
    (∀ a b : ℝ, rank1Deflation σ μ a u * rank1Deflation σ μ b u =
        rank1Deflation σ μ (a + b) u) ∧
    (rank1Deflation σ μ (-1 / 2) u * rank1Deflation σ μ (-1 / 2) u = spikeCov σ μ u) ∧
    (rank1Deflation σ μ (1 / 2) u * spikeCov σ μ u * rank1Deflation σ μ (1 / 2) u = 1) ∧
    (∀ (v : Fin n → ℝ) (a : ℝ), 0 < μ → dotProduct v v = 1 → dotProduct u v = 0 →
      (rank1Deflation σ μ a u * spikeCov σ μ u * rank1Deflation σ μ a u = 1 ↔ a = 1 / 2))

theorem iso_muon_vs_rank1_spike_slowdown {m n : ℕ}
    {σ μ e₀ : ℝ} {a : Fin m → ℝ} {u v : Fin n → ℝ}
    (hσ : 0 < σ) (hμ : 0 ≤ μ) (he₀ : 0 < e₀)
    (ha : dotProduct a a = 1)
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) (huv : dotProduct u v = 0) :
    let r := Real.sqrt (σ ^ 2 + μ ^ 2)
    let C := spikeCov σ μ u
    let S_C := rank1Deflation σ μ (-1 / 2) u
    let R_half := rank1Deflation σ μ (1 / 2) u
    let E := (e₀ / r) • Matrix.vecMulVec a u + (e₀ / σ) • Matrix.vecMulVec a v
    let G := E * C
    let Eu := Matrix.vecMulVec a u
    let Ev := Matrix.vecMulVec a v
    let w_iso := r • u + σ • v
    let ρ_iso := Real.sqrt (r ^ 2 + σ ^ 2)
    let P_iso := Matrix.vecMulVec a (ρ_iso⁻¹ • w_iso)
    let S_iso := (e₀ / ρ_iso) • Matrix.vecMulVec w_iso w_iso
    let c_iso := Real.sqrt ((r ^ 4 + σ ^ 4) / (r ^ 2 + σ ^ 2))
    let P_r1 := Matrix.vecMulVec a ((Real.sqrt 2)⁻¹ • (u + v))
    let S_r1 := (e₀ / Real.sqrt 2) • Matrix.vecMulVec (u + v) (u + v)
    let D_r1 := P_r1 * R_half
    (S_C * S_C = C ∧
     frobInner (E * S_C) (E * S_C) = 2 * e₀ ^ 2 ∧
     frobInner (E * S_C) Eu = e₀ ∧
     frobInner (E * S_C) Ev = e₀ ∧
     G = e₀ • Matrix.vecMulVec a w_iso) ∧
    (IsRectPolar G P_iso S_iso ∧
     frobInner Eu P_iso = r / ρ_iso ∧
     frobInner Ev P_iso = σ / ρ_iso ∧
     frobInner Eu P_iso / frobInner Ev P_iso = r / σ ∧
     μ / σ < r / σ ∧
     (0 < μ → frobInner Ev P_iso < σ / μ) ∧
     (frobInner ((e₀ * r) • Eu) P_iso) / (frobInner ((e₀ * σ) • Ev) P_iso) = 1 + μ ^ 2 / σ ^ 2 ∧
     DataOpLe (1 : Matrix (Fin m) (Fin m) ℝ) S_C (c_iso⁻¹ • P_iso) 1 ∧
     frobInner ((e₀ * σ) • Ev) (c_iso⁻¹ • P_iso) ≤ e₀ * (σ ^ 2 / r ^ 2)) ∧
    (IsRectPolar (G * R_half) P_r1 S_r1 ∧
     DataOpLe (1 : Matrix (Fin m) (Fin m) ℝ) S_C D_r1 1 ∧
     frobInner ((e₀ * r) • Eu) (Matrix.vecMulVec a ((Real.sqrt 2 * r)⁻¹ • u)) = e₀ / Real.sqrt 2 ∧
     frobInner ((e₀ * σ) • Ev) (Matrix.vecMulVec a ((Real.sqrt 2 * σ)⁻¹ • v)) = e₀ / Real.sqrt 2 ∧
     D_r1 = Matrix.vecMulVec a ((Real.sqrt 2 * r)⁻¹ • u) +
       Matrix.vecMulVec a ((Real.sqrt 2 * σ)⁻¹ • v))

theorem rank1Deflation_fails_anisotropic_perp
    {c₀ c₁ c₂ : ℝ} (hc12 : c₁ ≠ c₂) :
    let e₀ : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![c₀, c₁, c₂]
    ∀ (α β τ : ℝ), 0 < τ →
      let R : Matrix (Fin 3) (Fin 3) ℝ :=
        α • (1 : Matrix (Fin 3) (Fin 3) ℝ) + β • Matrix.vecMulVec e₀ e₀
      R * C * R ≠ τ • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem mahalanobis_spike_m37_witness :
    (lnMean ![11, 9] = 10 ∧ lnVar ![11, 9] = 1 ∧
      dotProduct (![11, 9] : Fin 2 → ℝ) ![11, 9] = 202) ∧
    (let u : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
     let v : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
     let r := Real.sqrt (1 ^ 2 + 10 ^ 2)
     let ρ := Real.sqrt (r ^ 2 + 1 ^ 2)
     10 < r ∧ 1 / ρ < 1 / 10 ∧
     rank1Deflation 1 10 (1 / 2) u * spikeCov 1 10 u * rank1Deflation 1 10 (1 / 2) u = 1 ∧
     orthDiag (1 : Matrix (Fin 2) (Fin 2) ℝ)
       (fun i => (if i = 0 then 1 ^ 2 + 10 ^ 2 else 1 ^ 2) ^ (-(1 / 2 : ℝ))) =
       rank1Deflation 1 10 (1 / 2) u ∧
     (r / ρ) / (1 / ρ) = r ∧
     frobInner (((1 : ℝ) * 1) • Matrix.vecMulVec u v)
       (Matrix.vecMulVec u ((Real.sqrt 2 * 1)⁻¹ • v)) = 1 / Real.sqrt 2 ∧
     frobInner (((1 : ℝ) * r) • Matrix.vecMulVec u u)
       (Matrix.vecMulVec u ((Real.sqrt 2 * r)⁻¹ • u)) = 1 / Real.sqrt 2) ∧
    (∀ α β τ : ℝ, 0 < τ →
      let e₀ : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
      let R := α • (1 : Matrix (Fin 3) (Fin 3) ℝ) + β • Matrix.vecMulVec e₀ e₀
      R * Matrix.diagonal ![100, 4, 1] * R ≠ τ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (∀ (L : ℕ) (η : ℝ), 0 ≤ η → 1 ≤ L →
      let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
      let Sinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 1]
      let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
      let ΔW : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => (η / (L : ℝ)) • 1
      DataOpLe Sinv S (modProd (dims := fun _ => 2) (fun k => W k + ΔW k) L - modProd (dims := fun _ => 2) W L) (Real.exp η - 1))

```

### `M37` — M37 (`M37-R` | `M01 × O05 × O07 × O45` | Motivated by `P01`): — Rectangularity-Dependent Optimal Asymmetric Preconditioning, — Wide-Matrix Projector Derivative & Batch-Size No-Go T
*File*: `TheoryLab/NNSubRiemannian/M37WidePolarRiskAndBatchNoGo.lean` (728 lines | 10 theorems, 0 lemmas, 3 defs)

**Definitions**: `HasMatDerivAt`, `batchSignalFactor`, `oneStepRisk`

```lean
theorem rowspace_projector_hasDerivAt {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Ginv : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (Ginv' : Matrix (Fin m) (Fin m) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) {a₀ : ℝ}
    (hL : Lᵀ = L)
    (hA : HasMatDerivAt A (-(A a₀ * L)) a₀)
    (hGinv : HasMatDerivAt Ginv Ginv' a₀)
    (hinv_left : ∀ a, Ginv a * (A a * (A a)ᵀ) = 1)
    (hinv_right0 : (A a₀ * (A a₀)ᵀ) * Ginv a₀ = 1) :
    let Proj : ℝ → Matrix (Fin n) (Fin n) ℝ := fun a => (A a)ᵀ * Ginv a * A a
    HasMatDerivAt Proj (-(Proj a₀ * L * (1 - Proj a₀) + (1 - Proj a₀) * L * Proj a₀)) a₀

theorem wide_projector_curvature_cost_hasDerivAt {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (Proj : ℝ → Matrix (Fin n) (Fin n) ℝ) {b a₀ : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hP_symm : (Proj a₀)ᵀ = Proj a₀) (hP_idem : Proj a₀ * Proj a₀ = Proj a₀)
    (hP_deriv : HasMatDerivAt Proj
      (-(Proj a₀ * orthDiag Q (fun i => Real.log (c i)) * (1 - Proj a₀) +
        (1 - Proj a₀) * orthDiag Q (fun i => Real.log (c i)) * Proj a₀)) a₀) :
    let M := orthDiag Q (fun i => c i ^ (1 - 2 * b))
    let g' := -∑ i : Fin n, ∑ j : Fin n,
      (c i ^ (1 - 2 * b) - c j ^ (1 - 2 * b)) *
      (Real.log (c i) - Real.log (c j)) *
      (Qᵀ * Proj a₀ * Q) i j ^ 2
    HasDerivAt (fun a => Matrix.trace (M * Proj a)) g' a₀ ∧
    (b < 1 / 2 → g' ≤ 0) ∧
    (b < 1 / 2 → (∃ i j : Fin n, c i ≠ c j ∧ (Qᵀ * Proj a₀ * Q) i j ≠ 0) → g' < 0)

theorem tall_square_risk_minimizer_eq_b {mn B τ h b g₀ : ℝ} {f g : ℝ → ℝ}
    (hB : 0 < B) (hh : 0 < h)
    (hg : ∀ a, g a = g₀)
    (hf_max : ∀ a, a ≠ b → f a < f b) :
    ∀ a, a ≠ b → oneStepRisk mn B τ h f g b < oneStepRisk mn B τ h f g a

theorem wide_risk_minimizer_strictly_gt_b {mn B τ h b g' : ℝ} {f g : ℝ → ℝ}
    (hh : 0 < h) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hf_max : ∀ a ∈ Set.Icc (0 : ℝ) 1, f a ≤ f b)
    (hf_deriv : HasDerivAt f 0 b)
    (hg_anti : ∀ a ∈ Set.Icc (0 : ℝ) b, g b ≤ g a)
    (hg_deriv : HasDerivAt g g' b) (hg'_neg : g' < 0) :
    HasDerivAt (oneStepRisk mn B τ h f g) ((h ^ 2 / 2) * g') b ∧
    (h ^ 2 / 2) * g' < 0 ∧
    (∀ a ∈ Set.Icc (0 : ℝ) b, ∃ a' ∈ Set.Ioc b 1,
      oneStepRisk mn B τ h f g a' < oneStepRisk mn B τ h f g a) ∧
    (∀ aStar ∈ Set.Icc (0 : ℝ) 1,
      (∀ a ∈ Set.Icc (0 : ℝ) 1, oneStepRisk mn B τ h f g aStar ≤ oneStepRisk mn B τ h f g a) →
      b < aStar)

theorem fixed_step_batch_comparative_statics {mn B₁ B₂ τ h : ℝ} {f g : ℝ → ℝ}
    {S : Set ℝ} {a₁ a₂ : ℝ}
    (hB1 : 0 < B₁) (hB12 : B₁ < B₂) (hτ : 0 < τ) (hh : 0 < h)
    (ha1 : a₁ ∈ S) (ha2 : a₂ ∈ S)
    (hmin1 : ∀ a ∈ S, oneStepRisk mn B₁ τ h f g a₁ ≤ oneStepRisk mn B₁ τ h f g a)
    (hmin2 : ∀ a ∈ S, oneStepRisk mn B₂ τ h f g a₂ ≤ oneStepRisk mn B₂ τ h f g a) :
    f a₁ ≤ f a₂ ∧
    g a₁ ≤ g a₂ ∧
    (StrictAntiOn f S → a₂ ≤ a₁)

theorem lr_optimized_batch_size_nogo {mn B₁ B₂ τ : ℝ} {f g : ℝ → ℝ}
    (hB1 : 0 < B₁) (hB2 : 0 < B₂) :
    (∀ B : ℝ, 0 < B → ∀ a : ℝ, 0 < f a → 0 < g a →
      let hStar := batchSignalFactor B τ * f a / g a
      0 < hStar ∧
      oneStepRisk mn B τ hStar f g a =
        mn / 2 - (1 / (2 * (1 + τ ^ 2 / B))) * (f a ^ 2 / g a) ∧
      ∀ h : ℝ, oneStepRisk mn B τ hStar f g a ≤ oneStepRisk mn B τ h f g a) ∧
    (∀ (S : Set ℝ) (aStar : ℝ), (∀ a ∈ S, 0 < f a ∧ 0 < g a) → aStar ∈ S →
      ((∀ a ∈ S,
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f a / g a) f g a) ↔
       (∀ a ∈ S, f a ^ 2 / g a ≤ f aStar ^ 2 / g aStar)) ∧
      ((∀ a ∈ S,
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f a / g a) f g a) ↔
       (∀ a ∈ S,
          oneStepRisk mn B₂ τ (batchSignalFactor B₂ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₂ τ (batchSignalFactor B₂ τ * f a / g a) f g a)))

theorem m37_wide_polar_risk_witness :
    let c : Fin 2 → ℝ := ![4, 1]
    let Proj₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • !![4, 2; 2, 1]
    Proj₀ᵀ = Proj₀ ∧
    Proj₀ * Proj₀ = Proj₀ ∧
    (-∑ i : Fin 2, ∑ j : Fin 2,
      (c i ^ (1 - 2 * (0 : ℝ)) - c j ^ (1 - 2 * (0 : ℝ))) *
      (Real.log (c i) - Real.log (c j)) * Proj₀ i j ^ 2) = -(24 / 25 : ℝ) * Real.log 4 ∧
    -(24 / 25 : ℝ) * Real.log 4 < 0

theorem wide_projector_aligned_zero_deriv_counterexample :
    let c : Fin 2 → ℝ := ![4, 1]
    let Proj₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
    Proj₀ᵀ = Proj₀ ∧
    Proj₀ * Proj₀ = Proj₀ ∧
    (-∑ i : Fin 2, ∑ j : Fin 2,
      (c i ^ (1 - 2 * (0 : ℝ)) - c j ^ (1 - 2 * (0 : ℝ))) *
      (Real.log (c i) - Real.log (c j)) * Proj₀ i j ^ 2) = 0

theorem wide_projector_curvature_cost_deriv_uniform_bound {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (m l : Fin n → ℝ) {osc_m osc_l : ℝ}
    (hB_symm : Bᵀ = B) (hB_idem : B * B = B)
    (hm : ∀ i j : Fin n, |m i - m j| ≤ osc_m) (hl : ∀ i j : Fin n, |l i - l j| ≤ osc_l) :
    |∑ i : Fin n, ∑ j : Fin n, (m i - m j) * (l i - l j) * B i j ^ 2| ≤
      Matrix.trace B * osc_m * osc_l

theorem polar_alignment_kantorovich_zero_deriv_at_matched {f : ℝ → ℝ} {b κ : ℝ}
    (hκ : 1 ≤ κ) (hfb : 0 ≤ f b)
    (hsand : ∀ a : ℝ,
      (2 * Real.sqrt (κ ^ (-|a - b|)) / (1 + κ ^ (-|a - b|))) * f b ≤ f a ∧ f a ≤ f b) :
    HasDerivAt f 0 b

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

### `M39` — M39 (`M-SAMPLE-POLAR` | `M37 × O45 × O07 × D42` | Motivated by `P01`): — Same-Batch Covariance Estimation Breaks the Gaussian Batch-Size No-Go — via Posterior Spectral Shrinkage
*File*: `TheoryLab/NNSubRiemannian/M39SampleBatchPosteriorPolar.lean` (2514 lines | 14 theorems, 43 lemmas, 22 defs)

**Definitions**: `matComap`, `sqNormVec`, `dotVec`, `stdGaussPdf1`, `stdGaussDensity`, `stdGaussMeasure`, `householderVec`, `householderLM`, `eIdx`, `xiIdx`, `gaussE`, `gaussXi`, `sampleCov`, `sameBatchG`, `gVec`, `rVec`, `shrink`, `tauEig`, ... (+4 more)

```lean
theorem condExp_dot_eq_zero_of_orth {k : ℕ} {α : Type*} [mα : MeasurableSpace α]
    (u : Fin k → ℝ) (G : (Fin k → ℝ) → α)
    (hGm : Measurable G)
    (hGinv : u ≠ 0 → ∀ z, G (householderVec u z) = G z) :
    (stdGaussMeasure k)[fun z => dotVec u z | MeasurableSpace.comap G mα] =ᵐ[stdGaussMeasure k] 0

theorem same_batch_gaussian_posterior_condExp {m n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (i : Fin m) (j : Fin n) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let K := (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    let G := sameBatchG (m := m) X σ_w σ_ε
    μ[fun z => gaussE σ_w z i j | matComap G] =ᵐ[μ] fun z => (G z * K) i j

theorem same_batch_residual_covariance {m n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let K := (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    let R := fun z => gaussE σ_w z - sameBatchG (m := m) X σ_w σ_ε z * K
    ∫ z, R z i₁ j₁ * R z i₂ j₂ ∂μ =
      (if i₁ = i₂ then 1 else 0) * ((σ_ε ^ 2 / (N : ℝ)) * K j₁ j₂)

theorem same_batch_expected_risk_tower {m n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (P : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (hPm : ∀ i j, Measurable (fun M => P M i j))
    (hPbd : ∀ M, SpecLe (P M) 1)
    (Rmat : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let K := (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    let G := sameBatchG (m := m) X σ_w σ_ε
    ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE σ_w z - h • (P (fun i j => G z i j) * Rmat)) ^ 2 ∂μ =
      (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) -
        h * ∫ z, frobInner (G z * K) (P (fun i j => G z i j) * Rmat) ∂μ +
        (h ^ 2 / 2) * ∫ z, frobNorm (P (fun i j => G z i j) * Rmat) ^ 2 ∂μ

theorem cauchy_quadForm_nonneg_and_eq_zero_iff {n : ℕ} (σ u : Fin n → ℝ) (hσ : ∀ i, 0 ≤ σ i) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, (σ i * σ j / (σ i + σ j)) * u i * u j ∧
    ((∑ i : Fin n, ∑ j : Fin n, (σ i * σ j / (σ i + σ j)) * u i * u j) = 0 →
      ∀ c : ℝ, 0 < c → (∑ i : Fin n with σ i = c, u i) = 0)

theorem cauchy_comonotone_nonneg {n : ℕ} (σ τ l : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hτ : Monotone τ) (hl : Monotone l) :
    let Tt := Wᵀ * Matrix.diagonal τ * W
    let Lt := Wᵀ * Matrix.diagonal l * W
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i

theorem cauchy_anticomonotone_nonpos {n : ℕ} (σ τ l : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hτ : Antitone τ) (hl : Monotone l) :
    let Tt := Wᵀ * Matrix.diagonal τ * W
    let Lt := Wᵀ * Matrix.diagonal l * W
    ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i ≤ 0

theorem two_eigenvalue_exact_global_max {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    {b s_H s_L δ : ℝ} (hsL : 0 < s_L) (hLH : s_L < s_H) (hδ : 0 < δ)
    (hs : ∀ i, s i = s_L ∨ s i = s_H)
    (G : Matrix (Fin m) (Fin n) ℝ) (a : ℝ)
    (P_a P_star : Matrix (Fin m) (Fin n) ℝ) (S_a S_star : Matrix (Fin n) (Fin n) ℝ)
    (hpol_a : IsRectPolar (G * orthDiag Q (fun i => s i ^ (-a))) P_a S_a)
    (hpol_star : IsRectPolar (G * orthDiag Q (fun i => s i ^ (-(twoEigOpt b s_H s_L δ)))) P_star S_star) :
    let B₀ := G * orthDiag Q (fun i => s i ^ (-b) / (s i + δ))
    frobInner B₀ P_a ≤ frobInner B₀ P_star

theorem two_eigenvalue_bounds_and_mono_N {b s_H s_L σ_w σ_ε : ℝ}
    (hsL : 0 < s_L) (hLH : s_L < s_H) (hσw : 0 < σ_w) (hσε : 0 < σ_ε) :
    let δ : ℕ → ℝ := fun N => σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    (∀ N : ℕ, 0 < N →
      b + shrink s_L (δ N) < twoEigOpt b s_H s_L (δ N) ∧
      twoEigOpt b s_H s_L (δ N) < b + shrink s_H (δ N) ∧
      b + shrink s_H (δ N) < b + 1) ∧
    (∀ N₁ N₂ : ℕ, 0 < N₁ → N₁ < N₂ →
      twoEigOpt b s_H s_L (δ N₁) < twoEigOpt b s_H s_L (δ N₂)) ∧
    Tendsto (fun N : ℕ => twoEigOpt b s_H s_L (δ N)) atTop (nhds (b + 1))

theorem exponent_localization_of_const_g {f : ℝ → ℝ} {c₀ g₀ h b pMin pMax aStar : ℝ}
    (hh : 0 < h)
    (hinc : StrictMonoOn f (Set.Iic (b + pMin)))
    (hdec : StrictAntiOn f (Set.Ici (b + pMax)))
    (hopt : ∀ a : ℝ, c₀ - h * f aStar + h ^ 2 / 2 * g₀ ≤ c₀ - h * f a + h ^ 2 / 2 * g₀) :
    aStar ∈ Set.Icc (b + pMin) (b + pMax)

theorem wide_same_batch_curvature_cost_hasDerivAt {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (Proj : ℝ → Matrix (Fin n) (Fin n) ℝ) {b a₀ : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ i, 0 < s i) (hb : 0 < b)
    (hP_symm : (Proj a₀)ᵀ = Proj a₀) (hP_idem : Proj a₀ * Proj a₀ = Proj a₀)
    (hP_deriv : HasMatDerivAt Proj
      (-(Proj a₀ * orthDiag Q (fun i => Real.log (s i)) * (1 - Proj a₀) +
        (1 - Proj a₀) * orthDiag Q (fun i => Real.log (s i)) * Proj a₀)) a₀) :
    let M := orthDiag Q (fun i => s i ^ (-2 * b))
    let g' := -∑ i : Fin n, ∑ j : Fin n,
      (s i ^ (-2 * b) - s j ^ (-2 * b)) * (Real.log (s i) - Real.log (s j)) *
        (Qᵀ * Proj a₀ * Q) i j ^ 2
    HasDerivAt (fun a => (M * Proj a).trace) g' a₀ ∧
    0 ≤ g' ∧
    ((∃ i j, s i ≠ s j ∧ (Qᵀ * Proj a₀ * Q) i j ≠ 0) → 0 < g')

theorem wide_strict_downward_correction_fixed_h {f g : ℝ → ℝ} {c₀ h aRef df dg aStar : ℝ}
    (hh : 0 < h)
    (hf_deriv : HasDerivAt f df aRef) (hg_deriv : HasDerivAt g dg aRef)
    (hdf : df ≤ 0) (hdg : 0 < dg)
    (hf_anti : AntitoneOn f (Set.Ici aRef))
    (hg_mono : MonotoneOn g (Set.Ici aRef))
    (hopt : ∀ a : ℝ, c₀ - h * f aStar + h ^ 2 / 2 * g aStar ≤ c₀ - h * f a + h ^ 2 / 2 * g a) :
    aStar < aRef

theorem wide_strict_downward_correction_lr_opt {f g : ℝ → ℝ} {c₀ aRef df dg aStar : ℝ}
    (hf_pos : ∀ a, 0 < f a) (hg_pos : ∀ a, 0 < g a)
    (hf_deriv : HasDerivAt f df aRef) (hg_deriv : HasDerivAt g dg aRef)
    (hdf : df ≤ 0) (hdg : 0 < dg)
    (hf_anti : AntitoneOn f (Set.Ici aRef))
    (hg_mono : MonotoneOn g (Set.Ici aRef))
    (hopt : ∀ a : ℝ, c₀ - (1 / 2 : ℝ) * (f aStar ^ 2 / g aStar) ≤
      c₀ - (1 / 2 : ℝ) * (f a ^ 2 / g a)) :
    aStar < aRef

theorem m39_same_batch_wide_1x2_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 * Real.sqrt 2, Real.sqrt 2]
    let μ := stdGaussMeasure (1 * 2 + 1 * 2)
    let K := (sampleCov X + (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹
    let G := sameBatchG (m := 1) X 1 1
    let Rmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), 1]
    let R_exp : ℝ → ℝ → ℝ := fun h a =>
      ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE 1 z - h • (witnessP1x2 a (fun i j => G z i j) * Rmat)) ^ 2 ∂μ
    let f_exp : ℝ → ℝ := fun a => ∫ z, witnessF1x2 (G z 0 0) (G z 0 1) a ∂μ
    let g_exp : ℝ → ℝ := fun a => ∫ z, witnessG1x2 (G z 0 0) (G z 0 1) a ∂μ
    sampleCov X = Matrix.diagonal ![4, 1] ∧
    (∀ j : Fin 2, μ[fun z => gaussE 1 z 0 j | matComap G] =ᵐ[μ] fun z => (G z * K) 0 j) ∧
    (∫ z, (gaussE 1 z - G z * K) 0 0 * (gaussE 1 z - G z * K) 0 0 ∂μ = 1 / 9 ∧
     ∫ z, (gaussE 1 z - G z * K) 0 1 * (gaussE 1 z - G z * K) 0 1 ∂μ = 1 / 3) ∧
    (twoEigOpt (1 / 2) 4 1 (1 / 2) = 1 / 2 + Real.log 3 / Real.log 4 ∧
     7 / 6 < twoEigOpt (1 / 2) 4 1 (1 / 2) ∧
     twoEigOpt (1 / 2) 4 1 (1 / 2) < twoEigOpt (1 / 2) 4 1 (1 / 4) ∧
     twoEigOpt (1 / 2) 4 1 (1 / 4) < 25 / 18 ∧
     (25 / 18 : ℝ) < 3 / 2 ∧
     Tendsto (fun N : ℕ => twoEigOpt (1 / 2) 4 1 (1 / (N : ℝ))) atTop (nhds (3 / 2))) ∧
    (∀ h a, R_exp h a = 1 - h * f_exp a + h ^ 2 / 2 * g_exp a) ∧
    (∀ h > 0, ∀ aStar, (∀ a, R_exp h aStar ≤ R_exp h a) → aStar < twoEigOpt (1 / 2) 4 1 (1 / 2)) ∧
    (∀ aStar, (∀ a, 1 - (1 / 2 : ℝ) * (f_exp aStar ^ 2 / g_exp aStar) ≤
        1 - (1 / 2 : ℝ) * (f_exp a ^ 2 / g_exp a)) → aStar < twoEigOpt (1 / 2) 4 1 (1 / 2))

```

### `O45` — O45 (`O-1` | `O02 × O07 × O15 × O41 × E07`): — Asymmetric Preconditioned Polar Operators, Noise-Whitening Uniqueness, — Anisotropic Shaped Weight Decay & One-Sided Fiber Balance Br
*File*: `TheoryLab/NNSubRiemannian/O45AsymmetricPolarAndShapedWD.lean` (2044 lines | 21 theorems, 6 lemmas, 3 defs)

**Definitions**: `orthDiag`, `asymPolar2`, `vecNorm2`

```lean
theorem asymmetric_polar_universal_descent {m n : ℕ}
    (M P : Matrix (Fin m) (Fin n) ℝ) (Q S : Matrix (Fin n) (Fin n) ℝ)
    (d_a d_b : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hda : ∀ i, 0 < d_a i) (hdb : ∀ i, 0 < d_b i)
    (hpol : IsRectPolar (M * orthDiag Q d_a) P S) :
    let H_b := orthDiag Q d_b
    frobInner M (P * H_b) = ∑ i : Fin n, (d_b i / d_a i) * (Qᵀ * S * Q) i i ∧
    (∀ c_lo : ℝ, (∀ i, c_lo ≤ d_b i / d_a i) → c_lo * Matrix.trace S ≤ frobInner M (P * H_b)) ∧
    (∀ c_hi : ℝ, (∀ i, d_b i / d_a i ≤ c_hi) → frobInner M (P * H_b) ≤ c_hi * Matrix.trace S) ∧
    0 ≤ frobInner M (P * H_b) ∧
    (M ≠ 0 → 0 < frobInner M (P * H_b))

theorem symmetric_polar_monotone_1x2 {r x₁ y₁ x₂ y₂ : ℝ} (_hr : 0 < r)
    (h1 : (r * x₁) ^ 2 + y₁ ^ 2 > 0) (h2 : (r * x₂) ^ 2 + y₂ ^ 2 > 0) :
    let d1 := asymPolar2 r r x₁ y₁
    let d2 := asymPolar2 r r x₂ y₂
    0 ≤ (x₂ - x₁) * (d2.1 - d1.1) + (y₂ - y₁) * (d2.2 - d1.2)

theorem asymmetric_polar_symm_jac_det {r_a r_b x y : ℝ}
    (hra : 0 < r_a) (_hrb : 0 < r_b) (hρsq : 0 < (r_a * x) ^ 2 + y ^ 2) :
    let u := r_a * x
    let ρ := Real.sqrt (u ^ 2 + y ^ 2)
    let j11 := r_a * r_b * y ^ 2 / ρ ^ 3
    let j12 := -(r_b * u * y) / ρ ^ 3
    let j21 := -(r_a * u * y) / ρ ^ 3
    let j22 := u ^ 2 / ρ ^ 3
    HasDerivAt (fun t => (asymPolar2 r_a r_b t y).1) j11 x ∧
    HasDerivAt (fun t => (asymPolar2 r_a r_b x t).1) j12 y ∧
    HasDerivAt (fun t => (asymPolar2 r_a r_b t y).2) j21 x ∧
    HasDerivAt (fun t => (asymPolar2 r_a r_b x t).2) j22 y ∧
    j11 * j22 - ((j12 + j21) / 2) ^ 2 = -((r_a - r_b) ^ 2 / 4) * (u ^ 2 * y ^ 2 / ρ ^ 6) ∧
    (j11 * j22 - ((j12 + j21) / 2) ^ 2 < 0 ↔ r_a ≠ r_b ∧ x ≠ 0 ∧ y ≠ 0)

theorem asymmetric_polar_equilibration_and_three_line_intersection
    {κ a b x y ρ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≠ 1) (hx : x ≠ 0) (hy : y ≠ 0) (hρ : 0 < ρ) :
    let xdot := -(κ ^ (1 - a - b) * x) / ρ
    let ydot := -y / ρ
    xdot / x - ydot / y = (1 - κ ^ (1 - (a + b))) / ρ ∧
    (xdot / x - ydot / y = 0 ↔ a + b = 1) ∧
    ((a = 1 / 2 ∧ a = b ∧ a + b = 1) ↔ (a = 1 / 2 ∧ b = 1 / 2))

theorem right_precond_noise_whitening_unique {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) {τ a : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc : ∀ i, 0 < c i) (hτ : 0 < τ) :
    let C := orthDiag Q c
    let H_a := orthDiag Q (fun i => c i ^ (-a))
    H_a * (τ • C) * H_a = τ • orthDiag Q (fun i => c i ^ (1 - 2 * a)) ∧
    (a = 1 / 2 → H_a * (τ • C) * H_a = τ • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    ((∃ i j : Fin n, c i ≠ c j) →
      (H_a * (τ • C) * H_a = τ • (1 : Matrix (Fin n) (Fin n) ℝ) ↔ a = 1 / 2))

theorem anisotropic_shaped_wd_inverse_ball {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W O : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {η lam s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hr : ∀ i, 0 < r i) (hη : 0 < η) (hlam : 0 < lam) (hs : 0 ≤ s)
    (hO : ∀ t, SpecLe (O t) 1)
    (hstep : ∀ t, W (t + 1) =
      W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)) - (η * s) • (O t * orthDiag Q r)) :
    let R := orthDiag Q r
    let q : Fin n → (Fin n → ℝ) := fun i j => Q j i
    (∀ i : Fin n, η * lam * r i ^ 2 ≤ 1 → ∀ t : ℕ,
      vecNorm2 ((W t).mulVec (q i)) ≤
        (1 - η * lam * r i ^ 2) ^ t * vecNorm2 ((W 0).mulVec (q i)) +
        (s / (lam * r i)) * (1 - (1 - η * lam * r i ^ 2) ^ t)) ∧
    (∀ i : Fin n, η * lam * r i ^ 2 ≤ 1 →
      vecNorm2 ((W 0 * R).mulVec (q i)) ≤ s / lam →
      ∀ t : ℕ, vecNorm2 ((W t * R).mulVec (q i)) ≤ s / lam) ∧
    ((∀ i : Fin n, η * lam * r i ^ 2 ≤ 1) →
      (∀ i : Fin n, vecNorm2 ((W 0 * R).mulVec (q i)) ≤ s / lam) →
      ∀ t : ℕ, frobInner (W t * R) (W t * R) ≤ (n : ℝ) * (s / lam) ^ 2)

theorem anisotropic_shaped_wd_divergence {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {η lam : ℝ} (hQ2 : Qᵀ * Q = 1)
    (hstep : ∀ t, W (t + 1) = W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)))
    (i : Fin n) (hdiv : 2 < η * lam * r i ^ 2) :
    let q : Fin n → ℝ := fun j => Q j i
    1 < |1 - η * lam * r i ^ 2| ∧
    ∀ t : ℕ,
      (W t).mulVec q = (1 - η * lam * r i ^ 2) ^ t • ((W 0).mulVec q) ∧
      vecNorm2 ((W t).mulVec q) = |1 - η * lam * r i ^ 2| ^ t * vecNorm2 ((W 0).mulVec q)

theorem anisotropic_shaped_wd_tendsto_atTop {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {η lam : ℝ} (hQ2 : Qᵀ * Q = 1)
    (hstep : ∀ t, W (t + 1) = W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)))
    (i : Fin n) (hdiv : 2 < η * lam * r i ^ 2)
    (hinit : (W 0).mulVec (fun j => Q j i) ≠ 0) :
    Filter.Tendsto (fun t : ℕ => vecNorm2 ((W t).mulVec (fun j => Q j i)))
      Filter.atTop Filter.atTop

theorem shaped_wd_operator_norm_exceeds_one_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
    let O₀ : Matrix (Fin 1) (Fin 2) ℝ := !![0, -1]
    let O₁ : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 0]
    let X₀ : Matrix (Fin 1) (Fin 2) ℝ := 0
    let X₁ := X₀ * (1 - A) - O₀ * A
    let X₂ := X₁ * (1 - A) - O₁ * A
    SpecLe O₀ 1 ∧ SpecLe O₁ 1 ∧
    X₂ = !![1, (1 / 4 : ℝ)] ∧
    frobInner X₂ X₂ = 17 / 16 ∧ (1 : ℝ) < frobInner X₂ X₂

theorem shaped_wd_stationary_variance_cancellation {η lam r s v : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hr : 0 < r) (hstab : η * lam * r ^ 2 < 2) :
    (η ^ 2 * s ^ 2 * r ^ 2 * v) / (1 - (1 - η * lam * r ^ 2) ^ 2) =
      (η * s ^ 2 * v) / (lam * (2 - η * lam * r ^ 2))

theorem asymmetric_polar_weighted_monotonicity {m n : ℕ}
    (M₁ M₂ P₁ P₂ : Matrix (Fin m) (Fin n) ℝ) (Q S₁ S₂ : Matrix (Fin n) (Fin n) ℝ)
    (d_a d_b : Fin n → ℝ)
    (hQ2 : Qᵀ * Q = 1) (hdb : ∀ i, 0 < d_b i)
    (hpol₁ : IsRectPolar (M₁ * orthDiag Q d_a) P₁ S₁)
    (hpol₂ : IsRectPolar (M₂ * orthDiag Q d_a) P₂ S₂) :
    let R := orthDiag Q d_b
    let Tinv := orthDiag Q (fun i => d_a i / d_b i)
    0 ≤ frobInner (M₁ - M₂) ((P₁ * R - P₂ * R) * Tinv)

theorem asymmetric_polar_frob_monotone_iff {m n : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin n) (Fin n) ℝ) (d_a d_b : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hda : ∀ i, 0 < d_a i) (hdb : ∀ i, 0 < d_b i) :
    let H := orthDiag Q d_a
    let R := orthDiag Q d_b
    ((∃ α : ℝ, 0 < α ∧ ∀ i, d_b i / d_a i = α) →
      ∀ (M₁ M₂ P₁ P₂ : Matrix (Fin m) (Fin n) ℝ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ),
        IsRectPolar (M₁ * H) P₁ S₁ → IsRectPolar (M₂ * H) P₂ S₂ →
        0 ≤ frobInner (M₁ - M₂) (P₁ * R - P₂ * R)) ∧
    ((∃ i₀ j₀ : Fin n, d_b i₀ / d_a i₀ ≠ d_b j₀ / d_a j₀) →
      ∃ (M₁ M₂ P₁ P₂ : Matrix (Fin m) (Fin n) ℝ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ),
        IsRectPolar (M₁ * H) P₁ S₁ ∧ IsRectPolar (M₂ * H) P₂ S₂ ∧
        frobInner (M₁ - M₂) (P₁ * R - P₂ * R) < 0)

theorem asymmetric_polar_kantorovich_alignment {m n : ℕ}
    (M P P_R : Matrix (Fin m) (Fin n) ℝ) (Q S S_R : Matrix (Fin n) (Fin n) ℝ)
    (d_a d_b : Fin n → ℝ) {ℓ u : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hda : ∀ i, 0 < d_a i) (hdb : ∀ i, 0 < d_b i)
    (hℓ : 0 < ℓ) (hbound : ∀ i, ℓ ≤ d_b i / d_a i ∧ d_b i / d_a i ≤ u)
    (hpol : IsRectPolar (M * orthDiag Q d_a) P S)
    (hpolR : IsRectPolar (M * orthDiag Q d_b) P_R S_R) :
    let R := orthDiag Q d_b
    (2 * Real.sqrt (ℓ * u) / (ℓ + u)) * Matrix.trace S_R ≤ frobInner M (P * R) ∧
    frobInner M (P * R) ≤ Matrix.trace S_R

theorem deterministic_asymmetric_polar_conjugacy {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (E P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {η a b : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hpol : ∀ t, IsRectPolar (E t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t, E (t + 1) = E t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let Y : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => E t * orthDiag Q (fun i => c i ^ b)
    (∀ t, Y (t + 1) = Y t - η • P t) ∧
    (∀ t, IsRectPolar (Y t * orthDiag Q (fun i => c i ^ (1 - a - b))) (P t) (S t))

theorem ordinary_muon_breaks_general_balance_2x2 {η : ℝ} :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, (1 : ℝ)]
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let W₁' := S + η • U
    let W₂' := S + η • U
    imbalance S S = 0 ∧
    IsPolarDecomp (horizStep1 S U) U (Matrix.diagonal ![1, (2 : ℝ)]) ∧
    IsPolarDecomp (horizStep2 S U) U S ∧
    imbalance W₁' W₂' = !![0, -(2 * η); -(2 * η), 0] ∧
    (η ≠ 0 → imbalance W₁' W₂' ≠ 0)

theorem one_sided_right_precond_breaks_balance_2x2 {r₁ r₂ η : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![r₁, r₂]
    let W₁' := W₁ + η • (U * R)
    let W₂' := W₂ + η • (U * R)
    IsPolarDecomp (horizStep1 W₂ U * R) U R ∧
    IsPolarDecomp (horizStep2 W₁ U * R) U R ∧
    imbalance W₁ W₂ = 0 ∧
    imbalance W₁' W₂' = Matrix.diagonal ![-(r₁ ^ 2 - r₂ ^ 2) * η ^ 2, (r₁ ^ 2 - r₂ ^ 2) * η ^ 2] ∧
    (r₁ ≠ r₂ → η ≠ 0 → imbalance W₁' W₂' ≠ 0)

theorem asymmetric_polar_kantorovich_sharp_witness {m n : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin n) (Fin n) ℝ) (d_a d_b : Fin n → ℝ)
    {i_lo i_hi : Fin n} (hne : i_lo ≠ i_hi)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hda : ∀ i, 0 < d_a i) (hdb : ∀ i, 0 < d_b i) :
    let H := orthDiag Q d_a
    let Hinv := orthDiag Q (fun i => (d_a i)⁻¹)
    let R := orthDiag Q d_b
    let ℓ := d_b i_lo / d_a i_lo
    let u := d_b i_hi / d_a i_hi
    let c_lo := Real.sqrt (u / (ℓ + u))
    let c_hi := Real.sqrt (ℓ / (ℓ + u))
    let z : Fin n → ℝ := fun k => c_lo * Q k i_lo + c_hi * Q k i_hi
    let w : Fin m → ℝ := fun i => if i = ⟨0, hm⟩ then 1 else 0
    let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j => w i * z j) * Hinv
    let P : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j => w i * z j)
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => z i * z j)
    let Tz : Fin n → ℝ := fun k => (c_lo * ℓ) * Q k i_lo + (c_hi * u) * Q k i_hi
    let ρ := Real.sqrt (ℓ * u)
    let P_R : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j => w i * (Tz j / ρ))
    let S_R : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => Tz i * Tz j / ρ)
    IsRectPolar (M * H) P S ∧
    IsRectPolar (M * R) P_R S_R ∧
    Matrix.trace S_R = ρ ∧
    frobInner M (P * R) = (2 * Real.sqrt (ℓ * u) / (ℓ + u)) * Matrix.trace S_R

theorem shaped_wd_frob_ball_not_invariant_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 1 / 4]
    let As : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 1 / 2]
    let X₀ : Matrix (Fin 1) (Fin 2) ℝ := !![0, Real.sqrt 2]
    let O₀ : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 0]
    let X₁ := X₀ * (1 - A) - O₀ * As
    As * As = A ∧
    SpecLe O₀ 1 ∧
    frobInner X₀ X₀ = 2 ∧
    frobInner X₁ X₁ = 17 / 8 ∧
    (2 : ℝ) < frobInner X₁ X₁

theorem shaped_wd_martingale_variance_recursion {η lam r s v : ℝ} (E : ℕ → ℝ)
    (hη : 0 < η) (hlam : 0 < lam) (hr : 0 < r)
    (hd2 : η * lam * r ^ 2 < 2)
    (hstep : ∀ t, E (t + 1) = (1 - η * lam * r ^ 2) ^ 2 * E t + (η * s * r) ^ 2 * v) :
    let d := η * lam * r ^ 2
    let E_star := η * s ^ 2 * v / (lam * (2 - d))
    (∀ t, E t - E_star = ((1 - d) ^ 2) ^ t * (E 0 - E_star)) ∧
    Filter.Tendsto E Filter.atTop (nhds E_star)

theorem two_sided_right_precond_balance_necessary_iff {n : ℕ}
    (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ) :
    (∀ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 → Uᵀ * U = 1 →
      U * (R₁ * R₁) * Uᵀ = R₂ * R₂) ↔
    ∃ c : ℝ, R₁ * R₁ = c • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      R₂ * R₂ = c • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem o45_asymmetric_polar_and_shaped_wd_witness :
    let d1 := asymPolar2 (1 / 16) (1 / 2) 64 3
    let d2 := asymPolar2 (1 / 16) (1 / 2) 96 8
    d1 = (2 / 5, 3 / 5) ∧
    d2 = (3 / 10, 4 / 5) ∧
    (96 - 64 : ℝ) * (d2.1 - d1.1) + (8 - 3 : ℝ) * (d2.2 - d1.2) = -11 / 5 ∧
    (96 - 64 : ℝ) * (d2.1 - d1.1) + (8 - 3 : ℝ) * (d2.2 - d1.2) < 0 ∧
    imbalance ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 10 : ℝ) • (!![0, 1; -1, 0] * Matrix.diagonal ![(2 : ℝ), 1]))
              ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 10 : ℝ) • (!![0, 1; -1, 0] * Matrix.diagonal ![(2 : ℝ), 1])) =
      Matrix.diagonal ![(-3 / 100 : ℝ), 3 / 100] ∧
    (1 : ℝ) < |(1 : ℝ) - 3|

```

### `O46` — O46 (`O46-R` | `O41 × O44 × O45 × E07` | Motivated by `P01`): — Wide Asymmetric Polar Descent: Nonconvex Coercive Even Lyapunov Potential, Asymptotic Sign Reversal, — Sharp Top-`m`
*File*: `TheoryLab/NNSubRiemannian/O46WideAsymmetricPolarTwoCycle.lean` (1695 lines | 7 theorems, 0 lemmas, 0 defs)

```lean
theorem wide_polar_lyapunov_descent_and_sign_reversal {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam k : Fin n → ℝ)
    (Z P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {η s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s)
    (hpol : ∀ t, IsRectPolar (Z t * orthDiag Q (fun i => Real.sqrt (k i))) (P t) (S t))
    (hstep : ∀ t, Z (t + 1) =
      Z t * (1 - orthDiag Q lam) - (η * s) • (P t * orthDiag Q (fun i => Real.sqrt (k i)))) :
    let Λs := orthDiag Q (fun i => Real.sqrt (lam i))
    let V : ℕ → ℝ := fun t =>
      frobInner (Z t) (Z t) - (1 / 2) * frobInner (Z t * Λs) (Z t * Λs) -
      (η * s) * Matrix.trace (S t)
    (∀ t : ℕ, V (t + 1) - V t ≤
      -(1 / 2) * frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs)) ∧
    (∀ t : ℕ, -((η * s) ^ 2 / 2) * ∑ i : Fin n, (k i / (2 - lam i)) ≤ V t) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs) ≤
        2 * (V 0 + ((η * s) ^ 2 / 2) * ∑ i : Fin n, (k i / (2 - lam i)))) ∧
    Filter.Tendsto (fun t : ℕ => frobInner (Z t + Z (t + 1)) (Z t + Z (t + 1)))
      Filter.atTop (nhds 0)

theorem wide_polar_two_cycle_classification_and_top_m_minimum {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam k : Fin n → ℝ)
    {η s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s) :
    let Λ := orthDiag Q lam
    let Λs := orthDiag Q (fun i => Real.sqrt (lam i))
    let Ks := orthDiag Q (fun i => Real.sqrt (k i))
    let B := orthDiag Q (fun i => 2 - lam i)
    let Binv := orthDiag Q (fun i => (2 - lam i)⁻¹)
    (∀ (Z P : Matrix (Fin m) (Fin n) ℝ),
      Z * (1 - Λ) - (η * s) • (P * Ks) = -Z ↔ Z * B = (η * s) • (P * Ks)) ∧
    (∀ (S : Finset (Fin n)) (P_S : Matrix (Fin m) (Fin n) ℝ),
      SpecLe P_S 1 →
      P_Sᵀ * P_S = orthDiag Q (fun i => if i ∈ S then (1 : ℝ) else 0) →
      let Z_S := (η * s) • (P_S * Ks * Binv)
      let S_mat := (η * s) • orthDiag Q (fun i => if i ∈ S then k i / (2 - lam i) else 0)
      IsRectPolar (Z_S * Ks) P_S S_mat ∧
      Z_S * (1 - Λ) - (η * s) • (P_S * Ks) = -Z_S ∧
      frobInner Z_S Z_S - (1 / 2) * frobInner (Z_S * Λs) (Z_S * Λs) - (η * s) * Matrix.trace S_mat =
        -((η * s) ^ 2 / 2) * ∑ i ∈ S, (k i / (2 - lam i)))

theorem wide_polar_1xn_saddle_and_local_contraction {n : ℕ} (hn : 0 < n)
    (lam k : Fin n → ℝ)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1) (hk : ∀ i, 0 < k i)
    (htop : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → k i / (2 - lam i) < k ⟨0, hn⟩ / (2 - lam ⟨0, hn⟩)) :
    let b : Fin n → ℝ := fun i => 2 - lam i
    let μ : Fin n → ℝ := fun i => k i / b i
    (∀ j : Fin n, j ≠ ⟨0, hn⟩ → 1 < 1 + b ⟨0, hn⟩ * (μ ⟨0, hn⟩ / μ j - 1)) ∧
    (∀ i : Fin n, i ≠ ⟨0, hn⟩ → |1 + b i * (μ i / μ ⟨0, hn⟩ - 1)| < 1)

theorem wide_polar_1xn_global_top_mode_convergence {n : ℕ} (hn : 0 < n)
    (lam k : Fin n → ℝ) (Y : ℕ → (Fin n → ℝ)) {η s : ℝ}
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s)
    (htop : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → k i / (2 - lam i) < k ⟨0, hn⟩ / (2 - lam ⟨0, hn⟩))
    (hY0_ne : ∀ t : ℕ, Y t ⟨0, hn⟩ ≠ 0)
    (hstep : ∀ t i, Y (t + 1) i =
      (1 - lam i) * Y t i - (η * s) * (k i * Y t i / vecNorm2 (fun j => k j * Y t j))) :
    let b : Fin n → ℝ := fun i => 2 - lam i
    let μ : Fin n → ℝ := fun i => k i / b i
    let α : ℕ → ℝ := fun t => (η * s) / vecNorm2 (fun j => k j * Y t j)
    Filter.Tendsto α Filter.atTop (nhds (1 / μ ⟨0, hn⟩)) ∧
    (∀ i : Fin n, i ≠ ⟨0, hn⟩ → Filter.Tendsto (fun t => Y t i) Filter.atTop (nhds 0)) ∧
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Filter.Tendsto (fun t => (-1 : ℝ) ^ t * Y t ⟨0, hn⟩) Filter.atTop
        (nhds (σ * (η * s / b ⟨0, hn⟩))))

theorem wide_polar_lyapunov_nonconvex_1d {b k c : ℝ} (hb : 0 < b) (hk : 0 < k) (hc : 0 < c) :
    let V : ℝ → ℝ := fun z => (b / 2) * z ^ 2 - c * Real.sqrt k * |z|
    let z := c * Real.sqrt k / (2 * b)
    V z = V (-z) ∧
    (1 / 2 : ℝ) * V z + (1 / 2 : ℝ) * V (-z) < V ((1 / 2 : ℝ) * z + (1 / 2 : ℝ) * (-z))

theorem wide_polar_sharp_top_m_floor_and_classification {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam k : Fin n → ℝ)
    (Z P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {η s : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1) (hk : ∀ i, 0 < k i)
    (hη : 0 < η) (hs : 0 < s)
    (hpol : IsRectPolar (Z * orthDiag Q (fun i => Real.sqrt (k i))) P S) :
    let Λ := orthDiag Q lam
    let Λs := orthDiag Q (fun i => Real.sqrt (lam i))
    let Ks := orthDiag Q (fun i => Real.sqrt (k i))
    let μ : Fin n → ℝ := fun i => k i / (2 - lam i)
    let M := orthDiag Q μ
    let V := frobInner Z Z - (1 / 2) * frobInner (Z * Λs) (Z * Λs) - (η * s) * Matrix.trace S
    (∀ (T : Finset (Fin n)) (τ : ℝ), T.card = m → 0 ≤ τ →
      (∀ i ∈ T, τ ≤ μ i) → (∀ i ∉ T, μ i ≤ τ) →
      -((η * s) ^ 2 / 2) * ∑ i ∈ T, μ i ≤ V) ∧
    (Z * (1 - Λ) - (η * s) • (P * Ks) = -Z →
      S = (η * s) • (Pᵀ * P * M) ∧ (Pᵀ * P) * M = M * (Pᵀ * P))

theorem wide_polar_1xn_zero_hit_counterexample :
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let k : Fin 2 → ℝ := ![2, 1]
    let Y₀ : Fin 2 → ℝ := ![Real.sqrt 15 / 2, 1]
    let step : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y i =>
      (1 - lam i) * y i - (k i * y i / vecNorm2 (fun j => k j * y j))
    let Y : ℕ → Fin 2 → ℝ := Nat.rec Y₀ (fun _ prev => step prev)
    Y 0 0 ≠ 0 ∧
    vecNorm2 (fun j => k j * Y 0 j) = 4 ∧
    Y 1 0 = 0 ∧
    Y 1 1 = 1 / 4 ∧
    (∀ t ≥ 1, Y t 0 = 0)

```

### `O47` — O47 (`O-1` | `O02 × O05 × O15 × O41 × O44 × O45`): — Non-Aligned `(a, b)` Asymmetric Polar Dynamics, Hidden Lyapunov No-Limit-Cycle Theorem, — Pareto Frontier `(1/2, b)` vs. `(b, b
*File*: `TheoryLab/NNSubRiemannian/O47AsymmetricPolarParetoAndCycles.lean` (1309 lines | 11 theorems, 0 lemmas, 2 defs)

**Definitions**: `trueLoss`, `asymLyap`

```lean
theorem asymPolar_metric_coord_reduction {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {a b η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hpol : IsRectPolar (R * orthDiag Q (fun i => c i ^ (1 - a))) P S) :
    let Rtilde := R * orthDiag Q (fun i => c i ^ b)
    let R' := R - η • (P * orthDiag Q (fun i => c i ^ (-b)))
    R' * orthDiag Q (fun i => c i ^ b) = Rtilde - η • P ∧
    IsRectPolar (Rtilde * orthDiag Q (fun i => c i ^ (1 - (a + b)))) P S

theorem asymPolar_sum_invariance {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R₁ R₂ P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {a₁ b₁ a₂ b₂ η : ℝ} (_hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hsum : a₁ + b₁ = a₂ + b₂)
    (hinit : R₂ 0 = R₁ 0 * orthDiag Q (fun i => c i ^ (b₁ - b₂)))
    (hpol₁ : ∀ t, IsRectPolar (R₁ t * orthDiag Q (fun i => c i ^ (1 - a₁))) (P t) (S t))
    (hstep₁ : ∀ t, R₁ (t + 1) = R₁ t - η • (P t * orthDiag Q (fun i => c i ^ (-b₁))))
    (hstep₂ : ∀ t, R₂ (t + 1) = R₂ t - η • (P t * orthDiag Q (fun i => c i ^ (-b₂)))) :
    ∀ t : ℕ,
      R₂ t = R₁ t * orthDiag Q (fun i => c i ^ (b₁ - b₂)) ∧
      R₁ t * orthDiag Q (fun i => c i ^ b₁) = R₂ t * orthDiag Q (fun i => c i ^ b₂) ∧
      IsRectPolar (R₂ t * orthDiag Q (fun i => c i ^ (1 - a₂))) (P t) (S t)

theorem asymPolar_equilibration_line_isotropic_muon {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {a b η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hline : a + b = 1)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t, R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let Rtilde := fun t => R t * orthDiag Q (fun i => c i ^ b)
    (∀ t, Rtilde (t + 1) = Rtilde t - η • P t ∧ IsRectPolar (Rtilde t) (P t) (S t))

theorem asymPolar_lyapunov_one_step {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {a b η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hpol : IsRectPolar (R * orthDiag Q (fun i => c i ^ (1 - a))) P S) :
    asymLyap Q c a b (R - η • (P * orthDiag Q (fun i => c i ^ (-b)))) -
      asymLyap Q c a b R =
    -η * Matrix.trace S +
      (η ^ 2 / 2) * frobInner P (P * orthDiag Q (fun i => c i ^ (1 - (a + b))))

theorem asymPolar_lyapunov_and_loss_hasDerivAt {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {a b t : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hderiv : ∀ i j, HasDerivAt (fun s => R s i j) ((-(P * orthDiag Q (fun k => c k ^ (-b)))) i j) t)
    (hpol : IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) P S) :
    HasDerivAt (fun s => asymLyap Q c a b (R s)) (-(Matrix.trace S)) t ∧
    HasDerivAt (fun s => trueLoss Q c (R s))
      (-(frobInner (R t * orthDiag Q c) (P * orthDiag Q (fun i => c i ^ (-b))))) t ∧
    (R t ≠ 0 → -(Matrix.trace S) < 0 ∧
      -(frobInner (R t * orthDiag Q c) (P * orthDiag Q (fun i => c i ^ (-b)))) < 0)

theorem asymPolar_continuous_no_limit_cycle {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : ℝ → Matrix (Fin m) (Fin n) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {a b t₀ T : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i) (hT : 0 < T)
    (hderiv : ∀ t i j, HasDerivAt (fun s => R s i j) ((-(P t * orthDiag Q (fun k => c k ^ (-b)))) i j) t)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hper : R (t₀ + T) = R t₀) :
    ∀ t ∈ Set.Icc t₀ (t₀ + T), R t = 0

theorem asymPolar_nonaligned_global_exp_conv {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi)
    (R P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t,
      let κ := c_hi / c_lo
      let rMin : ℝ := (min m n : ℝ)
      let α : ℝ := 1 / (rMin * κ ^ |1 - (a + b)|)
      let q : ℝ := Real.sqrt (1 - α / 4)
      let w_min : ℝ := min (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let w_max : ℝ := max (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let η := (Real.sqrt (2 * w_min * asymLyap Q c a b (R 0)) / (2 * w_max * rMin)) * q ^ t
      R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let κ := c_hi / c_lo
    let rMin : ℝ := (min m n : ℝ)
    let α : ℝ := 1 / (rMin * κ ^ |1 - (a + b)|)
    ∀ t : ℕ,
      asymLyap Q c a b (R t) ≤ (1 - α / 4) ^ t * asymLyap Q c a b (R 0) ∧
      trueLoss Q c (R t) ≤ κ ^ |a - b| * (1 - α / 4) ^ t * trueLoss Q c (R 0)

theorem asymPolar_fixed_step_absorbing_ball {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi) (hη : 0 < η)
    (R P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t, R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let p := 1 - (a + b)
    let rMin : ℝ := (min m n : ℝ)
    let w_min : ℝ := min (c_lo ^ p) (c_hi ^ p)
    let w_max : ℝ := max (c_lo ^ p) (c_hi ^ p)
    let B' : ℝ := (η ^ 2 * rMin / 2) * (rMin * w_max ^ 2 / w_min + w_max)
    let δ : ℝ := (η ^ 2 / 2) * rMin * w_max
    (∀ t, asymLyap Q c a b (R t) > B' → asymLyap Q c a b (R (t + 1)) ≤ asymLyap Q c a b (R t) - δ) ∧
    (∀ t, asymLyap Q c a b (R t) ≤ B' → asymLyap Q c a b (R (t + 1)) ≤ B') ∧
    (∃ T ≤ Nat.ceil (asymLyap Q c a b (R 0) / δ), ∀ t ≥ T, asymLyap Q c a b (R t) ≤ B')

theorem asymPolar_exact_period2_cycle {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (u : Fin m → ℝ) (i₀ : Fin n) {a b η : ℝ}
    (_hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i) (hη : 0 < η)
    (hu : dotProduct u u = 1) :
    let q : Fin n → ℝ := fun j => Q j i₀
    let E : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun r s => u r * q s
    let R : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => ((-1 : ℝ) ^ t * (η / 2) * c i₀ ^ (-b)) • E
    let P : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => ((-1 : ℝ) ^ t) • E
    let S : ℕ → Matrix (Fin n) (Fin n) ℝ := fun _ => ((η / 2) * c i₀ ^ (1 - (a + b))) • Matrix.of fun r s => q r * q s
    (∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t)) ∧
    (∀ t, R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) ∧
    (∀ t, R (t + 2) = R t ∧ R 1 ≠ R 0) ∧
    (∀ t, asymLyap Q c a b (R t) = (η ^ 2 / 8) * c i₀ ^ (1 - (a + b)) ∧
          trueLoss Q c (R t) = (η ^ 2 / 8) * c i₀ ^ (1 - 2 * b))

theorem asymPolar_pareto_frontier_and_cap {κ b η lam rMin : ℝ}
    (hκ : 1 < κ) (_hb0 : 0 ≤ b) (hb1 : b < 1 / 2)
    (hη : 0 < η) (hlam : 0 < lam) (hrMin : 1 ≤ rMin) :
    let α₁ := 1 / (4 * rMin * κ ^ (1 / 2 - b))
    let α₂ := 1 / (4 * rMin * κ ^ (1 - 2 * b))
    (η * lam * κ ^ (2 * b) < 2 ↔ b < Real.log (2 / (η * lam)) / (2 * Real.log κ)) ∧
    (η * lam * κ ^ (2 * b) ≤ 1 ↔ b ≤ Real.log (1 / (η * lam)) / (2 * Real.log κ)) ∧
    (κ ^ (1 / 2 - b) < κ ^ (1 - 2 * b) ∧ κ ^ (1 - 2 * b) = (κ ^ (1 / 2 - b)) ^ 2) ∧
    (κ ^ (4 * b - 1) = κ ^ (2 * b) / κ ^ (1 - 2 * b) ∧ κ ^ (4 * b - 1) < κ ^ (2 * b)) ∧
    (1 < κ ^ (1 / 2 - b)) ∧
    (∀ t : ℕ, (1 / 2 - b) * Real.log κ / (α₁ - α₂) < (t : ℝ) →
      κ ^ (1 / 2 - b) * (1 - α₁) ^ t < (1 - α₂) ^ t) ∧
    (2 ≤ κ ^ (1 / 2 - b) → ∀ t : ℕ,
      8 * rMin * κ ^ (1 / 2 - b) * (1 / 2 - b) * Real.log κ < (t : ℝ) →
      κ ^ (1 / 2 - b) * (1 - α₁) ^ t < (1 - α₂) ^ t)

theorem o47_asymmetric_pareto_and_cycle_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let c : Fin 2 → ℝ := ![16, 1]
    let x : Matrix (Fin 1) (Fin 2) ℝ := ![![3 / 4, 4]]
    let P : Matrix (Fin 1) (Fin 2) ℝ := ![![3 / 5, 4 / 5]]
    let x_asym : Matrix (Fin 1) (Fin 2) ℝ := x - (4 : ℝ) • (P * orthDiag Q (fun i => c i ^ (-(0 : ℝ))))
    let x_sym : Matrix (Fin 1) (Fin 2) ℝ := x - (4 : ℝ) • (P * orthDiag Q (fun i => c i ^ (-(1 / 2 : ℝ))))
    (asymLyap Q c (1 / 2) 0 x_asym - asymLyap Q c (1 / 2) 0 x = -84 / 25 ∧
      trueLoss Q c x_asym - trueLoss Q c x = 48 / 5 ∧
      trueLoss Q c x_sym - trueLoss Q c x = -12) ∧
    (let c2 : Fin 2 → ℝ := ![4, 1]
      let R0 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
      R0 * orthDiag Q c2 ≠ orthDiag Q c2 * R0 ∧
      ∀ (P0 : Matrix (Fin 2) (Fin 2) ℝ) (S0 : Matrix (Fin 2) (Fin 2) ℝ),
        IsRectPolar (R0 * orthDiag Q (fun i => c2 i ^ (1 - (1 : ℝ)))) P0 S0 →
        IsRectPolar R0 P0 S0) ∧
    ((1 / 4 : ℝ) * 1 * (16 : ℝ) ^ (2 * (1 / 8 : ℝ)) = 1 / 2 ∧
      (16 : ℝ) ^ (1 / 2 - (1 / 8 : ℝ)) < (16 : ℝ) ^ (1 - 2 * (1 / 8 : ℝ)) ∧
      (16 : ℝ) ^ (1 - 2 * (1 / 8 : ℝ)) = 8 ∧
      (16 : ℝ) ^ (2 * (1 / 8 : ℝ)) / (16 : ℝ) ^ (4 * (1 / 8 : ℝ) - 1) = 8)

```

### `O48` — O48 (`C × O` | `C01 × C05 × E07 × O26 × O37 × O45`): — Gauge-Covariant Two-Sided Polar Balance Preservation on Multi-Layer Fibers — & General Impossibility of Independent One-Sided
*File*: `TheoryLab/NNSubRiemannian/O48GaugeCovariantFiberBalance.lean` (724 lines | 8 theorems, 1 lemmas, 5 defs)

**Definitions**: `metricBalance`, `covW1`, `covW2`, `covCostate`, `planeSwap`

```lean
theorem metricBalance_eq_imbalance_tilde {d_in r d_out : Type*}
    [Fintype d_in] [Fintype d_out] [Fintype r]
    (G G_inv : Matrix r r ℝ)
    (R_in_inv : Matrix d_in d_in ℝ) (R_out : Matrix d_out d_out ℝ)
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (hRin_sym : R_in_invᵀ = R_in_inv) (hRout_sym : R_outᵀ = R_out) :
    metricBalance G G_inv R_in_inv R_out W₁ W₂ =
      imbalance (covW1 G_inv R_in_inv W₁) (covW2 G R_out W₂)

theorem cov_endToEnd_and_gradient_pullback {d_in r d_out : Type*}
    [Fintype d_in] [Fintype d_out] [Fintype r] [DecidableEq d_in] [DecidableEq d_out] [DecidableEq r]
    (G G_inv : Matrix r r ℝ)
    (R_in R_in_inv : Matrix d_in d_in ℝ)
    (R_out R_out_inv : Matrix d_out d_out ℝ)
    (W₁ ΔW₁ : Matrix r d_in ℝ) (W₂ ΔW₂ : Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ)
    (hG_LR : G * G_inv = 1)
    (hRin_LR : R_in * R_in_inv = 1) (hRin_RL : R_in_inv * R_in = 1)
    (hRout_LR : R_out * R_out_inv = 1) (hRout_RL : R_out_inv * R_out = 1)
    (hRin_sym : R_inᵀ = R_in) (hRout_sym : R_outᵀ = R_out)
    (hRout_inv_sym : R_out_invᵀ = R_out_inv) :
    let Wt1 := covW1 G_inv R_in_inv W₁
    let Wt2 := covW2 G R_out W₂
    let dWt1 := covW1 G_inv R_in_inv ΔW₁
    let dWt2 := covW2 G R_out ΔW₂
    let Ut := covCostate R_in R_out_inv U
    Wt2 * Wt1 = R_out * (W₂ * W₁) * R_in_inv ∧
    frobInner U (W₂ * ΔW₁ + ΔW₂ * W₁) = frobInner Ut (Wt2 * dWt1 + dWt2 * Wt1) ∧
    horizStep1 Wt2 Ut = Gᵀ * horizStep1 W₂ U * R_in ∧
    horizStep2 Wt1 Ut = R_out_inv * horizStep2 W₁ U * G_invᵀ

theorem gauge_covariant_two_sided_polar_preserves_balance {r : Type*} [Fintype r] [DecidableEq r]
    {G G_inv R_in R_in_inv R_out R_out_inv W₁ W₂ Q₁ Q₂ U P₁ S₁ P₂ S₂ : Matrix r r ℝ}
    {r₀ η lam : ℝ} (hr₀ : 0 < r₀)
    (hG_LR : G * G_inv = 1) (hG_RL : G_inv * G = 1)
    (hRin_LR : R_in * R_in_inv = 1) (hRin_RL : R_in_inv * R_in = 1)
    (hRout_LR : R_out * R_out_inv = 1) (hRout_RL : R_out_inv * R_out = 1)
    (hRin_sym : R_inᵀ = R_in) (hRout_sym : R_outᵀ = R_out)
    (hQ₁ : Q₁ * Q₁ᵀ = 1) (hQ₁' : Q₁ᵀ * Q₁ = 1)
    (hQ₂ : Q₂ * Q₂ᵀ = 1) (hQ₂' : Q₂ᵀ * Q₂ = 1)
    (hbal₁ : covW1 G_inv R_in_inv W₁ = r₀ • Q₁)
    (hbal₂ : covW2 G R_out W₂ = r₀ • Q₂)
    (hU : IsUnit U)
    (hpol₁ : IsPolarDecomp (Gᵀ * horizStep1 W₂ U * R_in) P₁ S₁)
    (hpol₂ : IsPolarDecomp (R_out_inv * horizStep2 W₁ U * G_invᵀ) P₂ S₂) :
    let W₁' := (1 - η * lam) • W₁ + η • (G * P₁ * R_in)
    let W₂' := (1 - η * lam) • W₂ + η • (R_out_inv * P₂ * G_inv)
    metricBalance G G_inv R_in_inv R_out W₁ W₂ = 0 ∧
    metricBalance G G_inv R_in_inv R_out W₁' W₂' = 0

theorem gauge_covariant_horizFlow_preserves_metricBalance
    {d_in r d_out : Type*} [Fintype d_in] [Fintype d_out] [Fintype r]
    [DecidableEq d_in] [DecidableEq d_out] [DecidableEq r]
    (G G_inv : Matrix r r ℝ)
    (R_in R_in_inv : Matrix d_in d_in ℝ)
    (R_out R_out_inv : Matrix d_out d_out ℝ)
    (hG_LR : G * G_inv = 1) (hG_RL : G_inv * G = 1)
    (hRin_LR : R_in * R_in_inv = 1) (hRin_RL : R_in_inv * R_in = 1)
    (hRout_LR : R_out * R_out_inv = 1) (hRout_RL : R_out_inv * R_out = 1)
    (hRin_sym : R_inᵀ = R_in) (hRout_sym : R_outᵀ = R_out)
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ)
    (hW₁ : ∀ t i j, HasDerivAt (fun τ => W₁ τ i j)
      ((G * Gᵀ * horizStep1 (W₂ t) (U t) * (R_in * R_in)) i j) t)
    (hW₂ : ∀ t i j, HasDerivAt (fun τ => W₂ τ i j)
      (((R_out_inv * R_out_inv) * horizStep2 (W₁ t) (U t) * (G_invᵀ * G_inv)) i j) t)
    (t₁ t₂ : ℝ) :
    metricBalance G G_inv R_in_inv R_out (W₁ t₁) (W₂ t₁) =
      metricBalance G G_inv R_in_inv R_out (W₁ t₂) (W₂ t₂)

theorem independent_right_precond_imbalance_exact {n : Type*} [Fintype n] [DecidableEq n]
    {U R₁ R₂ : Matrix n n ℝ} {η lam : ℝ}
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hR₁ : IsSPD R₁) (hR₂ : IsSPD R₂) :
    let W₁ : Matrix n n ℝ := 1
    let W₂ : Matrix n n ℝ := 1
    let W₁' := (1 - η * lam) • W₁ + η • (U * R₁)
    let W₂' := (1 - η * lam) • W₂ + η • (U * R₂)
    IsPolarDecomp (horizStep1 W₂ U * R₁) U R₁ ∧
    IsPolarDecomp (horizStep2 W₁ U * R₂) U R₂ ∧
    imbalance W₁ W₂ = 0 ∧
    imbalance W₁' W₂' =
      (η * (1 - η * lam)) • ((U * (R₁ - R₂)) + ((R₁ - R₂) * Uᵀ)) +
        η ^ 2 • (U * (R₁ * R₁) * Uᵀ - R₂ * R₂) ∧
    (R₁ = R₂ → imbalance W₁' W₂' = η ^ 2 • (U * (R₁ * R₁) * Uᵀ - R₁ * R₁)) ∧
    (R₁ = R₂ → η ≠ 0 → (imbalance W₁' W₂' = 0 ↔ U * (R₁ * R₁) = (R₁ * R₁) * U))

theorem independent_diag_right_precond_iff_scalar {n : ℕ}
    {r₁ r₂ : Fin n → ℝ} {η lam : ℝ}
    (hr₁ : ∀ i, 0 < r₁ i) (hr₂ : ∀ i, 0 < r₂ i)
    (hη : 0 < η) (hηlam : η * lam < 1) :
    let R₁ := Matrix.diagonal r₁
    let R₂ := Matrix.diagonal r₂
    (∀ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 → Uᵀ * U = 1 →
      imbalance ((1 - η * lam) • (1 : Matrix (Fin n) (Fin n) ℝ) + η • (U * R₁))
        ((1 - η * lam) • (1 : Matrix (Fin n) (Fin n) ℝ) + η • (U * R₂)) = 0) ↔
    (r₁ = r₂ ∧ ∀ i j : Fin n, r₁ i = r₁ j)

theorem nonstationary_gauge_connection_drift {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (Wt : ℝ → Matrix m n ℝ) (Wt' : Matrix m n ℝ)
    (R R_inv : ℝ → Matrix n n ℝ) (R' : Matrix n n ℝ) (t : ℝ)
    (hWt : ∀ i k, HasDerivAt (fun τ => Wt τ i k) (Wt' i k) t)
    (hR : ∀ k j, HasDerivAt (fun τ => R τ k j) (R' k j) t)
    (hR_RL : R_inv t * R t = 1) :
    let W : ℝ → Matrix m n ℝ := fun τ => Wt τ * R τ
    let drift := W t * (R_inv t * R')
    (∀ i j, HasDerivAt (fun τ => W τ i j) ((Wt' * R t + drift) i j) t) ∧
    (∀ W_left : Matrix n m ℝ, W_left * W t = 1 → R' ≠ 0 → drift ≠ 0)

theorem o48_gauge_covariant_fiber_witness :
    (let G : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]
     let G_inv : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, -1 / 2; 0, 1]
     let R_in : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
     let R_in_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 3, 1]
     let R_out : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
     let R_out_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 2]
     let W₁ := G * R_in
     let W₂ := R_out_inv * G_inv
     let U : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
     ∃ P₁ S₁ P₂ S₂ : Matrix (Fin 2) (Fin 2) ℝ,
       IsPolarDecomp (Gᵀ * horizStep1 W₂ U * R_in) P₁ S₁ ∧
       IsPolarDecomp (R_out_inv * horizStep2 W₁ U * G_invᵀ) P₂ S₂ ∧
       metricBalance G G_inv R_in_inv R_out W₁ W₂ = 0 ∧
       metricBalance G G_inv R_in_inv R_out
         ((1 - (1 / 2 : ℝ) * (1 / 4)) • W₁ + (1 / 2 : ℝ) • (G * P₁ * R_in))
         ((1 - (1 / 2 : ℝ) * (1 / 4)) • W₂ + (1 / 2 : ℝ) • (R_out_inv * P₂ * G_inv)) = 0) ∧
    (¬ ∀ U : Matrix (Fin 2) (Fin 2) ℝ, U * Uᵀ = 1 → Uᵀ * U = 1 →
      imbalance ((1 - (1 / 2 : ℝ) * (1 / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 / 2 : ℝ) • (U * Matrix.diagonal ![2, 1]))
        ((1 - (1 / 2 : ℝ) * (1 / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 / 2 : ℝ) • (U * Matrix.diagonal ![2, 1])) = 0) ∧
    (let Wt : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
     let R : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun τ => (Real.exp τ) • 1
     HasDerivAt (fun τ => (Wt τ * R τ) 0 0) 1 0 ∧ (1 : ℝ) ≠ 0)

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

### `O65` — O65 (`O-5` × `O-3` | `O62 × O63 × O64`): — Unequal-`(β₁, β₂)` Stochastic Kingma–Ba Bias-Corrected `AdamW`: — Exact `β₁² ⋚ β₂` Step-Ratio Trichotomy, Sharp `M(κ, Gs, εa)` Box Invari
*File*: `TheoryLab/NNSubRiemannian/O65UnequalBetaStochBCAdamW.lean` (1538 lines | 8 theorems, 13 lemmas, 4 defs)

**Definitions**: `geomSum`, `bcRatioSup`, `emaM`, `emaV`

```lean
theorem ema_ratio_exact_cs {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (g : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (emaM β₁ g k / (1 - β₁ ^ k)) ^ 2 ≤
      (geomSum (β₁ ^ 2 / β₂) k / geomSum β₁ k) *
        (geomSum β₂ k / geomSum β₁ k) *
        (emaV β₂ g k / (1 - β₂ ^ k))

theorem bcAdamWStoch_beta_sq_lt_ratio_bound {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1)
    (hsq : β₁ ^ 2 < β₂)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (ω : Fin T → Ω) (t : ℕ) (ht : t ≤ T) (i : Fin d) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    0 ≤ bcVHat β₂ tr t i ∧ bcMHat β₁ tr t i ^ 2 ≤ bcRatioSup β₁ β₂ * bcVHat β₂ tr t i

theorem bcAdamW_ratio_eq_linear_div {β₁ β₂ : ℝ} (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1)
    (heq : β₂ = β₁ ^ 2) (t : ℕ) :
    let g : ℕ → ℝ := fun j => β₁ ^ j
    let mHat := emaM β₁ g (t + 1) / (1 - β₁ ^ (t + 1))
    let vHat := emaV β₂ g (t + 1) / (1 - β₂ ^ (t + 1))
    (∀ j, 0 < g j ∧ g j ≤ 1) ∧ 0 < vHat ∧
      ((1 - β₁) / (1 + β₁)) * ((t : ℝ) + 1) ≤ mHat ^ 2 / vHat

theorem bcAdamW_ratio_gt_exp_div {β₁ β₂ : ℝ} (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hgt : β₂ < β₁ ^ 2) (t : ℕ) :
    let g : ℕ → ℝ := fun j => if j = 0 then 1 else 0
    let mHat := emaM β₁ g (t + 1) / (1 - β₁ ^ (t + 1))
    let vHat := emaV β₂ g (t + 1) / (1 - β₂ ^ (t + 1))
    (∀ j, 0 ≤ g j ∧ g j ≤ 1) ∧ 0 < vHat ∧
      ((1 - β₁) ^ 2 / (1 - β₂)) * (β₁ ^ 2 / β₂) ^ t ≤ mHat ^ 2 / vHat

theorem bcAdamW_ratio_sub_sharp_impulse {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) :
    let r : ℕ → ℝ := fun t =>
      let g : ℕ → ℝ := fun j => if j = t then 1 else 0
      (emaM β₁ g (t + 1) / (1 - β₁ ^ (t + 1))) ^ 2 /
        (emaV β₂ g (t + 1) / (1 - β₂ ^ (t + 1)))
    (∀ t, r t = ((1 - β₁) ^ 2 / (1 - β₂)) * ((1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) ^ 2)) ∧
      Tendsto r atTop (𝓝 ((1 - β₁) ^ 2 / (1 - β₂)))

theorem bcAdamWStoch_unequal_beta_box_invariant {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa Gs R : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1) (hsq : β₁ ^ 2 < β₂)
    (hlam : 0 < lam) (hεa : 0 < εa) (hGs : 0 ≤ Gs)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    {gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ} {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| ≤ R)
    (hR_gs : Real.sqrt (bcRatioSup β₁ β₂) * Gs /
      (lam * (Gs + Real.sqrt (bcRatioSup β₁ β₂) * εa)) ≤ R)
    (hg_bd : ∀ t w j, (∀ i, |w i| ≤ R) → ∀ i, |gSt t w j i| ≤ Gs)
    (ω : Fin T → Ω) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    ∀ t ≤ T, ∀ i,
      |(tr t).w i| ≤ R ∧
      |bcMHat β₁ tr t i| ≤ Gs ∧
      0 ≤ bcVHat β₂ tr t i ∧ bcVHat β₂ tr t i ≤ Gs ^ 2

theorem bcAdamWStoch_unequal_beta_last_iterate_rate {d T : ℕ} {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1)
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {ξ : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ}
    {β₁ β₂ lam εa G Gs Lg μ ΦStar σ R η : ℝ} {w₀ : Fin d → ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1) (hsq : β₁ ^ 2 < β₂)
    (hlam : 0 < lam) (hεa : 0 < εa)
    (hG : 0 ≤ G) (hGs : 0 ≤ Gs) (hLg : 0 ≤ Lg) (hμ : 0 < μ)
    (hR_nn : 0 ≤ R) (hR_lt : R < 1 / lam)
    (hw₀ : ∀ i, |w₀ i| ≤ R)
    (hR_gs : Real.sqrt (bcRatioSup β₁ β₂) * Gs /
      (lam * (Gs + Real.sqrt (bcRatioSup β₁ β₂) * εa)) ≤ R)
    (hη_pos : 0 < η) (hη_lam : η * lam ≤ 1)
    (hΦ_ge : ∀ w, (∀ i, |w i| ≤ R) → ΦStar ≤ adamwObj L lam εa w)
    (hL_smooth : ∀ w w', (∀ i, |w i| ≤ R) → (∀ i, |w' i| ≤ R) →
      L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w))
    (hg_bound : ∀ w, (∀ i, |w i| ≤ R) → ∀ i, |g w i| ≤ G)
    (hg_lip : ∀ w w', (∀ i, |w i| ≤ R) → (∀ i, |w' i| ≤ R) →
      vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w))
    (hgs_bound : ∀ t w j, (∀ i, |w i| ≤ R) → ∀ i, |g w i + ξ t w j i| ≤ Gs)
    (hξ_mean : ∀ t w i, ∑ j : Ω, p j * ξ t w j i = 0)
    (hξ_var : ∀ t w, ∑ j : Ω, p j * vecNormSq (ξ t w j) ≤ σ ^ 2)
    (hPL : ∀ w, (∀ i, |w i| ≤ R) →
      2 * μ * (adamwObj L lam εa w - ΦStar) ≤ vecNormSq (adamwObjGrad g lam εa w)) :
    let LPhi := Lg + εa * lam / (1 - lam * R) ^ 2
    let Bpsi := εa * lam * R / (1 - lam * R)
    let Gmax := max G Bpsi
    let cpsi := εa / (Gmax + εa) ^ 2
    let cs := εa ^ 3 / (Gmax + εa) ^ 2
    let Kδ := 1 / cpsi + 1
    let rm := 4 * η * Kδ / εa ^ 2
    let rv := 4 * η * Kδ / εa ^ 4
    let Am := 2 * rm / (1 - β₁)
    let Av := 2 * rv / (1 - β₂)
    let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
               96 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
    let ρ := max (1 - η * μ * cpsi / 2) (max (1 - (1 - β₁) / 2) (1 - (1 - β₂) / 2))
    let gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ := fun t w j => g w + ξ t w j
    let tr : (Fin T → Ω) → ℕ → AdamWState d := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀
    let errM : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcMHat β₁ (tr ω) (n + 1) - g (tr ω n).w
    let errV : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcVHat β₂ (tr ω) (n + 1) - vecSq (g (tr ω n).w)
    let qPrev : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 =>
        if h : n < T then bcAdamWExecDirAt β₁ β₂ lam εa n (tr ω n) (gSt n (tr ω n).w (ω ⟨n, h⟩))
        else 0
    let F : (Fin T → Ω) → ℕ → ℝ := fun ω t =>
      (adamwObj L lam εa (tr ω t).w - ΦStar) +
      Am * vecNormSq (errM ω t) + Av * vecNormSq (errV ω t) + 2 * Cq * η ^ 3 * vecNormSq (qPrev ω t)
    let Bnoise : ℕ → ℝ := fun s =>
      (Am + rm) * (1 - bcGamma β₁ s) ^ 2 * σ ^ 2 +
      (Av + rv) * (2 * (1 - bcGamma β₂ s) * σ ^ 4 +
        (1 - bcGamma β₂ s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2)
    η * LPhi ≤ min 1 (cs / 4) →
    4 * Cq * η ^ 2 ≤ min (cs / 4) Kδ →
    η * μ * cpsi ≤ 2 →
    0 < ρ ∧ ρ < 1 ∧
    (∀ ω, ∀ t ≤ T, ∀ i, |(tr ω t).w i| ≤ R) ∧
    (∀ s < T, expProd p (fun ω => F ω (s + 1)) ≤ ρ * expProd p (fun ω => F ω s) + Bnoise s) ∧
    (∀ s ≤ T, expProd p (fun ω => F ω s) ≤
      ρ ^ s * (adamwObj L lam εa w₀ - ΦStar) +
      ∑ k ∈ Finset.range s, ρ ^ (s - 1 - k) * Bnoise k) ∧
    (∀ t₀ ≤ T, β₁ ^ (t₀ + 1) ≤ 1 / 2 → β₂ ^ (t₀ + 1) ≤ 1 / 2 →
      η * μ * cpsi ≤ min (1 - β₁) (1 - β₂) →
      expProd p (fun ω => adamwObj L lam εa (tr ω T).w - ΦStar) ≤
        ρ ^ (T - t₀) * expProd p (fun ω => F ω t₀) +
        (96 * Kδ / (μ * cpsi * εa ^ 2)) * (1 - β₁) * σ ^ 2 +
        (96 * Kδ / (μ * cpsi * εa ^ 4)) * ((1 - β₂) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4))

theorem o65_unequal_beta_stoch_bc_adamw_witness :
    let L : (Fin 1 → ℝ) → ℝ := fun w => (1 / 4 : ℝ) * (w 0) ^ 2
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => (1 / 2 : ℝ) * w 0
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let ξ : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ _ j _ => (![1 / 8, -3 / 8] : Fin 2 → ℝ) j
    let gSt : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun t w j => g w + ξ t w j
    let gDet : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ w _ => g w
    let β₁ : ℝ := 9 / 10
    let β₂ : ℝ := 999 / 1000
    let η : ℝ := 1 / 10 ^ 10
    (∀ ω : Fin 1000 → Fin 2, ∀ t ≤ 1000,
      |(bcAdamWStochTraj β₁ β₂ η 1 1 gSt 0 ω t).w 0| ≤ 11 / 12) ∧
    (expProd p (fun ω : Fin 1000 → Fin 2 =>
        adamwObj L 1 1 (bcAdamWStochTraj β₁ β₂ η 1 1 gDet (fun _ => 1 / 2) ω 1000).w) ≤
      (1 - η / 288) ^ 1000 * adamwObj L 1 1 (fun _ => 1 / 2)) ∧
    (∀ t : ℕ, ((1 : ℝ) / 19) * ((t : ℝ) + 1) ≤
      (emaM (9 / 10) (fun j => (9 / 10 : ℝ) ^ j) (t + 1) / (1 - (9 / 10 : ℝ) ^ (t + 1))) ^ 2 /
      (emaV (81 / 100) (fun j => (9 / 10 : ℝ) ^ j) (t + 1) / (1 - (81 / 100 : ℝ) ^ (t + 1)))) ∧
    (∀ t : ℕ, ((1 : ℝ) / 50) * ((81 : ℝ) / 50) ^ t ≤
      (emaM (9 / 10) (fun j => if j = 0 then (1 : ℝ) else 0) (t + 1) / (1 - (9 / 10 : ℝ) ^ (t + 1))) ^ 2 /
      (emaV (1 / 2) (fun j => if j = 0 then (1 : ℝ) else 0) (t + 1) / (1 - (1 / 2 : ℝ) ^ (t + 1)))) ∧
    Tendsto (fun t : ℕ =>
      let gs : ℕ → ℝ := fun j => if j = t then 1 else 0
      (emaM β₁ gs (t + 1) / (1 - β₁ ^ (t + 1))) ^ 2 /
        (emaV β₂ gs (t + 1) / (1 - β₂ ^ (t + 1)))) atTop (𝓝 10)

```
