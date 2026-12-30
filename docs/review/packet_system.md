# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: System-Level Architecture & Research-Direction Audit
> **Primary Audit Criteria**:
> - Evaluate whether the 4 active tracks (`A / O / D / M`) plus `C / E` form a genuinely coherent, reusable mathematical foundation for deep learning, or a fragmented collection of disconnected lemmas;
> - Inspect the full catalog to pinpoint repetitive boilerplate stretches (diminishing returns) and boxes marked SOLID that still rest on 1D/linear toy assumptions;
> - Audit the 2 sampled latest modules' exact Lean theorem statements for hidden or over-strong hypotheses;
> - Identify the 3 highest-leverage blind spots and propose 3 sharp next conjectures.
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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `5c129bd`, committed `2026-12-30 17:02:47 +0000`)
- **Generated**: `2026-12-30 17:07 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 285 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `285` Lean files (`278,740` lines), **`1955`** public `theorem` declarations, **`1219`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=42 (Architecture) | `O`=43 (Optimizers) | `D`=41 (Dynamics & Generalization) | `M`=35 (Macro Effective Theory) | Base=93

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

**Archive & Number-Reclamation Rule**:
- Whenever future reviews deem certain numbered modules unimportant or off-axis, move them to `TheoryLab/Archive/` or `TheoryLab/Support/` and **roll back the remaining `A/O/D/M` sequence numbers** cleanly (`scripts/reclaim_numbers.py`).
- **FREEZE horizontal expansion** until the 3 Flagship Conjectures (**`A35`**, **`O37`**, **`D35`**) are genuinely completed.
- **Strict `SOLID` Gate**: A capability is `✅ SOLID` only when its core behavioral hypotheses are actually discharged for a concrete neural network and optimizer — not merely proved conditionally on an assumed inequality.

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
| **`A-1`** | `A` | Softmax, Cross-Entropy & QK-Norm Attention Geometry | ✅ SOLID (component-level) | `A01, A04, A08, A11` — Fisher-Rao, sharp `1/2` smoothness, QK-Norm lock, label smoothing vs. margin growth, FlashAttention online-softmax monoid, Gemma-2 soft-capping. |
| **`A-2`** | `A` | Positional Encoding & Relative Gauge (`RoPE`) | ✅ SOLID (symmetry-level) | `A05, A09, A12, A13` — `SO(2)^F` invariance, infinite-context QK-Norm compatibility, Dirichlet decay, conformal breaking, `ALiBi` decay, `NTK`-aware `RoPE`. |
| **`A-3`** | `A` | Deep Residual + Pre-Norm / Post-Norm Propagation | 🟡 PROTOTYPE | `A03, A06, A08–A10, A13–A15, A36, A39, A41` — deterministic envelopes + `A36` balanced continuous-flow power-law conditioning (`∀ L, d, U(t)`), end-to-end finite-step GD on non-commuting linear ResNets (`δ ≤ 1/40`), `A39… |
| **`A-4`** | `A` | Gated MLPs (`SwiGLU`/`GEGLU`) & Multi-Neuron Nonlinearity | 🟡 PROTOTYPE | `A02, A07, A11, A14, A15, D35, A38` — activation identities, symmetric bifurcations, `D35` Stage 1+2 trained 2-layer `z tanh z` (`SiLU(2z) - z`) feature specialization on XOR (`2`-phase GD, `d ≥ D₀`), & `A38` antipodal `… |
| **`A-5`** | `A` | Causal / Multi-Head Attention, MoE Routing & SSM Duality | 🟡 PROTOTYPE | `A07–A09, A12–A15, A57, A37, A40, A42` — structural equivalences, LTI SSM identities, `A37` non-commuting selective-SSM/DeltaNet + pure-aux MoE, `A40` coupled task+aux MoE joint training, AND `A42` (`285` files, **`3,181` decls**, **`0` warnings**!) general `(N, E, d)` multi-token input-dependent MoE gradients & Switch bounds, `y = s·c` separation (linear `≥ 1/2` vs auto-balanced `L_aux ≡ 1`, zero-WD exp conv & expert-WD emergent hard routing `p_0(+1) ≥ 1 - (e^{2β₀} + η lamW t/4)⁻¹ → 1`), and copy-with-distractors SSM separation (all stable LTI `|a| ≤ 1` collapse `≥ T/(T+1)`, unstable `|a|>1` blowup `2|a|^T` vs BIBO-stable `|h_T| ≤ 1` gated selective-SSM zero-saddle `O(t^{-1/2})` GD convergence for all `η > 0`); open: full multi-parameter `(R, W)` Top-k sparse MoE & jointly trained multi-channel `(W_A, W_B, W_C)` selective-SSM projections. |
| **`O-1`** | `O` | Non-Euclidean Steepest Descent & Layerwise Modular Duality (`Muon`/Finsler) | ✅ SOLID (norm duality) | `O02, O04, O07, O11–O13, O15, M01, O41` — Finsler/polar dualities, finite-width `√(m/n)` Muon scaling, `SignSGD` `ℓ_∞` duality, AND `O41` multi-step `Muon` trajectories (`√(2 L_spec Δ/T)` nuclear-norm stationarity, `O(m)… |
| **`O-2`** | `O` | Large-Step Stability, EoS (`2/η`, Momentum `2(1+β)/η`) & Self-Stabilization | 🟡 PROTOTYPE | `O03, O06, O09–O11, O13–O15, O39, O43` — scalar spectral thresholds, 2D self-stabilization, `O39` full-matrix rotating-curvature EoS `L(x,S)=½ xᵀ S x`, AND `O43` (`282` files, **`3,124` decls**!) exact `2×2` Jury `iff`, arbitrary-angle `ω` rotating-eigenbasis EoS monotonicity in `|cos ω| ` (minimized at `ω = π/2`, recovering static `2/η` at `ω = 0`), arbitrary-`d` orthogonal signed cyclic-shift rotating-curvature exact monodromy stability `iff` & `d`-step super-EoS deadbeat (`λ_{i₀} = 1, η = 1`), and exa… |
| **`O-3`** | `O` | High-D Adaptive Preconditioning (`Adam` under Block-Heterogeneous Curvature) | 🟡 PROTOTYPE | `O01, O05, O10, O12, O14, O38, O42` — diagonal blocks + `O38` universal flat-eigenmode collapse & RMSProp convergence; AND `O42` (`278` files, **`3,023` decls**, `0` warnings!) coupled stateful `(x_t, m_t, v_t)` **Adam**… |
| **`O-4`** | `O` | Mini-Batch Stochasticity, Noise Covariance & Critical Batch Size | 🟡 PROTOTYPE | `E02, D04, O05, O13, O14, O27, O37` — `O37` Stage 1+2 proves finite-step momentum-SGD anisotropic covariance transport & fiber tracking discharged on a concrete RoPE network (`rope_holonomy_tracking_witness`); open: non-… |
| **`O-5`** | `O` | Discrete Weight Decay + Normalization Coupled Dynamics (`AdamW` Effective LR) | 🟡 PROTOTYPE | `E04, E07, O01, O08–O10, O15, O40` — `ε = 0` scale invariance, prescribed leakage bounds, AND `O40` self-consistent `ε > 0` `RMSNorm_ε` leakage (`1/√ε` bound, `1/4 → 1/2` exponent shift, `ηλ = 1` chaos cure, `ε_c = (a₀/λ… |
| **`D-1`** | `D` | Saddle Escape, Staircase Learning & Lazy-vs-Rich Phase Transition | 🟡 PROTOTYPE | `D01, D02, D06–D08, D14, D35, D38, D40, D41` — independent modes, 1D/linear trajectories, `D35` Stage 1+2 XOR, `D38` `K = 2` staircase from `(0, 0)`, `D40` arbitrary-`K` staircase geometry & sublevel global geometric GD,… |
| **`D-2`** | `D` | Spherical Alignment, Token Rank Collapse & Counter-Balance (incl. Causal) | 🟡 PROTOTYPE | `D03, A06, A07, D11, D13, D37` — Rayleigh-Oja, Dobrushin contraction, `α = 1/L` floor, Simplex ETF & `D37` discrete coupled Attn+Residual-MLP collapse/co-expansive/depth-independent `1/L` bounds, real data-dependent soft… |
| **`D-3`** | `D` | Non-Convex PL Convergence & Learning-Rate Schedules (`WSD` / Decay) | ✅ SOLID (conditional analysis) | `D04, D08–D11, D13, D14` — conditional PL convergence, `∑ η_k` dichotomy, WSD noise floor & exact `O(1/n)` / linear cooldown variance laws. |
| **`D-4`** | `D` | **Generalization, Train-vs-Test Risk, Benign Overfitting & Double Descent** | 🟡 PROTOTYPE | `D05, D07–D09, D12–D14, D35, D36, D39` — linear min-norm interpolation, model soups, Gibbs identities, `D35` Stage 1+2 XOR population risk, `D36` dynamic Grokking separation, AND `D39` exact high-dimensional isotropic Ri… |
| **`D-5`** | `D` | Slow-Manifold Fiber Drift & Grokking Beyond 1D | 🟡 PROTOTYPE | `D01, O06, O07, D09, D10, D12, O37, D36` — `O37` Stage 1+2 proves stochastic anisotropic momentum-SGD fiber drift & `√(η log η⁻¹)` tracking on a concrete RoPE network (`S⁺ ≡ 0`, pure `S⁻` drift); `D36` closes the end-to-… |
| **`M-1`** | `M` | Finite-Width Intrinsic Operator Geometry & Width/Depth Scaling (`μP`) | 🟡 PROTOTYPE | `M01, M11, M30, M33, M35` — dimensionally consistent update rules, `M30` exact linear multi-step `μP` closure, `M33` unconditional Du et al. smooth-activation `NTK` global exponential convergence + nonlinear multi-step `… |
| **`M-2`** | `M` | Representation-Space / Gram Closure & NFA (`M₁² = AGOP`) Beyond Linear | 🟡 PROTOTYPE | `M02, M05, M11, M31` — exact linear closure (`C = 0 → M₁² = AGOP`, converse needs full row rank), nonlinear `σ''` obstruction & `M31` dynamic WD closure control (`p`-homogeneous `e^{-2λt}` balance decay, full-matrix acti… |
| **`M-3`** | `M` | Multi-Timescale Fast-Slow Singular Perturbation & Adiabatic Fiber Reduction | ✅ SOLID (coercivity discharged on RoPE) | `M03, M07, O37` — Hilbert-space adiabatic trapping tube & `O(1/ε)` Tikhonov shadowing plus `O37` Stage 2 finite-step stochastic momentum-SGD fiber tracking with coercivity (`κ = 1`) discharged on concrete nonlinear RoPE… |
| **`M-4`** | `M` | Data–Capacity–Compute Macro Scaling Laws (`N, D, C` & Sample Complexity) | 🟡 PROTOTYPE | `M04, D05, M08–M10, M12, M13, M32` — scaling laws from prescribed spectra PLUS `M32` (`272` files, `2,903` decls): first-principles `2^L × 2^L` hierarchical-tree Haar & discrete 1D periodic Sobolev/Matérn emergence (`γ =… |
| **`M-5`** | `M` | In-Context Learning (ICL) & Compositional / Hierarchical Data Structure | 🟡 PROTOTYPE | `M06, M08–M10, M13, M14, M29, M34` — constructed ICL circuits, static depth separations, `M29` shared-prompt linear-attention meta-GD (`iclPopRisk < d/4 < d/2`), AND `M34` (`280` files, **`3,077` decls**, `0` warnings!)… |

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

#### Pillar 4 (`A`) — Nonlinear & Architecture Primitives (42 core modules)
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

#### Pillar 3 (`O`) — Optimizers & Stochastic Dynamics (43 core modules)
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

#### Pillar 5 (`D`) — Long-Time Dynamics & Generalization (41 core modules)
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

#### Macro Layer (`M`) — Macroscopic Effective Theory (35 core modules)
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

### 📚 Shelf 2 — Supporting Math & Systems Library (44 unnumbered Support + 25 sealed `E` modules)
- `TheoryLab/Support/` (44 unnumbered files: systems/serving accounting & classical math/CS utilities) + sealed linear matrix geometry `E01–E25` (25 files). Retained for `import` reuse (e.g., `BooleanFourierHypercontractivityAndArrow`, `SauerShelahGoldenThompsonAndBvN`); stripped of `A/O/D/M` numbers.

### 📦 Shelf 3 — Archived Boilerplate Stretch (`TheoryLab/Archive/`, 47 files — Collapsed)
- Rounds 16–27 repetitive Jacobian/Muon/PAC/exp/log wrapper stretch moved out of `NNSubRiemannian/` and stripped of active sequence numbers. Kept compiled for import compatibility only.

---

## Exact Lean Theorem Signatures of the 2 Newest Modules (Full Recent-6 in `packet_recent.md`)

### `A42` — A42 (`A-5` | `A07 × A40`): Multi-Token Input-Dependent Soft-Mixture MoE — & Data-Dependent Selective-SSM (Mamba) Copy-With-Distractors Training Trajectories
*File*: `TheoryLab/NNSubRiemannian/A42MultiTokenMoEAndSelectiveSSM.lean` (1374 lines | 16 theorems, 7 lemmas, 15 defs)

```lean
theorem mtMoeBatchAuxLoss_bounds {N E d : ℕ} (hN : 0 < N) (hE : 0 < E)
    (R : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) :
    1 ≤ mtMoeBatchAuxLoss R x ∧ mtMoeBatchAuxLoss R x ≤ (E : ℝ)

theorem hasDerivAt_mtMoeTaskLoss_expert {N E d : ℕ}
    (R W : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => mtMoeTaskLoss R (Function.update W e₀ (Function.update (W e₀) k₀ t)) x y)
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ * x i k₀)
      (W e₀ k₀)

theorem hasDerivAt_mtMoeTaskLoss_router {N E d : ℕ} (hE : 0 < E)
    (R W : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => mtMoeTaskLoss (Function.update R e₀ (Function.update (R e₀) k₀ t)) W x y)
      ((N : ℝ)⁻¹ * ∑ i : Fin N,
        (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ *
          (dotProduct (W e₀) (x i) - mtMoePred R W x i) * x i k₀)
      (R e₀ k₀)

theorem hasDerivAt_mtMoeBatchAuxLoss_router {N E d : ℕ} (hE : 0 < E)
    (R : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => (2 : ℝ)⁻¹ *
        mtMoeBatchAuxLoss (Function.update R e₀ (Function.update (R e₀) k₀ t)) x)
      (((E : ℝ) / (N : ℝ)) * ∑ i : Fin N,
        mtMoeProb R x i e₀ *
          (mtMoeAvgLoad R x e₀ - ∑ a : Fin E, mtMoeAvgLoad R x a * mtMoeProb R x i a) * x i k₀)
      (R e₀ k₀)

theorem dense_linear_task_switch_lower (ws wc b : ℝ) :
    (2 * (4 : ℝ))⁻¹ * ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2 =
      (2 : ℝ)⁻¹ * (ws ^ 2 + wc ^ 2 + b ^ 2 + 1) ∧
    (2 : ℝ)⁻¹ ≤ (2 * (4 : ℝ))⁻¹ *
      ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2

theorem moe2_task_switch_exact (β w : ℝ) :
    let R : Fin 2 → Fin 2 → ℝ := ![![0, β], ![0, -β]]
    let W : Fin 2 → Fin 2 → ℝ := ![![w, 0], ![-w, 0]]
    (∀ e : Fin 2, mtMoeAvgLoad R switchX e = (1 / 2 : ℝ)) ∧
    mtMoeBatchAuxLoss R switchX = 1 ∧
    mtMoeTaskLoss R W switchX switchY = (2 : ℝ)⁻¹ * (Real.tanh β * w - 1) ^ 2

theorem moe2_zero_wd_global_exp_conv {η β₀ w₀ : ℝ}
    (hβ₀ : 0 < β₀) (hw₀ : 0 ≤ w₀) (hr₀ : Real.tanh β₀ * w₀ ≤ 1)
    (hη_pos : 0 < η) (hη_ub : η * ((Real.tanh β₀)⁻¹ + 1) ^ 2 ≤ 1) (t : ℕ) :
    let p := (moe2Step η 0)^[t] (β₀, w₀)
    let τ₀ := Real.tanh β₀
    β₀ ≤ p.1 ∧ w₀ ≤ p.2 ∧ 0 ≤ 1 - Real.tanh p.1 * p.2 ∧
    1 - Real.tanh p.1 * p.2 ≤ (1 - η * τ₀ ^ 2) ^ t * (1 - τ₀ * w₀) ∧
    (2 : ℝ)⁻¹ * (Real.tanh p.1 * p.2 - 1) ^ 2 ≤
      (1 - η * τ₀ ^ 2) ^ (2 * t) * ((2 : ℝ)⁻¹ * (τ₀ * w₀ - 1) ^ 2)

theorem moe2_with_wd_hard_routing_emergence {η lamW β₀ w₀ : ℝ}
    (hβ₀ : 1 ≤ β₀) (hlam0 : 0 < lamW) (hlam1 : lamW ≤ 1 / 4)
    (hw₀ : 1 / 2 ≤ w₀) (hr₀ : lamW / 4 ≤ 1 - Real.tanh β₀ * w₀)
    (hη_pos : 0 < η) (hη_ub : η ≤ lamW / 16) (t : ℕ) :
    let p := (moe2Step η lamW)^[t] (β₀, w₀)
    1 ≤ p.1 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 4 / 3 ∧
    lamW / 4 ≤ 1 - Real.tanh p.1 * p.2 ∧
    Real.exp (2 * β₀) + (η * lamW / 4) * (t : ℝ) ≤ Real.exp (2 * p.1) ∧
    1 - (Real.exp (2 * β₀) + (η * lamW / 4) * (t : ℝ))⁻¹ ≤ moeRouter ![p.1, -p.1] 0

theorem ltiCopyLoss_exact (T : ℕ) (a b : ℝ) :
    ltiCopyLoss T a b = (b * a ^ T - 1) ^ 2 + b ^ 2 * ∑ k : Fin T, a ^ (2 * k.val)

theorem lti_stable_copy_loss_lower (T : ℕ) (a b : ℝ) (ha : |a| ≤ 1) :
    (T : ℝ) / ((T : ℝ) + 1) ≤ ltiCopyLoss T a b

theorem lti_unstable_sensitivity_blowup (T : ℕ) {a b : ℝ} (hb : b * a ^ T = 1) (s : ℝ) :
    |ltiState (2 * T) a b s (fun _ => 0) - ltiState (2 * T) a b (-s) (fun _ => 0)| =
      2 * |a| ^ T * |s|

theorem selState_bibo_stable (T : ℕ) (α s : ℝ) (d : Fin T → ℝ)
    (hs : |s| ≤ 1) (hd : ∀ k : Fin T, |d k| ≤ 1) :
    |selState T α s d| ≤ 1

theorem selCopyLoss_exact (T : ℕ) (α : ℝ) :
    let p := selSigmoid α
    selCopyLoss T α = (1 - p ^ (T + 1)) ^ 2 + ((1 - p) / (1 + p)) * (1 - p ^ (2 * T))

theorem hasDerivAt_selCopyLoss (T : ℕ) (hT : 1 ≤ T) (α : ℝ) :
    HasDerivAt (selCopyLoss T) (selCopyGrad T α) α ∧ selCopyGrad T α < 0

theorem sel_ssm_gd_global_convergence (T : ℕ) (hT : 1 ≤ T) {η α₀ : ℝ}
    (hη : 0 < η) (hα₀ : 0 ≤ α₀) (t : ℕ) :
    let α := (selStep T η)^[t] α₀
    α₀ ≤ α ∧
    Real.exp (2 * α₀) + (η / 8) * (t : ℝ) ≤ Real.exp (2 * α) ∧
    1 - selSigmoid α ≤ (Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ)))⁻¹ ∧
    selCopyLoss T α ≤ (((T : ℝ) + 1) ^ 2 + 1) /
      Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ))

theorem a42_mtmoe_and_selssm_witness :
    (∀ ws wc b : ℝ, (2 : ℝ)⁻¹ ≤ (2 * (4 : ℝ))⁻¹ *
      ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2) ∧
    (∀ t : ℕ,
      let p := (moe2Step (1 / 16) 0)^[t] (1, 1 / 2)
      mtMoeBatchAuxLoss ![![0, p.1], ![0, -p.1]] switchX = 1 ∧
      (2 : ℝ)⁻¹ * (Real.tanh p.1 * p.2 - 1) ^ 2 ≤
        (1 - (9 / 256 : ℝ)) ^ (2 * t) * ((2 : ℝ)⁻¹ * (Real.tanh 1 * (1 / 2) - 1) ^ 2)) ∧
    (∀ t : ℕ,
      let p := (moe2Step (1 / 64) (1 / 4))^[t] (1, 1 / 2)
      1 - (Real.exp 2 + (t : ℝ) / 1024)⁻¹ ≤ moeRouter ![p.1, -p.1] 0) ∧
    (∀ a b : ℝ, |a| ≤ 1 → (10 / 11 : ℝ) ≤ ltiCopyLoss 10 a b) ∧
    (∀ t : ℕ,
      let α := (selStep 10 1)^[t] 0
      (∀ s d, |s| ≤ 1 → (∀ k : Fin 10, |d k| ≤ 1) → |selState 10 α s d| ≤ 1) ∧
      selCopyLoss 10 α ≤ (122 : ℝ) / Real.sqrt (1 + (t : ℝ) / 8)) ∧
    (∃ t : ℕ, selCopyLoss 10 ((selStep 10 1)^[t] 0) < (1 / 2 : ℝ))

```

### `M35` — M35 (`M-1` | `M33 × M34`): Random-Init `λ_min(K(0))` & Output Concentration, — Unconditional High-Probability Global NTK Convergence & `n > d` Non-Orthogonal `tanh` Positivity
*File*: `TheoryLab/NNSubRiemannian/M35RandomInitNTK.lean` (1573 lines | 15 theorems, 10 lemmas, 7 defs)

```lean
theorem ntkPopGram_psd_and_upper {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n d : ℕ}
    {σ' : ℝ → ℝ} {L₁ R : ℝ} (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ) (v : Fin n → ℝ) :
    0 ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v) ∧
    dotProduct v ((ntkPopGram σ' x wOf).mulVec v) ≤
      ((n : ℝ) * L₁ ^ 2 * R ^ 2) * dotProduct v v

theorem ntkPopGram_quad_ge_feature_mul_min_norm_sq {Ω : Type*} [Fintype Ω] {n d : ℕ}
    (σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (wOf : Ω → Fin d → ℝ)
    {lamH rMin : ℝ} (hlamH : 0 ≤ lamH) (hrMin : 0 ≤ rMin)
    (hH : ∀ u : Fin n → ℝ,
      lamH * dotProduct u u ≤ dotProduct u ((ntkFeatPopGram σ' x wOf).mulVec u))
    (hx : ∀ i : Fin n, rMin ≤ vecNorm (x i)) (v : Fin n → ℝ) :
    (lamH * rMin ^ 2) * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v)

theorem finite_hoeffding_abs_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Ω → ℝ) {M : ℝ} (hM : 0 < M) (hbound : ∀ ω, |g ω| ≤ M)
    (N : ℕ) (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ) :
    let μ := (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, g ω
    ((Finset.univ.filter (fun s : Fin N → Ω =>
        τ ≤ |(N : ℝ)⁻¹ * (∑ j : Fin N, g (s j)) - μ|)).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ N ≤
      2 * Real.exp (-((N : ℝ) * τ ^ 2) / (8 * M ^ 2))

theorem ntkGram_spectral_conc {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) {σ' : ℝ → ℝ} {L₁ R ε : ℝ}
    (hL₁ : 0 < L₁) (hR : 0 < R) (hε : 0 < ε)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ) :
    ((Finset.univ.filter (fun Widx : Fin N → Ω =>
        ∃ v : Fin n → ℝ,
          ε * dotProduct v v <
            |dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j)) -
              ntkPopGram σ' x wOf).mulVec v)|)).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ N ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-((N : ℝ) * ε ^ 2) / (8 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4))

theorem ntkGram_lambda_min_conc {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) {σ' : ℝ → ℝ} {L₁ R lamInf : ℝ}
    (hL₁ : 0 < L₁) (hR : 0 < R) (hlamInf : 0 < lamInf)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v)) :
    ((Finset.univ.filter (fun Widx : Fin N → Ω =>
        ¬ ∀ v : Fin n → ℝ,
          (lamInf / 2) * dotProduct v v ≤
            dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j))).mulVec v))).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ N ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4))

theorem ntkGram_lambda_min_conc_paired {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) {σ' : ℝ → ℝ} {L₁ R lamInf : ℝ}
    (hL₁ : 0 < L₁) (hR : 0 < R) (hlamInf : 0 < lamInf)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v)) :
    ((Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
        ¬ ∀ v : Fin n → ℝ,
          (lamInf / 2) * dotProduct v v ≤
            dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v))).card : ℝ) /
        (Fintype.card (NeuronInit Ω) : ℝ) ^ N ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4))

theorem ntkPred_init_conc_paired {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) {σ : ℝ → ℝ} {R Bσ t : ℝ}
    (_hR : 0 ≤ R) (hBσ : 0 < Bσ) (ht : 0 ≤ t)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ) (hw : ∀ ω, vecNorm (wOf ω) ≤ 1) :
    ((Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
        ∃ i : Fin n, t < |ntkPred (initA s) σ (initW wOf s) (x i)|)).card : ℝ) /
        (Fintype.card (NeuronInit Ω) : ℝ) ^ N ≤
      2 * (n : ℝ) * Real.exp (-(t ^ 2) / (8 * Bσ ^ 2))

theorem ntk_random_init_global_exp_conv_whp {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R Bσ lamInf η t δ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hR : 0 < R) (hBσ : 0 < Bσ)
    (hlamInf : 0 < lamInf) (hη : 0 < η) (ht : 0 ≤ t)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (wOf : Ω → Fin d → ℝ) (hw : ∀ ω, vecNorm (wOf ω) ≤ 1)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v))
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hprobK : 2 * (n : ℝ) ^ 2 *
        Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4)) ≤ δ / 2)
    (hprobF : 2 * (n : ℝ) * Real.exp (-(t ^ 2) / (8 * Bσ ^ 2)) ≤ δ / 2)
    (hW1 : 2 * (n : ℝ) * L₁ * L₂ * R ^ 3 *
        (4 * L₁ * R * Real.sqrt n * (vecNorm y + Real.sqrt n * t) /
          ((lamInf / 2) * Real.sqrt N)) ≤ (lamInf / 2) / 2) :
    let rBound := vecNorm y + Real.sqrt n * t
    let ρ := 1 - η * lamInf / 8
    let Dmax := 8 * L₁ * R * Real.sqrt n * rBound / (lamInf * Real.sqrt N)
    let Good := Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
      let W : ℕ → Fin N → Fin d → ℝ :=
        fun k => (ntkStep η (initA s) σ σ' x y)^[k] (initW wOf s)
      vecNorm (ntkRes (initA s) σ x y (initW wOf s)) ≤ rBound ∧
      (∀ v : Fin n → ℝ, (lamInf / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v)) ∧
      (∀ k : ℕ,
        vecNorm (ntkRes (initA s) σ x y (W k)) ≤ ρ ^ k * rBound ∧
        (∀ j : Fin N, vecNorm (W k j - initW wOf s j) ≤ Dmax) ∧
        (∀ v : Fin n → ℝ,
          |dotProduct v ((ntkGram σ' x (W k) - ntkGram σ' x (initW wOf s)).mulVec v)| ≤
            (lamInf / 4) * dotProduct v v) ∧
        (∀ v : Fin n → ℝ, (lamInf / 4) * dotProduct v v ≤
          dotProduct v ((ntkGram σ' x (W k)).mulVec v))))
    1 - δ ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N

theorem ntk_random_init_global_exp_conv_explicit_N {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R Bσ lamInf η δ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hR : 0 < R) (hBσ : 0 < Bσ)
    (hlamInf : 0 < lamInf) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (wOf : Ω → Fin d → ℝ) (hw : ∀ ω, vecNorm (wOf ω) ≤ 1)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v))
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hNK : (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4 / lamInf ^ 2) *
        Real.log (4 * (n : ℝ) ^ 2 / δ) ≤ (N : ℝ))
    (hNW : let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
        let rBound := vecNorm y + Real.sqrt n * t
        4096 * (n : ℝ) ^ 3 * L₁ ^ 4 * L₂ ^ 2 * R ^ 8 * rBound ^ 2 / lamInf ^ 4 ≤ (N : ℝ)) :
    let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
    let rBound := vecNorm y + Real.sqrt n * t
    let ρ := 1 - η * lamInf / 8
    let Dmax := 8 * L₁ * R * Real.sqrt n * rBound / (lamInf * Real.sqrt N)
    let Good := Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
      let W : ℕ → Fin N → Fin d → ℝ :=
        fun k => (ntkStep η (initA s) σ σ' x y)^[k] (initW wOf s)
      vecNorm (ntkRes (initA s) σ x y (initW wOf s)) ≤ rBound ∧
      (∀ v : Fin n → ℝ, (lamInf / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v)) ∧
      (∀ k : ℕ,
        vecNorm (ntkRes (initA s) σ x y (W k)) ≤ ρ ^ k * rBound ∧
        (∀ j : Fin N, vecNorm (W k j - initW wOf s j) ≤ Dmax) ∧
        (∀ v : Fin n → ℝ,
          |dotProduct v ((ntkGram σ' x (W k) - ntkGram σ' x (initW wOf s)).mulVec v)| ≤
            (lamInf / 4) * dotProduct v v) ∧
        (∀ v : Fin n → ℝ, (lamInf / 4) * dotProduct v v ≤
          dotProduct v ((ntkGram σ' x (W k)).mulVec v))))
    1 - δ ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N ∧ Good.Nonempty

theorem ntk_rademacher_init_global_exp_conv_explicit_N {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) (hd_pos : 0 < d)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R Bσ lamInf η δ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hR : 0 < R) (hBσ : 0 < Bσ)
    (hlamInf : 0 < lamInf) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x (rademacherW d)).mulVec v))
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hNK : (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4 / lamInf ^ 2) *
        Real.log (4 * (n : ℝ) ^ 2 / δ) ≤ (N : ℝ))
    (hNW : let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
        let rBound := vecNorm y + Real.sqrt n * t
        4096 * (n : ℝ) ^ 3 * L₁ ^ 4 * L₂ ^ 2 * R ^ 8 * rBound ^ 2 / lamInf ^ 4 ≤ (N : ℝ)) :
    let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
    let rBound := vecNorm y + Real.sqrt n * t
    let ρ := 1 - η * lamInf / 8
    let Dmax := 8 * L₁ * R * Real.sqrt n * rBound / (lamInf * Real.sqrt N)
    let Good := Finset.univ.filter (fun s : Fin N → NeuronInit (Fin d → Bool) =>
      let W : ℕ → Fin N → Fin d → ℝ :=
        fun k => (ntkStep η (initA s) σ σ' x y)^[k] (initW (rademacherW d) s)
      vecNorm (ntkRes (initA s) σ x y (initW (rademacherW d) s)) ≤ rBound ∧
      (∀ v : Fin n → ℝ, (lamInf / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (initW (rademacherW d) s)).mulVec v)) ∧
      (∀ k : ℕ,
        vecNorm (ntkRes (initA s) σ x y (W k)) ≤ ρ ^ k * rBound ∧
        (∀ j : Fin N, vecNorm (W k j - initW (rademacherW d) s j) ≤ Dmax) ∧
        (∀ v : Fin n → ℝ,
          |dotProduct v ((ntkGram σ' x (W k) - ntkGram σ' x (initW (rademacherW d) s)).mulVec v)| ≤
            (lamInf / 4) * dotProduct v v) ∧
        (∀ v : Fin n → ℝ, (lamInf / 4) * dotProduct v v ≤
          dotProduct v ((ntkGram σ' x (W k)).mulVec v))))
    1 - δ ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit (Fin d → Bool)) : ℝ) ^ N ∧
      Good.Nonempty

theorem ntkGram_orthogonal_det_lambda_min {N n d : ℕ} (hN : 0 < N)
    {σ' : ℝ → ℝ} {R rMin cMin : ℝ} (hrMin : 0 ≤ rMin) (hcMin : 0 ≤ cMin)
    (x : Fin n → Fin d → ℝ)
    (horth : ∀ i i' : Fin n, i ≠ i' → dotProduct (x i) (x i') = 0)
    (hnorm_lo : ∀ i : Fin n, rMin ≤ vecNorm (x i))
    (hnorm_hi : ∀ i : Fin n, vecNorm (x i) ≤ R)
    (hσ'_lo : ∀ z : ℝ, |z| ≤ R → cMin ≤ |σ' z|)
    (W : Fin N → Fin d → ℝ) (hW : ∀ j : Fin N, vecNorm (W j) ≤ 1)
    (v : Fin n → ℝ) :
    (cMin ^ 2 * rMin ^ 2) * dotProduct v v ≤ dotProduct v ((ntkGram σ' x W).mulVec v)

theorem ntkGram_antipodal_singular {N n d : ℕ}
    {σ' : ℝ → ℝ} (heven : ∀ z, σ' (-z) = σ' z)
    (x : Fin n → Fin d → ℝ) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (hant : x i₁ = -x i₀)
    (W : Fin N → Fin d → ℝ) :
    let v : Fin n → ℝ := Pi.single i₀ 1 + Pi.single i₁ 1
    dotProduct v v = 2 ∧ dotProduct v ((ntkGram σ' x W).mulVec v) = 0

theorem ntkPopGram_antipodal_singular {Ω : Type*} [Fintype Ω] {n d : ℕ}
    {σ' : ℝ → ℝ} (heven : ∀ z, σ' (-z) = σ' z)
    (x : Fin n → Fin d → ℝ) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (hant : x i₁ = -x i₀)
    (wOf : Ω → Fin d → ℝ) :
    let v : Fin n → ℝ := Pi.single i₀ 1 + Pi.single i₁ 1
    dotProduct v v = 2 ∧ dotProduct v ((ntkPopGram σ' x wOf).mulVec v) = 0

theorem tanh_ntkPopGram_n3_d2_pos (v : Fin 3 → ℝ) :
    (1 / 144 : ℝ) * dotProduct v v ≤
      dotProduct v ((ntkPopGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (rademacherW 2)).mulVec v)

theorem m35_random_init_ntk_witness :
    (∀ v : Fin 3 → ℝ,
      (1 / 144 : ℝ) * dotProduct v v ≤
        dotProduct v ((ntkPopGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (rademacherW 2)).mulVec v)) ∧
    (∀ (N : ℕ), 0 < N →
      let y : Fin 3 → ℝ := ![1, -1, 1]
      let t := Real.sqrt (8 * Real.log 120)
      let rBound := vecNorm y + Real.sqrt 3 * t
      let Dmax := 8 * Real.sqrt 2 * Real.sqrt 3 * rBound / ((1 / 144 : ℝ) * Real.sqrt N)
      ((32 * 9 * 1 * 4 / ((1 / 144 : ℝ) ^ 2)) * Real.log 360 ≤ (N : ℝ)) →
      (4096 * 27 * 1 * 4 * 16 * rBound ^ 2 / ((1 / 144 : ℝ) ^ 4) ≤ (N : ℝ)) →
      let Good := Finset.univ.filter (fun s : Fin N → NeuronInit (Fin 2 → Bool) =>
        let W : ℕ → Fin N → Fin 2 → ℝ :=
          fun k => (ntkStep (1 / 6) (initA s) Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2)
            biasData3 y)^[k] (initW (rademacherW 2) s)
        vecNorm (ntkRes (initA s) Real.tanh biasData3 y (initW (rademacherW 2) s)) ≤ rBound ∧
        (∀ v : Fin 3 → ℝ, (1 / 288 : ℝ) * dotProduct v v ≤
          dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3
            (initW (rademacherW 2) s)).mulVec v)) ∧
        (∀ k : ℕ,
          vecNorm (ntkRes (initA s) Real.tanh biasData3 y (W k)) ≤
            (1 - (1 / 6912 : ℝ)) ^ k * rBound ∧
          (∀ j : Fin N, vecNorm (W k j - initW (rademacherW 2) s j) ≤ Dmax) ∧
          (∀ v : Fin 3 → ℝ, (1 / 576 : ℝ) * dotProduct v v ≤
            dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (W k)).mulVec v))))
      (9 / 10 : ℝ) ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit (Fin 2 → Bool)) : ℝ) ^ N ∧
        Good.Nonempty) ∧
    (∀ (N : ℕ), 0 < N → ∀ (W : Fin N → Fin 2 → ℝ), (∀ j, vecNorm (W j) ≤ 1) →
      let xOrth : Fin 2 → Fin 2 → ℝ := ![![(1 : ℝ), 0], ![0, 1]]
      ∀ v : Fin 2 → ℝ, (1 / 16 : ℝ) * dotProduct v v ≤
        dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) xOrth W).mulVec v)) ∧
    (∀ (N : ℕ) (W : Fin N → Fin 2 → ℝ),
      let xAnt : Fin 2 → Fin 2 → ℝ := ![![(-1 : ℝ), 1], ![1, -1]]
      let v : Fin 2 → ℝ := Pi.single 0 1 + Pi.single 1 1
      dotProduct v v = 2 ∧
      dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) xAnt W).mulVec v) = 0 ∧
      dotProduct v ((ntkPopGram (fun z => (Real.cosh z)⁻¹ ^ 2) xAnt (rademacherW 2)).mulVec v) = 0)

```
