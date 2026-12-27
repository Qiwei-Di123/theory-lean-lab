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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `e53fc1f`, committed `2026-12-27 14:47:53 +0000`)
- **Generated**: `2026-12-27 14:52 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 194 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `194` Lean files (`127,482` lines), **`1286`** public `theorem` declarations, **`440`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=40 (Architecture) | `O`=41 (Optimizers) | `D`=40 (Dynamics & Generalization) | `M`=40 (Macro Effective Theory) | Base=2

---
## Current Framework & Frontier Map (`FRAMEWORK.md`)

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
1. **Closure / Riemannian Submersion**: Gradient flow closes locally on $M = \Phi(\Theta)$ iff $S_\theta^+ \equiv 0$.
2. **Holonomy & 2nd-Order Feature Learning**: Vertical Lie bracket $P_V[X_u, X_v] = -2 S_\theta^-(u, v)$, and a small control loop shifts $K_\theta^{(2)}$ by $-4\,\delta A\,\langle S_\theta^+, S_\theta^-\rangle_\Theta$.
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

### Open-Ended Multi-Tier Exploration & Anti-Boilerplate Policy
- **Open-Ended Frontier Map (NOT a Closed Checklist)**: The original 20 Level-1 boxes (`A-1..5`, `O-1..5`, `D-1..5`, `M-1..5`) were only a *first-pass scaffold* and are now complete (`✅ SOLID`). Exploration is now **widened to Level 2+ Deep Frontiers** (`A-6..9`, `O-6..9`, `D-6..9`, `M-6..9`), and the Theorist is **freely encouraged to add brand-new rows (`X-10+`)** whenever genuinely new theoretical territories emerge.
- **No Boilerplate / No Repetitive Wrapper Pipelines**: Do NOT repeat mechanical templates (such as Rounds 17–27's `Jacobian → Muon ball → exp-rate entry → log entry cert` loop). Every new module must bring genuine mathematical novelty (a new mechanism, phase transition, separation, exact duality, or multi-step dynamical phenomenon).
- **Balanced Rotation Across `{A, O, D, M}`**: Never run two consecutive modules in the same pillar prefix; rotate freely across open frontiers and cross-pillar bridges.
- **Sealed Pillars**: `C` (`C01–C06`) is the established base; `E` (`E01–E25`) is **CLOSED** — never queue `E26+`.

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
   - `M02`: Representation-space / Gram-matrix order-parameter closure (exact width-independent closed ODE for `(P, M₁, M₂)`, exact Neural Feature Ansatz `M₁² = AGOP` iff `C = 0`, and low-rank data subspace invariance).
   - `M03`: Fast-horizontal / slow-vertical two-timescale singular perturbation (global `O(ε)` adiabatic trapping tube and Tikhonov slow-manifold shadowing over `O(1/ε)` slow time).
   - `M04`: Structured data geometry (first-principles two-sided Neural Scaling Law `c_lo t^{-(b-1)/a} ≤ L_M(t) ≤ c_hi t^{-(b-1)/a}` for power-law spectral data and spiked signal-before-noise early-stopping window).

## 6. Capability Coverage Matrix (True Maturity Tracker)

> **Rule**: Do NOT judge pillar progress by file count. Every active track (`A`, `O`, `D`, `M`) is tracked by 5 core foundational capabilities:
> - `✅ SOLID`: Proved in general / high-dimensional / nonlinear form; ready to directly support real ML paper counterparts (`P01+`).
> - `🟡 PROTOTYPE`: Currently verified only in 1D, linear, diagonal, or symmetric toy regimes; requires a real upgrade before marking `✅ SOLID`.
> - `⬜ MISSING`: Genuinely uncovered foundational capability (highest priority).

| ID | Pillar | Core Foundational Capability | Status | Current Modules & Remaining Gap |
| :--- | :---: | :--- | :---: | :--- |
| **`A-1`** | `A` | Softmax, Cross-Entropy & QK-Norm Attention Geometry | ✅ SOLID | `A01, A04, A08, A11` — Fisher-Rao, sharp `1/2` smoothness, QK-Norm lock, label smoothing vs. margin growth, FlashAttention online-softmax monoid, AND `A11` Gemma-2 `c·tanh(z/c)` soft-capping (`1`-Lip, exact `p_i ≤ e^{2c}/(e^{2c}+T-1)` cap) + `μP` `1/d_h` vs. `1/√d_h` attention scaling dichotomy! |
| **`A-2`** | `A` | Positional Encoding & Relative Gauge (`RoPE`) | ✅ SOLID | `A05, A09, A12, A13` — `SO(2)^F` invariance, infinite-context QK-Norm compatibility, Dirichlet decay, conformal breaking, `A12` `ALiBi` exact two-sided decay sandwich/tail/slope hierarchy, AND `A13` `NTK`-aware `RoPE` band-preserving base scaling (`ω_0 = 1` locked, `ω_{d/2-1} / s` stretched, strict interior)! |
| **`A-3`** | `A` | Deep Residual + Pre-Norm / Post-Norm Propagation | ✅ SOLID | `A03, A06, A08, A09, A10, A13, A14, A15` — `radNorm`, Post/Pre-Norm, `DyT`, `LoRA`/`rsLoRA`/`DoRA`, dropout `p^L`, `LayerNorm` affine invariance, AND `A15` `RMSNorm` positive-scale invariance, Pythagorean variance split, zero-mean coincidence, & shift-invariance failure witness! |
| **`A-4`** | `A` | Gated MLPs (`SwiGLU`/`GEGLU`) & Multi-Neuron Nonlinearity | ✅ SOLID | `A02, A07, A11, A14, A15` — multi-neuron competition, `SwiGLU` conservation & indefinite Hessian, `SiLU` `-1` floor, `ReLU`/`LeakyReLU`, AND `A15` symmetric-CDF `GELU`/`SiLU` exact odd/even decomposition & cone bounds! |
| **`A-5`** | `A` | Causal / Multi-Head Attention, MoE Routing & SSM Duality | ✅ SOLID | `A07, A08, A09, A12, A13, A14, A15, M12` — causal/`<BOS>` sink, multi-head, MoE, Mamba-2 SSD, FlashAttention, `GQA`, weight-tying & KV AI, `MLA` `64×` absorption, `SWA` KV cap, AND `A15` `Mixture-of-Depths` exact `C/T` FLOP ratio & `L`-layer savings `(T - C) L d`! |
| **`O-1`** | `O` | Non-Euclidean Steepest Descent & Layerwise Modular Duality (`Muon`/Finsler) | ✅ SOLID | `O02, O04, O07, O11, O12, O13, O15, M01` — Finsler/Newton-Schulz polar trap + rectangular polar decomposition, `RMS→RMS`/`ℓ₁→RMS`/`RMS→ℓ₂` dualities, `Lion` `ℓ_∞` sign-momentum trust region & absorbing box (`O11`), unified heterogeneous `Muon + AdamW` modular budget, `O12` global Hilbert gradient clipping, `O13` Shampoo rank-1 polar collapse + Kronecker compression, AND `O15` exact `SignSGD` `ℓ_∞` steepest-descent duality & `√n` `ℓ₁–ℓ₂` norm sandwich! |
| **`O-2`** | `O` | Large-Step Stability, EoS (`2/η`, Momentum `2(1+β)/η`) & Self-Stabilization | ✅ SOLID | `O03, O06, O09, O10, O11, O13, O14, O15` — GD `2/η` EoS + Heavy-Ball `2(1+β)/η` + Nesterov `NAG` `2(1+β)/(1+2β) ↓ 4/3`, 2D nonlinear self-stabilization, `SAM`, `O13` linear-warmup endpoint iff, `O14` Armijo backtracking termination, AND `O15` Heavy-Ball exact critical damping `β* = (1-√(ηλ))²`, double root `r* = 1-√(ηλ) < 1-ηλ`, & closed-form trajectory! |
| **`O-3`** | `O` | High-D Adaptive Preconditioning (`Adam` under Block-Heterogeneous Curvature) | ✅ SOLID | `O01, O05, O10, O12, O14` — arbitrary-block/dim `Ω(κ log(1/ε))` GD slowdown vs. SignSGD/Adam, `O10` bias-correction ratio & damping threshold, `O12` `Adafactor` rank-1 factorization & cosine decay, AND `O14` exact `ε = 0` positive-scale invariance vs. `ε > 0` strict monotonicity, half-max crossover `c √v̂ = ε`, & `c → ∞` limit! |
| **`O-4`** | `O` | Mini-Batch Stochasticity, Noise Covariance & Critical Batch Size | ✅ SOLID | `E02, D04, O05, O13, O14` — `σ²/B` scaling, `η*(B)`, McCandlish critical batch, `O13` gradient accumulation vs. micro-clip erasure, AND `O14` `Polyak–Ruppert` exact Polyak–Juditsky cancellation `v_∞(1+a)/(1-a) = σ²/λ²` & strict `< σ²/(λ² T)` bound (`> 52×` drop witness)! |
| **`O-5`** | `O` | Discrete Weight Decay + Normalization Coupled Dynamics (`AdamW` Effective LR) | ✅ SOLID | `E04, E07, O01, O08, O09, O10, O15` — exact intrinsic `η_eff = η / ‖W‖`, `ε = 0` EMA scale invariance & Kingma-Ba Cauchy-Schwarz norm bound, zero-mean-leakage `r_*`, persistent-leakage absorbing ball, WSD & Cosine schedule tracking, `O10` coupled-`L₂` vs. decoupled-`AdamW` impossibility, AND `O15` general real-normed-space decoupled WD exact finite-`t` geometric envelope & step-size-independent absorbing ball `B/λ`! |
| **`D-1`** | `D` | Saddle Escape, Staircase Learning & Lazy-vs-Rich Phase Transition | ✅ SOLID | `D01, D02, D06, D07, D08, D14` — multi-mode logistic/power-law staircase, Lazy-vs-Rich NTK drift/travel/nuclear-norm, uniform-in-time NTK bounds, AND `D14` exact spectral-bias hitting time `t_m = log(r_0/ε)/λ_m`, ratio `t_j/t_k = λ_k/λ_j`, & strict residual gap! |
| **`D-2`** | `D` | Spherical Alignment, Token Rank Collapse & Counter-Balance (incl. Causal) | ✅ SOLID | `D03, A06, A07, D11, D13` — Rayleigh-Oja, Dobrushin `(1-m)^L`, doubly-stochastic collapse, `α = 1/L` ResNet floor, `tanh` pitchfork, `D11` Simplex `ETF`, AND `D13` softmax temperature scaling (`τ > 0` order-preserving, `τ → 0⁺` winner-take-all, `τ → ∞` uniform `1/K`)! |
| **`D-3`** | `D` | Non-Convex PL Convergence & Learning-Rate Schedules (`WSD` / Decay) | ✅ SOLID | `D04, D08, D09, D10, D11, D13, D14` — global PL, `∑ η_k`, WSD floor & `O(1/n)` decay, `SWA`/`EMA` crossover, OU Gibbs, cosine symmetry, Bregman three-point identity, AND `D14` linear-decay cooldown exact sums, variance-to-progress² ratio `∈ (1/T, 4/(3T))`, & `O(1/T²)` final variance! |
| **`D-4`** | `D` | **Generalization, Train-vs-Test Risk, Benign Overfitting & Double Descent** | ✅ SOLID | `D05, D07, D08, D09, D12, D13, D14` — min-norm, bias-variance, Woodbury benign overfitting, Grokking, Ridge `λ*`, max-margin, `DPO` Gibbs optimum & `Z`-cancellation, AND `D14` general inner-product-space model-soup exact Pythagorean diversity gain `∑ p_m ‖A w_m - A w̄‖²`! |
| **`D-5`** | `D` | Slow-Manifold Fiber Drift & Grokking Beyond 1D | ✅ SOLID | `D01, O06, D07, D09, D10, D12` — slow-manifold drift, bilinear valley `-η³ s_k³ σ_k²` label-noise drift, `AdamW` Grokking `Ω(μ/λ)` plateau, `SWA`/`EMA` variance reduction, `D10` finite-step sharpness repulsion & basin-selection dichotomy, AND `D12` continual-learning catastrophic forgetting exact cross-Gram law (`iff X₁ X₂ᵀ = 0`) + diagonal-Fisher `EWC` unique global minimizer & Pareto locking! |
| **`M-1`** | `M` | Finite-Width Intrinsic Operator Geometry & Width/Depth Scaling (`μP`) | ✅ SOLID | `M01, M11` — `RmsOpLe ↔ SpecLe`, NTK artifact proof, finite-width `μP`, `L`-layer `e^η - 1` budget, AND `M11` exact Yang–Hu `abc`-parametrization characterization (`c_v - b_v = 1/2`), strict `μP`/`NTK`/`SP` width-`n` limit trichotomy, & `LoRA+` rank-independent `η_B/η_A = (σ_B/σ_A) n` scaling! |
| **`M-2`** | `M` | Representation-Space / Gram Closure & NFA (`M₁² = AGOP`) Beyond Linear | ✅ SOLID | `M02, M05, M11` — exact linear closure + general `(m, d, N, σ)` nonlinear residual (`σ''`), generalized NFA/AGOP master identity, AND `M11` arbitrary rectangular `(k, m, d)` active-cone exact `AGOP = c • NFM` & universal Loewner PSD dominance `0 ≤ vᵀ AGOP v ≤ L₂ vᵀ NFM v` for ANY mask `|s_i| ≤ 1`! |
| **`M-3`** | `M` | Multi-Timescale Fast-Slow Singular Perturbation & Adiabatic Fiber Reduction | ✅ SOLID | `M03, M07` — upgraded from 1D scalar to ANY real inner product space `E` (incl. `r × r` Frobenius imbalance space), time-varying non-symmetric/nonlinear coercive restoring fields `⟪r, F t r⟫ ≥ k_min ‖r‖²`, operator-perturbation robustness (`k_min - δ`), full `O(1/ε)` slow-horizon `O(ε²)` Tikhonov shadowing, and skew-coupled `2D` oscillator witness `K = [[2,-1],[1,2]]`. |
| **`M-4`** | `M` | Data–Capacity–Compute Macro Scaling Laws (`N, D, C` & Sample Complexity) | ✅ SOLID | `M04, D05, M08, M09, M10, M12, A12, M13, M15` — two-sided `L(N, T)`, Chinchilla, Muennighoff, `IsoFLOP`, sparse `MoE`, KV AI, Llama-3 inference-aware overtraining, quantization outlier amplification, AND `M15` exact `Roofline` crossover batch `B* = F/(W c_ops)` + `Speculative Decoding` speedup `(1 - α^{γ+1})/(1 - α)` & `γ = 1` break-even `c < α`! |
| **`M-5`** | `M` | In-Context Learning (ICL) & Compositional / Hierarchical Data Structure | ✅ SOLID | `M06, M08, M09, M10, M13, M14, M15` — linear-attention ICL GD, parity separation, causal induction head, Best-of-`N` `KL`/`pass@k`, `GRPO` affine-invariant advantage, max-entropy ceiling, Bernoulli `Pinsker`, AND `M15` exact `Perplexity` geometric-mean/uniform/reciprocal laws & token miss-error bound `1 - p ≤ -log p`! |

### 6.2 Level 2+ Deep & Unexplored Frontiers (Open-Ended — Freely Extensible to `X-10+`!)

> **Free-Exploration Mandate**: The 20 Level-1 boxes above were only the first-pass foundation. Below are **16 brand-new Level-2 frontiers** spanning major untouched areas of modern deep learning theory (`⬜ OPEN`).
> - Explore freely across these frontiers (always rotating `{A, O, D, M}` and obeying the **Anti-Boilerplate Rule** in `AGENTS.md` — NO repetitive `Jacobian → Muon → exp-rate → log cert` wrapper loops!).
> - **Self-Expanding Map**: If free exploration discovers an exciting, fundamental direction not yet listed below, **append a new row (`A-10+`, `O-10+`, `D-10+`, `M-10+`)** directly into this table!

| ID | Pillar | Deep Frontier Territory | Status | Suggested Core Questions & Theoretical Targets |
| :--- | :---: | :--- | :---: | :--- |
| **`A-6`** | `A` | Expressivity, Circuit Complexity & Formal-Language Separations | 🟡 PROTOTYPE | `A37` — permutation-invariant pooling transposition blindness, arbitrary bounded-logit `[c, c+B]` single-layer softmax self-attention `O(M e^B / T)` sensitivity dilution (sharp `2M/T` at `B=0`), constant-state linear/matrix recurrences for `ℤ₂` parity (exact `2` gap), `ℤ_k` modular counting, & non-Abelian `S₃` word problem (`3×3` matrix SSM, `[s₀₁, s₁₂]` vs `[s₁₂, s₀₁]`). Gap: multi-layer causal positional Transformers, unbounded/hard attention, Dyck/context-free languages, & finite-precision `TC⁰` lower bounds. |
| **`A-7`** | `A` | Generative Model & Continuous-Time Flow Architectures | 🟡 PROTOTYPE | `A36, A40` — exact CFM Pythagorean unbiasedness & gradient identity, Benamou-Brenier straight-line uniqueness in any complete real inner product space `E`, 1-step Reflow double-deficit contraction, `L¹` vs `L²` separation; AND `A40` exact finite-GMM Tweedie posterior-mean formula (1D & arbitrary-`d` coordinatewise) + 1D velocity–score bridge, pointwise ESM/DSM Pythagorean equivalence (`J_DSM = J_ESM + gmmCondScoreVar`, unique minimizer `gmmScore`), 1D Hyvärinen integration-by-parts on `[a, b]` with `R → ∞` boundary vanishing, exact 1D PF-ODE continuity PDE `∂_t p_t + ∂_x (v_t p_t) = 0` for arbitrary differentiable `(α, σ)`, constant-`β` VP-SDE Fokker–Planck PDE equivalence, `snrFlowTime α σ = α/(α+σ)` reparametrization, & exact `tanh` 2-mode mixture witness. Gap: `d`-D improper `ℝ^d` Hyvärinen divergence & PF-ODE PDE, time-varying `β(t)`, stochastic reverse-SDE discretization KL/W₂ error bounds, & non-smooth crossing ODE construction. |
| **`A-8`** | `A` | Equivariant, Geometric, Graph & Multimodal Architectures | 🟡 PROTOTYPE | `A38` — exact DeepSets `S_n`-equivariance iff (`W = a I + b 1 1ᵀ`, `n² → 2` parameters, all `n ≥ 2`), finite-group Reynolds averaging projection & composition closure, doubly-stochastic GNN exponential consensus & Dirichlet-energy oversmoothing, 1-WL `C₆` vs `K₃ ⊔ K₃` depth-`L` impossibility vs `tr(A³) = 0` vs `12`, & CLIP normal-cone modality-gap shift invariance. Gap: continuous `SE(3)`/`SO(3)` spherical harmonics, higher-order `k`-WL hierarchy, & nonlinear graph attention dynamics. |
| **`A-9`** | `A` | Test-Time Compute, Looped / Universal Transformers & Adaptive Depth | 🟡 PROTOTYPE | `A39` — general complete-normed-space DEQ Banach fixed point, geometric convergence & sharp observable residual certificate `‖z-z*‖ ≤ ‖f z - z‖/(1-L)`, exact Neumann telescoping / `L^K/(1-L)` truncation, `HasFDerivAt` implicit differentiation `(1-J) dz* = b` & `O(1)`-memory adjoint fixed point, weight-tied SPD looped linear solver (`ρ* = (κ-1)/(κ+1)`) & 1-layer Chebyshev degree-`2^t` amplification, constant-width-4 ReLU CoT scratchpad exact `d`-bit parity vs affine `L² ≥ 1` (`d ≥ 2`), `WithTop ℝ` Bellman-Ford `t`-hop optimality / pigeonhole `n-1` stabilization / chain impossibility, and ACT early-exit savings & residual stopping guarantee. Gap: IFT existence of `z*(θ)` without assuming curve differentiability, multi-head looped attention dynamics, and stochastic/learned ACT halting policies. |
| **`O-6`** | `O` | SDE / Fokker-Planck & Continuous-vs-Discrete Stochastic Dynamics | 🟡 PROTOTYPE | `O39` — exact arbitrary-`n` non-commuting discrete-SGD Lyapunov solution `η Σ̃_{ij}/(λ_i+λ_j-η λ_i λ_j)`, uniqueness, PSD/SPD preservation, geometric convergence, basis-free spectral wrapper, `HasDerivAt` stationary Fokker-Planck PDE `iff`, skew Ao/Onsager probability current & detailed-balance `iff` (`H Σ = Σ H`), isotropic vs Fisher (`Σ = c H`) vs finite-step non-Gibbs equipartition breaking (`(2-η λ_i)/(2-η λ_j)`), and linear scaling rule `η(B)=κ B` breakdown (`B_crit = 2/(κ λ_max)`). Gap: Itô stochastic calculus, non-convex Kramers barrier escape, heavy-tailed/non-Gaussian invariant measures. |
| **`O-7`** | `O` | Second-Order, Natural Gradient, K-FAC & Spectral Preconditioning | 🟡 PROTOTYPE | `O38` — exact Fisher-Rao pullback SPD & inverse `J⁻¹ Gθ⁻¹ J⁻ᵀ`, contravariant natural-gradient transform & pushforward reparametrization invariance, exact 1-step `G`-quadratic solve, Gauss-Newton vs. full-Hessian decomposition & PSD gap (`r = 0` exactness, non-convex saddle witness), & exact K-FAC Kronecker inverse `(A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹`. Gap: empirical `E[aaᵀ ⊗ ggᵀ] - E[aaᵀ] ⊗ E[ggᵀ]` Kronecker error, full `C²` `fderiv` pullback chain rule, finite-step curvature drift, & Shampoo/SOAP spectral alignment. |
| **`O-8`** | `O` | RL, Post-Training & Preference Optimization Geometry | 🟡 PROTOTYPE | `O37, O41` — exact finite-horizon & discounted Performance-Difference Lemma, exact symmetric-KL mirror policy ascent (`KL+KL = η ΔJ`), Donsker-Varadhan optimality, & exact Goodhart reward-hacking covariance/collapse dichotomy (`β = 40` vs `1/2` vs `0⁺`); AND `O41` exact off-policy IS `χ²` variance, Kish `ESS`, `H`-step product-policy exponential blowup `(1 + χ²)^H`, `2 TV² ≤ χ²` & `KL ≤ log(1+χ²) ≤ χ²`, PPO clipped surrogate 3-regime `HasDerivAt` slope geometry & ratio-ball trust region (`TV ≤ ε/2, χ² ≤ ε², KL ≤ ε²`), exact Schulman/TRPO discounted occupancy-shift bound `‖d_{π'}-d_π‖₁ ≤ 2 γ δ/(1-γ)` & `J_diff - L_surr ≥ -2 M γ δ/(1-γ)²`, arbitrary inner-product-space optimal REINFORCE baseline Pythagorean identity (`b* = 𝔼[R ‖g‖²]/𝔼[‖g‖²]`), and `K ≥ 2` RLOO unbiasedness vs `(K-1)/K` batch-mean shrinkage bias. Gap: continuous-action policy gradient, multi-step stochastic PPO convergence trajectories, and `MeasureTheory` product-space RLOO variance bounds. |
| **`O-9`** | `O` | Non-Convex Saddle Escape, Perturbed GD & Distributed Optimization | 🟡 PROTOTYPE | `O40` — orthogonal-eigenbasis strict-saddle trap vs PGD minimal-time exponential escape `T = ⌈log(R/r)/log(1+ηγ)⌉₊` & unconditional loss drop, inner-product-space DiLoCo/Local-SGD exact client-drift `D_H = (1-(1-ηλ)^H)² ζ²` + Pythagorean global-loss penalty + 1-sync `α*`, complete Async-SGD staleness `iff` stability shrinkage (`2 → 1 → (√5-1)/2`, exact period-6 & minimal period-10 boundary cycles, exponential blowup), and non-convex quartic double-well saddle bonus. Gap: general Hessian-Lipschitz non-convex saddle escape with isotropic noise, heterogeneous non-scalar Hessian Local-SGD bias, and stochastic gradient noise with random delays. |
| **`D-6`** | `D` | True Multi-Step Nonlinear Feature Learning & Circuit Formation | 🟡 PROTOTYPE | `D38` — arbitrary-width 2-layer quadratic XOR exact population loss, per-neuron Noether conservation `2 a_j² - (u_j² + v_j²) = const`, `D₄`-symmetric manifold invariance, cubic-logistic ODE `ṙ = 2 r²(1 - 4 r³)` sharp polynomial `Θ(1/r₀)` escape vs linear `Θ(log(1/r₀))` & post-threshold `e^{-3/2 t}` convergence, general `d`-dim `k`-sparse parity orthonormality / low-degree `L² ≥ 1` blindness (`C(d, k)` tasks), 4-neuron ReLU XOR circuit, and all-`p ≥ 3` real Fourier-inversion + 3-phase-shift width-`3(p - 1) < p²` modular-addition circuit. Gap: Picard-Lindelöf ODE existence, coupled multi-neuron ReLU training trajectories, and full gradient-flow Grokking selection dynamics on `ℤ_p`. |
| **`D-7`** | `D` | Distribution Shift, OOD Generalization, Calibration & Spurious Shortcuts | 🟡 PROTOTYPE | `D39` — Gaussian spurious-shortcut exact `2×2` ERM (`w_s* = 0 ↔ ρ = 0 ∨ v_c = 0`), `HasDerivAt` initial simplicity bias (`|ρ| μ_s > μ_c`), exact group-risk gap & unique global Group-DRO minimax `(μ_c/(μ_c² + v_c), 0)` strictly beating ERM; hard & soft entropy-regularized Group-DRO simplex duality (`q_τ` uniqueness + log-sum-exp sandwich); covariate-shift IW unbiasedness & Bayes invariance vs binary label-shift log-odds intercept shift & exact BBSE `C⁻¹ μ_q`; exact Brier & binary Log-Loss strict properness regrets, Murphy (1973) `REL - RES + UNC` decomposition (`REL = 0 ↔ calibrated`), and `ECE ≤ √REL`. Gap: multi-step nonlinear spurious-feature gradient trajectories, continuous-support Radon-Nikodym importance weighting, and temperature-scaling calibration optimality on multi-class logits. |
| **`D-8`** | `D` | Self-Supervised, Contrastive & Predictive Representation Dynamics | 🟡 PROTOTYPE | `D36` — exact InfoNCE alignment-uniformity split, regular Simplex ETF global minimizer & `finrank < K - 1` collapse impossibility + existence in `ℝ^K`, symmetric no-stopgrad exponential collapse, BYOL universal Noether law `‖W‖_F² + 2 tr P = const`, & eigenmode anti-collapse invariant. Gap: full nonlinear masked-prediction/JEPA dynamics & stochastic augmentation trajectories. |
| **`D-9`** | `D` | Multi-Agent, Self-Play & Game-Theoretic Training Dynamics | 🟡 PROTOTYPE | `D37, D40` — bilinear min-max 5-way separation (Sim-GDA blowup, continuous Hamiltonian, Alt-GDA shadow invariant, Extragradient `1/L` transition, Proximal-Point) & Matching Pennies Nash; AND `D40` arbitrary finite `M`-player exact potential games (Lyapunov descent, `≤ (Φ_max-Φ_min)/δ` & `< |S|` termination, pure Nash existence), elementary Hoeffding's lemma (`η²/8`) + Hedge/MWU exact KL-Bregman regret `√(T log n / 2)` & Freund–Schapire minimax convergence, complete finite-alphabet Pinsker's inequality, continuous-time bipartite/skew replicator KL conservation, discrete MWU strict outward KL drift vs. global Mirror-Prox KL decrease (`|A_{ij}| ≤ L, η L < 1`), and exact all-`η > 0` linearized OMWU Matching Pennies phase diagram (`iff η < 1/√3`, critical damping `η* = 1/2`, boundary `1/√3` period-6). Gap: general non-convex-non-concave games, nonlinear global OMWU trajectory contraction, ODE Picard–Lindelöf existence, and multi-player non-zero-sum equilibria. |
| **`M-6`** | `M` | Random Matrix Theory (RMT) & Free Probability Macro-Laws | 🟡 PROTOTYPE | `M36, M40` — exact finite-D additive/multiplicative rank-1 secular equations, orthogonal invariance, Cauchy interlacing, BBP phase transition (`θ_c = √γ`, `λ_out = (1+θ)(1+γ/θ)`, overlap `(1-γ/θ²)/(1+γ/θ)`), AND `M40` Catalan/Dyck reflection bijection + semicircle Stieltjes (both sign conventions) & free additive R-transform `R_{v₁}+R_{v₂}=R_{v₁+v₂}`, Narayana-MP reflection bijection bridged directly to `M36.mpStieltjes` (`γ z s² - (z+γ-1) s + 1 = 0`, R-transform `1/(1-γw)`, truncated cancellation, transpose duality `γ^{k-1} m_k(γ⁻¹) = m_k(γ)`), Weyl stability, rank-`r` PSD interlacing, outlier count lower bound, and arbitrary-`(n, s, r)` sharp constant-`1` operator-norm Davis–Kahan `sin Θ` (shifted-resolvent proof, zero `√r` loss!). Gap: asymptotic convergence `n⁻¹ X Xᵀ → μ_MP`, general non-crossing partition `NC(n)` cumulant algebra, non-Hermitian bulk, & heavy-tailed spectral exponents. |
| **`M-7`** | `M` | Information Theory, Bottleneck, Compression & Rate-Distortion | 🟡 PROTOTYPE | `M37` — exact Gaussian reverse water-filling optimality/uniqueness/pruning cutoff, finite-alphabet Shannon Data-Processing chain rule (`I(X;Y)-I(X;Z)=I(X;Y|Z)≥0` with sufficiency iff), & Gaussian Information Bottleneck 2nd-order phase transition (`β_c = 1/ρ²`). Gap: non-Gaussian Blahut-Arimoto convergence, MDL/Kolmogorov complexity bounds, & discrete multi-layer neural quantization rate-distortion limits. |
| **`M-8`** | `M` | Mean-Field / Wasserstein Gradient Flow & Feature-Learning Bridges | 🟡 PROTOTYPE | `M38` — exact Gibbs inequality (allowing boundary zeros), Fenchel-Rockafellar duality gap `F_τ(μ)-D(λ) = ½‖r-λ‖² + τ KL(μ‖G_λ)`, Boltzmann-Gibbs global optimality & strict uniqueness, Fisher-Rao birth-death dissipation `-Var_μ(g) ≤ 0` with zero spurious local minima, exact finite-particle `O(1/m)` product variance, coordinatewise Kantorovich/W₁ sensitivity, & `1/m` vs `1/√m` velocity scaling. Gap: infinite-D measure-space Wasserstein-2 PDE existence, Brouwer fixed-point existence, & multi-step nonlinear particle propagation of chaos. |
| **`M-9`** | `M` | Test-Time Scaling, Reasoning Search & Generative Sample-Quality Laws | 🟡 PROTOTYPE | `M39` — exact Best-of-`N` exponential lower bound `N ≥ (1 - η) p^{-H}` & log-factor bound vs oracle PRM quasi-linear `B H = O((H/p) log(H/η))`, exact equal-budget pointwise dominance (`prmSuccess ≥ bonSuccess`, strict for `H, B ≥ 2`), noisy PRM horizon ceiling `qStep^H` & attainment transition, CoT 2-state error vs self-correction exact closed form / oscillation / `β > α` majority phase transition, binary noisy-verifier Best-of-`N` precision cancellation & monotonicity trichotomy + 3-type Goodhart rise-then-collapse `(1-ε)^N - (1-q-ε)^N → 0`, general finite-state Doeblin Markov KL contraction `(1 - a)^T → 0`, and 1D Gaussian VP DDPM forward KL contraction `(1 - β)^T → 0`. Gap: multi-beam backtracking trees, value-guided MCTS, and `d`-D non-Gaussian reverse diffusion score-error KL/W₂ discretization bounds. |


---

## Full Module Catalog (Grouped by Pillar, Proof Bodies Stripped)

### Pillar 1 (`C`) — Core Sub-Riemannian Base (6 modules)
- **`C01`** (8 thms): C01: Matrix Factorization `Φ(W₁, W₂) = W₂ W₁` — Balance Conservation & Imbalance Invariance
- **`C02`** (20 thms): C02: Matrix Factorization `Φ(W₁, W₂) = W₂ W₁` — Exact Lyapunov Holonomy Equation
- **`C03`** (10 thms): C03: RMSNorm / 0-Homogeneous Radial Vertical Fiber Identity
- **`C04`** (12 thms): C04: Proposition 1 — Function-Space Closure / Riemannian Submersion
- **`C05`** (13 thms): C05: Proposition 2 — Horizontal Curvature & Infinitesimal Holonomy Shift
- **`C06`** (8 thms): C06: Proposition 3 — Mirror Descent / Hessian Integrability Obstruction

### Pillar 2 (`E`) — Linear Matrix Geometry (CLOSED) (25 modules)
- **`E01`** (12 thms): E01: 2-Layer Nonlinear Network — Activation Curvature `σ''` & Holonomy
- **`E02`** (20 thms): E02: Discrete SGD & Mini-Batch Baker–Campbell–Hausdorff (BCH) Vertical Drift
- **`E03`** (30 thms): E03: Full Pre-Norm Transformer Block (`RMSNorm + Attention + SwiGLU + Residual`)
- **`E04`** (24 thms): E04: Real-Training Symmetry Breaking — Weight Decay, Differential LR, Rotational Equilibrium & `ε > 0` RMSNorm
- **`E05`** (24 thms): E05: Arbitrary-Depth `L`-Layer Linear Networks — Balance Conservation, Weight Decay, Differential LR & Balance…
- **`E06`** (7 thms): E06: Converse Poincaré Lemma on Star-Shaped Open Sets — Closing Claim 3 (C06) into a Full `iff`
- **`E07`** (27 thms): E07: Optimizer-Dependent Rotational Equilibrium, Global Multi-Step Convergence & Radial/Balance Leakage
- **`E08`** (18 thms): E08: Exact Discrete Muon Geometry — Spectral-Norm `1/λ` Envelope, Anisotropic & 2-Step Balance Breaking, and 3…
- **`E09`** (25 thms): E09: Arbitrary-Depth `L`-Layer Linear Holonomy — Moment-Map Adjoint, Tridiagonal Lyapunov System & Pure `∏ O(d…
- **`E10`** (20 thms): E10: Arbitrary-Depth `L`-Layer Linear `S⁺ / S⁻` Orthogonal Duality, Zero-Holonomy Balanced Law & Isotropic SGD…
- **`E11`** (18 thms): E11: Universal `L`-Layer Balanced Isotropic SGD U-Shaped Norm Profile & `L = 2` Geometric Self-Balancing
- **`E12`** (18 thms): E12: Factorization Mirror-Descent Trichotomy — Diagonal KL / Arcsinh / Tsallis vs. `SPD(2)` Bures-Wasserstein …
- **`E13`** (14 thms): E13: All-Depth `L ≥ 2` `SPD(2)` No-Mirror-Descent Theorem (Exact Codazzi Obstruction Formula)
- **`E14`** (14 thms): E14: Canonical All-Depth `SPD(2)` `L`-th Root, Scalar-Point Codazzi Flatness & Unconditional No-Mirror-Descent
- **`E15`** (11 thms): E15: Universal All-Depth `L ≥ 2`, All-Dimension `SPD(n)` (`n ≥ 2`) No-Mirror-Descent Theorem
- **`E16`** (17 thms): E16: Scalar-Imbalance `L = 2` Matrix Arcsinh Phase Transition & Global `Sym(n)` Nowhere-Mirror-Descent
- **`E17`** (16 thms): E17: Diagonal `L = 2` Arcsinh Q-Potential Implicit Bias (`ℓ₂ ↔ ℓ₁` Phase Transition) & Exact Matrix-vs-Spectra…
- **`E18`** (17 thms): E18: Universal All-Depth `L ≥ 2` Daleckii-Krein Softening Ratio, Conjugate-Depth Duality & Complete `L = 2` Ar…
- **`E19`** (13 thms): E19: Universal `SPD(n)` / `Sym(n)` Loewner Softening, Anisotropy Monotonicity of `ρ_L`, Exact Condition-Number…
- **`E20`** (22 thms): E20: Complete `Sym(n)` Arcsinh Loewner Sandwich, Global Isospectral Alignment-Time Speedup & Exact `L ≥ 1` Spe…
- **`E21`** (9 thms): E21: First-Principles 3D Cone Riemann Tensor, All-Depth Rank-1 Boundary Saturation (`K_link(L, 0⁺) ≡ 2`, `L² -…
- **`E22`** (7 thms): E22: Negative Sectional Curvature & Scalar Sign-Flip Phase Transition on Unbalanced `L = 2` `Sym(2)` Arcsinh &…
- **`E23`** (7 thms): E23: Complete All-`Sym(2)` Unbalanced `L = 2` Arcsinh Riemann Tensor, Global Non-Scalar Negative Curvature The…
- **`E24`** (13 thms): E24: Twin Indefinite `Sym(2)` Warped Cone, Universal `-1/3` Anti-Scalar Duality, — `L = 3` Real Matrix Pullbac…
- **`E25`** (5 thms): E25: All-Depth Balanced Indefinite Matrix Pullback, Infinite-Depth Curvature Convergence — (Outer `1 + sec²(2φ…

### Pillar 4 (`A`) — Nonlinear & Architecture Primitives (40 modules)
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
- **`A24`** (4 thms): A24 (`A01 × A03 × A05 × A16 × A18 × A22 × A23 × D23 × M24` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens…
- **`A25`** (7 thms): A25 (`A01 × A03 × A05 × A16 × A23 × A24 × O25 × D24 × M25` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens…
- **`A26`** (5 thms): A26 (`A04 × A07 × A11 × A22 × A23 × A24 × A25` | Deepens `A-1`, `A-3`, `A-4`, `A-5` — opens Round 18, 136th Le…
- **`A27`** (5 thms): A27 (`A01 × A04 × A05 × A11 × A23 × A25 × A26` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 19, 1…
- **`A28`** (5 thms): A28 (`A11 × A24 × A25 × A26 × A27 × M20 × D15` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 20, 1…
- **`A29`** (4 thms): A29 (`A04 × A08 × A22 × A26 × A28 × M22` | Deepens `A-1`, `A-4`, `A-5` — opens Round 21, 148th Lean file): — `…
- **`A30`** (4 thms): A30 (`A04 × A12 × A23 × A28 × A29` | Deepens `A-1`, `A-4`, `A-5` — **30th `A` milestone, opens Round 22, 152nd…
- **`A31`** (3 thms): A31 (`A30 × O31 × A29 × A26 × A24` | Deepens `A-1`, `A-4`, `A-5` — **opens Round 23, 156th Lean file!**): — `S…
- **`A32`** (3 thms): A32 (`A31 × A30 × A27 × A24` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **opens Round 24, 160th Lean file m…
- **`A33`** (4 thms): A33 (`A32 × A28 × A24` | Deepens `A-1`, `A-3`, `A-4`, `A-5` — **opens Round 25, 164th Lean file!**): — `SiLU` …
- **`A34`** (4 thms): A34 (`A01 × A05 × A24 × A31 × A32` | Deepens `A-1`, `A-2`, `A-3`, `A-5` — **opens Round 26, 168th Lean file!**…
- **`A35`** (4 thms): A35 (`A12 × A14 × A15 × A31 × A32 × A33` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **opens Round 27, 172nd…
- **`A36`** (5 thms): A36 (`A-7` | Level-2 Frontier: Generative Flow Matching & Rectified Flow Geometry): — Conditional Flow Matchin…
- **`A37`** (4 thms): A37 (`A-6` | Level-2 Frontier): Permutation-Invariant Attention vs. Recurrent State-Tracking Separation
- **`A38`** (6 thms): A38 (`A-8` | Level-2 Frontier: Equivariant, Geometric, Graph & Multimodal Architectures): — DeepSets `S_n` Equ…
- **`A39`** (5 thms): A39 (`A-9` | Level-2 Frontier: Test-Time Compute, Looped / Universal Transformers & Adaptive Depth): — DEQ Fix…
- **`A40`** (4 thms): A40 (`A-7` | Level-2 Deepening toward `SOLID`: Generative Models & Continuous-Time Flows): — Exact Tweedie For…

### Pillar 3 (`O`) — Optimizers & Large-Step Stability (41 modules)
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
- **`O25`** (4 thms): O25 (`O02 × O15 × O18 × O20 × O23 × O24 × A24 × M23` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — `Attentio…
- **`O26`** (4 thms): O26 (`O02 × O20 × O25 × A24 × A25 × M23 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — `Multi-Head` `K…
- **`O27`** (4 thms): O27 (`O20 × O25 × O26 × A26 × M23 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — 137th Lean file): — `Mo…
- **`O28`** (4 thms): O28 (`O25 × O26 × O27 × A27 × D15 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — 141st Lean file): — `Mu…
- **`O29`** (4 thms): O29 (`O25 × O27 × O28 × A28 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — 145th Lean file): — `Muon`-Tr…
- **`O30`** (4 thms): O30 (`O29 × A29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **30th `O` milestone, 149th Lean file!**)…
- **`O31`** (4 thms): O31 (`O30 × A30 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **153rd Lean file!**): — `Muon`-Trained `…
- **`O32`** (4 thms): O32 (`O31 × A31 × O25 × O29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **157th Lean file!**): — `Muo…
- **`O33`** (4 thms): O33 (`O32 × A32 × O25 × O29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **161st Lean file!**): — `Muo…
- **`O34`** (4 thms): O34 (`O33 × A33 × O25 × O29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **165th Lean file!**): — `Muo…
- **`O35`** (4 thms): O35 (`O34 × O25 × O29 × A34 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **169th Lean file!**): — `Muo…
- **`O36`** (4 thms): O36 (`O35 × O25 × O29 × A35 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **173rd Lean file!**): — `Lay…
- **`O37`** (5 thms): O37 (`O-8` | Level-2 Frontier: RL Policy-Gradient, Trust-Region Monotonic Improvement & Reward Hacking): — Exa…
- **`O38`** (4 thms): O38 (`O-7` | Level-2 Frontier): Fisher-Rao Natural Gradient Invariance, Gauss-Newton vs. Hessian PSD Gap & K-F…
- **`O39`** (7 thms): O39 (`O-6` | Level-2 Frontier: SDE / Fokker-Planck & Continuous-vs-Discrete Stochastic Dynamics): — Anisotropi…
- **`O40`** (6 thms): O40 (`O-9` | Level-2 Frontier: Non-Convex Saddle Escape, Perturbed GD & Distributed Optimization): — Strict-Sa…
- **`O41`** (4 thms): O41 (`O-8` | Level-2 Deepening toward `SOLID`: RL, Post-Training & Preference Optimization Geometry): — Off-Po…

### Pillar 5 (`D`) — Long-Time Dynamics & Generalization (40 modules)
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
- **`D24`** (4 thms): D24 (`D04 × D22 × D23 × O25 × A24 × M23 × M24` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **130th Lean File…
- **`D25`** (4 thms): D25 (`D23 × D24 × O26 × A25 × M24` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — High-Probability `Multi-Hea…
- **`D26`** (4 thms): D26 (`D23 × D24 × O27 × A26` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — 138th Lean file): — High-Probabilit…
- **`D27`** (3 thms): D27 (`D24 × D26 × O28 × A27 × D15` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — 142nd Lean file): — Exponenti…
- **`D28`** (4 thms): D28 (`D24 × D27 × O29 × A28 × D15` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — 146th Lean file): — Exponenti…
- **`D29`** (4 thms): D29 (`D24 × D28 × O30 × A29` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **150th Lean File Milestone!**): — …
- **`D30`** (4 thms): D30 (`D29 × O31 × A30` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **30th `D` milestone, 154th Lean file!**)…
- **`D31`** (4 thms): D31 (`D30 × D24 × O32 × A31` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **158th Lean file!**): — Exponentia…
- **`D32`** (4 thms): D32 (`D31 × D24 × O33 × A32` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **162nd Lean file!**): — Exponentia…
- **`D33`** (4 thms): D33 (`D32 × D24 × O34 × A33` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **166th Lean file!**): — Exponentia…
- **`D34`** (4 thms): D34 (`D33 × D24 × O35 × A34` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **170th Lean file milestone!**): — …
- **`D35`** (4 thms): D35 (`D34 × D24 × O36 × A35` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **174th Lean file!**): — Exponentia…
- **`D36`** (5 thms): D36 (`D-8` | Level-2 Frontier: Self-Supervised / Contrastive Learning & BYOL Anti-Collapse): — Hyperspherical …
- **`D37`** (8 thms): D37 (`D-9` | Level-2 Frontier: Multi-Agent, Self-Play & Game-Theoretic Training Dynamics): — Bilinear Min-Max …
- **`D38`** (5 thms): D38 (`D-6` | Level-2 Frontier: True Multi-Step Nonlinear Feature Learning & Circuit Formation): — 2-Layer Quad…
- **`D39`** (5 thms): D39 (`D-7` | Level-2 Frontier: Distribution Shift, OOD Generalization, Calibration & Spurious Shortcuts): — Sp…
- **`D40`** (6 thms): D40 (`D-9` | Level-2 Deepening toward `SOLID`: Multi-Agent & Game-Theoretic Training Dynamics): — Exact Potent…

### Macro Layer (`M`) — Macroscopic Effective Theory (Post-NTK / Mean-Field) (40 modules)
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
- **`M15`** (4 thms): M15 (`M04 × M12 × M13 × A04 × A09` | Deepens `M-4`, `M-5`): — Speculative Decoding Speedup Law, Roofline Criti…
- **`M16`** (4 thms): M16 (`M12 × M13 × M14 × M15 × A13 × D15` | Deepens `M-4`, `M-5`): — `KV-Cache` Group Quantization, Arbitrary-A…
- **`M17`** (4 thms): M17 (`M04 × M12 × M13 × M14 × M15 × M16 × D15` | Deepens `M-1`, `M-4`, `M-5`): — `Pipeline-Parallel` Bubble La…
- **`M18`** (4 thms): M18 (`M04 × M12 × M13 × M14 × M15 × M16 × M17 × D15 × D17` | Deepens `M-1`, `M-4`, `M-5`): — `Amdahl` vs. `Gus…
- **`M19`** (4 thms): M19 (`M04 × M15 × M16 × M17 × M18 × D15 × D17 × D18 × A18` | Deepens `M-1`, `M-4`, `M-5`): — `Ring All-Reduce`…
- **`M20`** (4 thms): M20 (`M15 × M17 × M18 × M19 × A18 × A19 × D15 × D19` | Deepens `M-1`, `M-4`, `M-5` — **20th `M` Milestone**): …
- **`M21`** (4 thms): M21 (`M15 × M16 × M17 × M18 × M19 × M20 × A18 × D15 × D20` | Deepens `M-1`, `M-4`, `M-5`): — `Mutual Informati…
- **`M22`** (4 thms): M22 (`M15 × M16 × M17 × M18 × M19 × M20 × M21 × D15 × D18 × D21 × O20` | Deepens `M-1`, `M-4`, `M-5`): — Exact…
- **`M23`** (5 thms): M23 (`M17 × M19 × M20 × M21 × M22 × D22 × O23 × A22` | Deepens `M-1`, `M-4`, `M-5` — closes Round 14): — Macro…
- **`M24`** (4 thms): M24 (`M13 × M16 × M22 × M23 × D23 × O24 × A23` | Deepens `M-1`, `M-4`, `M-5` — closes Round 15): — Finite-Clas…
- **`M25`** (4 thms): M25 (`M22 × M23 × M24 × A24 × O25 × D24` | Deepens `M-1`, `M-4`, `M-5` — closes Round 16): — `PAC` Attention S…
- **`M26`** (4 thms): M26 (`M24 × M25 × A25 × O26 × D25` | Deepens `M-1`, `M-4`, `M-5` — closes Round 17, 135th Lean file): — `PAC` …
- **`M27`** (4 thms): M27 (`M24 × M25 × M26 × A26 × O27 × D26` | Deepens `M-1`, `M-4`, `M-5` — closes Round 18, 139th Lean file): — …
- **`M28`** (4 thms): M28 (`M24 × M26 × M27 × A27 × O28 × D27` | Deepens `M-1`, `M-4`, `M-5` — closes Round 19, 143rd Lean file): — …
- **`M29`** (4 thms): M29 (`M24 × M26 × M28 × A28 × O29 × D28` | Deepens `M-1`, `M-4`, `M-5` — closes Round 20, 147th Lean file): — …
- **`M30`** (4 thms): M30 (`M24 × M29 × A29 × O30 × D29` | Deepens `M-1`, `M-4`, `M-5` — **30th `M` milestone, closes Round 21, 151s…
- **`M31`** (4 thms): M31 (`M24 × M30 × A30 × O31 × D30` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 22, 155th Lean file!**): — `…
- **`M32`** (4 thms): M32 (`M24 × M31 × A31 × O32 × D31` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 23, 159th Lean file!**): — `…
- **`M33`** (4 thms): M33 (`M24 × M32 × A32 × O33 × D32` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 24, 163rd Lean file!**): — `…
- **`M34`** (5 thms): M34 (`M24 × M33 × A33 × O34 × D33` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 25, 167th Lean file!**): — T…
- **`M35`** (5 thms): M35 (`M24 × M34 × A34 × O35 × D34` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 26, 171st Lean file!**): — D…
- **`M36`** (6 thms): M36 (`M-6` | Level-2 Frontier: Random Matrix Theory & Spiked Spectral Phase Transition): — Rank-1 Spiked Pertu…
- **`M37`** (4 thms): M37 (`M-7` | Level-2 Frontier: Information Theory, Bottleneck & Rate-Distortion): — Gaussian Rate-Distortion R…
- **`M38`** (5 thms): M38 (`M-8` | Level-2 Frontier: Mean-Field / Wasserstein Gradient Flow & Feature-Learning Bridges): — Entropic …
- **`M39`** (5 thms): M39 (`M-9` | Level-2 Frontier: Test-Time Scaling, Reasoning Search & Generative Sample-Quality Laws): — Best-o…
- **`M40`** (11 thms): M40 (`M-6` | Level-2 Deepening toward `SOLID`: Random Matrix Theory & Free Probability Macro-Laws): — Wigner S…

---

## Exact Lean Theorem Signatures of the 2 Newest Modules (Full Recent-6 in `packet_recent.md`)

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
