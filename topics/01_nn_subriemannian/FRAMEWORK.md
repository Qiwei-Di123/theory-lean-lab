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

### Uniform Coverage-Driven & Cross-Pillar Synthesis Policy
- **Progress Is Measured by Capability Coverage, NOT File Count**: Module counts can hide major conceptual blind spots (e.g., 1D/linear prototypes or missing generalization/stochasticity blocks). Track true maturity in **Section 6 (Capability Coverage Matrix)** using `⬜ MISSING`, `🟡 PROTOTYPE`, and `✅ SOLID`.
- **Balanced Rotation Across `{A, O, D, M}`**: Never run two consecutive modules in the same pillar prefix. Prioritize filling **`⬜ MISSING`** capabilities first, then upgrading **`🟡 PROTOTYPE` → `✅ SOLID`** (high-D / nonlinear / general), preferring **cross-pillar bridges** (e.g., `O × M`, `D × M`, `M × A`, `A × D`, `O × D`) over isolated single-layer variants.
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
| **`A-2`** | `A` | Positional Encoding & Relative Gauge (`RoPE`) | ✅ SOLID | `A05, A09, A12` — `SO(2)^F` invariance, infinite-context QK-Norm compatibility (extended to shared-KV GQA groups in `A09`), Dirichlet decay, conformal breaking, AND `A12` `ALiBi` exact two-sided exponential decay sandwich, geometric tail bound, slope monotonicity, & `2^{-8h/H}` head-slope hierarchy! |
| **`A-3`** | `A` | Deep Residual + Pre-Norm / Post-Norm Propagation | ✅ SOLID | `A03, A06, A08, A09, A10` — exact `radNorm` Fréchet calculus (`ε = 0` RMSNorm/LayerNorm in arbitrary Hilbert space `E`), Post-Norm constant radius & exponential Jacobian decay/explosion, Pre-Norm `1/√L` & `1/L` bounds, `DyT` smooth boundedness & `A09` inductive `L`-layer Pre-DyT `HasFDerivAt` composition (`‖J_L‖ ≤ (1 + BG/L)^L ≤ exp(BG)`), AND `A10` `PEFT` primitives: `LoRA` rectangular rank/tangent/zero-init asymmetry, `rsLoRA` (`α/√r`) rank-stable norm vs. `O(1/r)` collapse, & `DoRA` exact Pythagorean magnitude-direction decoupling via `A06.radNorm`! |
| **`A-4`** | `A` | Gated MLPs (`SwiGLU`/`GEGLU`) & Multi-Neuron Nonlinearity | ✅ SOLID | `A02, A07, A11` — smooth multi-neuron competition + gated bilinear (`SwiGLU`) exact `p`-homogeneous scaling, `‖w₁‖² - ‖w₃‖²` conservation, indefinite mixed Hessian (`det < 0` even at `σ'' = 0`), AND `A11` exact `SiLU`/`SwiGLU` `HasDerivAt` (reusing `E03.silu`/`E03.sigmoid`), global strict floor `-1 < silu x`, `|silu x| ≤ |x|`, and box bound `|swiglu u v| ≤ UV`! |
| **`A-5`** | `A` | Causal / Multi-Head Attention, MoE Routing & SSM Duality | ✅ SOLID | `A07, A08, A09, A12, M12` — causal stochasticity/future-independence/`<BOS>` sink contraction, multi-head orthogonal Pythagorean decomposition, MoE aux-loss variance & restoring gradient, exact Mamba-2 SSD recurrent↔parallel duality, arbitrary-tile online-softmax FlashAttention monoid, `A09` `GQA` exact `H/G` KV savings & sharp rank law, `A12` non-separable weight-tied embedding/LM-head coupled gradient + `2×` savings & KV-cache decode/prefill arithmetic-intensity law (`H/G` uplift), AND `M12` sparse `top-k` of `E` `MoE` exact active-FLOP speedup `1 < savings ≤ E/k` (equality iff `N_shared = 0`)! |
| **`O-1`** | `O` | Non-Euclidean Steepest Descent & Layerwise Modular Duality (`Muon`/Finsler) | ✅ SOLID | `O02, O04, O07, O11, O12, O13, M01` — Finsler/Newton-Schulz polar trap + rectangular polar decomposition, `RMS→RMS`/`ℓ₁→RMS`/`RMS→ℓ₂` dualities, `Lion` `ℓ_∞` sign-momentum trust region & absorbing box (`O11`), unified heterogeneous `Muon + AdamW` modular budget, `O12` global Hilbert gradient clipping, AND `O13` Shampoo rank-1 polar collapse (`G_sh = (u/‖u‖)(v/‖v‖)ᵀ` = exact `Muon` polar factor) + `m²+n² < (mn)²` Kronecker compression (`524,288×` at `1024×1024`)! |
| **`O-2`** | `O` | Large-Step Stability, EoS (`2/η`, Momentum `2(1+β)/η`) & Self-Stabilization | ✅ SOLID | `O03, O06, O09, O10, O11, O13` — GD `2/η` EoS + Heavy-Ball `2(1+β)/η` + **Nesterov `NAG` exact complex-root Schur limit `2(1+β)/(1+2β) = 1 + 1/(1+2β) ↓ 4/3`** (strictly tighter than GD & Heavy-Ball!), minimal 2D nonlinear coupled self-stabilization, `SAM` dual-norm curvature bias, AND `O13` linear-warmup exact endpoint iff (`η_max λ_0 ≤ 2W ∧ η_max λ_0 ≤ 2(1+c(W-1))`) guaranteeing global monotone contraction vs. constant-LR blow-up! |
| **`O-3`** | `O` | High-D Adaptive Preconditioning (`Adam` under Block-Heterogeneous Curvature) | ✅ SOLID | `O01, O05, O10, O12` — arbitrary-block/dim `Ω(κ log(1/ε))` GD slowdown vs. `κ`-independent SignSGD & ideal block-RMS Adam (`κ = 10⁶` witness), `O10` exact `Adam` bias-correction ratio & damping threshold, AND `O12` `Adafactor` exact marginal-preserving rank-1 second-moment factorization (`m+n < mn` for `m,n ≥ 3`, `50×` witness at `100×100`) & cosine-annealing exact envelope! |
| **`O-4`** | `O` | Mini-Batch Stochasticity, Noise Covariance & Critical Batch Size | ✅ SOLID | `E02, D04, O05, O13` — exact `σ²/B` mini-batch variance scaling, `η*(B)`, exact hyperbolic Pareto law & McCandlish (2018) `tr(H Σ_g)/(gᵀ H g)`, AND `O13` gradient accumulation exact linearity vs. micro-batch clipping asymmetry (signal-erasure witness `4 → 2 → 0`)! |
| **`O-5`** | `O` | Discrete Weight Decay + Normalization Coupled Dynamics (`AdamW` Effective LR) | ✅ SOLID | `E04, E07, O01, O08, O09, O10` — exact intrinsic `η_eff = η / ‖W‖`, `ε = 0` EMA scale invariance & Kingma-Ba Cauchy-Schwarz norm bound, zero-mean-leakage `r_*` & `η_eff* ∝ √(η λ/d)`, persistent-leakage absorbing ball, WSD & Cosine schedule tracking, unique `ε > 0` `AdamW ↔ E04 SGDW` crossover, AND `O10` Loshchilov–Hutter (2019) exact coupled-`L₂` vs. decoupled-`AdamW` global impossibility whenever `s_i ≠ s_j` (`10×` witness). |
| **`D-1`** | `D` | Saddle Escape, Staircase Learning & Lazy-vs-Rich Phase Transition | ✅ SOLID | `D01, D02, D06, D07, D08` — upgraded from 1D scalar modes to arbitrary rank `r` multi-mode logistic Frobenius-loss staircase & exact sequential plateau separation (`σ_i ≥ 4 σ_j`, `ε ≤ σ_j²/(σ_i + 2 σ_j)`), arbitrary-depth `L ≥ 3` multi-mode power-law `Θ(ε^{-(L-2)/L}/σ_k)` non-overlapping staircase hierarchy (`D08`), multi-mode Lazy-vs-Rich NTK drift/travel/nuclear-norm convergence, AND arbitrary-rank uniform-in-time NTK trajectory error `ℓ₁ ≤ 2 ∑ σ_k³/α_min⁴`, `ℓ₂² ≤ 4 ∑ σ_k⁶/α_min⁸` (diagonalized orthogonal modes; coupled nonlinear multi-mode emergence optional later). |
| **`D-2`** | `D` | Spherical Alignment, Token Rank Collapse & Counter-Balance (incl. Causal) | ✅ SOLID | `D03, A06, A07, D11` — Rayleigh-Oja alignment, non-symmetric/causal Dobrushin `(1-m)^L` contraction, doubly-stochastic `(1-Tm)²` collapse, `α = 1/L` ResNet anti-collapse floor, `d`-D `tanh` pitchfork bifurcation, AND `D11` Papyan (2020) `NC2` Simplex `ETF` universal bound `max_{i≠j} ⟪μ_i, μ_j⟫ ≥ -1/(K-1)` & exact dist² `2K/(K-1)` (`K=3,4` explicit witnesses in `EuclideanSpace`)! |
| **`D-3`** | `D` | Non-Convex PL Convergence & Learning-Rate Schedules (`WSD` / Decay) | ✅ SOLID | `D04, D08, D09, D10, D11` — global PL, `∑ η_k`, WSD floor & `O(1/n)` decay, spectral-bias half-lives, `SWA`/`EMA` variance crossover, `D10` discrete `OU` Gibbs equipartition & `(2/η)⁻` blow-up, AND `D11` `O12.cosineLR` reflection symmetry / exact midpoint-grid average & causal `EMA` drift-lag vs. variance Pareto `(β/(1-β))·((1-β)/(1+β)) = β/(1+β) < 1/2`! |
| **`D-4`** | `D` | **Generalization, Train-vs-Test Risk, Benign Overfitting & Double Descent** | ✅ SOLID | `D05, D07, D08, D09, D12` — min-norm interpolation, exact bias-variance, `p = n` explosion, isotropic shrinkage, Woodbury Bartlett (2020) benign overfitting, split-covariance Grokking excess-risk coupling, gradient-flow spectral-bias U-shaped curve, `D09` exact spectral Ridge derivative & `λ* = σ²/b²`, AND `D12` arbitrary-`N` logistic margin sandwich & finite-radius max-margin directional dominance (`R > log(2N)/Δγ`)! |
| **`D-5`** | `D` | Slow-Manifold Fiber Drift & Grokking Beyond 1D | ✅ SOLID | `D01, O06, D07, D09, D10, D12` — slow-manifold drift, bilinear valley `-η³ s_k³ σ_k²` label-noise drift, `AdamW` Grokking `Ω(μ/λ)` plateau, `SWA`/`EMA` variance reduction, `D10` finite-step sharpness repulsion & basin-selection dichotomy, AND `D12` continual-learning catastrophic forgetting exact cross-Gram law (`iff X₁ X₂ᵀ = 0`) + diagonal-Fisher `EWC` unique global minimizer & Pareto locking! |
| **`M-1`** | `M` | Finite-Width Intrinsic Operator Geometry & Width/Depth Scaling (`μP`) | ✅ SOLID | `M01, M11` — `RmsOpLe ↔ SpecLe`, NTK artifact proof, finite-width `μP`, `L`-layer `e^η - 1` budget, AND `M11` exact Yang–Hu `abc`-parametrization characterization (`c_v - b_v = 1/2`), strict `μP`/`NTK`/`SP` width-`n` limit trichotomy, & `LoRA+` rank-independent `η_B/η_A = (σ_B/σ_A) n` scaling! |
| **`M-2`** | `M` | Representation-Space / Gram Closure & NFA (`M₁² = AGOP`) Beyond Linear | ✅ SOLID | `M02, M05, M11` — exact linear closure + general `(m, d, N, σ)` nonlinear residual (`σ''`), generalized NFA/AGOP master identity, AND `M11` arbitrary rectangular `(k, m, d)` active-cone exact `AGOP = c • NFM` & universal Loewner PSD dominance `0 ≤ vᵀ AGOP v ≤ L₂ vᵀ NFM v` for ANY mask `|s_i| ≤ 1`! |
| **`M-3`** | `M` | Multi-Timescale Fast-Slow Singular Perturbation & Adiabatic Fiber Reduction | ✅ SOLID | `M03, M07` — upgraded from 1D scalar to ANY real inner product space `E` (incl. `r × r` Frobenius imbalance space), time-varying non-symmetric/nonlinear coercive restoring fields `⟪r, F t r⟫ ≥ k_min ‖r‖²`, operator-perturbation robustness (`k_min - δ`), full `O(1/ε)` slow-horizon `O(ε²)` Tikhonov shadowing, and skew-coupled `2D` oscillator witness `K = [[2,-1],[1,2]]`. |
| **`M-4`** | `M` | Data–Capacity–Compute Macro Scaling Laws (`N, D, C` & Sample Complexity) | ✅ SOLID | `M04, D05, M08, M09, M10, M12, A12` — two-sided `L(N, T)`, exact Chinchilla frontier, Muennighoff multi-epoch saturation, `M10` fixed-FLOP `N(R) = C/(RD)` KKT/IVT interior optimum, `M12` exact asymmetric Chinchilla `IsoFLOP` `N* ∝ C^{β/(α+β)}, D* ∝ C^{α/(α+β)}` global minimality & sparse `MoE` FLOP savings, AND `A12` KV-cache decode/prefill roofline arithmetic intensity (`(2/b)(H/G)` vs `T` & `(T+1)/2` reuse)! |
| **`M-5`** | `M` | In-Context Learning (ICL) & Compositional / Hierarchical Data Structure | ✅ SOLID | `M06, M08, M09, M10` — exact `k`-layer linear attention = `k`-step preconditioned ICL GD, optimal `P* = Cᵀ M⁻¹`, meta-GD PL learnability, exact finite-context `Θ(1/n)` risk law, Walsh-Fourier `r ≥ 2^{d-1}` parity separation, AND `M10` exact 2-layer causal induction-head copy mechanism (Olsson et al. 2022) wired to `A07.causalSoftmaxAttn` (`w = e^β/(e^β + i) → 1`, `ℓ₂² ≤ 2(1-w)²` vs. 1-layer content head placing `2e^β/(2e^β + i - 1)` on wrong token `tok i`!). |
