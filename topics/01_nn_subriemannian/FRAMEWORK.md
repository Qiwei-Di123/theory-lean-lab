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
| **`A-7`** | `A` | Generative Model & Continuous-Time Flow Architectures | 🟡 PROTOTYPE | `A36` — exact CFM Pythagorean unbiasedness & gradient identity, Benamou-Brenier straight-line uniqueness in any complete real inner product space `E`, 1-step Reflow double-deficit contraction, & `L¹` vs `L²` separation. Gap: score-matching / Fokker-Planck SDE equivalence, continuity equation PDE, & non-smooth crossing ODE construction. |
| **`A-8`** | `A` | Equivariant, Geometric, Graph & Multimodal Architectures | ⬜ OPEN | Group equivariance (`G`-CNN / `SE(3)` / permutation), GNN message-passing oversmoothing & WL expressivity, cross-modal contrastive / CLIP alignment geometry. |
| **`A-9`** | `A` | Test-Time Compute, Looped / Universal Transformers & Adaptive Depth | ⬜ OPEN | Weight-tied looped transformers, Deep Equilibrium Models (DEQ) fixed-point implicit differentiation, Chain-of-Thought scratchpad expressivity amplification. |
| **`O-6`** | `O` | SDE / Fokker-Planck & Continuous-vs-Discrete Stochastic Dynamics | ⬜ OPEN | SGD as state-dependent anisotropic diffusion, Kramers escape from sharp vs. flat minima, non-Gibbs invariant measures, linear scaling rule breakdown. |
| **`O-7`** | `O` | Second-Order, Natural Gradient, K-FAC & Spectral Preconditioning | 🟡 PROTOTYPE | `O38` — exact Fisher-Rao pullback SPD & inverse `J⁻¹ Gθ⁻¹ J⁻ᵀ`, contravariant natural-gradient transform & pushforward reparametrization invariance, exact 1-step `G`-quadratic solve, Gauss-Newton vs. full-Hessian decomposition & PSD gap (`r = 0` exactness, non-convex saddle witness), & exact K-FAC Kronecker inverse `(A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹`. Gap: empirical `E[aaᵀ ⊗ ggᵀ] - E[aaᵀ] ⊗ E[ggᵀ]` Kronecker error, full `C²` `fderiv` pullback chain rule, finite-step curvature drift, & Shampoo/SOAP spectral alignment. |
| **`O-8`** | `O` | RL, Post-Training & Preference Optimization Geometry | 🟡 PROTOTYPE | `O37` — exact finite-horizon & discounted Performance-Difference Lemma, exact symmetric-KL mirror policy ascent (`KL+KL = η ΔJ`), Donsker-Varadhan optimality, & exact Goodhart reward-hacking covariance/collapse dichotomy (`β = 40` vs `1/2` vs `0⁺`). Gap: off-policy importance-sampling variance blowup, multi-step PPO clipping trust-region bounds, & continuous-action policy gradient. |
| **`O-9`** | `O` | Non-Convex Saddle Escape, Perturbed GD & Distributed Optimization | ⬜ OPEN | Strict-saddle escape via isotropic perturbation, Local-SGD / DiLoCo communication-drift tradeoffs, asynchronous staleness stability boundaries. |
| **`D-6`** | `D` | True Multi-Step Nonlinear Feature Learning & Circuit Formation | ⬜ OPEN | Beyond 1D/linear: coupled multi-neuron ReLU/quadratic feature emergence, XOR / sparse parity / modular-addition Fourier circuit formation & phase-transition times. |
| **`D-7`** | `D` | Distribution Shift, OOD Generalization, Calibration & Spurious Shortcuts | ⬜ OPEN | Simplicity bias & spurious-feature shortcut dynamics, covariate/label shift invariance, group-DRO worst-group error, proper scoring & calibration geometry. |
| **`D-8`** | `D` | Self-Supervised, Contrastive & Predictive Representation Dynamics | 🟡 PROTOTYPE | `D36` — exact InfoNCE alignment-uniformity split, regular Simplex ETF global minimizer & `finrank < K - 1` collapse impossibility + existence in `ℝ^K`, symmetric no-stopgrad exponential collapse, BYOL universal Noether law `‖W‖_F² + 2 tr P = const`, & eigenmode anti-collapse invariant. Gap: full nonlinear masked-prediction/JEPA dynamics & stochastic augmentation trajectories. |
| **`D-9`** | `D` | Multi-Agent, Self-Play & Game-Theoretic Training Dynamics | ⬜ OPEN | Min-max / GAN / adversarial cycling vs. extragradient convergence, RLHF preference-game Nash equilibrium, non-transitive game dynamics. |
| **`M-6`** | `M` | Random Matrix Theory (RMT) & Free Probability Macro-Laws | 🟡 PROTOTYPE | `M36` — exact finite-D additive/multiplicative rank-1 secular equations, orthogonal invariance, strict Cauchy interlacing, sharp emergence threshold `θ_c`, AND analytic MP Stieltjes/BBP phase transition (`θ_c = √γ`, `λ_out = (1+θ)(1+γ/θ)`, overlap `(1-γ/θ²)/(1+γ/θ)`). Gap: asymptotic convergence `n⁻¹ X Xᵀ → μ_MP`, multi-spike / non-Hermitian bulk, & heavy-tailed spectral exponents. |
| **`M-7`** | `M` | Information Theory, Bottleneck, Compression & Rate-Distortion | 🟡 PROTOTYPE | `M37` — exact Gaussian reverse water-filling optimality/uniqueness/pruning cutoff, finite-alphabet Shannon Data-Processing chain rule (`I(X;Y)-I(X;Z)=I(X;Y|Z)≥0` with sufficiency iff), & Gaussian Information Bottleneck 2nd-order phase transition (`β_c = 1/ρ²`). Gap: non-Gaussian Blahut-Arimoto convergence, MDL/Kolmogorov complexity bounds, & discrete multi-layer neural quantization rate-distortion limits. |
| **`M-8`** | `M` | Mean-Field / Wasserstein Gradient Flow & Feature-Learning Bridges | ⬜ OPEN | Bridging finite-width `M01–M02` to 2-layer Wasserstein / McKean-Vlasov particle transport, entropic regularization & global convergence on measure space. |
| **`M-9`** | `M` | Test-Time Scaling, Reasoning Search & Generative Sample-Quality Laws | ⬜ OPEN | Verifier/tree search vs. Best-of-`N` compute-optimal scaling, diffusion discretization & score-error KL/Wasserstein bounds, multi-step CoT error accumulation vs. self-correction. |
