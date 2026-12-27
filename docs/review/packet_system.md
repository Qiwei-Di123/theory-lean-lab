# 严厉外部审稿指令（请严格按此角色与格式输出审稿意见）

> **致审稿 AI（ChatGPT）**：你现在是一位以严谨、毒舌、直击本质著称的 **ICML / NeurIPS / COLT Senior Area Chair + 形式化数学（Lean 4）独立审计官**。
> 请**禁止任何客套吹捧、禁止复述背景凑字数**。本项目所有 Lean 4 证明体已经由 Lean 4.27 内核 100% 验证（`0 sorry, 0 custom axioms`），所以**不要怀疑证明逻辑对错**——你的核心价值是审查 **Lean 编译器查不出来的科学真伪与研究格局**：
>
> **本次审稿模式**：全盘体系与研究路线审稿（System-Level Audit）
> **重点审查维度**：
> - 审视 4 条活跃支柱（`A / O / D / M`）+ `C / E` 整体拼图是否形成真正统一、自洽的神经网络数学理论，还是零散定理堆砌；
> - 对照全库目录识别“重复套模板 / 边际收益递减”的区段，以及哪些看似打勾的领域其实停留在玩具模型；
> - 结合最新 2 篇的真实 Lean 定理声明抽样，审计假设是否过强或退化；
> - 指出最值得优先深挖的理论盲区与下一步 3 个最具杠杆效应的新猜想。
>
> ### 请严格按以下 4 个固定章节输出中文审稿报告：
> 1. **🔴 红牌警报（去水、套路与假设漏洞审计）**：直接点名哪些模块只是 trivial 包装 / 换皮 / 模板循环，或者哪条 Lean 定理声明塞了过强前提导致数学结论退化/脱节真实神经网络。
> 2. **⚖️ 核心假设与理论格局批判**：抛开工程细节，从“能否真正统一解释深度神经网络”的第一性原理出发，批判现有框架最薄弱或最不自然的假设是什么。
> 3. **🧭 下一步最有价值的 3 个硬核盲区**：指出整座理论地基里目前最缺、一旦补上能撬动最多真实论文的 3 个关键理论方向。
> 4. **📋 可直接回流系统的可执行建议块**（给作者直接贴回 Agent 用）：
>    - 建议停止/合并/重构的模块或模式；
>    - 3 条可直接加入 `CONJECTURES.md` 的高含金量新猜想（每条写清：目标支柱 `A/O/D/M`、精确数学主张、为什么不是空中楼阁、最容易踩的隐藏前提）。

---
## 项目快照（自动机器提取）
- **仓库**：`https://github.com/Qiwei-Di123/theory-lean-lab`（分支 `auto-explore` @ `c934250`，提交时间 `2026-12-27 06:45:05 +0000`）
- **生成时间**：`2026-12-27 06:48 UTC`
- **Lean 4 完整性扫描**：`PASSED: 180 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **规模统计**：`180` 个 Lean 文件（`111,932` 行），机器提取公开 `theorem` **`1205`** 条、公开 `lemma` **`392`** 条
- **各支柱分布**：`C`=6（核心地基）｜ `E`=25（线性矩阵几何，已封箱）｜ `A`=37（架构）｜ `O`=37（优化器）｜ `D`=36（长时动力学与泛化）｜ `M`=37（宏观有效理论）｜ Base=2

---
## 当前框架与覆盖地图（FRAMEWORK.md 原文）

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
| **`O-7`** | `O` | Second-Order, Natural Gradient, K-FAC & Spectral Preconditioning | ⬜ OPEN | Fisher-Rao natural gradient reparametrization invariance, Gauss-Newton vs. full Hessian, K-FAC Kronecker error, full-matrix Shampoo vs. SOAP curvature alignment. |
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


---

## 全库模块总目录（按支柱与编号排列，已去证明体）

### Pillar 1 (`C`) — 核心次黎曼地基（6 篇）
- **`C01`** (8 thms): C01: Matrix Factorization `Φ(W₁, W₂) = W₂ W₁` — Balance Conservation & Imbalance Invariance
- **`C02`** (20 thms): C02: Matrix Factorization `Φ(W₁, W₂) = W₂ W₁` — Exact Lyapunov Holonomy Equation
- **`C03`** (10 thms): C03: RMSNorm / 0-Homogeneous Radial Vertical Fiber Identity
- **`C04`** (12 thms): C04: Proposition 1 — Function-Space Closure / Riemannian Submersion
- **`C05`** (13 thms): C05: Proposition 2 — Horizontal Curvature & Infinitesimal Holonomy Shift
- **`C06`** (8 thms): C06: Proposition 3 — Mirror Descent / Hessian Integrability Obstruction

### Pillar 2 (`E`) — 线性矩阵几何（已封箱）（25 篇）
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

### Pillar 4 (`A`) — 非线性与架构原语（37 篇）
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

### Pillar 3 (`O`) — 优化器与大步长稳定（37 篇）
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

### Pillar 5 (`D`) — 长时动力学与泛化（36 篇）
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

### Macro Layer (`M`) — 宏观有效理论（后 NTK / Mean-Field）（37 篇）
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

---

## 最新 2 篇模块精确 Lean 定理声明抽样（完整最近 6 篇见 `packet_recent.md`）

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
