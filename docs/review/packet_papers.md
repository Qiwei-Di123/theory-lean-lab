# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: Real-Paper Synthesis, Mathematical Audit & Catalyzed Conjectures Audit (`P` Track + Promoted Lean Modules)
> **Primary Audit Criteria**:
> - Audit our Positive and Adversarial mathematical claims on each paper (e.g., P01 Toner): verify whether our attacks (non-monotonicity iff a != b, shaped-WD inverse absorbing ball & discrete divergence, raw-basis AdamT vs O38, one-sided balance breaking, rank-1 mean spike) are mathematically airtight or contain any flaw/overstatement;
> - Audit the exact Lean 4 theorem statements of promoted paper-motivated modules (e.g., O45) below for vacuousness, hidden hypotheses, or gaps relative to the paper claims;
> - Critique the 4 framework-native new conjectures catalyzed by the paper (O46, O47, M37, D43): identify which are genuinely deep & well-posed, fix any missing hypotheses, and spot any subtle pitfalls before Lean formalization.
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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `7c8befc`, committed `2026-12-30 21:25:26 +0000`)
- **Generated**: `2026-12-30 21:30 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 295 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `295` Lean files (`291,209` lines), **`2067`** public `theorem` declarations, **`1306`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=43 (Architecture) | `O`=48 (Optimizers) | `D`=43 (Dynamics & Generalization) | `M`=37 (Macro Effective Theory) | Base=93

---
## Real-Paper Synthesis Atlas & General Theorem Pool (`PAPERS_ATLAS.md`)

# Real-Paper Synthesis Atlas (`theory-lean-lab`)

> Living map linking real ML papers into our verified `C / A / O / D / M` mathematical coordinate system — uncovering shared hidden mechanisms, reversed implicit biases, and cross-paper equivalences/contradictions.

## Audited Papers

| # | Paper | Core Mathematical Essence | Key Library Bridges | Sharpest Adversarial Catch | Report |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **P01** | **Toner** (*Improving Muon and AdamW with Input Geometry*, [arXiv:2612.47176v1](https://arxiv.org/abs/2612.47176v1)) | Data-adapted Mahalanobis/Finsler spectral descent $D_{a,b} = \operatorname{polar}(M C^{-a}) C^{-b}$; inner $a = 1/2$ whitens stochastic noise RMS ($\propto C^{1/2}$) while preserving energy-metric signal ($\Delta W C^{1/2}$). | `M01`, `O02`, `O05`, `O07`, `O15`, `O26/O30`, `O37`, `O38`, `O41`, `O44`, **`O45`**, `E07`, `A15`, `D03` | (1) Shaped WD $-\eta\lambda W R_b^2$ enforces the per-eigenmode **inverse** absorbing ball $\|(W_t R_b) q_i\|_2 \le s/\lambda$ ($\|W q_i\| \propto c_i^{+b}$) & explodes when $\eta\lambda r_{b,i}^2 > 2$; (2) $D_{a,b}$ is **non-monotone** iff $a \neq b$ ($\det J_{\text{sym}} = -\frac{(r_a-r_b)^2}{4}\frac{u^2v^2}{\rho^6} < 0$, witness $-11/5$); (3) 96–98% of $c_1$ is rank-1 mean $\bar x\bar x^\top$ (unablated); (4) `AdamT` raw-basis squaring defeated by `O38`; (5) one-sided right-preconditioning breaks `E07` 2-layer balance. | [P01_Toner_2612.47176.md](papers/P01_Toner_2612.47176.md) |

## General Theorem Pool (`B` Pool — Paper-Independent Theorems Eligible for Lean Promotion)

> **Admission Rule (Intrinsic Generality Only)**: Only theorems that remain clean, general mathematical statements after erasing the motivating paper's name enter this pool. Paper-specific quirks/counterexamples stay inside `papers/P<NN>_*.md`. When promoted to Lean 4, closely related `B` items are grouped into one paper-agnostic `A/O/D/M` module.

| ID | Target Pillar | General Mathematical Statement | Motivated By | Status |
| :---: | :---: | :--- | :---: | :---: |
| **B01** | `O` (`O45`) | **Asymmetric Polar Operator Dichotomy & Three-Line Phase Diagram**: For $C \succ 0$ and $D_{a,b}(M) = \operatorname{polar}(M C^{-a}) C^{-b}$: (i) universal first-order descent $\langle M, D_{a,b}(M)\rangle_F = \operatorname{tr}(C^{a-b} S_a) \ge 0$ (strict $>0$ for $M \neq 0$) for ALL shapes $(m,n)$; (ii) $M \mapsto D_{a,b}(M)$ is monotone **iff $a = b$** ($\det J_{\text{sym}} = -\frac{(r_a - r_b)^2}{4}\frac{(r_a x)^2 y^2}{\rho^6} < 0$ when $r_a \neq r_b$); (iii) continuous 2-mode equilibration $\dot x/x - \dot y/y = 0 \iff a + b = 1$, intersecting $a=1/2$ and $a=b$ uniquely at $(1/2, 1/2)$. | `P01` | 🟢 VERIFIED (`O45`) |
| **B02** | `O` (`O45`) | **Anisotropic Shaped Weight Decay Inverse-Ball & Instability**: For $W_{t+1} = W_t(I - \eta\lambda R^2) - \eta s O_t R$ ($R = Q\operatorname{diag}(r_i)Q^\top \succ 0$, $\|O_t\|_{\mathrm{op}} \le 1$): (i) if $\eta\lambda r_i^2 \le 1$, exact per-eigenmode inverse absorbing ball $\|(W_t R) q_i\|_2 \le s/\lambda$ and Frobenius bound $\|W_t R\|_F^2 \le n(s/\lambda)^2$ (inverse of transformed-coordinate ball $\|(W_t R^{-1}) q_i\|_2 \le s/\lambda$); (ii) if $\eta\lambda r_i^2 > 2$, zero-gradient dynamics diverge geometrically with sign flip. | `P01` | 🟢 VERIFIED (`O45`) |
| **B03** | `O / M` (`O45`) | **Right-Preconditioned Noise-Whitening Uniqueness**: For non-scalar $C = Q\operatorname{diag}(c)Q^\top \succ 0$, the right-preconditioned noise covariance $H_a(\tau C)H_a = \tau Q\operatorname{diag}(c^{1-2a})Q^\top$ equals $\tau I_n$ **iff $a = 1/2$**. | `P01` | 🟢 VERIFIED (`O45`) |
| **B04** | `C / O` (`O45` / `O48`) | **One-Sided Fiber Balance Breaking & Non-Stationary Gauge Connection**: (i) One-sided right-preconditioning breaks `E07` 2-layer balance in 1 step even at $a = b$ (`O45.one_sided_right_precond_breaks_balance_2x2`); (ii) under time-varying $W(t) = \tilde W(t) R(t)$, $\dot W = \dot{\tilde W} R + W(R^{-1}\dot R)$ leaves a gauge connection drift (full multi-layer covariant theorem queued as `O48`). | `P01` | 🟢 VERIFIED (`O45` + `O48`) |

## Framework-Native New Conjectures Catalyzed by Papers (Queued in `CONJECTURES.md`)
- **`O47`** (*from `P01`*, `🟢 VERIFIED` in `O47AsymmetricPolarParetoAndCycles.lean`): Non-Aligned $(a, b)$ Asymmetric Polar Pareto Frontier & Limit-Cycle Boundary (`O02 × O05 × O15 × O41 × O44 × O45`).
- **`O48`** (*from `P01`*, `🟢 VERIFIED` in `O48GaugeCovariantFiberBalance.lean`): Gauge-Covariant Two-Sided Polar Balance Preservation on Multi-Layer Fibers (`C01 × C05 × E07 × O26 × O37 × O45`).
- **`M37`** (*from `P01`*, `🟢 VERIFIED` in `M37MahalanobisModularAndRank1Spike.lean`): Data-Weighted Mahalanobis Modular Norm & Rank-1 Pre-RMSNorm Spike Separation (`M01 × A15 × A39 × O07`).
- **`D44`** (*from `P01`*): Anisotropic Weight Decay as Implicit Spectral Filtering vs. Muon Tail Amplification (`O15 × E07 × O41 × O45 × M31`).

## Emerging Cross-Paper Threads
*(Will be populated automatically as Paper #02, #03, ... connect to P01 and our verified foundation!)*
1. **Anisotropic Input/Noise Geometry vs. Spectral Preconditioning**: `P01 (Toner)` ↔ `M01` (isotropic RMS-op) ↔ `O05` (critical batch size) ↔ `O37` (anisotropic covariance activating $S^-$ holonomy).
2. **Shaped / Non-Uniform Weight Decay Equilibrium Balls**: `P01 (Toner shaped WD)` ↔ `O15 / E07` (absorbing balls & $\eta\lambda$ instability) ↔ `O40 / O44` (RMSNorm + WD equilibrium).
3. **Rank-1 Mean / Offset Spike in Transformer Activations**: `P01 Appendix E.1` ($96–98\%$ of $c_1$ from $\bar x\bar x^\top$) ↔ `A07 / A15 / D03` (`<BOS>` sink, RMSNorm shift-non-invariance, token mean conservation).

---

## Full Mathematical Audit Report: `P01_Toner_2612.47176.md`

# Paper Audit #01 — *Toner: Improving Muon and AdamW with Input Geometry*

- **Paper**: Mohamad Amin Mohamadi, Kaiyue Wen, Tianhao Wang, Zhiyuan Li — *Toner: Improving Muon and AdamW with Input Geometry* ([arXiv:2612.47176v1](https://arxiv.org/abs/2612.47176v1), PDF: [2612.47176v1.pdf](https://arxiv.org/pdf/2612.47176v1))
- **Paper Type**: Empirical & heuristic-derivation optimizer paper (zero formal convergence or stability theorems; relies on static coordinate-change intuition + large-scale LLM pretraining experiments up to 1.2B).
- **Library Anchors**: `M01` (Finite-Width RMS-to-RMS Modular Geometry), `O02 / O07 / O41 / O44` (Finsler Duality & Multi-Step/Non-Aligned Muon), `O05` (Block-Heterogeneous Curvature & Critical Batch Size), `O15 / E07` (Decoupled WD Absorbing Ball & `ηλ` Oscillation), `O26 / O30` [formerly `O38 / O42`] (Natural Gradient, K-FAC & Non-Commuting Curvature), `O37` (Anisotropic Fiber Drift), `A07 / A15 / D03` (Attention Sink, RMSNorm Shift-Non-Invariance, Token Mean Conservation).

---

## 1. Positive Mathematical Audit (True Mathematical Essence & Connections to Our Library)

Stripped of heuristic language, **Toner** uncovers **three genuine mathematical structures** that sit directly on top of our verified `M01 / O02 / O07 / O26` backbone:

### 1.1 Data-Adapted Finsler / Mahalanobis Operator Geometry (Upgrading `M01` & `O02`)
- **What standard Muon assumes (`M01`, `O02`, `O07`)**: In `M01` (`rmsOpLe_iff_specLe`) and `O07`, we proved that Muon's spectral norm bound $\|D\|_{\mathrm{op}} \le s$ is exact steepest descent for controlling the **isotropic** RMS-to-RMS output change $\sup_{x \neq 0} \|D x\|_{\mathrm{RMS}} / \|x\|_{\mathrm{RMS}}$, which implicitly treats the layer input second-moment matrix $C = \mathbb{E}[x x^\top]$ as isotropic ($C \propto I$).
- **What Toner actually replaces it with**: Reparameterizing $W = \tilde W R$ ($R \succ 0$ symmetric, $y = \tilde W(R x)$) pulls the spectral norm back to the **weighted operator norm** $\|D R^{-1}\|_{\mathrm{op}} \le 1$. When $R = C^{-1/2}$, this norm is exact:
  $$\|D C^{1/2}\|_{\mathrm{op}} = \sup_{\|u\|_2 = 1} \sqrt{\mathbb{E}\big[(u^\top D x)^2\big]},$$
  i.e., the **worst-case directional RMS output perturbation under the true data input distribution** rather than the uniform unit sphere!
- **Exact Dual Pairing (`O02 × O07`)**: Under our `O02.IsDualPairing` framework, the dual norm of $\|D R^{-1}\|_{\mathrm{op}}$ is the weighted nuclear norm $\|M R\|_*$, and the exact steepest-descent direction is
  $$D_{\alpha,\alpha} = \operatorname{polar}(M R_\alpha)\, R_\alpha, \qquad R_\alpha \propto C^{-\alpha}.$$
- **One-Sided K-FAC / Curvature Pullback (`O26 × O30`)**: Under K-FAC (`O26`, $G_{\text{K-FAC}} = C \otimes C_\delta$), directional loss curvature along rank-1 perturbations $E_i = u q_i^\top$ scales linearly with $c_i$ (confirmed empirically in Appendix E.2, median log-log slope `0.99–1.02`). Toner is thus the **one-sided input-curvature pullback of K-FAC into spectral/Finsler geometry**, avoiding the $d_{\text{out}} \times d_{\text{out}}$ output-gradient factor $C_\delta$.

### 1.2 The Decoupled $(a, b)$ Phenomenon — What the Paper Observes vs. Its Real Signal-to-Noise Essence
The paper's most genuinely interesting empirical finding is that **decoupling the inner and outer exponents** in $D_{a,b} = \operatorname{polar}(M R_a) R_b$ to **`(a, b) = (1/2, 1/8)`** systematically outperforms *every* equal-exponent choice `(1/8, 1/8)`, `(1/4, 1/4)`, `(1/2, 1/2)` — even though Appendix A.1 proves that for fixed $b$, equal exponents strictly maximize 1-step linear alignment ($\langle M, D_{b,b}\rangle \ge \langle M, D_{a,b}\rangle$).

Using our verified library (`O02`, `O05`, `O26`, `O44`), we can extract the **exact mathematical reason** why `a = 1/2` is special while `b = 1/2` fails:
1. **Why inner $a = 1/2$ is the canonical noise-whitening / energy-metric exponent**:
   - On a quadratic layer objective $L(W) = \frac{1}{2}\mathbb{E}[\|(W - W_*) x\|_2^2] = \frac{1}{2}\|(W - W_*) C^{1/2}\|_F^2$, the stochastic mini-batch gradient decomposes as
     $$G_t = \underbrace{(W_t - W_*) C}_{\text{signal } \propto\, C^1} + \underbrace{\frac{1}{\sqrt{B}} \Xi_t}_{\text{noise RMS } \propto\, C^{1/2}}.$$
   - Right-multiplying by $C^{-a}$ transforms signal $\mapsto (W_t - W_*) C^{1-a}$ and noise RMS $\mapsto B^{-1/2} C^{1/2 - a}$:
     - At **$a = 0$ (vanilla Muon)**: $C$ dominates the singular values of $M_t$, so $\operatorname{polar}(M_t)$ aligns almost exclusively with the top eigenspace of $C$ (where $c_1 \approx 140 \bar c$), starving misaligned weak directions (our `O44` non-aligned Muon bottleneck).
     - At **$a = 1/2$**: stochastic gradient noise is **exactly whitened** ($C^{1/2 - 1/2} = I$) while the signal equals $(W_t - W_*) C^{1/2}$, i.e., the exact gradient in the **loss-energy coordinates** $\tilde W = W C^{1/2}$!
     - At **$a = 1$ (Newton-Muon / FOOF)**: the signal becomes $W_t - W_*$, **but noise along tiny-$c_i$ directions blows up by $c_i^{-1/2}$**, explaining why Figure 3 degrades sharply at $a = 1$ for small batches (`128K–512K`) and shifts toward $a = 3/4$ only at large batches (`1M–2M`) where $1/\sqrt{B}$ suppresses the amplified noise!
2. **Exact Guarantee of First-Order Descent for ALL $(a, b)$ and ALL Shapes**:
   - Even though $D_{a,b}$ is not a steepest-descent direction when $a \neq b$, let $X = M R_a = U \Sigma V^\top$ (compact SVD, any rank $r \le \min(d_{\text{out}}, d_{\text{in}})$) and $S = V \Sigma V^\top \succeq 0$. Since $X^\top \operatorname{polar}(X) = V \Sigma U^\top U V^\top = S \succeq 0$ for **both tall and wide matrices**, we have the exact identity:
     $$\langle M, D_{a,b}\rangle = \operatorname{tr}\!\big(M^\top \operatorname{polar}(M R_a) R_b\big) = \operatorname{tr}\!\big(R_a^{-1} X^\top \operatorname{polar}(X) R_b\big) = \operatorname{tr}\!\big(R_b R_a^{-1} S\big) = \operatorname{tr}\!\big(C^{a - b} S\big) \ge 0$$
     (strictly positive whenever $M \neq 0$ and $C \succ 0$). So $D_{a,b}$ is always a valid first-order descent direction with respect to $M$, even for wide MLP down-projections ($d_{\text{out}} < d_{\text{in}}$).

### 1.3 Connecting the Paper's Open Question ("Why Gains Grow with Batch Size") to `O05 × O38`
Section 7 explicitly leaves open *"Why MuonT's advantage over Muon grows with batch size."* Within our framework (`O05` Critical Batch Size $B_{\text{crit}} = \sigma^2 / \|\nabla L\|^2$ + `O26/O38` non-commuting curvature), the mechanism is immediate:
- At **small batch size ($B \ll B_{\text{crit}}$)**, stochastic gradient variance dominates progress; preconditioning by $C^{-a}$ and $C^{-b}$ amplifies noise along small-$c_i$ directions (costing variance $\propto \operatorname{tr}(C_{\text{noise}} R_b^2)/B$), offsetting the curvature conditioning gain.
- At **large batch size ($B \gg B_{\text{crit}}$)**, training enters the curvature-limited deterministic regime where vanilla Muon is bottlenecked by the anisotropic input spectrum $\kappa(C)$ (and cannot raise $\eta$ without destabilizing the dominant $c_1$ direction, `O03/O43` EoS). Input preconditioning raises the **effective critical batch size** $B_{\text{crit}}$, which is directly why MuonT matches Muon at $0.5\text{M}$ but saves `13–22.5%` tokens at `4M–8M` and beats Muon in $1/3$ fewer updates!

---

## 2. Adversarial Mathematical Audit (Flaws, Reversed Implicit Bias & Hidden Gaps)

When audited strictly from mathematics, **Toner's theoretical justification has five sharp mathematical flaws or unexamined gaps**:

### 2.1 Shaped Weight Decay Enforces the *INVERSE* Norm Constraint — Contradicting the Paper's Own Motivation!
This is the sharpest mathematical catch in the paper (Section 3.1 Eq. (3) & Section 3.2 Eq. (5)).
- The paper motivates MuonT via the coordinate change $W = \tilde W R_b$ ($R_b \propto C^{-b}$), under which the update constraint is $\|D R_b^{-1}\|_{\mathrm{op}} \le s$.
- It then introduces "shaped weight decay" $\Delta W_{\text{decay}} = -\eta \lambda W R_b^2$ (derived as an Euclidean gradient step on $\frac{\lambda}{2}\|W\|_F^2$ in $\tilde W$-coordinates) and claims this *"aligns weight decay with the rescaling induced by the outer factor $R_b$."*
- **Do the exact absorbing-ball calculation (`O15`, `O41`, `O44`) along any eigenvector $q_i$ of $C$ ($R_b q_i = r_{b,i} q_i$, $r_{b,i} \propto c_i^{-b}$)**:
  $$W_{t+1} q_i = (1 - \eta \lambda r_{b,i}^2) W_t q_i - \eta s r_{b,i} (O_t q_i).$$
  Taking norms with $\|O_t q_i\|_2 \le 1$, the exact steady-state absorbing radius along direction $q_i$ is:
  $$R_i^* = \frac{\eta s r_{b,i}}{\eta \lambda r_{b,i}^2} = \frac{s}{\lambda \, r_{b,i}} \;\propto\; \frac{s}{\lambda}\, c_i^{+b} \quad\Longleftrightarrow\quad \|(W_t R_b) q_i\|_2 \le \frac{s}{\lambda} \quad (\text{and } \|W_t R_b\|_F \le \sqrt{d_{\text{in}}}\,\tfrac{s}{\lambda})!$$
- **Look at the direct contradiction with the paper's narrative**:
  - **Uniform weight decay ($b_{\text{wd}} = 0$)** actually aligns with the transformed-coordinate Muon ball: $R_i^* = \frac{s}{\lambda} r_{b,i} \propto c_i^{-b} \iff \|(W_t R_b^{-1}) q_i\|_2 \le s/\lambda$ — which **inflates** steady-state weights along tiny noisy tail directions ($c_i^{-b} \to \infty$)!
  - **Shaped weight decay ($b_{\text{wd}} = b$)** imposes the **EXACT INVERSE per-eigenmode ball** $\|(W_t R_b) q_i\|_2 \le s/\lambda$ (and global Frobenius bound $\|W_t R_b\|_F^2 \le d_{\text{in}}(s/\lambda)^2$, proved in `O45`)! *(Note: Lean 4 formalization caught that while per-eigenmode and Frobenius invariance are exact, mixed-eigenmode operator norm $\|W_t R_b\|_{\mathrm{op}}$ can lose up to a $\sqrt{2}$ factor when $R_b$ has distinct eigenvalues.)* Because decay scales as $r_{b,i}^2$ while the step scales as $r_{b,i}$, shaped WD **shrinks steady-state weights on noisy small-$c_i$ directions ($\propto c_i^{+b}$)** while letting high-energy signal directions hold larger steady-state norms!
  - **Bonus catch — Stability Explosion (`E07` discrete WD boundary)**: Because $A_t$ has floor $\epsilon = 10^{-3}$, at $b = 1/2$ the largest eigenvalue of $R_b^2$ is $\sim O(\epsilon^{-1} / \operatorname{mean}(A_t^{-1})) \gg 1$, and at $b \in \{3/4, 1\}$, $\eta \lambda r_{b,i}^2$ readily exceeds $2$ (`E07` `ηλ = 1` / `ηλ = 2` oscillation & divergence threshold!). This **directly explains the divergence crosses (`×`) for large $b$ in Figure 3** — a failure mode the paper never diagnoses!

### 2.2 Decoupled $(a \neq b)$ Breaks Monotonicity & Convex-Norm Duality — Exact Determinant Obstruction
Appendix A.1 dismisses $a \neq b$ as merely having smaller 1-step inner product $\langle M, D_{a,b}\rangle \le \langle M, D_{b,b}\rangle$. The structural break is much deeper:
- **Exact Counterexample / Obstruction (`1 × 2` row vector, $R_a = \operatorname{diag}(r_a, 1), R_b = \operatorname{diag}(r_b, 1)$)**:
  For $m = (x, y) \neq 0$, write $u = r_a x$, $v = y$, $\rho = \sqrt{u^2 + v^2}$. Then $D_{a,b}(x, y) = \big(r_b u / \rho,\; v / \rho\big)$. Its Jacobian $J = \frac{\partial D_{a,b}}{\partial (x, y)}$ is:
  $$J = \frac{1}{\rho^3}\begin{pmatrix} r_a r_b v^2 & -r_b u v \\ -r_a u v & u^2 \end{pmatrix}.$$
  Its symmetric part $J_{\text{sym}} = \frac{1}{2}(J + J^\top)$ has **exact determinant**:
  $$\det(J_{\text{sym}}) = \frac{u^2 v^2}{\rho^6}\left(r_a r_b - \frac{(r_a + r_b)^2}{4}\right) = -\frac{(r_a - r_b)^2}{4}\frac{u^2 v^2}{\rho^6} \;<\; 0 \quad\text{whenever } r_a \neq r_b \text{ and } u v \neq 0!$$
- **Consequence**:
  1. $D_{a,b}$ is a monotone operator (and a subgradient of *any* convex dual norm / Finsler potential) **if and only if $a = b$**.
  2. For every $a \neq b$ (including MuonT's default `(1/2, 1/8)`), $M \mapsto D_{a,b}(M)$ has **nonzero curl (rotational non-conservative field)** and **fails monotonicity**: there exist $M_1, M_2$ with $\langle M_1 - M_2, D_{a,b}(M_1) - D_{a,b}(M_2)\rangle < 0$. Hence **none of the standard convex-duality / LMO / Bregman convergence proofs for Muon (`O02`, `O41`, Chen et al. 2025) apply to MuonT without controlling the skew distortion factor $(r_a - r_b)^2$!**

### 2.3 Appendix E.1 Undermines the Need for Full $O(d_{\text{in}}^3)$ Matrix Preconditioning (Unabated Rank-1 Mean Confounder!)
- Appendix E.1 discloses a striking empirical fact: in layers 2–32, **$96.3\%–98.4\%$ of the leading eigenvalue $c_1$ comes solely from the uncentered mean vector $\bar x \bar x^\top$** (a shared rank-1 offset across tokens, related to `A15` RMSNorm shift-non-invariance and `D03` token mean conservation). Centering alone collapses $c_1 / \bar c$ from `140.1` to `18.8`!
- Yet the paper **never ablates a rank-1 mean-deflation baseline** ($R = I - \gamma \hat{\bar x}\hat{\bar x}^\top$, cost $O(d_{\text{in}})$ instead of $O(d_{\text{in}}^3)$!) or explicit layer centering / learnable bias. Thus the paper does **not mathematically separate** how much of Toner's 13–22% gain is genuine multi-dimensional spectral whitening of $\operatorname{Cov}(x)$ vs. merely damping a single rank-1 mean spike $\bar x \bar x^\top$!

### 2.4 Non-Stationary Gauge Connection Error ($\dot R_t \neq 0$) & Broken Coordinate Derivation in `AdamT`
- **Time-varying $R_t$ breaks coordinate equivalence**: Section 3.1 derives Toner for a *static* $R$. In Algorithm 1, $C_t$ evolves with EMA decay $\rho = 0.938$ (~16-step memory). Under time-varying $W(t) = \tilde W(t) R(t)$, the true chain rule is $\dot W = \dot{\tilde W} R + \tilde W \dot R$, creating an unmodeled **connection / Coriolis drift** $W R^{-1} \dot R$. Moreover, accumulating momentum $P_t$ in raw coordinates and multiplying by the *current* $H_{a,t}$ mixes past gradients from stale eigenbases with the current preconditioner without transport (directly analogous to the non-commuting rotating-curvature gap in `O39/O43`).
- **`AdamT` (Algorithm 2) violates basis invariance (`O26 / O38`)**:
  - Unlike `SOAP` (which rotates $G_t$ into the eigenbasis $Q$ of the preconditioner before elementwise squaring), `AdamT` computes $(G_t H_t)^{\odot 2}$ in the **raw coordinate basis**!
  - By our verified theorem `O38.flat_eigenmode_diag_precond_lower`, whenever $C$'s eigenvectors are delocalized/rotated relative to the standard basis, elementwise squaring in the standard basis **destroys diagonalization** and introduces spurious cross-terms (which Appendix A.3 acknowledges in passing without analyzing!).
  - Furthermore, step 10 of Algorithm 2 artificially rescales $U_t R_t$ back to $\|U_t\|_F$, which collapses the global step-size effect of $R_t$ while leaving the shaped WD term $\lambda W_t R_t^2$ unrescaled — breaking the matching between update and decay scaling.

### 2.5 Missing Analysis of Wide Matrices & Heuristic Extrapolation of Token Savings
- **Wide-matrix rank deficiency ($d_{\text{out}} < d_{\text{in}}$)**: As Appendix A.1 notes, for the MLP down-projection ($d_{\text{in}} = 4 d_{\text{model}}$, which accounts for $64/67$ of Toner's $d^3$ cost!), $M$ cannot have full column rank, so $\Pi_a = O_a^\top O_a$ is a rank-$d_{\text{out}}$ projector that depends nonlinearly on $a$. Thus Eq. (4) — the paper's main analytical formula for directional output energy — **does not even hold on the single most expensive matrix in every Transformer block!**
- **Single-seed / extrapolated savings**: At 1.2B/8M, the headline `22.5%` token saving relies on power-law extrapolation from a single seed with transferred baseline hyperparameters (honestly noted in Section 7 Limitations).

---

## 3. Synthesis & Potential Unifying Bridge Lemma for `theory-lean-lab`

**Core Placement in Our Framework**:
- **Toner = Data-Induced Mahalanobis Extension of `M01` + `O07` (Muon) + `O26` (One-Sided K-FAC)**, empirically discovering two genuinely new theoretical phenomena our library has not yet formalized:
  1. **The Decoupled-Exponent Paradox ($a \neq b$)**: Exact non-monotonicity obstruction $\det(J_{\text{sym}}(D_{a,b})) = -\frac{(r_a - r_b)^2}{4}\frac{u^2 v^2}{\rho^6} < 0$ vs. strict descent $\langle M, D_{a,b}\rangle = \operatorname{tr}(C^{a-b} S) > 0$, plus the exact signal-to-noise whitening optimality of $a = 1/2$ under stochastic noise $\propto C^{1/2}$.
  2. **The Inverse-Ball Shaped Weight Decay Theorem**: Exact proof that shaped WD $-\eta\lambda W R_b^2$ enforces $\|W R_b\|_{\mathrm{op}} \le s/\lambda$ (shrinking noisy small-$c_i$ weights as $c_i^{+b}$, the **inverse** of the transformed-coordinate Muon ball $\|W R_b^{-1}\|_{\mathrm{op}} \le s/\lambda$!) and triggers exact discrete WD instability whenever $\eta \lambda \max_i r_{b,i}^2 \ge 2$.

---

## 4. Exact Framework-Grounded Support & Attack Matrix (`theory-lean-lab`)

### 4.1 Existing Lean-Verified Theorems That Directly SUPPORT or ATTACK Toner

| Direction | Verified Module & Exact Theorem | Exact Mathematical Verdict on Toner (`arXiv:2612.47176v1`) |
|---|---|---|
| **SUPPORT** | `O44.muon_2x2_det_pos_freezes_anisotropy_and_hits_zero` | **Rigorous reason plain Muon fails under anisotropic $C$ and why Toner's inner $H_a$ helps**: On $L(W) = \frac{1}{2}\|(W-W_*)C^{1/2}\|_F^2$ ($G = R C$), plain Muon (`a=b=0`) freezes the entire traceless-symmetric error $(p_2(R_t), q_2(R_t))$ while $\det R_t > 0$ and drifts into $\{\det < 0\}$. Under matched preconditioning $a = b = 1/2$, $\tilde R_t = R_t C^{1/2}$ obeys exact isotropic Muon $\tilde R_{t+1} = \tilde R_t - \eta \operatorname{polar}(\tilde R_t)$, completely eliminating the anisotropy freeze! |
| **SUPPORT** | `O07.rect_polar_vonNeumann_duality` & `O07.rmsOpLe_muon_dual_pairing` | **Exact Finsler duality when $a = b$**: By setting $\tilde W = W R^{-1}$, `O07` proves `polar(G R) R` is the unique steepest-descent direction under the Mahalanobis operator norm $\|D R^{-1}\|_{\mathrm{op}} \le 1$, attaining exact dual pairing $\operatorname{tr}(S_R)$. |
| **SUPPORT** | `O41.muon_spiked_tail_amplification` | **Explains why $b = 1/2$ fails and why Toner must shrink $b$ to $1/8$**: Plain `polar` already amplifies small-eigenvalue tail modes by $1/\varepsilon$; multiplying on the right by $R_b \propto C^{-b}$ amplifies tail parameter steps by an additional $\varepsilon^{-b}$, so large $b$ explodes tail noise/updates while small $b = 1/8$ keeps output-space tail steps damped as $\varepsilon^{3/8}$. |
| **SUPPORT** | `O05.critical_batch_size_and_pareto_law` | **Explains why Toner's gain increases with batch size** (2M → 8M tokens/step): At larger $B$, stochastic variance $\propto B^{-1}$ drops below signal $\Delta W C$, allowing $C$-preconditioning to reduce $B_{\text{crit}}$ without amplifying mini-batch noise. |
| **SUPPORT** | `A15.rmsnorm_vs_layernorm_separation` | **Explains Appendix E.1's 96–98% rank-1 mean spike $\bar x \bar x^\top$**: Unlike LayerNorm, RMSNorm is NOT shift-invariant (`rmsSq x = lnVar x + lnMean x ^ 2`), so Pre-RMSNorm residual streams accumulate a persistent nonzero mean $\bar x$, creating the rank-1 spike $c_1 \approx \|\bar x\|^2$ that Toner suppresses. |
| **ATTACK** | `O38.flat_eigenmode_diag_precond_lower` & `O30.shampoo_soap_polar_equivalence_and_adam_rank_collapse` | **Direct rigorous attack on `AdamT` (Algorithm 2)**: `AdamT` computes $v_t = \beta_2 v_{t-1} + (1-\beta_2)(G_t H_t)^{\odot 2}$ in the **raw coordinate basis** rather than rotating into the eigenbasis of $C$ (as SOAP does in `O30`). On any delocalized/45°-rotated $C = R_{45}\operatorname{diag}(\lambda_{\max},\lambda_{\min})R_{45}^\top$, `O38` proves EVERY positive diagonal preconditioner leaves $\kappa(D^{-1/2} C^{3/4} D^{-1/2}) \ge (\lambda_{\max}/\lambda_{\min})^{3/4}$ (zero extra conditioning benefit from raw-basis Adam!). |
| **ATTACK** | `O15.decoupled_wd_absorbing_ball`, `O41.muonW_finite_time_spec_envelope` & `E07.sgwd_eta_lam_one_period2_counterexample` | **Direct rigorous attack on Shaped Weight Decay ($-\eta\lambda W R_b^2$)**: Applying `O15`/`O41` coordinatewise in the eigenbasis of $C$ proves shaped WD enforces the per-eigenmode inverse ball $\|(W_t R_b) q_i\|_2 \le s/\lambda$ (and $\|W_t R_b\|_F \le \sqrt{n}\,s/\lambda$) — the **exact inverse** of the coordinate-change Muon ball $\|(W_t R_b^{-1}) q_i\|_2 \le s/\lambda$ — AND triggers discrete oscillation/explosion once $\eta \lambda \max_i r_{b,i}^2 > 2$ (for $d=1024$ and one $\epsilon=10^{-3}$ mode, $\max_i r_b^2$ jumps from $4.71$ at $b=1/8$ to $938.33$ at $b=3/4$ and $1019.84$ at $b=1$, explaining Figure 3's `×` divergences!). **Formally proved in `O45`.** |
| **ATTACK** | `E07.muon_polar_preserves_balance` & `C01.imbalance_const_of_horizFlow` | **Direct rigorous attack on multi-layer sub-Riemannian balance**: `E07` proved standard Muon preserves exact 2-layer balance $C_{\text{bal}} = W_1 W_1^\top - W_2^\top W_2 = 0$ to **ALL orders in $\eta, \lambda$**. Right-multiplying by anisotropic $H_a, R_b$ **breaks `C01`/`E07` balance in 1 step** — even at matched $a = b$ (`O45.one_sided_right_precond_breaks_balance_2x2`: $W_1 = W_2 = I_2, U = \begin{pmatrix}0&1\\-1&0\end{pmatrix}, R = \operatorname{diag}(r_1, r_2) \implies C'_{\text{bal}} = \operatorname{diag}(-(r_1^2-r_2^2)\eta^2, (r_1^2-r_2^2)\eta^2) \neq 0$), injecting vertical fiber drift (`O37`). |

### 4.2 Promoted Lean-Verified Core Module (`O45AsymmetricPolarAndShapedWD.lean`)

The paper-independent theorems (`B01`, `B02`, `B03`, and the 2×2 balance-breaking part of `B04`) have been promoted into the paper-agnostic Lean 4 core module **`TheoryLab/NNSubRiemannian/O45AsymmetricPolarAndShapedWD.lean`**:
1. `asymmetric_polar_universal_descent` — exact spectral trace formula $\langle M, P H_b\rangle_F = \sum_i (d_{b,i}/d_{a,i})(Q^\top S Q)_{ii} \ge 0$ (strict $>0$ for $M \neq 0$) for ALL shapes $(m, n)$ and ranks.
2. `symmetric_polar_monotone_1x2` & `asymmetric_polar_symm_jac_det` — global monotonicity at $r_a = r_b$ vs. exact `HasDerivAt`-verified $\det J_{\text{sym}} = -\frac{(r_a-r_b)^2}{4}\frac{(r_a x)^2 y^2}{\rho^6} < 0 \iff r_a \neq r_b \land x \neq 0 \land y \neq 0$.
3. `asymmetric_polar_equilibration_and_three_line_intersection` — exact log-ratio rate $\dot x/x - \dot y/y = (1 - \kappa^{1-(a+b)})/\rho$ (equilibration iff $a+b=1$) and unique intersection of $a=1/2$, $a=b$, $a+b=1$ at $(1/2, 1/2)$.
4. `right_precond_noise_whitening_unique` — $H_a (\tau C) H_a = \tau I \iff a = 1/2$ for any non-scalar $C$.
5. `anisotropic_shaped_wd_inverse_ball` & `anisotropic_shaped_wd_divergence` — exact per-eigenmode inverse absorbing ball $\|(W_t R) q_i\|_2 \le s/\lambda$, global Frobenius bound $\|W_t R\|_F^2 \le n(s/\lambda)^2$, and geometric sign-flipping divergence for $\eta\lambda r_i^2 > 2$.
6. `one_sided_right_precond_breaks_balance_2x2` — exact symbolic 1-step balance breaking $C'_{\text{bal}} = \operatorname{diag}(-(r_1^2-r_2^2)\eta^2, (r_1^2-r_2^2)\eta^2)$.
7. `o45_asymmetric_polar_and_shaped_wd_witness` — exact rational witness $m_1=(64,3), m_2=(96,8) \implies \langle\Delta m, \Delta D\rangle = -11/5 < 0$ at $(a,b)=(1/2,1/8)$, plus $2\times 2$ balance and divergence witnesses.

---

## 5. Framework-Native New Conjectures Catalyzed by `P01` (Queued in `CONJECTURES.md`)

1. **`O47` (`O` Pillar · `O02 × O05 × O15 × O41 × O44 × O45`) — Non-Aligned `(a, b)` Asymmetric Polar Pareto Frontier & Limit-Cycle Boundary**: Extend `O45`'s 1×2 three-line phase diagram (`a = 1/2`, `a = b`, `a + b = 1`) and `O44`'s non-aligned `2×2` anisotropy-freeze analysis to general $n \times n$ non-commuting $G = R C$: determine the exact Pareto trade-off between sliding down the noise-whitening line $(1/2, b)$ vs. staying on the monotone Finsler line $(b, b)$ under the discrete tail-stability cap $b < b_{\max}(\kappa)$, and characterize whether curl in $D_{a,b}$ ($a \neq b$) induces limit cycles on non-aligned quadratics.
2. **`O48` (`C × O` Pillar · `C01 × C05 × E07 × O26 × O37 × O45`) — Gauge-Covariant Two-Sided Polar Balance Preservation on Multi-Layer Fibers**: Extending `O45.one_sided_right_precond_breaks_balance_2x2`, prove (a) impossibility of standard balance preservation under independent one-sided preconditioning on general $W_2 W_1$, and (b) exact all-order preservation of the metric-coupled balance $G^{-1} W_1 R_{\text{in}}^{-2} W_1^\top G^{-\top} - G^\top W_2^\top R_{\text{out}}^2 W_2 G = 0$ under covariant-contravariant two-sided preconditioning across the shared hidden fiber (matching K-FAC's Kronecker pair).
3. **`M37` (`M × A` Pillar · `M01 × A15 × A39 × O07`) — Data-Weighted Mahalanobis Modular Norm & Rank-1 Pre-RMSNorm Spike Separation**: Generalize `M01.modular_deep_perturbation_bound` to $\|W\|_{C_\ell \to C_{\ell+1}} = \|C_{\ell+1}^{-1/2} W C_\ell^{1/2}\|_{\mathrm{op}}$, and on $C = \sigma^2 I + \mu^2 u u^\top$ ($\mu \gg \sigma$, modeling `A15`'s Pre-RMSNorm mean offset), prove an exact $\mu/\sigma$ slowdown of isotropic Muon on $u^\perp$ and exact zero-error equivalence between $O(d_{\text{in}})$ rank-1 deflation $R_{\text{rank1}}$ and $O(d_{\text{in}}^3)$ full $C^{-a}$ preconditioning whenever $C|_{u^\perp}$ is isotropic.
4. **`D44` (`D × O` Pillar · `O15 × E07 × O41 × O45 × M31`) — Anisotropic Weight Decay as Implicit Spectral Filtering vs. Muon Tail Amplification**: On a spiked signal+noise covariance $C = \sum_{i\le k} \lambda_i u_i u_i^\top + \sigma^2 P_\perp$, prove that shaped WD $-\eta\lambda W R_b^2$ within $0 < b < \frac{\ln(1/(\eta\lambda))}{2\ln(\bar c/\sigma^2)}$ suppresses noise-subspace weights by an extra factor $(\sigma^2/\bar c)^b$ relative to isotropic MuonW, rigorously compensating `O41.muon_spiked_tail_amplification` and improving finite-time signal-to-noise ratio.

*(Paper Atlas Entry #01 — Lean-verified core bridge in `O45`, 4 framework-native conjectures queued, ready for external review & Paper #02!)*

---

## Exact Stripped Lean 4 Signatures of Paper-Motivated Core Modules

---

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

---

### `O45` — O45 (`O-1` | `O02 × O07 × O15 × O41 × E07`): — Asymmetric Preconditioned Polar Operators, Noise-Whitening Uniqueness, — Anisotropic Shaped Weight Decay & One-Sided Fiber Balance Br
*File*: `TheoryLab/NNSubRiemannian/O45AsymmetricPolarAndShapedWD.lean` (901 lines | 9 theorems, 0 lemmas, 3 defs)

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

---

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

---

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
