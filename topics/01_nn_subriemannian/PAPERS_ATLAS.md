# Real-Paper Synthesis Atlas (`theory-lean-lab`)

> Living map linking real ML papers into our verified `C / A / O / D / M` mathematical coordinate system — uncovering shared hidden mechanisms, reversed implicit biases, and cross-paper equivalences/contradictions.

## Audited Papers

| # | Paper | Core Mathematical Essence | Key Library Bridges | Sharpest Adversarial Catch | Report |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **P01** | **Toner** (*Improving Muon and AdamW with Input Geometry*, [arXiv:2612.47176v1](https://arxiv.org/abs/2612.47176v1)) | Data-adapted Mahalanobis/Finsler spectral descent $D_{a,b} = \operatorname{polar}(M C^{-a}) C^{-b}$; inner $a = 1/2$ whitens stochastic noise RMS ($\propto C^{1/2}$) while preserving energy-metric signal ($\Delta W C^{1/2}$). | `M01`, `O02`, `O05`, `O07`, `O15`, `O26/O30`, `O37`, `O44`, `E07`, `A15`, `D03` | (1) Shaped WD $-\eta\lambda W R_b^2$ enforces the **inverse** absorbing ball $\|W R_b\|_{\mathrm{op}} \le s/\lambda$ ($\|W q_i\| \propto c_i^{+b}$) & explodes when $\eta\lambda r_{b,i}^2 \ge 2$; (2) $D_{a,b}$ is **non-monotone** iff $a \neq b$ ($\det J_{\text{sym}} = -\frac{(r_a-r_b)^2}{4}\frac{u^2v^2}{\rho^6} < 0$); (3) 96–98% of $c_1$ is rank-1 mean $\bar x\bar x^\top$ (unablated). | [P01_Toner_2612.47176.md](papers/P01_Toner_2612.47176.md) |

## General Theorem Pool (`B` Pool — Paper-Independent Theorems Eligible for Lean Promotion)

> **Admission Rule (Intrinsic Generality Only)**: Only theorems that remain clean, general mathematical statements after erasing the motivating paper's name enter this pool. Paper-specific quirks/counterexamples stay inside `papers/P<NN>_*.md`. When promoted to Lean 4, closely related `B` items are grouped into one paper-agnostic `A/O/D/M` module.

| ID | Target Pillar | General Mathematical Statement | Motivated By | Status |
| :---: | :---: | :--- | :---: | :---: |
| **B01** | `O` (extends `O02/O07`) | **Asymmetric Polar Operator Dichotomy**: For $C \succ 0$ and $D_{a,b}(M) = \operatorname{polar}(M C^{-a}) C^{-b}$: (i) universal first-order descent $\langle M, D_{a,b}(M)\rangle_F = \operatorname{tr}(C^{a-b} S_a) \ge 0$ holds for ALL shapes $(m,n)$ and ALL $a, b \ge 0$; (ii) $M \mapsto D_{a,b}(M)$ is a monotone operator (and a convex dual-norm subgradient) **iff $a = b$**, with exact $1\times 2$ symmetric Jacobian determinant $\det J_{\text{sym}} = -\frac{(r_a - r_b)^2}{4}\frac{u^2 v^2}{\rho^6} < 0$ when $r_a \neq r_b$. | `P01` | ⚪ CANDIDATE |
| **B02** | `O` (extends `O15/E07/O41`) | **Anisotropic Shaped Weight Decay Inverse-Ball & Instability**: For $W_{t+1} = W_t(I - \eta\lambda R^2) - \eta s O_t R$ ($R = Q\operatorname{diag}(r_i)Q^\top \succ 0$, $\|O_t\|_{\mathrm{op}} \le 1$): (i) if $\eta\lambda \max_i r_i^2 < 1$, exact absorbing ball is $\|W R\|_{\mathrm{op}} \le s/\lambda$ ($\|W_\infty q_i\|_2 \le s/(\lambda r_i)$, inverse of transformed-coordinate ball $\|W R^{-1}\|_{\mathrm{op}} \le s/\lambda$); (ii) if $\eta\lambda \max_i r_i^2 > 2$, zero-gradient dynamics diverge geometrically with sign flip. | `P01` | ⚪ CANDIDATE |
| **B03** | `O / M` (extends `M01/O05`) | **Right-Preconditioned Noise-Whitening Uniqueness**: For $G_t = (W - W_*)C + B^{-1/2}\delta_t x_t^\top$ ($\mathbb{E}[x_t x_t^\top]=C \succ 0$, independent noise $\mathbb{E}[\delta_t^2]=\sigma^2$), the right-preconditioned noise covariance of $G_t C^{-a}$ is $\sigma^2 B^{-1} C^{1-2a}$, which is isotropic ($\propto I$) **iff $a = 1/2$**. | `P01` | ⚪ CANDIDATE |
| **B04** | `C / O` (extends `C01/O43`) | **Non-Stationary Right-Gauge Connection Drift**: Under time-varying reparameterization $W(t) = \tilde W(t) R(t)$, $\dot W = \dot{\tilde W} R + W(R^{-1}\dot R)$; omitting $W R^{-1}\dot R$ leaves an explicit gauge connection residual, and in 2-layer networks right-preconditioning breaks `E07.muon_polar_preserves_balance`. | `P01` | ⚪ CANDIDATE |

## Emerging Cross-Paper Threads
*(Will be populated automatically as Paper #02, #03, ... connect to P01 and our verified foundation!)*
1. **Anisotropic Input/Noise Geometry vs. Spectral Preconditioning**: `P01 (Toner)` ↔ `M01` (isotropic RMS-op) ↔ `O05` (critical batch size) ↔ `O37` (anisotropic covariance activating $S^-$ holonomy).
2. **Shaped / Non-Uniform Weight Decay Equilibrium Balls**: `P01 (Toner shaped WD)` ↔ `O15 / E07` (absorbing balls & $\eta\lambda$ instability) ↔ `O40 / O44` (RMSNorm + WD equilibrium).
3. **Rank-1 Mean / Offset Spike in Transformer Activations**: `P01 Appendix E.1` ($96–98\%$ of $c_1$ from $\bar x\bar x^\top$) ↔ `A07 / A15 / D03` (`<BOS>` sink, RMSNorm shift-non-invariance, token mean conservation).
