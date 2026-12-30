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
