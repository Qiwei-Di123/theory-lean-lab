# Real-Paper Synthesis Atlas (`theory-lean-lab`)

> Living map linking real ML papers into our verified `C / A / O / D / M` mathematical coordinate system — uncovering shared hidden mechanisms, exact obstructions, and cross-paper equivalences/contradictions.
> Every Support/Attack claim carries an explicit **Evidence Tag**: `EXACT_INSTANCE` | `CONDITIONAL_TRANSFER` | `COUNTEREXAMPLE` | `EMPIRICAL_HYPOTHESIS` | `ANALOGY`.

## Audited Papers

| # | Paper | Core Mathematical Essence | Key Library Bridges | Sharpest Verified Catches (Post-Referee Audit) | Report |
| :---: | :--- | :--- | :--- | :--- | :---: |
| **P01** | **Toner** (*Improving Muon and AdamW with Input Geometry*, [arXiv:2612.47176v1](https://arxiv.org/abs/2612.47176v1)) | Asymmetric right-preconditioned polar descent $D_{a,b} = \operatorname{polar}(M C^{-a}) C^{-b}$ + shaped WD $-\eta\lambda W R_b^2$; weighted-monotone in $\langle\cdot,\cdot\rangle_{T^{-1}}$, Kantorovich alignment $\ge \frac{2\sqrt{\ell u}}{\ell+u}\|MR\|_*$; wide-matrix projector derivative $g'(a) < 0$ drives $a^* > b$ (`M37`). | `O02`, `O07`, `O15`, `O38`, `O41`, `O44`, **`O45`**, **`M37`**, **`D43`**, **`O46`**, `E07` | (1) [`EXACT_INSTANCE`] Frobenius-monotone iff $H^{-1}R = \alpha I$ in ALL dims (`O45`); (2) [`COUNTEREXAMPLE`] Shaped WD does NOT preserve inverse operator-norm ball ($\sqrt{17}/4 > 1$) — sharp moving amplification is $\Theta(\sqrt{\Gamma\log(1+T/\Gamma)})$ (`D43`), and i.i.d. stationary variance cancels $r_i^2$ (`O45`); (3) [`EXACT_INSTANCE`] Wide-matrix 1-step Gaussian risk forces $a^* \in (b, 1]$ for $m < n$ vs $a^* = b$ for $m \ge n$, with LR-optimized batch-size no-go (`M37`); (4) [`EXACT_INSTANCE`] Wide zero-target dynamics converge to top-$m$ two-cycle $(-1)^t Y_t \to \eta s P_\infty B^{-1}$ (`O46`); (5) [`EMPIRICAL_HYPOTHESIS`] 96–98% across-token mean spike $\bar x\bar x^\top$ unablated against rank-1 deflation. | [P01_Toner_2612.47176.md](papers/P01_Toner_2612.47176.md) |

## General Theorem Pool (`B` Pool — Paper-Independent Theorems)

> **Admission Rule (Intrinsic Generality Only)**: Only theorems that remain clean, general mathematical statements after erasing the motivating paper's name enter this pool. Paper-specific quirks, scalar bookkeeping, and unverified empirical hypotheses stay inside `papers/P<NN>_*.md`.

| ID | Target Pillar | General Mathematical Statement | Motivated By | Status |
| :---: | :---: | :--- | :---: | :---: |
| **B01** | `O` (`O45`) | **Asymmetric Polar Weighted Monotonicity, Arbitrary-Dim Frobenius Dichotomy & Kantorovich Alignment**: For commuting $H, R \succ 0$ ($T = H^{-1}R$): (i) universal positive alignment $\langle M, P R\rangle_F = \operatorname{tr}(T S) \ge 0$; (ii) exact weighted monotonicity $\langle M_1 - M_2, (D(M_1)-D(M_2))T^{-1}\rangle_F \ge 0$; (iii) Frobenius-monotone in ANY dimension $m, n \ge 1$ **iff $T = \alpha I$**; (iv) sharp alignment sandwich $\frac{2\sqrt{\ell u}}{\ell+u}\|M R\|_* \le \langle M, D(M)\rangle_F \le \|M R\|_*$. | `P01` | 🟢 VERIFIED (`O45`) |
| **B02** | `O / D` (`O45`, `D43`) | **Fixed-Geometry & Moving Shaped Weight Decay Envelopes + Sharp Amplification**: (i) Per-eigenmode inverse envelope $\|(W_t R) q_i\|_2 \le s/\lambda$, Frobenius bound, homogeneous instability $d_i > 2$, and i.i.d. stationary variance cancellation (`O45`); (ii) non-commuting moving shaped-WD sharp operator amplification $c\sqrt{\Gamma\log(1+T/\Gamma)} \le \mathcal{A}(T, \Gamma) \le \sqrt{2\Gamma\log(1+T/\Gamma)}$ (`D43`). | `P01` | 🟢 VERIFIED (`O45`, `D43`) |
| **B03** | `O` (`O45`) | **Power Whitening Under Proportional Covariance**: For non-scalar $C = Q\operatorname{diag}(c)Q^\top \succ 0$, $H_a(\tau C)H_a = \tau I_n \iff a = 1/2$ (supporting spectral lemma; full Gaussian regression retains $+C^{1/2}ee^\top C^{1/2}$). | `P01` | 🟢 VERIFIED (`O45`) |
| **B04** | `C / O` (`O45`) | **Two-Layer Balance Breaking (Ordinary First-Order & One-Sided Second-Order)**: Ordinary Muon already breaks general 2-layer balance at 1st order ($S = \operatorname{diag}(2, 1)$); one-sided anisotropic right-preconditioning breaks balance at 2nd order even at $W_1 = W_2 = I_2$ (and universal 2nd-order preservation at $I_2$ forces $R_1 = R_2 = c I$). | `P01` | 🟢 VERIFIED (`O45`) |
| **B05** | `M` (`M37`) | **Wide-Matrix Projector Derivative & Batch-Size No-Go**: Pointwise projector identity $\frac{d}{da}\operatorname{tr}(C^{1-2b}\Pi_a) = -\sum_{i,j}(c_i^{1-2b}-c_j^{1-2b})(\log c_i - \log c_j)(\Pi_a)_{ij}^2 < 0$ for wide $m < n$ forces $a^* \in (b, 1]$ vs. $a^* = b$ for $m \ge n$; LR-optimized $a^*$ is independent of batch size $B$. | `P01` | 🟢 VERIFIED (`M37`) |
| **B06** | `O` (`O46`) | **Wide Asymmetric Polar Lyapunov Two-Cycle Selection**: Convex even Lyapunov $V(Z) = \|Z\|_F^2 - g(Z)$ proves $Z_t + Z_{t+1} \to 0$, exact two-cycle classification, unique global minimization at $\Pi_{\mathrm{top}\,m}(K B^{-1})$, strict saddle instability of non-principal subspaces, and global top-mode convergence on $1\times n$ vectors. | `P01` | 🟢 VERIFIED (`O46`) |

## Emerging Cross-Paper Threads
1. **Asymmetric Spectral Preconditioning & Wide-Matrix Projector Geometry**: `P01 (Toner)` ↔ `O07` (weighted spectral oracle) ↔ `O45` (weighted monotonicity & Kantorovich factor) ↔ `M37` (wide-matrix projector derivative & batch no-go) ↔ `O46` (wide two-cycle mode selection).
2. **Moving Non-Commuting Preconditioned Weight Decay**: `P01 (Toner shaped WD)` ↔ `O15 / E07` (fixed scalar envelopes) ↔ `O45` (per-mode envelope & variance cancellation) ↔ `D43` ($\Theta(\sqrt{\Gamma\log(1+T/\Gamma)})$ sharp moving amplification).
3. **Across-Token Mean Spikes vs. Within-Token Normalization**: `P01 Appendix E.1` (across-token $\bar x\bar x^\top$, unablated rank-1 deflation) vs. `A15` (within-token RMSNorm vs. LayerNorm).

### Cloud `auto-explore` Verified Extensions (Merged Alongside `main`)
- **`M37Mahalanobis`** (`🟢 VERIFIED` in `M37MahalanobisModularAndRank1Spike.lean`): Data-weighted Mahalanobis modular norm, two-sided Finsler duality & `O(d_in)` rank-1 Pre-RMSNorm spike deflation.
- **`O48GaugeCovariant`** (`🟢 VERIFIED` in `O48GaugeCovariantFiberBalance.lean`): Gauge-covariant two-sided polar balance preservation, `I_n` one-sided impossibility & `B04(ii)` non-stationary gauge-connection drift.
- **`O47AsymPolarPareto`** (`🟢 VERIFIED` in `O47AsymmetricPolarParetoAndCycles.lean`): Non-aligned `m × n` metric reduction, hidden Lyapunov no-limit-cycle theorem, global convergence, `O(η²)` absorbing ball, period-2 cycles & `(1/2, b)` vs `(b, b)` Pareto frontier.
- **`D44SpectralFilter`** (`🟢 VERIFIED` in `D44AnisotropicWDFiltering.lean`): Spiked-covariance shaped-WD `(σ²/c̄)^b` suppression, `O41` cancellation `iff ηλ < ε²`, universal stability floor `s √(η/λ)` & early `t = 1` inflation vs late `t = 30` SNR reversal.
