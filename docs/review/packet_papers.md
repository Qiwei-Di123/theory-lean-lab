# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: Focused Real-Paper Synthesis & Promoted Lean Modules Slice (`P` Track Only)
> **Primary Audit Criteria**:
> - Audit our Positive and Adversarial mathematical claims on each paper AND verify every Evidence Tag (`EXACT_INSTANCE`, `CONDITIONAL_TRANSFER`, `COUNTEREXAMPLE`, `EMPIRICAL_HYPOTHESIS`, `ANALOGY`) for overstatement or invalid theorem transfer;
> - Audit the exact Lean 4 theorem statements of ALL promoted paper-motivated core modules below for vacuousness, hidden hypotheses, or gaps relative to the claimed mathematical conclusions;
> - Identify any remaining subtle mathematical gaps or next high-leverage bridge conjectures needed before moving to the next paper.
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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `2d4b2f9`, committed `2027-01-01 20:11:02 +0000`)
- **Generated**: `2027-01-01 20:17 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 356 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `356` Lean files (`376,977` lines), **`2611`** public `theorem` declarations, **`1909`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=56 (Architecture) | `O`=64 (Optimizers) | `D`=57 (Dynamics & Generalization) | `M`=53 (Macro Effective Theory) | Base=95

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

## Full Mathematical Audit Report: `P01_Toner_2612.47176.md`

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

## Exact Stripped Lean 4 Signatures of Paper-Motivated Core Modules

---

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

---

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

---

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

---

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

---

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

---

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
