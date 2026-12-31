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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `main` @ `146e2ce`, committed `2026-12-30 13:17:11 -0800`)
- **Generated**: `2026-12-31 01:54 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 293 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `293` Lean files (`289,489` lines), **`2047`** public `theorem` declarations, **`1265`** public `lemma` declarations, **`1`** audited real paper(s) (`4` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=43 (Architecture) | `O`=46 (Optimizers) | `D`=43 (Dynamics & Generalization) | `M`=37 (Macro Effective Theory) | Base=93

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
| **P01** | **Toner** (*Improving Muon and AdamW with Input Geometry*, [arXiv:2612.47176v1](https://arxiv.org/abs/2612.47176v1)) | Idealized asymmetric right-preconditioned polar descent $D_{a,b} = \operatorname{polar}(M C^{-a}) C^{-b}$ + shaped WD $-\eta\lambda W R_b^2$. Practical Algorithm 1 adds online covariance EMA, Nesterov momentum, damping $\epsilon$, and Newton–Schulz normalization. | `O02`, `O07`, `O15`, `O38`, `O41`, `O44`, **`O45`**, **`M37`**, **`D43`**, **`O46`**, `E07` | **No verified contradiction of Toner's central theoretical statements**; verified results extend its idealized geometry and refute stronger claims introduced during analysis: (1) [`FULL_TARGET` / `EXACT_INSTANCE`] weighted monotonicity in $\langle\cdot,\cdot\rangle_{T^{-1}}$, arbitrary-dim Frobenius monotonicity iff $H^{-1}R = \alpha I$, and sharp Kantorovich alignment + extremizer (`O45`); (2) [`FULL_TARGET` / `COUNTEREXAMPLE` to universal operator-ball invariance] shaped WD breaks operator-norm ball ($\sqrt{17}/4 > 1$) and Frobenius ball ($\sqrt{17/8} > \sqrt{2}$), with sharp non-commuting moving operator-norm amplification $\Theta(\sqrt{\Gamma\log(1+T/\Gamma)})$ (`O45`, `D43`); (3) [`CONDITIONAL` / `CONDITIONAL_TRANSFER`] deterministic projector calculus $g'(a) \le 0$ (strict `< 0` iff distinct eigenspaces are mixed), Kantorovich $f'(b) = 0$ shortcut, and abstract separable-risk batch-size no-go (`M37`, full Gaussian expectation bridge reopened); (4) [`CONDITIONAL` / `EXACT_INSTANCE` on idealized zero-target model] nonconvex coercive even Lyapunov $V(Z)$, universal $Z_t + Z_{t+1} \to 0$, sharp top-$m$ energy lower bound $-\frac{c^2}{2}\sum_{i=1}^m \mu_i^\downarrow$, complete stationary two-cycle classification, conditional $1\times n$ convergence + 1-step top-mode extinction counterexample (`O46`, general $m \ge 2$ a.e. selection reopened). | [P01_Toner_2612.47176.md](papers/P01_Toner_2612.47176.md) |

## General Theorem Pool (`B` Pool — Paper-Independent Theorems)

> **Admission Rule**: Only theorems that remain clean, general mathematical statements after erasing the motivating paper's name enter this pool. Statuses strictly follow the Dual-Axis Evidence Policy (no item is marked `FULL_TARGET` while missing existence, statistical expectation bridge, converse, or measure-zero obligations).

| ID | Target Pillar | General Mathematical Statement | Motivated By | Math Status |
| :---: | :---: | :--- | :---: | :---: |
| **B01** | `O` (`O45`) | **Asymmetric Polar Weighted Monotonicity, Arbitrary-Dim Frobenius Dichotomy & Sharp Kantorovich Alignment**: For commuting $H, R \succ 0$ ($T = H^{-1}R$): (i) universal positive alignment $\langle M, P R\rangle_F = \operatorname{tr}(T S) \ge 0$; (ii) weighted monotonicity $\langle M_1 - M_2, (D(M_1)-D(M_2))T^{-1}\rangle_F \ge 0$; (iii) Frobenius-monotone in ANY dimension $m, n \ge 1$ **iff $T = \alpha I$** (on support-polar relations and canonical rank-1 selections); (iv) sharp alignment sandwich $\frac{2\sqrt{\ell u}}{\ell+u}\|M R\|_* \le \langle M, D(M)\rangle_F \le \|M R\|_*$ with explicit rank-1 extremizer attaining equality. | `P01` | `FULL_TARGET` (support-polar relation; canonical compact-SVD function interface separated in P1) |
| **B02** | `O / D` (`O45`, `D43`) | **Fixed-Geometry & Moving Shaped Weight Decay Envelopes + Sharp Operator Amplification**: (i) Fixed-geometry per-eigenmode inverse envelope $\|(W_t R) q_i\|_2 \le s/\lambda$ ($d_i \le 1$), homogeneous divergence ($d_i > 2$), operator-norm ($\sqrt{17}/4$) and Frobenius-ball ($\sqrt{17/8}$) counterexamples, and 2nd-moment recursion fixed point (`O45`); (ii) non-commuting moving shaped-WD sharp two-sided operator-norm amplification $\sqrt{2\Gamma\log(1+T/\Gamma)}$ upper bound AND explicit admissible matrix-schedule realization lower bound (`D43`). | `P01` | `CONDITIONAL` (upper + explicit dyadic-horizon matrix lower bound verified; trace-normalized $\operatorname{tr}(R_t^2)=n$ & all-$T$ padding + probability-space martingale derivation pending) |
| **B03** | `O` (`O45`) | **Power Whitening Under Proportional Covariance**: For non-scalar $C = Q\operatorname{diag}(c)Q^\top \succ 0$ and $\tau > 0$, $H_a(\tau C)H_a = \tau I_n \iff a = 1/2$ (supporting spectral lemma; full Gaussian regression retains $+C^{1/2}ee^\top C^{1/2}$). | `P01` | `IDENTITY` (supporting spectral lemma) |
| **B04** | `C / O` (`O45`) | **Two-Layer Balance Breaking & Universal Second-Order Necessity**: Ordinary Muon breaks general 2-layer balance at 1st order ($S = \operatorname{diag}(2, 1)$); one-sided right-preconditioning breaks balance at 2nd order even at $W_1 = W_2 = I_2$; universal 2nd-order preservation at $I_2$ over all orthogonal $U$ holds **iff $R_1^2 = R_2^2 = c I$** (`O45`). | `P01` | `FULL_TARGET` (`O45`) |
| **B05** | `M` (`M37`) | **Wide-Matrix Projector Derivative, Kantorovich Zero-Derivative Shortcut & Separable Risk No-Go**: Pointwise projector identity $\frac{d}{da}\operatorname{tr}(C^{1-2b}\Pi_a) = -\sum_{i,j}(c_i^{1-2b}-c_j^{1-2b})(\log c_i - \log c_j)(Q^\top \Pi_a Q)_{ij}^2 \le 0$ (strict `< 0` iff $b < 1/2$ and $\Pi_a$ mixes distinct eigenspaces; zero on aligned rank-1 witness $N = (1, 0)$), uniform dominated-convergence bound, Kantorovich $f'(b) = 0$ shortcut, and abstract separable-risk batch-size no-go. | `P01` | `CONDITIONAL` (**PARTIAL / REOPENED**: deterministic projector calculus & abstract scalar risk verified; Gaussian random-matrix expectation bridge pending) |
| **B06** | `O` (`O46`) | **Wide Asymmetric Polar Nonconvex Even Lyapunov, Sharp Top-$m$ Energy Floor & Stationary Classification**: Nonconvex coercive even Lyapunov $V(Z) = \frac{1}{2}\|Z B^{1/2}\|_F^2 - c\|Z K^{1/2}\|_*$ proves universal $Z_t + Z_{t+1} \to 0$, sharp wide lower bound $V(Z) \ge -\frac{c^2}{2}\sum_{i=1}^m \mu_i^\downarrow$, complete stationary two-cycle classification ($S = c P^\top P M$ symmetric $\implies$ commuting orthogonal projector of rank $\le m$), conditional $1\times n$ convergence off $\{Y_t(0)=0\}$, and 1-step top-mode extinction counterexample $Y_0 = (\sqrt{15}/2, 1)$. | `P01` | `CONDITIONAL` (**PARTIAL / REOPENED**: universal sign-reversal, sharp top-$m$ floor, stationary classification & conditional $1\times n$ convergence verified; general $m \ge 2$ a.e. principal-subspace selection pending) |

## Emerging Cross-Paper & Unification Threads
1. **End-to-End Unification Priorities (Referee R2)**: `D-ORDER-OBS` (unprojected epoch-order $S^-$ drift → held-out risk gap $0$ vs $2$), `A-ATTN-TRUE-PL` (true backprop Jacobian PL + `O45` finite-step attention training), `M-SAMPLE-POLAR` (same-batch covariance $S = \frac{1}{N}XX^\top$ breaking the batch-size no-go via posterior spectral shrinkage).
2. **Asymmetric Spectral Preconditioning & Wide-Matrix Projector Geometry**: `P01 (Toner)` ↔ `O07` ↔ `O45` ↔ `M37` ↔ `O46`.
3. **Moving Non-Commuting Preconditioned Weight Decay**: `P01 (Toner shaped WD)` ↔ `O15 / E07` ↔ `O45` ↔ `D43`.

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
*File*: `TheoryLab/NNSubRiemannian/D43MovingShapedWDAmplification.lean` (964 lines | 4 theorems, 0 lemmas, 2 defs)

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
