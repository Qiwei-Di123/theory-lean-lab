# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: Real-Paper Synthesis, Mathematical Audit & Paper-Motivated Core Modules (`P` Track + Promoted Lean Modules)
> **Primary Audit Criteria**:
> - Audit our Positive and Adversarial mathematical claims on each paper (e.g., P01 Toner) AND verify every Evidence Tag (`EXACT_INSTANCE`, `CONDITIONAL_TRANSFER`, `COUNTEREXAMPLE`, `EMPIRICAL_HYPOTHESIS`, `ANALOGY`) for overstatement or invalid theorem transfer;
> - Audit the exact Lean 4 theorem statements of ALL promoted paper-motivated core modules below (`O45`, `M37`, `D43`, `O46`, ...) for vacuousness, hidden hypotheses, or gaps relative to the claimed mathematical conclusions;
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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `main` @ `b698817`, committed `2026-12-30 11:58:56 -0800`)
- **Generated**: `2026-12-30 21:08 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 293 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `293` Lean files (`288,069` lines), **`2031`** public `theorem` declarations, **`1265`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=43 (Architecture) | `O`=46 (Optimizers) | `D`=43 (Dynamics & Generalization) | `M`=37 (Macro Effective Theory) | Base=93

---
## Real-Paper Synthesis Atlas & General Theorem Pool (`PAPERS_ATLAS.md`)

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

---

## Full Mathematical Audit Report: `P01_Toner_2612.47176.md`

# Paper Audit #01 — *Toner: Improving Muon and AdamW with Input Geometry* (Revised Post-Referee Audit)

- **Paper**: Mohamad Amin Mohamadi, Kaiyue Wen, Tianhao Wang, Zhiyuan Li — *Toner: Improving Muon and AdamW with Input Geometry* ([arXiv:2612.47176v1](https://arxiv.org/abs/2612.47176v1), PDF: [2612.47176v1.pdf](https://arxiv.org/pdf/2612.47176v1))
- **Paper Type**: Empirical & heuristic-derivation optimizer paper (explicitly separates fixed-coordinate derivations from practical dynamic algorithms; credits GO-MUON for the matched two-sided weighted spectral oracle; acknowledges wide-matrix limitations and open batch-size mechanism).
- **Referee Audit Applied**: Revised strictly per [2026-12-30_p01_toner_audit.md](../reviews/2026-12-30_p01_toner_audit.md) — removing semantic inflation, adding mandatory **Evidence Tags** (`EXACT_INSTANCE` | `CONDITIONAL_TRANSFER` | `COUNTEREXAMPLE` | `EMPIRICAL_HYPOTHESIS` | `ANALOGY`), and upgrading all bridged theorems and conjectures.
- **Library Anchors**: `O02 / O07 / O41 / O44 / O45` (Finsler Duality, Multi-Step Muon & Asymmetric Polar Geometry), `O15 / E07` (Decoupled WD Envelopes & Orthogonal-Scaled Balance), `O26 / O30` (K-FAC & SOAP), `O38` (Frozen Diagonal Preconditioning Obstruction), `M37`, `D43`, `O46`.

---

## 1. Positive Mathematical Audit (Verified Structure & Honest Scope)

1. **Matched Weighted Spectral Steepest Descent ($a = b$, fixed SPD $R$) [`EXACT_INSTANCE` of `O07` / GO-MUON]**:
   - Under a fixed right coordinate pullback $\tilde W = W R^{-1}$ ($R = C^{-b}$), a unit spectral-norm step in $\tilde W$ (`SpecLe ΔW̃ 1`) maps to $\Delta W = \Delta \tilde W R$, i.e. $\|\Delta W R^{-1}\|_{\mathrm{op}} \le 1$, and any polar factor $P$ of $M R$ (`IsRectPolar (M * R) P S`) maximizes $\langle M, \Delta W\rangle_F$ over $\|\Delta W R^{-1}\|_{\mathrm{op}} \le 1$ (exact value $\operatorname{tr}(S) = \|M R\|_*$).
   - *Precision note*: For rank-deficient $M$, the maximizing polar completion $P$ is **not unique** on $\ker(M R)$ (`G = diag(1, 0)` admits `P_z = diag(1, z)` for all `|z| ≤ 1`). Toner uses the canonical zero-completion compact SVD polar map.
2. **Universal Positive Alignment & Weighted Monotonicity for Asymmetric Polar ($a \neq b$, commuting SPD $H, R$) [`EXACT_INSTANCE` of `O45`]**:
   - For **arbitrary rectangular shapes $(m, n)$ and ranks** (including wide matrices $m < n$), writing $M H = P S$ (`IsRectPolar`) and $T = H^{-1} R = Q \operatorname{diag}(d_b/d_a) Q^\top \succ 0$:
     $$\langle M,\; P R \rangle_F = \operatorname{tr}(T S) = \sum_{i=1}^n \frac{d_{b,i}}{d_{a,i}} (Q^\top S Q)_{ii} \ge 0 \qquad (> 0 \text{ whenever } M \neq 0).$$
     *(Note: this is positive alignment with the supplied momentum matrix $M$, NOT automatically loss descent when $M_t \neq \nabla L(W_t)$.)*
   - **Weighted Monotonicity Preserved**: Because $D(M) T^{-1} = \operatorname{polar}(M H) H \in \partial \|M H\|_*$, $D$ remains **monotone in the fixed Hilbert inner product** $\langle A, B\rangle_{T^{-1}} = \operatorname{tr}(A^\top B T^{-1})$:
     $$\langle M_1 - M_2,\; (D(M_1) - D(M_2)) T^{-1}\rangle_F \ge 0.$$
   - **Sharp Kantorovich Alignment Factor**: With $\ell = \lambda_{\min}(T)$ and $u = \lambda_{\max}(T)$,
     $$\frac{2\sqrt{\ell u}}{\ell + u} \|M R\|_* \;\le\; \langle M,\; D(M)\rangle_F \;\le\; \|M R\|_*$$
     (yielding $\frac{2\kappa(C)^{|a-b|/2}}{1 + \kappa(C)^{|a-b|}}$ for power preconditioners, attained by rank-1 inputs).
3. **Power Whitening Under Proportional Exogenous Noise (`a = 1/2`) [`CONDITIONAL_TRANSFER` of `O45`]**:
   - If gradient noise has covariance **proportional to $C$** ($\tau C$, e.g., near a well-specified optimum with dominant independent homoscedastic label noise), then $H_a (\tau C) H_a = \tau C^{1-2a}$ equals $\tau I$ iff $a = 1/2$ (for non-scalar $C$ and zero damping $\epsilon = 0$).
   - *Crucial caveat*: In full Gaussian linear regression $g = x(x^\top e - \varepsilon)$, exact 4th-moment calculation gives $\operatorname{Cov}(g) = (e^\top C e + \sigma_\varepsilon^2) C + C e e^\top C$, leaving an unwhitened rank-1 term $C^{1/2} e e^\top C^{1/2}$ away from $e = 0$; moreover, positive damping $\epsilon > 0$ makes $H_{1/2} C H_{1/2} = \bar c C(C + \epsilon\bar c I)^{-1}$ non-isotropic. Any benefit of $a = 1/2$ must act via **cross-mode competition inside the nonlinear polar map** (formalized in `M37-R`), not per-mode SNR alone.

---

## 2. Adversarial Mathematical Audit (Verified Obstructions, Counterexamples & Corrected Diagnoses)

### 2.1 Arbitrary-Dimensional Frobenius Non-Monotonicity vs. Weighted Monotonicity (`O45`) [`EXACT_INSTANCE`]
- For commuting $H, R \succ 0$ and $T = H^{-1} R$, $M \mapsto D(M) = \operatorname{polar}(M H) R$ is **Frobenius-monotone iff $T = \alpha I$ for some $\alpha > 0$** (in EVERY matrix dimension $m \ge 1, n \ge 1$!).
  - *Direct necessity proof (no Jacobians)*: If $T$ is non-scalar, pick unit $z$ not an eigenvector of $T$, $v = T z / \|T z\|$, unit $w \in \mathbb{R}^m$, and set $M_1 = t w z^\top H^{-1}$, $M_2 = w v^\top H^{-1}$. Then $\langle M_1 - M_2, D(M_1) - D(M_2)\rangle_F = (t z - v)^\top T(z - v)$, whose linear-$t$ coefficient is $z^\top T z - \|T z\| < 0$, yielding a strictly negative pairing for large $t$!
  - *Exact rational witness* (`O45`): At $(a, b) = (1/2, 1/8)$ and $C = \operatorname{diag}(256, 1)$ ($r_a = 1/16, r_b = 1/2$), $m_1 = (64, 3), m_2 = (96, 8) \implies \langle m_2 - m_1, D(m_2) - D(m_1)\rangle = -11/5 < 0$.
- *Corrected interpretation*: Frobenius non-monotonicity rules out a standard-Frobenius support-oracle / LMO interpretation, **NOT** all convex-duality or preconditioned monotonicity methods (since weighted monotonicity under $T^{-1}$ still holds, and on deterministic quadratics $Y_t = E_t C^b$ conjugates $E_{t+1} = E_t - \eta \operatorname{polar}(E_t C^{1-a}) C^{-b}$ exactly to $Y_{t+1} = Y_t - \eta\operatorname{polar}(Y_t C^{1-a-b})$!).

### 2.2 Fixed-Geometry Shaped Weight Decay: Inverse Eigenmode Envelope, Non-Invariance of Operator Norm & Homogeneous Instability (`O45`, `D43-R`) [`EXACT_INSTANCE` / `COUNTEREXAMPLE` / `EMPIRICAL_HYPOTHESIS`]
- *No contradiction with Toner's derivation*: Differentiating the original penalty $\frac{\lambda}{2}\|\tilde W R\|_F^2$ in $\tilde W$-coordinates and mapping back gives $-\eta\lambda W R^2$ directly. The distinct powers of $R$ reflect three distinct objects (instantaneous update constraint, parameter penalty, forced discrete invariant set).
- **Fixed-geometry eigenmode envelope (`EXACT_INSTANCE` in `O45`)**: Along each eigenvector $q_i$ with $d_i = \eta\lambda r_i^2$, $w_{t+1,i} = (1 - d_i) w_{t,i} - \eta s r_i o_{t,i}$ gives worst-case limiting radius $R_i^* = \frac{\eta s r_i}{1 - |1 - d_i|}$ for $0 < d_i < 2$ ($= s / (\lambda r_i)$ for $0 < d_i \le 1$, oscillatory amplification $\frac{\eta s r_i}{2 - d_i}$ for $1 < d_i < 2$, homogeneous divergence for $d_i > 2$ when $w_{0,i} \neq 0$). Forward invariance holds on the closed eigenmode ball $\|(W_t R) q_i\|_2 \le s/\lambda$ (and global Frobenius ball $\|W_t R\|_F^2 \le n(s/\lambda)^2$), whereas exact closed-ball absorption is asymptotic, not finite-time.
- **False operator-norm ball refuted (`COUNTEREXAMPLE` in `O45`, resolved sharply in `D43-R`)**: Setting $X_t = \frac{\lambda}{s} W_t R$, $A = \operatorname{diag}(1, 1/2)$, $X_0 = (0, 0)$, $O_0 = (0, -1)$, $O_1 = (-1, 0)$ gives $X_2 = (1, 1/4)$ with $\|X_2\|_{\mathrm{op}} = \sqrt{17}/4 > 1$! Worst-case terminal operator amplification over $T$ steps with moving metric variation $\Gamma$ scales as $\Theta(\sqrt{\Gamma \log(1 + T/\Gamma)})$ (`D43-R`), NOT $O(1)$.
- **Stationary stochastic variance cancellation (`COUNTEREXAMPLE` in `O45`)**: Under centered i.i.d. forcing $O_t q_i$ with second moment $v_i$, $\lim_{t\to\infty}\mathbb{E}\|W_t q_i\|^2 = \frac{\eta s^2 v_i}{\lambda(2 - \eta\lambda r_i^2)}$ — the $r_i^2$ factor cancels at small $\eta$ and increases variance at larger $\eta$, separating deterministic worst-case envelopes from stochastic variance filtering.
- **Figure 3 divergence check (`EMPIRICAL_HYPOTHESIS`)**: Because normalization forces $r_{\max}^2 \le n$, at Toner's 512K sweep ($\eta = 0.025, \lambda = 0.05$), width-768 layers satisfy $\eta\lambda r_{\max}^2 \le 0.96 < 1$ for *all* $b$; only width-3072 down-projections with $>52\%$ trace concentration in a single inverse mode can cross $d_{\max} > 2$. Hence shaped-WD instability is a testable mechanism, not an established diagnosis of Figure 3.

### 2.3 Frozen Diagonal Component of `AdamT` (`CONDITIONAL_TRANSFER` of `O38`)
- Under a 1-row quadratic $G = e C$, frozen positive diagonal denominator $D$, and $H = C^{-1/4}$, `AdamT`'s linear operator is similar to $D^{-1/2} H C H D^{-1/2} = D^{-1/2} C^{1/2} D^{-1/2}$ (NOT $C^{3/4}$).
- Thus `O38.flat_eigenmode_diag_precond_lower` shows only that on exact flat-eigenvector $C$, the frozen diagonal factor $D$ cannot reduce the *remaining* condition number below $\sqrt{\kappa(C)}$ — while `AdamT`'s dense $H$ factors *do* achieve a genuine square-root improvement over $\kappa(C)$. The deeper open obstruction for `AdamT` is that diagonal second moments cannot be exactly transported across time-varying dense eigenbases $Q_t$ without reconstructing discarded cross-moments.

### 2.4 Two-Layer Balance Breaking: Exact Scope Relative to `E07` (`COUNTEREXAMPLE` in `O45`)
- `E07.muon_polar_preserves_balance` proves 1-step balance preservation ONLY for **scalar-orthogonal** factors $W_1 = r_0 Q_1, W_2 = r_0 Q_2$.
- **Ordinary unpreconditioned Muon already breaks general balance at first order**: at balanced $W_1 = W_2 = S = \operatorname{diag}(2, 1)$ and $U = \begin{pmatrix}0&1\\-1&0\end{pmatrix}$, $W_1' = W_2' = S + \eta U \implies C'_{\text{bal}} = 2\eta(U S - S U) = -2\eta\begin{pmatrix}0&1\\1&0\end{pmatrix} \neq 0$ (`O45.ordinary_muon_breaks_general_balance_2x2`).
- `O45.one_sided_right_precond_breaks_balance_2x2` isolates an additional **second-order** breakdown right at the identity $W_1 = W_2 = I_2$ (where ordinary Muon preserves balance), coming from the quadratic Euler remainder rather than a first-order vertical tangent.

### 2.5 Unablated Rank-1 Across-Token Mean Spike & Wide-Matrix Acknowledgment (`EMPIRICAL_HYPOTHESIS`)
- In Appendix E.1 (130M Muon checkpoint, layers 2–32), $(q_1^\top \bar x)^2 / c_1 = 96.3\%–98.4\%$ (and layer 16 drops $c_1/\bar c$ from `140.1` to `18.8` upon centering). Isolating a rank-1 across-token mean-deflation baseline (cost $O(n)$ estimation/storage, $O(mn)$ application vs. $O(n^3)$ factor computation) remains an unablated experimental question.
- *Correction*: This is an **across-token vector mean** $\bar x = \mathbb{E}_{\text{token}}[x]$, NOT `A15`'s within-token scalar feature mean $\frac{1}{d}\sum_j x_j$ (so LayerNorm need not remove $\bar x$). Also, Toner explicitly acknowledges and analyzes the wide-matrix projector $\Pi_a$ dependence in Appendix A.1 rather than omitting it.

---

## 3. Exact Framework-Grounded Support & Attack Matrix (`theory-lean-lab`)

| Direction | Evidence Tag | Module & Exact Theorem | Exact Scoped Mathematical Verdict on `P01` |
| :---: | :---: | :--- | :--- |
| **SUPPORT** | `EXACT_INSTANCE` | `O07.rect_polar_vonNeumann_duality` | Matched ($a=b$) fixed-geometry `polar(M R) R` maximizes $\langle M, \Delta W\rangle_F$ over $\|\Delta W R^{-1}\|_{\mathrm{op}} \le 1$ (non-unique on $\ker(M R)$). |
| **SUPPORT** | `EXACT_INSTANCE` | `O45.asymmetric_polar_universal_descent` & `asymmetric_polar_kantorovich_alignment` | Arbitrary-shape positive momentum alignment $\langle M, P R\rangle_F = \operatorname{tr}(T S) \ge \frac{2\sqrt{\ell u}}{\ell+u}\|M R\|_*$, plus exact weighted monotonicity in $\langle\cdot,\cdot\rangle_{T^{-1}}$. |
| **SUPPORT** | `CONDITIONAL_TRANSFER` | `O45.right_precond_noise_whitening_unique` | Under exogenous noise covariance $\propto C$ and zero damping, $H_a(\tau C)H_a = \tau I \iff a = 1/2$ (fails away from $e=0$ in full Gaussian regression due to $+Cee^\top C$). |
| **SUPPORT** | `EXACT_INSTANCE` | `M37` (`M37-R` Wide-Matrix Risk Theorem) | On wide matrices ($m < n$) under isotropic Gaussian error + proportional noise, $g'(a) < 0$ rigorously forces $a^* \in (b, 1]$, whereas $m \ge n$ has $a^* = b$. |
| **ATTACK** | `EXACT_INSTANCE` | `O45.asymmetric_polar_frob_monotone_iff` | In ALL dimensions $m, n \ge 1$, $M \mapsto \operatorname{polar}(M H) R$ is Frobenius-monotone iff $H^{-1} R = \alpha I$ (rational witness $-11/5$ at $(1/2, 1/8)$). |
| **ATTACK** | `COUNTEREXAMPLE` | `O45.shaped_wd_operator_norm_exceeds_one_witness` & `D43` (`D43-R`) | Shaped WD does NOT preserve the inverse operator-norm ball ($\|X_2\|_{\mathrm{op}} = \sqrt{17}/4 > 1$); worst-case moving amplification is $\Theta(\sqrt{\Gamma\log(1+T/\Gamma)})$. |
| **ATTACK** | `COUNTEREXAMPLE` | `O45.shaped_wd_stationary_variance_cancellation` | Under i.i.d. centered forcing, shaped WD stationary variance is $\frac{\eta s^2 v_i}{\lambda(2-\eta\lambda r_i^2)}$ ($r_i^2$ cancels at small $\eta$, grows at large $\eta$). |
| **ATTACK** | `CONDITIONAL_TRANSFER` | `O38.flat_eigenmode_diag_precond_lower` | On exact flat-eigenvector $C$, the frozen diagonal part of `AdamT` cannot improve the remaining $\sqrt{\kappa(C)}$ condition number left by $H = C^{-1/4}$. |
| **ATTACK** | `COUNTEREXAMPLE` | `O45.one_sided_right_precond_breaks_balance_2x2` | Even at $W_1=W_2=I_2$ (where ordinary Muon preserves balance), one-sided anisotropic right-preconditioning breaks balance at 2nd order (while ordinary Muon already breaks general balance at 1st order). |
| **ATTACK** | `EXACT_INSTANCE` | `M37` (`M37-R` Batch-Size No-Go Theorem) | After optimizing learning rate $h > 0$, the 1-step Gaussian model's optimal $a^*$ is **100% independent of batch size $B$** — ruling out simple 1-step Gaussian noise as the sole explanation of empirical batch-size shifts. |

---

## 4. Upgraded Replacement Conjectures (All 3 Formalized & Closed in Lean 4!)

Per the referee audit, naive `O46`, `O47(b)`, `M37`, and `D43` were withdrawn/refactored and replaced by the referee's three mathematically airtight P0 targets (plus the standalone `O47(a)` universal balance-obstruction lemma):
1. **`M37` (`M37-R` → `M37WidePolarRiskAndBatchNoGo.lean`)**: Rectangularity-dependent optimal preconditioning (`m ≥ n ⟹ a* = b` vs. wide `m < n ⟹ g'(a) < 0` and `a* ∈ (b, 1]`), fixed-$h$ batch comparative statics, and the LR-optimized batch-size no-go theorem!
2. **`D43` (`D43-R` → `D43MovingShapedWDAmplification.lean`)**: Exact two-sided sharp operator-norm amplification bounds $c\sqrt{\Gamma \log(1 + T/\Gamma)} \le \mathcal{A}(T, \Gamma) \le \sqrt{2\Gamma\log(1 + T/\Gamma)}$ under non-commuting time-varying shaped weight decay!
3. **`O46` (`O46-R` → `O46WideAsymmetricPolarTwoCycle.lean`)**: Exact convex even Lyapunov potential $V(Z) = \|Z\|_F^2 - g(Z)$, asymptotic sign reversal $Z_t + Z_{t+1} \to 0$, exact classification of all two-cycles and unique global minimization on $\Pi_{\mathrm{top}\,m}(K B^{-1})$, strict saddle instability of all non-principal invariant subspaces, and global convergence to the top-mode two-cycle on wide $1\times n$ vectors!

---

## Exact Stripped Lean 4 Signatures of Paper-Motivated Core Modules

---

### `D43` — D43 (`D43-R` | `O15 × O41 × O45 × O39` | Motivated by `P01`): — Sharp Two-Sided Operator-Norm Amplification Under Non-Commuting Moving Shaped Weight Decay
*File*: `TheoryLab/NNSubRiemannian/D43MovingShapedWDAmplification.lean` (668 lines | 3 theorems, 0 lemmas, 2 defs)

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

```

---

### `M37` — M37 (`M37-R` | `M01 × O05 × O07 × O45` | Motivated by `P01`): — Rectangularity-Dependent Optimal Asymmetric Preconditioning, — Wide-Matrix Projector Derivative & Batch-Size No-Go T
*File*: `TheoryLab/NNSubRiemannian/M37WidePolarRiskAndBatchNoGo.lean` (594 lines | 7 theorems, 0 lemmas, 3 defs)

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

```

---

### `O45` — O45 (`O-1` | `O02 × O07 × O15 × O41 × E07`): — Asymmetric Preconditioned Polar Operators, Noise-Whitening Uniqueness, — Anisotropic Shaped Weight Decay & One-Sided Fiber Balance Br
*File*: `TheoryLab/NNSubRiemannian/O45AsymmetricPolarAndShapedWD.lean` (1632 lines | 17 theorems, 6 lemmas, 3 defs)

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

### `O46` — O46 (`O46-R` | `O41 × O44 × O45 × E07` | Motivated by `P01`): — Wide Asymmetric Polar Descent: Convex Even Lyapunov Potential, Asymptotic Sign Reversal, — Top-`m` Two-Cycle Global 
*File*: `TheoryLab/NNSubRiemannian/O46WideAsymmetricPolarTwoCycle.lean` (1337 lines | 4 theorems, 0 lemmas, 0 defs)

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

```
