# External Review — theory-lean-lab

- **Submitted**: 2026-12-28 22:13:37 (America/Los_Angeles)
- **Target**: `main @ f1fad50`
- **Scope**: `system`
- **Model**: ChatGPT
- **Reviewer**: Anonymous

---

## 1. 🔴 Red-Flag Audit (Boilerplate, Trivial Wrappers & Over-Strong Assumptions)

**Verdict: Reject the current claim of a unified mathematical foundation for deep learning. Major revision of the research strategy is warranted.**

The repository contains a coherent geometric research program concentrated in `C01–C06`, parts of `E01–E20`, and selected early `A/O/D/M` modules. Subsequent expansion has increasingly optimized mathematical coverage at the expense of explanatory depth.

My assessment covers the supplied `f1fad50` catalog and all eight exact theorem signatures from `A57` and `D57`. Independent access to the GitHub revision was unavailable. Accordingly, repetition findings outside these two modules are catalog-level assessments, rather than proof-body similarity measurements.

### 1.1 Repetitive stretches and diminishing returns

| Modules | Diagnosis | Recommendation |
|---|---|---|
| `A25–A35`, `O26–O36`, `D25–D35`, `M26–M35` | **43 modules** implicated in the acknowledged Jacobian–Muon–exponential-rate–entry-certificate pipeline. Changing the architecture or activation frequently leaves the underlying argument unchanged. | Consolidate into parameterized results and architecture-specific instances. |
| `A11–A15` | Soft-capping, ALiBi, KV-cache compression, sliding windows and FLOP ratios repeatedly receive credit toward multiple architectural capabilities. | Separate architectural identities, computational accounting and trainability results. |
| `O11–O23` | Repeated trust-region, clipping, contraction, bias-correction and absorbing-ball arguments. | Extract reusable optimizer inequalities. Require subsequent applications to establish genuinely coupled dynamics. |
| `M15–M23` | Roofline models, communication accounting, Amdahl/Gustafson laws and quantization formulas have drifted away from effective learning theory. | Move systems-performance results into a separate supporting library. |
| `E12–E20` | Successive extensions of mirror-descent obstructions and spectral softening exhibit declining marginal returns. | Maintain the existing seal on `E`. |
| `A49–A57`, `D49–D57`, `M51–M56`, `O51–O56` | A second form of boilerplate has emerged through repeated packaging of several unrelated classical results into milestone modules. | Introduce a downstream-use requirement before opening additional frontiers. |

The latest pattern is arguably more dangerous than the earlier wrapper pipeline. It produces genuinely difficult mathematics while allowing the central research question to remain untouched.

`D57`, for example, simultaneously addresses pendulum convergence, Gaussian semigroups, queueing networks, celestial mechanics and traffic congestion. The common denominator is the pillar name.

Neither a shared namespace nor an import establishes theoretical unity.

### 1.2 The `SOLID` classification is systematically inflated

Under the repository's own definition, I would withdraw unconditional `SOLID` status from the following capabilities.

| Capability | Revised status | Reason |
|---|---|---|
| `A-3` Deep residual propagation | 🟡 Prototype | Deterministic propagation envelopes do not establish that a trained residual stack preserves signal and gradient conditioning. |
| `A-4` Nonlinear feature specialization | 🟡 Prototype | Activation identities and symmetric bifurcations leave generic multi-neuron specialization unresolved. |
| `A-5` Attention, MoE and SSM | 🟡 Prototype | Architectural equivalence and FLOP identities establish little about learned routing or selective memory. |
| `O-2` Edge of stability | 🟡 Prototype | Scalar spectral thresholds and low-dimensional self-stabilization leave rotating eigenspaces and state-dependent curvature unresolved. |
| `O-3` Adaptive preconditioning | 🟡 Prototype | Arbitrarily many diagonal or independent blocks preserve the central simplification. Noncommuting curvature and adaptive state are missing. |
| `O-4` Mini-batch stochasticity | 🟡 Prototype | Variance scaling and quadratic critical-batch formulas omit trajectory-dependent sampling and covariance transport. |
| `O-5` AdamW and normalization | 🟡 Prototype | Exact scale invariance at \(\varepsilon=0\) and prescribed leakage regimes leave the actual evolution of the leakage uncontrolled. |
| `D-1` Lazy–rich transition | 🟡 Prototype | Independent modes and explicitly solvable escape trajectories do not establish a generic nonlinear transition. |
| `D-4` Generalization | 🟡 Prototype | Linear interpolation, model soups and Gibbs identities do not yield the population risk of an adaptively trained nonlinear model. |
| `D-5` Grokking | 🟡 Prototype | A prolonged optimization plateau or movement along a zero-loss manifold does not imply delayed improvement in test accuracy. |
| `M-1` Width/depth scaling | 🟡 Prototype | Dimensionally consistent update rules leave feature evolution and prediction limits unproved. |
| `M-2` Nonlinear Gram closure | 🟡 Prototype | An exact residual identity establishes the obstruction. Closure requires controlling or eliminating that residual. |
| `M-4` Neural scaling laws | 🟡 Prototype | Prescribing power-law spectra or separable loss curves imports much of the observed scaling behavior. |
| `M-5` In-context learning | 🟡 Prototype | Constructing a circuit that implements an algorithm leaves open whether training discovers it. |

I would retain **narrowly scoped** mature status for component-level softmax geometry, positional symmetries, selected norm dualities, conditional PL convergence and abstract coercive fast–slow estimates.

The distinction matters. A general theorem conditional on a PL inequality can be mature analysis while the corresponding neural-network convergence capability remains open.

### 1.3 Exact signature audit — `D57`

**`barbalat_lasalle_chetaev_and_damped_pendulum`**

- The LaSalle component assumes that the entire forward trajectory remains in a compact set and that its Lyapunov value is antitone. For neural-network applications, establishing these two properties can constitute most of the research problem.
- The semiflow composition hypothesis is imposed along the designated initial orbit. The conclusion is correspondingly orbit-specific.
- The Chetaev component assumes compactness of a positive-radius closed ball in a real normed space. This effectively restricts the theorem to finite-dimensional spaces despite its abstract type signature.
- The Chetaev conclusion establishes escape for a supplied positive-energy initial condition. A complete equilibrium-instability theorem additionally needs such initial conditions arbitrarily close to the equilibrium.
- The pendulum component assumes a globally defined solution. Its conclusion allows convergence to any \(k\pi\), including inverted equilibria.

**Assessment:** Useful conditional dynamical analysis. Limited direct progress toward global neural-training dynamics.

**`ou_fokker_planck_hermite_and_mehler`**

The strongest spectral-decay statement has a decisive restriction:

\[
f=\sum_{k=0}^{N}c_kH_k,\qquad c_0=0.
\]

Only for this finite expansion does the signature establish

\[
\|P_tf\|_{L^2(\gamma)}^2
\le e^{-2t}\|f\|_{L^2(\gamma)}^2.
\]

For general measurable square-integrable \(f\), the exported conclusion is merely

\[
\|P_tf\|_{L^2(\gamma)}^2\le \|f\|_{L^2(\gamma)}^2.
\]

The extension to all centered \(L^2(\gamma)\) functions requires an additional density or equivalent spectral argument.

Moreover, the entire OU construction is one-dimensional, Gaussian, stationary and reversible. It leaves multiplicative gradient noise, changing Hessians and finite-step optimizer bias untouched.

**Assessment:** A legitimate classical analysis module with an incomplete spectral-gap interface for its intended ML applications.

**`birth_death_jackson_and_ehrenfest`**

Three distinctions should be explicit in the digest.

- The gambler's-ruin expressions satisfy deterministic difference equations. The signature does not identify them with hitting probabilities and expected stopping times of a constructed stochastic process.
- Jackson-network traffic equations and stability are supplied. Strict row substochasticity is additionally required for the displayed traffic-vector uniqueness result, excluding some perfectly valid transient routing matrices.
- The Ehrenfest Poincaré inequality establishes the spectral-gap constant \(2/N\). The ordinary Ehrenfest chain is periodic, so this alone cannot imply convergence in total variation from a point mass.

**Assessment:** The distinction between stationary identities and stochastic convergence is being blurred.

**`euler_lagrange_noether_kepler_and_roughgarden_tardos`**

The Noether component essentially receives

\[
\dot L_{v_i}=L_{q_i},
\qquad
\sum_i(L_{q_i}\xi_i+L_{v_i}\dot\xi_i)=\dot K
\]

and derives

\[
\frac{d}{dt}\left(\sum_iL_{v_i}\xi_i-K\right)=0.
\]

The substantive symmetry-to-infinitesimal-invariance argument is already encoded in the second premise. The remaining implication is a product-rule calculation.

Similarly, the general Roughgarden–Tardos component assumes the relevant variational inequality for the supplied pair of flows. It establishes the smoothness bound without deriving general network equilibrium conditions.

**Assessment:** This is the clearest sampled example of an exported theorem combining substantive mathematics, elementary consequences and unrelated witnesses.

### 1.4 Exact signature audit — `A57`

**`ssm_tustin_jury_lyapunov_and_hankel`**

The principal stability-dependent result assumes

\[
\exists M,\rho,\quad 0\le\rho<1,\qquad
|(A^t)_{ij}|\le M\rho^t
\]

for every entry and every time.

For a fixed finite-dimensional matrix, this is essentially the exponential stability property needed to establish convergence of the Gramian series. The assumption is mathematically natural. Its limitation is that stability has already been supplied, with no useful uniform control over the transient prefactor.

More importantly, modern selective SSMs introduce input-dependent parameters. Their central difficulty is controlling products of changing transition matrices. [arxiv.org](https://arxiv.org/abs/2312.00752?utm_source=chatgpt.com)

Consider

\[
A_1=\begin{pmatrix}0&2\\0&0\end{pmatrix},
\qquad
A_2=\begin{pmatrix}0&0\\2&0\end{pmatrix}.
\]

Both matrices are nilpotent. Yet

\[
A_2A_1=\operatorname{diag}(0,4).
\]

Alternating them produces exponential growth. The exported LTI result cannot address this failure mode.

The final balanced-truncation component is explicitly scalar. It bounds an absolute impulse-response sum by \(2\sigma_H\). General multidimensional model reduction with discarded Hankel singular values remains uncovered.

**`lovasz_theta_shannon_capacity_and_c5`**

The general statements concern feasible orthogonal representations and the existence of representations induced by colorings. The advertised sandwich needs careful quantifier placement.

What follows is

\[
\alpha(G)\le
\inf_{(u,c)\text{ feasible}}\vartheta(u,c)
\le\overline{\chi}(G).
\]

An arbitrary feasible representation need not satisfy the upper bound.

The exact \(C_5\) capacity statement is mathematically substantial. Its relevance to the neural architecture pillar remains unspecified.

**`omp_erc_coherence_and_khatri_rao`**

The OMP result assumes that the current nonzero residual belongs to the true support span, together with Gram invertibility and the exact recovery condition.

The conclusion establishes strict preference for an in-support atom. Full iterative recovery additionally requires preservation of the residual invariant, exclusion of previously selected atoms, termination and correct treatment of ties.

The rank-two tensor uniqueness component assumes linear independence for all six factor families, including the competing decomposition. Some of these assumptions should be derivable from the mode ranks of the original tensor. Exporting that derivation would improve the identifiability theorem.

**`wht_cooley_tukey_butterfly_and_a57_witness`**

The correctness and cost statements are logically separate.

In particular,

```lean
2 * fftOps k = k * 2 ^ k
```

does not by itself establish that evaluating `fftRadix2` incurs that cost. The connection requires a verified execution-cost model that accounts for shared intermediate computations.

**Overall sampled-module verdict:** The eight theorem declarations are poor units of mathematical organization. Large conjunctions conceal the distinction between reusable primitives, conditional implications, numerical witnesses and completed research theorems.

## 2. ⚖️ First-Principles Critique of Core Assumptions & Architecture

### 2.1 The original geometry contains a real organizing principle, but the framework overstates its conclusions

The most promising object in the repository is the pair

\[
(S_\theta^+,S_\theta^-).
\]

With \(J=D\Phi\), \(K=JJ^\top\) and \(v\in\ker J\), the identity

\[
DK_\theta[v](a,b)
=2\langle S_\theta^+(a,b),v\rangle
\]

gives a precise measure of how functionally invisible parameter motion changes subsequent learning geometry.

Similarly,

\[
P_V[X_u,X_v]=-2S_\theta^-(u,v)
\]

identifies a mechanism generating such motion.

Their interaction is a plausible foundation for studying training-order dependence and implicit bias.

However, three logical qualifications are essential.

**First, local differential closure requires a regularity domain.** Vanishing vertical derivatives gives constancy along connected regular fiber components. Global factorization through \(\Phi\) requires additional connectivity or compatibility assumptions.

**Second, the initialization can carry indispensable state.** For the scalar factorization \(f=ab\),

\[
K=a^2+b^2
=\sqrt{(a^2-b^2)^2+4f^2}.
\]

The output alone does not determine the kernel. The output together with the conserved imbalance does.

Consequently, failure of output-only closure need not imply failure of useful low-dimensional closure.

This distinction is particularly important given existing work on commuting parameterizations, conservation laws and initialization-dependent intrinsic training dynamics. These results substantially overlap the repository's foundational territory. Any novelty claim must explicitly distinguish the new invariant or implication from those results. [papers.neurips.cc](https://papers.neurips.cc/paper_files/paper/2022/hash/dfa1106ea7065899b13f2be9da04efb4-Abstract-Conference.html?utm_source=chatgpt.com)

**Third, vertical holonomy and total kernel drift are different observables.** This is the most important mathematical qualification missing from the framework summary.

For the bracket convention \([X,Y]=DY\,X-DX\,Y\),

\[
\begin{aligned}
DK_\theta[[X_u,X_v]](a,b)
={}&-4\langle S^+(a,b),S^-(u,v)\rangle\\
&+DK_\theta[P_H[X_u,X_v]](a,b).
\end{aligned}
\]

The second term generally survives.

A concrete nonlinear counterexample is

\[
\Phi(a,u,v)=
\big(a\tanh u,\ a\tanh(u+v)\big)
\]

at

\[
\theta_0=(1,0,\operatorname{arctanh}(1/2)).
\]

Here

\[
J=
\begin{pmatrix}
0&1&0\\
1/2&3/4&3/4
\end{pmatrix},
\qquad
V=\operatorname{span}\{(1,0,-2/3)\}.
\]

Take the observable \(q=K_{11}\). For the two coordinate gradient fields, direct calculation gives

\[
Dq[X_1,X_2]=0,
\qquad
Dq[P_V[X_1,X_2]]=\frac9{13}.
\]

More strikingly, for negative squared-loss gradient fields with targets \(1\) and \(3/2\), respectively, the corresponding coefficients become

\[
\boxed{
Dq[F_1,F_2]=-\frac34,\qquad
Dq[P_V[F_1,F_2]]=\frac9{13}.
}
\]

The signs disagree.

Thus, the geometric coupling can predict the wrong direction for the observed kernel change if the horizontal contribution is discarded. This challenges the unrestricted interpretation of Claim 2 in `FRAMEWORK.md`. The exact scope of `C05` should be preserved if it already specifies an appropriate projection or output-closing construction.

### 2.2 Smooth, regular fibers exclude several central learning phenomena

The framework begins at regular points of a smooth realization map. Several important neural events occur precisely where this description becomes fragile:

- ReLU activation-pattern changes.
- Rank emergence and collapse.
- Neuron duplication and symmetry breaking.
- MoE routing boundaries.
- Singular attention or representation configurations.

The codimension and orientation of \(\ker D\Phi\) can change. A smooth projector onto that space may cease to exist.

A theory of feature formation that assumes a uniformly regular stratum throughout training can exclude the phenomenon it intends to explain.

### 2.3 The optimizer framework loses essential state

For an SPD preconditioner \(P_t\),

\[
\dot\theta=-P_tJ^\top\nabla_f\mathcal L,
\]

the instantaneous output operator becomes

\[
K_t^{P}=JP_tJ^\top.
\]

The associated horizontal space depends on the metric. Momentum introduces historical state, while Adam introduces additional coordinate-dependent second moments.

Two runs can have identical \(\theta\), \(\Phi\), \(J\), \(K\), \(S^+\) and \(S^-\), yet produce different subsequent updates because their optimizer buffers differ.

This is a structural obstacle to applying the Euclidean core directly to `O`.

The same issue applies to stochasticity. A scalar noise magnitude \(\sigma^2/B\) cannot encode how the covariance is oriented relative to the Hessian, the vertical space and the representation Jacobian.

### 2.4 The macro layer frequently assumes what it intends to explain

`M02` deserves particular scrutiny.

Under the conventional two-layer linear definitions,

\[
M_1=W_1^\top W_1,\qquad
\mathrm{AGOP}=W_1^\top W_2^\top W_2W_1,
\]

the exact identity is

\[
M_1^2-\mathrm{AGOP}=W_1^\top C W_1.
\]

Therefore, the advertised equivalence with \(C=0\) requires an injectivity condition on this compression.

For example, take

\[
W_1=\operatorname{diag}(1,0),\qquad W_2=I_2.
\]

Then \(M_1^2=\mathrm{AGOP}\), while \(C=\operatorname{diag}(0,-1)\ne0\).

If the original theorem includes full row rank or an equivalent restriction, that assumption must appear prominently in the capability description.

Similar problems arise elsewhere:

- `M07` assumes a coercive restoring field. Deriving coercivity from a network is the difficult application.
- `M04` derives scaling behavior from prescribed spectral regularity. Explaining the emergence of that regularity remains open.
- `M11` establishes operator and parameterization relations. These alone cannot establish that a finite trained network follows a particular feature-learning limit.

### 2.5 Novelty and unity need a different evaluation standard

The existing literature already establishes meaningful results concerning neural conservation laws, initialization-dependent intrinsic dynamics, label-noise-induced manifold drift and Lie-bracket predictions of training order. [proceedings.mlr.press](https://proceedings.mlr.press/v267/marcotte25a.html?utm_source=chatgpt.com)

The repository's strongest prospective contribution is a **quantitative relationship between these mechanisms**, with explicit finite-dimensional error bounds and observable learning consequences.

The current catalog offers little evidence of such a relationship.

## 3. 🧭 Top 3 High-Leverage Blind Spots

### 1. A quantitative theory connecting parameter geometry to observable training outcomes

**Missing connection:** `C04–C05 × E02 × A × D`.

The framework identifies infinitesimal geometric quantities but lacks a general result converting them into finite-step differences in predictions, kernels or held-out risk.

The needed primitive must distinguish:

- Changes caused by different output trajectories.
- Changes caused by motion within a common output fiber.
- Higher-order discretization errors.
- Accumulation and cancellation across many training examples.

This would directly support research on curriculum ordering, continual learning, gradient interference, catastrophic forgetting and optimizer-dependent feature learning.

**Highest priority.** This is where the repository has its strongest opportunity for an identifiable original contribution.

### 2. Stochastic, stateful, nonlinear training dynamics over meaningful time horizons

**Missing connection:** `O01 × O39 × M07 × M48 × C05`.

The repository has separate components for covariance analysis, deterministic contraction, martingale concentration and manifold geometry.

What remains missing is their simultaneous use in an actual training process, for example

\[
(\theta_t,m_t,v_t)
\longmapsto
(\theta_{t+1},m_{t+1},v_{t+1})
\]

with parameter-dependent stochastic gradients.

The essential technical requirements are control of the entire trajectory, derivation of the effective drift and a quantitative approximation error over the relevant timescale.

This primitive would support rigorous counterparts to work on SGD implicit regularization, momentum, adaptive optimization, sharpness selection and late-stage training.

### 3. End-to-end nonlinear feature learning with a genuine statistical separation

**Missing connection:** `A02/A07 × D38/D42 × M44/M45/M53 × A51`.

The library needs a benchmark in which all of the following arise in the same theorem:

1. Random initialization independent of the target.
2. A finite random training sample.
3. Actual iterative parameter updates.
4. Emergence of a useful representation.
5. A population-risk guarantee.
6. A lower bound for an appropriate frozen-feature comparator.

The comparator is essential. Merely obtaining small test error does not establish that feature learning was responsible.

Existing work on XOR already demonstrates that rigorous near-linear sample complexity and nonlinear training analyses are possible. Consequently, another explicitly constructed XOR circuit would have little research value. [proceedings.iclr.cc](https://proceedings.iclr.cc/paper_files/paper/2024/hash/e6d37cc5723e810b793c834bcb6647cf-Abstract-Conference.html?utm_source=chatgpt.com)

The relevant frontier is a quantitative separation under a specified training algorithm with finite-sample reuse.

## 4. 📋 Actionable Handoff Block (Ready to Paste Back into the Research System)

### Immediate research-policy changes

- **PAUSE** new encyclopedic Tier-21+ quartets until an existing cross-pillar research problem is completed.
- **CONSOLIDATE** the 43 identified wrapper candidates into generic results and independently useful instances.
- **KEEP SEALED** the pure linear geometry pillar `E`.
- **REFACTOR** `A57` and `D57` into individually named mathematical primitives. Move numerical witnesses into separate examples or regression tests.
- **SEPARATE** verified classical mathematics, verified ML mechanisms and original research contributions in the maturity tracker.
- **REMOVE** file-count milestones and balanced rotation as primary research objectives.
- **REQUIRE** every proposed `SOLID` upgrade to identify where its principal behavioral assumptions are discharged for a concrete network and optimizer.
- **REQUIRE** each new research module to expose a reusable theorem with a downstream consumer and an explicit failure witness.

The following three conjectures form a coordinated research agenda. Their precise quantitative statements are proposed targets, with originality relative to the full literature still requiring verification.

### CONJECTURE 1 — `A58`: Training-order variance from vertical holonomy

**Target pillar:** `A`  
**Dependencies:** `C04`, `C05`, `E02`, `M48`  
**Priority:** P0

**Mathematical claim**

Let \(\Phi:\mathbb R^p\to\mathbb R^m\) be \(C^4\) and have constant rank near \(\theta_0\). Let \(\Pi\) be the local Euclidean nearest-point projection onto

\[
\mathcal F_0=\{\theta:\Phi(\theta)=\Phi(\theta_0)\}.
\]

For \(N\) smooth example losses, define

\[
F_i(\theta)=-J_\theta^\top\nabla\ell_i(\Phi(\theta)),
\qquad
u_i=-\nabla\ell_i(\Phi(\theta_0)).
\]

Given a uniformly random permutation \(\pi\), let \(\theta_\pi\) denote the result of applying the Euler updates \(\theta\leftarrow\theta+\eta F_i(\theta)\) in order \(\pi\), starting at \(\theta_0\). Let \(\pi^R\) be its reversal.

For a fixed kernel observable \(q(\theta)=K_\theta(a,b)\), define

\[
\Delta_\pi=q(\Pi\theta_\pi)-q(\Pi\theta_{\pi^R}),
\]

and the antisymmetric coefficients

\[
b_{ij}=-4\langle S^+(a,b),S^-(u_i,u_j)\rangle.
\]

Assume the \(C^2\) norms of all \(F_i\) and \(q\circ\Pi\) are bounded by \(L\) on a common radius-\(r\) neighborhood.

With \(\eta=h/N\), prove that there exist \(h_0,C>0\), depending only on \(L,r\), such that for \(0<h<h_0\),

\[
\boxed{
\left|
\mathbb E_\pi\Delta_\pi^2
-\frac{h^4}{3N^4}
\left[
\sum_{i<j}b_{ij}^2+
\sum_i\left(\sum_j b_{ij}\right)^2
\right]
\right|
\le C\frac{h^5}{N}.
}
\]

**Why this matters**

The theorem would turn the original holonomy tensor into a quantitative predictor of how much example ordering changes learning geometry after matching training outputs.

Recent work already connects Lie brackets to local transfer-order effects. The proposed advance is the projected observable, the exact permutation variance and the uniform finite-epoch remainder. [arxiv.org](https://arxiv.org/abs/2606.24993?utm_source=chatgpt.com)

**Subtlest hidden assumption**

The projection must exist with controlled derivatives on a common neighborhood. These constants can diverge near rank changes.

The permutation signs are also correlated. Treating them as independent incorrectly removes the squared row-sum term.

**Required witness**

Use the tanh network from Section 2.1 to establish that the projected and unprojected order effects can have opposite signs.

---

### CONJECTURE 2 — `O57`: Anisotropic label-noise drift with momentum and finite-step error

**Target pillar:** `O`  
**Dependencies:** `C05`, `O01`, `O39`, `M07`, `M48`  
**Priority:** P0

**Mathematical claim**

Let

\[
\mathcal L(\theta)=\frac12\|\Phi(\theta)-y\|^2,
\qquad
\Gamma=\Phi^{-1}(y),
\]

where \(\Phi:\mathbb R^p\to\mathbb R^m\) is \(C^5\).

Consider normalized momentum SGD

\[
\begin{aligned}
g_k&=J_k^\top\left(B_k(\Phi(\theta_k)-y)-\xi_k\right),\\
m_{k+1}&=\beta m_k+(1-\beta)g_k,\\
\theta_{k+1}&=\theta_k-\eta m_{k+1},
\end{aligned}
\]

with fixed \(0\le\beta<1\), \(m_0=0\) and \(\theta_0\in\Gamma\).

The pairs \((B_k,\xi_k)\) are bounded and i.i.d., with diagonal \(B_k\succeq0\) and

\[
\mathbb E B_k=I,\qquad
\mathbb E\xi_k=0,\qquad
\mathbb E[\xi_k\xi_k^\top]=\Sigma.
\]

For \(z\in\Gamma\), define \(K_z=J_zJ_z^\top\) and let \(Q_z\) solve

\[
K_zQ_z+Q_zK_z=\Sigma.
\]

Define the effective trajectory by

\[
\dot z=
-\sum_{i,j}(K_zQ_z)_{ij}S_z(e_i,e_j),
\qquad z(0)=\theta_0.
\]

Assume that on a fixed neighborhood of \(z([0,T])\), derivatives through order five are bounded and

\[
\lambda_{\min}(K_z)\ge\kappa>0.
\]

Prove that for sufficiently small \(\eta\),

\[
\boxed{
\Pr\left(
\max_{0\le k\le\lfloor T/\eta^2\rfloor}
\|\theta_k-z(k\eta^2)\|
>C_T\sqrt{\eta\log(1/\eta)}
\right)\le\eta.
}
\]

The effective drift must admit the decomposition

\[
\dot z=
-\frac12\sum_{ij}\Sigma_{ij}S_z^+(e_i,e_j)
-\frac12\sum_{ij}[K_z,Q_z]_{ij}S_z^-(e_i,e_j).
\]

In particular, isotropic covariance \(\Sigma=\sigma^2I\) should recover

\[
\dot z=-\frac{\sigma^2}{4}P_V\nabla\operatorname{tr}K_z.
\]

**Why this matters**

Research on post-interpolation SGD already identifies projected sharpness drift, and small-learning-rate momentum has corresponding limiting-dynamics results. [arxiv.org](https://arxiv.org/abs/2110.06914?utm_source=chatgpt.com)

The proposed contribution is a finite-step, high-probability trajectory estimate together with a geometric decomposition identifying when anisotropic noise activates the skew coupling.

This directly connects the repository's original `S⁻` tensor with an observable stochastic training mechanism.

**Subtlest hidden assumption**

The normal restoring gap must remain controlled throughout the relevant neighborhood. Assuming that the SGD trajectory stays inside that neighborhood would remove a substantial part of the theorem.

The proof must establish confinement probabilistically. It must also keep \(\beta\) fixed as \(\eta\to0\), unless a separate momentum-timescale argument is supplied.

**Required witness**

Construct a nonlinear two-output network with \([K,Q]\ne0\) and a nonzero skew contribution. Establish explicitly that replacing anisotropic noise by equal-trace isotropic noise changes the predicted vertical drift.

---

### CONJECTURE 3 — `D58`: Finite-sample nonlinear XOR learning beyond the initial tangent space

**Target pillar:** `D`  
**Dependencies:** `A07`, `A51`, `D38`, `D42`, `M48`, `M53`  
**Priority:** P1

**Mathematical claim**

Let \(x\) be uniform on \(\{-1,1\}^d\), with target

\[
y=x_px_q,\qquad p\ne q.
\]

Consider the smooth two-layer gated network

\[
f_\theta(x)=\frac1m\sum_{r=1}^m
a_r\sigma(w_r^\top x),
\qquad
\sigma(z)=z\tanh z=\operatorname{SiLU}(2z)-z.
\]

Initialize independently

\[
a_r^{(0)}\sim\operatorname{Unif}\{-1,1\},
\qquad
w_{rj}^{(0)}\sim\operatorname{Unif}\{-1/d,1/d\}.
\]

Set

\[
m=\lceil8\log d\rceil,\qquad
n=\lceil d\log^2d\rceil,\qquad
T=\lceil12\log d\rceil.
\]

Draw one training dataset \(S\) of \(n\) independent examples and reuse it throughout full-batch gradient descent on both layers:

\[
\widehat L_S(\theta)=
\frac1{2n}\sum_{i=1}^n(f_\theta(x_i)-y_i)^2,
\]

\[
\theta_{t+1}=\theta_t-\frac m{10}\nabla\widehat L_S(\theta_t).
\]

Define population risk and the initial affine tangent class by

\[
R(f)=\mathbb E_x[(f(x)-y)^2],
\]

\[
\mathcal T_0=
\left\{
f_{\theta_0}+
\langle\nabla_\theta f_{\theta_0},v\rangle:
v\in\mathbb R^{m(d+1)}
\right\}.
\]

Prove that for every sufficiently large \(d\), with probability at least \(1-d^{-1/4}\) over initialization and training data,

\[
\boxed{
R(f_{\theta_T})\le\frac1{\log d}
\quad\land\quad
\inf_{g\in\mathcal T_0}R(g)
\ge1-\frac1{\log d}.
}
\]

**Why this matters**

This would establish a direct statistical advantage for learned nonlinear features over the entire initial tangent class, even allowing the comparator to choose arbitrary coefficients.

The lower-bound direction has a clear starting point. Coordinate-exchangeable initialization and Walsh orthogonality imply

\[
\mathbb E\|P_{\operatorname{span}(\mathcal T_0)}
(x_px_q)\|_2^2
\le
\frac{1+m(d+1)}{\binom d2}.
\]

The genuinely difficult direction is proving that training learns the target using the reused sample.

Related XOR results already establish strong guarantees for ReLU and quadratic networks. The proposed distinction is the smooth gated activation, simultaneous training, fixed-sample reuse and population-risk separation from the initial tangent class. [proceedings.iclr.cc](https://proceedings.iclr.cc/paper_files/paper/2024/hash/e6d37cc5723e810b793c834bcb6647cf-Abstract-Conference.html?utm_source=chatgpt.com)

**Subtlest hidden assumption**

After the first update, the weights are statistically dependent on every training example. Applying fresh-sample concentration independently at each iteration would invalidate the argument.

A successful proof needs a uniform concentration argument, leave-one-out analysis or another mechanism controlling adaptive sample reuse.

**Preliminary numerical sanity check**

I tested the specified training schedule with ten independent runs per dimension and 8,192 fresh evaluation examples per run.

| Dimension | Median held-out MSE | Worst observed MSE |
|---:|---:|---:|
| 64 | 0.00442 | 0.00649 |
| 128 | 0.00147 | 0.00224 |
| 256 | 0.00065 | 0.00093 |

These experiments support investigating the proposed constants. They establish neither the asymptotic probability guarantee nor the tangent-space lower bound.

---

**Final research recommendation:** Freeze horizontal expansion. Complete these three conjectures before opening another mathematical territory.

Their successful resolution would give the repository a defensible research identity connecting **architecture-dependent geometry, stochastic optimizer dynamics and statistically demonstrable feature learning**. That would constitute substantially greater progress toward a unified theory of deep learning than another hundred disconnected classical formalizations.
