# External Review — theory-lean-lab

- **Submitted**: 2026-12-30 16:58:26 (America/Los_Angeles)
- **Target**: `main @ 189a503`
- **Scope**: `system`
- **Model**: ChatGPT
- **Reviewer**: Anonymous

---

## 1. 🔴 Red-Flag Audit (Boilerplate, Trivial Wrappers & Over-Strong Assumptions)

**Referee verdict: Major revision. The repository contains several coherent mathematical research programs, but it does not yet constitute a unified theory of deep learning. The principal defect is now theorem-to-claim fidelity rather than lack of mathematical machinery.**

I examined the supplied framework, capability matrix, all six supplied theorem-signature sets, the corresponding source files pinned to commit `189a503`, selected upstream foundational modules, the revised conjecture queue, and Toner v1. My project-wide assessment is a semantic and architectural audit, not an assertion that I independently inspected every declaration in all 293 files.

The most concerning finding is that **none of the three previous P0 replacement conjectures has been formalized in full as originally specified**, despite the revised P01 report declaring all three closed. The repository's own conjecture queue partially acknowledges the missing pieces, but substantially understates their mathematical significance. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/topics/01_nn_subriemannian/CONJECTURES.md))

### 1.1 Executive maturity assessment

| Research program | Mathematical substance | Fidelity to advertised claims | Referee decision |
|---|---|---|---|
| `C01–C06 × E06` | High within regular differential geometry | Mostly accurate, with important locality qualifications | Retain as theoretical backbone |
| `E01–E25` | Substantial but increasingly specialized | Limited transfer beyond matrix factorization | Keep sealed |
| `A35 × O37` | High research potential | Concrete witnesses do not yet establish generalization consequences | Prioritize |
| `D35 × D36` | Genuine trajectory theorems | Restricted data and architectural constructions | Retain as controlled separations |
| `M29–M36` | Uneven but increasingly substantive | Several behavioral claims rely on engineered regimes | Selectively deepen |
| `O38–O44` | Substantive optimizer dynamics | Frequently restricted to deterministic quadratics and conservative step sizes | Retain with narrower labels |
| `O45` | Reusable spectral mathematics | Mostly repaired; several advertised corollaries remain unexported | Retain and refactor |
| `M37` | Good projector calculus; incomplete statistical theory | Major mismatch | Reopen |
| `D43` | Strong moving-metric upper bound | Matching operator lower bound not actually exported | Reopen lower-bound component |
| `O46` | Strong Lyapunov estimate and conditional vector convergence | Major mismatch | Reopen classification and matrix convergence |
| `A43` | Useful attention perturbation estimates | Claimed PL theorem uses a gradient proxy | Reopen PL component |
| `M36` | Useful piecewise dynamics and coercivity | Mixed-pattern nonlinear closure remains unresolved | Retain as prototype |
| `PAPERS_ATLAS` | Potentially useful research-selection mechanism | Evidence tags still conflate surrogate results with paper instances | Redesign admission gate |

---

### 1.2 `M37`: the Gaussian risk theorem has not been formalized

**Severity: Critical.**

The mathematical content of `M37WidePolarRiskAndBatchNoGo.lean` separates cleanly into two disconnected blocks:

1. Deterministic differential identities for orthogonal projectors.
2. Optimization of an abstract scalar functional involving arbitrary functions \(f,g:\mathbb R\to\mathbb R\).

The missing bridge between those blocks is precisely the statistical theorem advertised by B05.

The actual definition is

\[
\operatorname{oneStepRisk}(a)
=
\frac{mn}{2}
-h(1+\tau^2/B)^{-1/2}f(a)
+\frac{h^2}{2}g(a).
\]

Here `mn` is an arbitrary real number, not even a product of matrix dimensions. The definition contains no Gaussian random variable, expectation, polar operator, regression model, or covariance matrix. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/M37WidePolarRiskAndBatchNoGo.lean))

| Theorem | Actual content | Missing mathematical obligation |
|---|---|---|
| `rowspace_projector_hasDerivAt` | Differentiates a supplied inverse-based projector | Assumes the inverse family is differentiable and exists everywhere |
| `wide_projector_curvature_cost_hasDerivAt` | Correct pointwise derivative and conditional strict negativity | No Gaussian full-rank or eigenspace-mixing theorem |
| `tall_square_risk_minimizer_eq_b` | Constant \(g\) and assumed strict maximization of \(f\) imply scalar risk minimization | The difficult strict-maximization property is assumed |
| `wide_risk_minimizer_strictly_gt_b` | Negative derivative excludes \([0,b]\) under supplied functional inequalities | No matrix dimensions, Gaussian law, expectation, or minimizer-existence theorem |
| `fixed_step_batch_comparative_statics` | Revealed-preference inequalities for two scalar optimization problems | Parameter ordering requires additional monotonicity |
| `lr_optimized_batch_size_nogo` | Completing the square in \(h\) | No derivation of the assumed batch-factor separability |
| `m37_wide_polar_risk_witness` | Evaluates a finite sum at a supplied projector | Does not instantiate the complete risk theorem |

The projector identity is mathematically correct:

\[
g'(a)=-
\sum_{i,j}
(c_i^{1-2b}-c_j^{1-2b})
(\log c_i-\log c_j)
(\Pi_a)_{ij}^2.
\]

But the atlas's unconditional strict inequality for wide matrices is false.

Take

\[
m=1,\quad n=2,\quad
C=\operatorname{diag}(4,1),\quad N=(1,0).
\]

Then

\[
\Pi_a=\operatorname{diag}(1,0)
\]

for every \(a\), hence \(g'(a)=0\).

Width alone does not imply strict negativity. The actual Lean theorem correctly requires coupling between distinct eigenspaces. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/M37WidePolarRiskAndBatchNoGo.lean))

There is also a documentation inconsistency: the source header advertises the witness derivative as \(-3\log(4)/2\), whereas the actual theorem correctly establishes \(-24\log(4)/25\). ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/M37WidePolarRiskAndBatchNoGo.lean))

#### The missing Gaussian bridge is tractable—but not cosmetic

For the originally proposed model, let \(X,Z\) be independent standard Gaussian matrices and put

\[
N=\frac{X+\tau Z/\sqrt B}{\sqrt{1+\tau^2/B}},
\qquad
P_a=\operatorname{polar}(NC^{1/2-a}).
\]

The required concrete functions are

\[
f(a)=\mathbb E\langle NC^{1/2-b},P_a\rangle_F,
\]

\[
g(a)=\mathbb E\operatorname{tr}(C^{1-2b}P_a^\top P_a).
\]

To claim B05, establish at least:

- Gaussian conditioning:
  \[
  \mathbb E[X\mid N]=(1+\tau^2/B)^{-1/2}N.
  \]
- Almost-sure full rectangular rank.
- Almost-sure mixing of distinct \(C\)-eigenspaces in the wide case.
- Strictness of the matched alignment optimum in the tall case.
- Continuity, differentiability where needed, and existence of minimizers on \([0,1]\).
- Identification of expected post-step loss with `oneStepRisk`.

There is a useful simplification that the current implementation misses. O45's Kantorovich bound directly gives

\[
0\le f(b)-f(a)
\le
\left[
1-\operatorname{sech}\left(
\frac{|a-b|\log\kappa(C)}2
\right)
\right]f(b).
\]

The right-hand side is \(O((a-b)^2)\).

Therefore, \(f'(b)=0\) follows **without differentiating the polar factor under the expectation**. This avoids a potentially serious small-singular-value integrability problem.

Likewise, the pointwise projector derivative is uniformly bounded by

\[
m\,\operatorname{osc}(c^{1-2b})
\,\operatorname{osc}(\log c),
\]

because \(\sum_{ij}(\Pi_a)_{ij}^2=m\) in the full-row-rank regime. This supplies a straightforward dominated-convergence route for \(g'(a)\).

Finally, the comparative-statics theorem does not need strict antitonicity of \(f\) once strict antitonicity of \(g\) is available. Its conclusion \(g(a_1)\le g(a_2)\) already yields \(a_2\le a_1\).

**Decision:** B05 must be `PARTIAL`. The projector calculus is verified; the Gaussian optimizer theorem is not.

---

### 1.3 `D43`: the upper bound is substantive; the lower bound is currently a scalar certificate

**Severity: High.**

`moving_shaped_wd_upper_bound` is the strongest promoted P01 theorem in terms of genuinely noncommuting dynamics.

It establishes a dimension-free terminal operator bound for

\[
F_{t+1}=F_t(I-A_t)-O_tA_t^{1/2}
\]

under one-sided relative metric variation, bounded forcing, and zero initialization.

Unlike many preceding envelope results, it does not require simultaneous diagonalization across time.

However, `moving_shaped_wd_lower_bound` concludes only

\[
c^2\Gamma\log(1+T/\Gamma)
\le\sum_{j<L}c_{\mathrm{mode},j}^2
\]

for explicitly defined real numbers and dyadic horizons.

There is **no matrix trajectory in its conclusion**. No `SPDContraction`, no \(F\), no \(O\), no `SpecLe`, no terminal operator norm, and no existence quantifier over admissible schedules. The Lean documentation claims that these objects have been constructed; the exported proposition does not say so. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/D43MovingShapedWDAmplification.lean))

This is not merely an aesthetic distinction. A lower bound for a formally defined supremum requires a feasible member of the class over which the supremum is taken.

#### Exact missing realization argument

The scalar certificate can be connected to the intended recurrence explicitly.

Set

\[
a_j=2^{-(j+1)},\qquad
A_t=
\begin{cases}
\Gamma^{-1}\operatorname{diag}(a_j),&t<T-1,\\
\operatorname{diag}(a_j),&t=T-1.
\end{cases}
\]

Take one output row and choose

\[
O_{T-1-k}=-e_j^\top
\]

for each backward index \(k\) in the block defining `c_mode j`, with zero terminal forcing.

Unrolling the recurrence gives exactly

\[
(F_TA_{T-1}^{1/2})_j
=
\sum_{k\in I_j}
\frac{a_j}{\sqrt\Gamma}
(1-a_j)(1-a_j/\Gamma)^{k-1}
=c_{\mathrm{mode},j}.
\]

Since this is a row matrix, its spectral norm equals its Euclidean norm.

Two additional obligations remain:

- **All horizons:** the theorem currently treats only \(T=\lceil\Gamma\rceil(2^L-1)+1\). Use a smaller admissible variation budget when \(T<\Gamma\), and pad the beginning with zero forcing to cover intermediate horizons.
- **Trace normalization:** the original conjecture imposed \(\operatorname{tr}(R_t^2)=n\). This is absent from the current formulation. It can be restored by augmenting the construction with unused coordinates carrying compensating eigenvalues.

There is also a small interface issue: `SPDContraction.As` is symmetric and squaring to \(A\), but need not be the principal positive square root. This does not invalidate the upper bound; it means the interface is more general than its documentation. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/D43MovingShapedWDAmplification.lean))

#### Novelty assessment

For fixed geometry, dualizing the forcing problem gives

\[
\sup_{\|v\|=1}
\sum_{k=0}^{T-1}
\|A(I-A)^kv\|.
\]

This is exactly a finite-horizon quadratic-GD path-length functional.

Gupta, Balakrishnan and Ramdas already establish sharp quadratic path-length dependence on dimension and condition number. The research contribution should therefore be positioned around **moving noncommuting geometry, one-sided variation, and finite-horizon amplification**, not discovery of logarithmic growth in the frozen case. ([jmlr.csail.mit.edu](https://jmlr.csail.mit.edu/papers/volume22/19-979/19-979.pdf?utm_source=openai#page=1))

**Decision:** mark the upper bound verified; mark the operator lower bound and normalized sharpness claim pending.

---

### 1.4 `O46`: the most serious advertised-theorem mismatch

**Severity: Critical.**

There are four separate issues.

#### (a) The Lyapunov potential is not convex

The module repeatedly describes

\[
V(Z)=
\frac12\|ZB^{1/2}\|_F^2
-c\|ZK^{1/2}\|_*,
\quad
B=2I-\Lambda,\quad c=\eta s,
\]

as a convex even Lyapunov potential.

It is even. It is coercive. It is **not convex**.

Already in one dimension,

\[
V(z)=\frac b2z^2-c\sqrt{k}|z|.
\]

For sufficiently small \(z\ne0\),

\[
V(z)=V(-z)<V(0),
\]

contradicting convexity.

The convex even function used to derive descent is instead

\[
g(Z)=\frac12\|Z\Lambda^{1/2}\|_F^2+
c\|ZK^{1/2}\|_*.
\]

The distinction is theoretically important: the nonconvexity of \(V\) is exactly what permits multiple stationary two-cycles.

#### (b) `wide_polar_two_cycle_classification_and_top_m_minimum` proves neither complete classification nor top-\(m\) minimization

The first conjunct is an algebraic rearrangement:

\[
Z(I-\Lambda)-cPK^{1/2}=-Z
\iff
ZB=cPK^{1/2}.
\]

It does not even require \(P\) to be a polar factor.

The second conjunct constructs cycles from supplied coordinate projectors and computes their energies.

It does **not** prove:

- Every cycle arises in that way.
- The requisite \(P_S\) exists.
- The supplied set has cardinality \(m\).
- A top-\(m\) set minimizes the energy over all admissible \(Z\).
- The minimizing subspace is unique.
- Nonprincipal cycles are saddles.

In particular, for \(|S|>m\), the projector hypothesis is impossible. The implication for such \(S\) is vacuous. No spectral-gap hypothesis occurs in this theorem either. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/O46WideAsymmetricPolarTwoCycle.lean))

The missing global minimization argument has a short exact starting point. Write

\[
D=K^{1/2},\qquad M=KB^{-1}.
\]

For any support polar factor \(P\) of \(ZD\),

\[
\boxed{
V(Z)=
\frac12\|ZB^{1/2}-cPD B^{-1/2}\|_F^2
-\frac{c^2}{2}\operatorname{tr}(MP^\top P).
}
\]

Since

\[
0\preceq P^\top P\preceq I,\qquad
\operatorname{tr}(P^\top P)\le m,
\]

the correct lower bound in the wide case is

\[
V(Z)\ge-\frac{c^2}{2}
\sum_{i=1}^{m}\mu_i^\downarrow,
\qquad
\mu_i=\frac{k_i}{2-\lambda_i}.
\]

The existing universal lower bound sums over **all \(n\)** modes and is consequently not sharp for \(m<n\).

At a stationary sign-reversing cycle, writing \(ZD=PS\), one obtains

\[
S=P^\top ZD=cP^\top P M.
\]

Symmetry of \(S\) forces \(P^\top P\) to commute with \(M\). The stationary equation also forces the rank of \(P\) to equal the rank of \(ZD\); consequently \(P^\top P\) is an orthogonal projector.

This is the missing classification mechanism.

Uniqueness must be stated as uniqueness of the **right principal subspace** under

\[
\mu_m^\downarrow>\mu_{m+1}^\downarrow,
\]

not uniqueness of the minimizing matrix. Left-orthogonal rotations generate an entire family of minimizers.

#### (c) The alleged saddle theorem is a scalar multiplier inequality

`wide_polar_1xn_saddle_and_local_contraction` contains no update map, derivative, fixed point, or neighborhood.

It proves two inequalities about explicit numbers. These become stability statements only after deriving the linearization of the sign-flipped update.

For the full matrix problem, this is particularly consequential because left-orthogonal symmetry introduces neutral directions.

#### (d) The global convergence theorem is conditional and one-dimensional in output

The actual theorem assumes

```lean
(hY0_ne : ∀ t : ℕ, Y t ⟨0, hn⟩ ≠ 0)
```

This is an assumption about the entire unknown trajectory, not merely about the initial condition. It is explicitly present in the pinned source. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/O46WideAsymmetricPolarTwoCycle.lean))

It cannot be replaced by \(Y_{0,0}\ne0\).

Consider

\[
\Lambda=\tfrac12 I,\qquad
K=\operatorname{diag}(2,1),\qquad
c=1,\qquad
Y_0=(\sqrt{15}/2,1).
\]

Then

\[
\|Y_0K\|=4
\]

and the first update gives

\[
Y_1=(0,1/4).
\]

The top mode has disappeared permanently. The subsequent scalar dynamics approach the nonprincipal alternating cycle.

Thus even a nonzero initial top component does not guarantee top-mode selection.

The signed update

\[
X_{t+1}
=
T(X_t)
=
X_t(I-B)+c\,\operatorname{polar}(X_tD)D,
\qquad X_t=(-1)^tZ_t,
\]

is gradient descent on \(V\) wherever the matrix has full row rank. On that locus, a plausible path to completing the original almost-everywhere theorem is:

1. Prove rank-loss preimages have measure zero using the Jacobian of \(T\) along rays.
2. Use sign-reversal convergence and \(P_tP_t^\top=I_m\) to establish eventual separation from rank deficiency.
3. Establish normal nondegeneracy of the stationary left-orthogonal orbits.
4. Prove convergence to an individual stationary point.
5. Apply a suitable center-stable avoidance argument to nonprincipal orbits.

The last step cannot simply invoke the standard smooth strict-saddle theorem globally: the polar map is nonsmooth at rank loss, and the update need not be everywhere locally invertible.

Related quadratic two-cycle selection is already established for SAM, while recent Muon work addresses constant-step nonconvergence. The potentially novel result is the **rectangular matrix principal-subspace selection law**, which is precisely the part not yet established. ([jmlr.org](https://www.jmlr.org/papers/v24/23-043.html?utm_source=openai))

**Decision:** retain universal sign-reversal convergence and conditional \(1\times n\) convergence. Withdraw the atlas's general top-\(m\) convergence claim immediately.

---

### 1.5 `O45`: genuine general mathematics mixed with overpromoted corollaries

The previous audit's principal algebraic objections have largely been repaired.

The following results merit retention:

- `asymmetric_polar_universal_descent`
- `asymmetric_polar_weighted_monotonicity`
- `asymmetric_polar_frob_monotone_iff`
- `asymmetric_polar_kantorovich_alignment`
- `deterministic_asymmetric_polar_conjugacy`
- Both symbolic balance-breaking counterexamples.

Nevertheless, five qualifications remain.

**1. The monotonicity theorem concerns a polar relation.**

`IsRectPolar` allows arbitrary contractive nullspace completions. It is not a definition of the canonical compact-SVD polar function. O07 establishes existence and support optimality, which is sufficient for the alignment results. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/O07ModularSteepestDescent.lean))

The rank-one necessity construction also works for canonical polar selections, but that should be exported directly rather than inferred from an existential relation.

**2. The Kantorovich inequality is proved; its optimality is not exported.**

To establish sharpness, take unit eigenvectors \(v_\ell,v_u\) of \(T\) at its extreme eigenvalues and define

\[
z=
\sqrt{\frac{u}{\ell+u}}v_\ell+
\sqrt{\frac{\ell}{\ell+u}}v_u.
\]

For a unit output vector \(w\), choose

\[
MH=wz^\top.
\]

Then

\[
\frac{\langle M,D(M)\rangle_F}{\|MR\|_*}
=
\frac{z^\top Tz}{\|Tz\|}
=
\frac{2\sqrt{\ell u}}{\ell+u}.
\]

Promote this extremizer if the word *sharp* is retained.

**3. `shaped_wd_stationary_variance_cancellation` is a rational-function identity.**

Its signature contains no probability measure, independence, second-moment recursion, or limit. It does not even require \(v\ge0\). ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/O45AsymmetricPolarAndShapedWD.lean))

The intended stochastic result is true for exogenous martingale-difference forcing with constant conditional second moment and a square-integrable initial state:

\[
\mathbb E\|w_{t+1}\|^2
=(1-d)^2\mathbb E\|w_t\|^2+\eta^2s^2r^2v.
\]

The missing part is deriving this equation from the stochastic process.

Also correct the prose: the variance diverges as \(d\uparrow2\) when the forcing variance is positive, but the small-step cancellation is only leading-order:

\[
\frac{\eta s^2v}{\lambda(2-d)}
=
\frac{\eta s^2v}{2\lambda}
\left(1+\frac d2+O(d^2)\right).
\]

**4. Frobenius aggregation is not Frobenius-ball invariance.**

The theorem assumes every initial eigenmode lies inside its individual ball.

A Frobenius bound on initialization alone is insufficient. In normalized coordinates choose

\[
A=\operatorname{diag}(1,1/4),\qquad
X_0=(0,\sqrt2),\qquad O_0=(-1,0).
\]

Then

\[
\|X_0\|_F^2=2,\qquad
\|X_1\|_F^2=1+\frac{18}{16}=\frac{17}{8}>2.
\]

The invariant object is a product of column balls in the eigenbasis, which is **contained in** the Frobenius ball.

The revised paper report's oscillatory-regime formula \(1<d<2\) is mathematically correct but is not contained in `anisotropic_shaped_wd_inverse_ball`, whose hypothesis remains \(d\le1\).

**5. B04 still advertises an absent general theorem.**

The two witnesses are correct. The claimed universal necessity for independent right factors is absent from the supplied exports.

Its proof should be straightforward: preservation of the quadratic coefficient at identity for every orthogonal costate \(U\) requires

\[
UR_1^2U^\top=R_2^2.
\]

Setting \(U=I\) and then varying \(U\) forces both SPD factors to be the same scalar multiple of identity.

This is a short but separate universal theorem. The existing witnesses do not establish it.

---

### 1.6 `A43`: the PL theorem is not a PL theorem for the stated network

**Severity: Critical for the architecture pillar.**

Define the attended feature matrix \(Z_\ell\in\mathbb R^{d\times T}\) by collecting its token columns. The pre-norm network has recurrence

\[
X_{\ell+1}
=
X_\ell+\frac1L W_\ell Z_\ell(X_\ell).
\]

Let

\[
r=X_L-Y_*,
\qquad
J_{\ell+1:L}
=
D_{X_{\ell+1}}X_L.
\]

The true value-matrix gradient is

\[
\boxed{
\nabla_{W_\ell}\mathcal L
=
\frac1L
\big(J_{\ell+1:L}^*r\big)Z_\ell^\top.
}
\]

The quantity bounded in `preNorm_attn_orth_pl_lower` is instead

\[
G_\ell=\frac1L rZ_\ell^\top.
\]

The downstream Jacobian is missing.

The source itself uses the word *proxy* immediately before the theorem, while the module header and capability descriptions advertise a PL result. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/A43MultiTokenAttnPrePostNorm.lean))

A scalar example suffices to disprove identification with the gradient.

Take \(T=d=1,\ L=2,\ W_0=0,\ W_1=w\ne0,\ X_0=1\), and

\[
\phi(x)=\frac{x}{\sqrt{x^2+\epsilon}}.
\]

Then

\[
\nabla_{W_0}\mathcal L
=
\left(1+\frac w2\phi'(1)\right)G_0,
\]

where

\[
\phi'(1)=\frac{\epsilon}{(1+\epsilon)^{3/2}}>0.
\]

This discrepancy persists for arbitrarily small nonzero \(w\), including within the advertised perturbative regime.

The existing estimate may be convertible into a genuine PL theorem. The supplied `hpert` condition is sufficiently restrictive to make downstream Jacobians close to identity. But that conversion must actually be made.

Additional issues:

- **The standard PL constant scales as \(1/L\).** The coefficient \(\mu_0\) may be independent of depth, but the inequality is \(2\mu_0\mathcal L/L\), not \(2\mu_0\mathcal L\).
- **The initialization neighborhood shrinks aggressively.** The stated `hpert` implies
  \[
  R_W
  \le
  \frac{\mathrm{gap}}{4\sqrt T(1+4\beta d^{3/2})}.
  \]
  For fixed positive \(\beta\), this is an extremely small Frobenius neighborhood.
- **The general post-norm theorem does not imply vanishing.** It proves \(q^m\) growth control without assuming \(q<1\). Moreover, `DF` is supplied as an abstract map, not identified by a derivative equality with an attention layer.
- **The saturated witness changes the architecture and scale.** It compares uniform averaging followed by saturated `tanh`, \(d=2\), weights near \(20I\), and residual scale \(1\), against a small-weight pre-norm model with residual scale \(1/L\). This is not a controlled pre-norm versus post-norm comparison.
- **The softmax Lipschitz constant is not sharp.** The source labels the bound \(2\) sharp. In fact, for \(p=\operatorname{softmax}(s)\),
  \[
  \|J_pv\|_1
  =\mathbb E_p|v-\mathbb E_pv|
  \le\sqrt{\operatorname{Var}_p(v)}
  \le\|v\|_\infty.
  \]
  The optimal uniform constant is \(1\), attained infinitesimally by two equiprobable coordinates and \(v=(1,-1)\).

The forward attention estimates remain useful. The claimed optimizer-level PL conclusion must be withdrawn until the adjoint chain rule and trajectory confinement are proved.

---

### 1.7 `M36`: the post-crossing theorem eliminates the central nonlinear difficulty by hypothesis

The cross-pattern identity

\[
\dot C_{ij}
=
-2\lambda C_{ij}
+
\sum_\alpha u_\alpha(g_{i\alpha}-g_{j\alpha})
(a_i z_{j\alpha}-a_j z_{i\alpha})
\]

is the most reusable result in this module.

The remaining major claim assumes:

```lean
hact : every active neuron is positive on every example
hdead_init : every dead neuron is negative on every example
```

This does not model a general network with mixed activation patterns. It models a globally linear active subnetwork together with inactive neurons.

There is a particularly serious feasibility obstruction:

\[
0\in\operatorname{conv}\{x_1,\ldots,x_N\}
\]

implies that no bias-free neuron can have strictly positive preactivation on every example, or strictly negative preactivation on every example.

Consequently, for any nonempty hidden layer, the joint active/dead partition hypothesis is impossible on centered or antipodally symmetric datasets satisfying that convex-hull condition.

This includes natural datasets from the repository's own Boolean feature-learning track.

#### Explicit stationary counterexample to unrestricted nonlinear NFA decay

Consider one ReLU neuron with

\[
x_1=1,\quad x_2=-1,\quad
a=w=1,\quad
y=(1+\lambda,0),\quad\lambda>0.
\]

For the repository's regularized summed-MSE convention, this is an exact stationary point:

\[
\dot a=\dot w=-\lambda+\lambda=0.
\]

Yet

\[
ww^\top-aa^\top=0,
\]

while

\[
(W^\top W)^2=1,\qquad
\operatorname{AGOP}=\frac12.
\]

Thus

\[
\boxed{
\|(W^\top W)^2-\operatorname{AGOP}\|_F=\frac12
}
\]

forever, even with exact balance and positive regularization.

This uses the actual empirical-average AGOP definition in M05. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/M05NonlinearRepClosure.lean))

The obstruction is not simply a missing technical bound. It shows that the unweighted NFA target itself must be modified in mixed-gate regimes.

Other qualifications:

- `regMSE_hasDerivAt_dissipation_subgrad` assumes the required activation chain rule in `hσz`. It is not a general nonsmooth gradient-flow existence or chain-rule theorem.
- A `Finset ℝ` of exceptional times does not cover arbitrary absolutely continuous ReLU differential-inclusion trajectories.
- `coercive_smooth_nfa_agop_frob_bound` contains a nonvanishing curvature residual, scaling as \(2L_1L_2X_{\max}B^5\). Coercivity alone does not establish small NFA error.
- `relu_autonomous_kink_crossing_exact` establishes the ODE only **before** the crossing. Its explicit continuation is not certified as the post-crossing ODE solution.
- `relu_post_crossing_positive_cone_invariance` assumes `hlaunch`, precisely the local continuation event that still needs to be established. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/M36ReLUKinkAndCoerciveNFA.lean))

The concrete launch gap is probably repairable. With \(r=\texttt{kinkR}(t_*)\), the right-active vector field gives

\[
\dot z_{01}(t_*^+)=r(15-r^2)>0,
\]

since \(0<r<2\). A local smooth active-branch existence theorem should discharge `hlaunch`, after which the existing trapping argument becomes meaningful.

**Decision:** keep cross-pattern dynamics, coercivity and dead-neuron trapping. Reclassify the NFA theorem as an active-cone specialization.

---

### 1.8 P01 evidence-tag audit

Toner explicitly distinguishes ideal polar geometry from the practical Newton–Schulz algorithm. Algorithm 1 uses time-varying input statistics, Nesterov momentum, damping, and normalized outer factors. Its own appendix analyzes wide-matrix projector dependence. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

The revised P-track still fails to consistently respect those distinctions.

| P01 assertion | Current tag | Correct disposition |
|---|---|---|
| Matched weighted spectral oracle | `EXACT_INSTANCE` | **Retain** for fixed exact-polar geometry. Toner explicitly credits GO-MUON. |
| Positive momentum alignment | `EXACT_INSTANCE` | **Retain** for the ideal operator, not finite-step loss descent. |
| Weighted monotonicity | `EXACT_INSTANCE` | **Retain** for a fixed pair of commuting SPD factors. |
| Sharp Kantorovich factor | `EXACT_INSTANCE` | Inequality verified; extremizer requires separate export. |
| Power whitening | `CONDITIONAL_TRANSFER` | Correct, with \(\tau>0\), proportional covariance, and zero damping. |
| Gaussian wide optimum \(a^*>b\) | `EXACT_INSTANCE` | **Downgrade to `CONDITIONAL_TRANSFER`**, with statistical bridge unverified. |
| LR-optimized batch no-go | `EXACT_INSTANCE` | Exact for the abstract separable risk functional; conditional for a Gaussian optimizer; not an attack on Toner's training results. |
| Frobenius non-monotonicity | `EXACT_INSTANCE` | Retain for the ideal map. It is a structural observation, not a contradiction of a claim made by Toner. |
| Inverse eigenmode envelope | `EXACT_INSTANCE` | Conditional on fixed geometry, bounded forcing, initialization, and \(d_i\le1\). |
| Operator-ball counterexample | `COUNTEREXAMPLE` | Retain against the universal bounded-forcing claim, not against Toner's empirical method. |
| Moving amplification law | `COUNTEREXAMPLE` | Split: verified upper bound; incomplete lower-bound realization. |
| Stochastic variance cancellation | `COUNTEREXAMPLE` | Conditional stochastic corollary; only the algebraic simplification is exported. |
| Frozen AdamT conditioning | `CONDITIONAL_TRANSFER` | Retain with additional exclusions: momentum, decay, damping, and direction-dependent Frobenius normalization. |
| Two-layer balance breaking | `COUNTEREXAMPLE` | Retain for the specified updater drift. |
| General wide top-\(m\) two-cycle convergence | `EXACT_INSTANCE` | **Withdraw.** Neither proved in the supplied exports nor true for all initializations. |
| Across-token mean spike | `EMPIRICAL_HYPOTHESIS` | Separate the reported empirical measurement from the hypothesis that rank-one correction explains the gains. |
| Figure 3 weight-decay instability | `EMPIRICAL_HYPOTHESIS` | Correct category; refine the exclusion calculations below. |

#### A stronger exclusion calculation for the Figure 3 divergences

For Toner's normalized damped power,

\[
r_i^2=
\frac{(c_i/\bar c+\epsilon)^{-2b}}
{n^{-1}\sum_j(c_j/\bar c+\epsilon)^{-2b}},
\]

Jensen's inequality gives

\[
r_{\max}^2
\le
\min\left\{
n,\left(\frac{1+\epsilon}{\epsilon}\right)^{2b}
\right\}.
\]

At \(b=1/2,\epsilon=10^{-3}\),

\[
r_{\max}^2\le1001.
\]

At the 512K reference setting,

\[
\eta\lambda r_{\max}^2
\le0.025(0.05)(1001)=1.25125<2.
\]

Even at the **highest tested** 512K learning rate,

\[
0.035355(0.05)(1001)<1.77<2.
\]

Thus pure homogeneous shaped-WD divergence at \(b=1/2\) is impossible at **all three tested 512K learning rates, including the wide down-projection**, in the exact normalized-factor model.

The report's \(0.96\) bound is specific to width 768 at the reference rate; \(0.025\) was not the only 512K learning rate. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

#### The remaining empirical judgments

The reported mean-spike statistic is correctly transcribed. It concerns the end of the \(4\times\) Marin 130M Muon run. A large fraction of the leading eigenvalue coming from the mean is not a statement that the remaining covariance is approximately isotropic or that removing the mean reproduces Toner's benefits. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

The empirical exponent shift is real within the reported sweep: the best tested inner exponent moves from \(1/2\) to \(3/4\) at larger batches. But the paper uses a finite learning-rate grid and evaluates final validation loss, not the infimum of a one-step expected training risk. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

The paper also explicitly acknowledges extrapolation, transferred learning rates, and limited seed coverage. Those limitations cannot be resolved by any of the current B-pool theorems. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

**There is currently no verified contradiction of Toner's central theoretical statements.** The strongest P01 results are extensions of its idealized geometry and counterexamples to stronger interpretations introduced by the repository itself.

### 1.9 Final B-pool status

| B item | Correct status |
|---|---|
| **B01** | `VERIFIED_CORE` — alignment, weighted monotonicity, relational dichotomy, inequality; sharpness witness and canonical-map interface pending |
| **B02** | `PARTIAL` — fixed nonoscillatory envelope, homogeneous divergence, moving upper bound; stochastic realization and matching operator lower bound pending |
| **B03** | `VERIFIED` — with \(\tau>0\), as a supporting spectral lemma only |
| **B04** | `PARTIAL` — two counterexamples verified; general necessity theorem absent |
| **B05** | `PARTIAL` — projector calculus and abstract scalar optimization verified; Gaussian statistical instantiation absent |
| **B06** | `PARTIAL` — Lyapunov descent, sign reversal, explicit cycle construction and conditional vector convergence; full classification, global minimization and matrix selection absent |

---

## 2. ⚖️ First-Principles Critique of Core Assumptions & Architecture

### 2.1 The repository has three mathematical programs, not yet one theory

The dependency structure reveals three reasonably coherent research programs:

\[
\boxed{\text{Realization geometry}}
\]

\[
C01\text{–}C06
\longrightarrow
E01\text{–}E25
\longrightarrow
A35,\ O37.
\]

\[
\boxed{\text{Optimizer and spectral dynamics}}
\]

\[
M01,\ O02,\ O07
\longrightarrow
O38\text{–}O46
\longrightarrow
M37,\ D43.
\]

\[
\boxed{\text{Learning and statistical behavior}}
\]

\[
D35\text{–}D42,\quad M29\text{–}M36.
\]

The third program currently has relatively few necessary mathematical dependencies on the first. For example, D36 develops its grokking model without importing the principal geometrical modules. M37 and D43 both directly import O45, but neither currently needs the project's defining \(S^+/S^-\) geometry. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab.lean))

That is acceptable for a mathematical library. It is insufficient for a claim of theoretical unity.

The correct test for unity is:

> Can the same mathematical quantity be derived from an architecture, propagated under a specified optimizer, and used to predict a nontrivial statistical or functional observable?

Most current connections are thematic rather than deductive.

### 2.2 The geometric backbone is local, regular, and optimizer-dependent

The core identities are meaningful in their proper regime. The framework's prose should be more precise about that regime.

#### Closure requires more than constancy on one fiber

C04 establishes vertical derivative identities, fiber-curve constancy, and a local converse under submersion assumptions. It does not mean that vanishing \(S^+\) on one fiber automatically supplies an output-only dynamical system in a neighborhood. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/C04ClosureSubmersion.lean))

For example, consider locally

\[
\Phi(x,z)=x+zx^2.
\]

Along \(x=0\),

\[
K=\|\nabla\Phi\|^2=1,
\]

and the vertical derivative vanishes.

But on nearby fibers \(\Phi=y\),

\[
K=1+4zy+O(y^2).
\]

The kernel is not a function of \(y\) alone.

A correct local closure theorem needs fiber constancy across a regular neighborhood, not merely at the reference fiber.

#### Mirror geometry requires integrability and domain conditions

C06 establishes horizontal-bracket/Codazzi equivalence. E06 supplies the converse Hessian construction on star-shaped open sets and even contains an annulus counterexample to unrestricted global integrability. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/C06MirrorHessian.lean))

Therefore, the framework should distinguish:

- Local Hessian representability.
- Global Hessian representability under topology assumptions.
- Existence of a Legendre mirror potential suitable for a particular discrete algorithm.
- Equivalence of continuous-time dynamics to mirror flow.

These are not interchangeable. Existing research on commuting parameterizations already develops related mirror-flow characterizations; the distinctive contribution here should be the projected-bracket criterion under closure, not mirror descent equivalence generically. ([papers.neurips.cc](https://papers.neurips.cc/paper_files/paper/2022/hash/dfa1106ea7065899b13f2be9da04efb4-Abstract-Conference.html))

#### The horizontal distribution is not optimizer-independent

For Euclidean gradient evolution,

\[
H_\theta=\operatorname{im}J_\theta^\top.
\]

For SPD preconditioning \(A_\theta\),

\[
H_\theta^{A}=\operatorname{im}(A_\theta J_\theta^\top).
\]

For momentum, the instantaneous velocity may belong to neither distribution. For spectral-normalized optimizers, the update is nonlinear in the costate and may be set-valued at singularities.

Consequently, O02's norm duality does not automatically generalize C04–C06 to Muon, Adam, or Toner.

A universal theory must specify an augmented state, a metric or update oracle, and an appropriate notion of vertical motion. Otherwise, “fiber drift” becomes an interpretation applied to unrelated update identities.

### 2.3 The distinction between vertical motion and feature learning is unresolved

The framework's clearest example is O37.

Its concrete tracking witness uses

\[
\Phi(x,y,z)=
\left(
2(x\cos z-y\sin z),
x\sin z+y\cos z
\right).
\]

On the zero-output fiber, it proves

\[
K=\operatorname{diag}(4,1),\qquad
S^+=0,\qquad
S^-(e_1,e_2)\ne0,
\]

and an anisotropic drift of \(24/5\) along the latent angular coordinate. The high-probability trajectory statement is genuinely instantiated with a finite shock distribution. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/O37AnisotropicFiberDrift.lean))

But along that fiber:

- Training predictions remain unchanged.
- The NTK is constant.
- The pure vertical contribution to NTK shift is zero because \(S^+=0\).
- No held-out predictor is specified.

This is a theorem about latent motion. It is not yet a theorem about beneficial feature learning.

Even noncommuting covariance is insufficient by itself to guarantee nonzero skew drift. The term

\[
\sum_{ij}[K,Q]_{ij}S^-(e_i,e_j)
\]

can vanish because \(S^-=0\), because the relevant components vanish, or because of cancellation.

A35 supplies another important warning: its concrete opposite-sign result distinguishes ordinary coordinate-gradient brackets from loss-gradient brackets. The raw coordinate-gradient observable derivative is zero; the \(-3/4\) result concerns squared-loss gradient fields. The projected contribution is \(9/13\) in both cases. The compact framework statement should retain this distinction. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/A35HolonomyOrderVariance.lean))

### 2.4 The `SOLID` gate is inconsistently applied

The maturity matrix currently mixes mathematical completeness and empirical explanatory maturity.

| Capability | Current status | Recommended status |
|---|---|---|
| `A-1` Softmax/CE/QK | SOLID | **SOLID primitive**, not trained attention behavior |
| `A-2` RoPE | SOLID | **SOLID algebra; PROTOTYPE behavioral theory** |
| `O-1` Norm duality | SOLID | **SOLID exact-oracle mathematics; PROTOTYPE practical optimizer dynamics** |
| `D-3` PL and schedules | SOLID conditional | **PROTOTYPE behavior; SOLID recurrence library** |
| `M-3` Fast-slow reduction | SOLID | **SOLID conditional machinery and one discharged witness; PROTOTYPE general architecture transfer** |
| `A-3` Residual conditioning | PROTOTYPE | Retain; explicitly flag A43's proxy |
| `D-4` Generalization | PROTOTYPE | Retain |
| `M-2` Nonlinear Gram/NFA closure | PROTOTYPE | Retain; mixed-gate closure target requires revision |

Specific reasons follow.

**A-2: misplaced RoPE symmetry breaking.**

A05's conformality obstruction concerns scores of the form

\[
q^\top R_m^\top M R_n k.
\]

Standard RoPE instead applies rotation after query/key projections:

\[
(R_mW_Qx_m)^\top(R_nW_Kx_n)
=
x_m^\top W_Q^\top R_{n-m}W_Kx_n.
\]

Arbitrary anisotropic \(W_Q,W_K\) do not themselves break relative-position invariance in this architecture. The obstruction applies when a bilinear form is inserted **between** the rotations, or when projection and rotation order is changed. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/A05RoPEGeometry.lean))

Similarly, the QK probability floor

\[
p_j\ge
\frac1{1+(T-1)e^{2R_qR_k/\tau}}
\]

is uniform in positions, not bounded away from zero uniformly in context length. Arithmetic-frequency Dirichlet cancellation also does not directly describe standard geometric RoPE frequencies.

**D-3: the behavioral inequality is assumed.**

`D04.pl_global_exponential_convergence` begins by assuming

\[
L'(t)\le-2\mu L(t).
\]

It then derives exponential decay. The scalar argument is reusable, but establishing the PL inequality for the network is the difficult part.

The summable-learning-rate stagnation theorem is also narrower than the prose dichotomy: it uses a total normalized step budget below one. A summable schedule containing a single step \(\eta_k\lambda=1\) can reach zero exactly. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/D04LearningRateSchedulesAndStability.lean))

**M-3: the RoPE witness is not a transformer.**

O37's learned rotation angle is a valid nonlinear realization, but standard RoPE uses predetermined position-dependent rotations inside attention. Its discharged coercivity does not establish coercivity for an actual learned QK-attention network.

**O-3: global adaptive convergence operates in a highly conservative regime.**

O42's bias-corrected theorem requires an SPD quadratic and

\[
\eta
\le
\frac{\epsilon(1-\beta_1)(\sqrt{\beta_2}-\beta_1)}{2L}.
\]

At illustratively chosen values \(\beta_1=0.9,\beta_2=0.999,\epsilon=10^{-8},L=1\), this is approximately

\[
4.97\times10^{-11}.
\]

This is a legitimate global stability result, but not an explanation of the large-step regime associated with practical adaptive optimization. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/O42NonCommutingAdamGlobal.lean))

### 2.5 Several flagship statistical results need narrower interpretations

**D35 — meaningful separation, unusable quantitative threshold.**

The final separation theorem compares a trained nonlinear predictor against the entire initial affine tangent class, using reused samples. This is materially stronger than a static representational example.

However, the implemented sufficient threshold is

\[
D_0=\left\lceil\exp(\exp(\exp(10000)))\right\rceil.
\]

That is a valid asymptotic existence result, not a quantitatively informative finite-dimensional guarantee. It also uses a designed two-phase schedule and special initialization. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/D35NonlinearXORSeparation.lean))

**D36 — delayed feature selection, not feature discovery.**

The architecture already contains the generalizing feature:

\[
f_\theta(x)
=
(u_g^2-v_g^2)\phi(x)
+\sum_i(u_i^2-v_i^2)\mathbf 1_{\{x=x_i\}}.
\]

The target is \(s\phi(x)\).

The optimizer decides when to favor a preinstalled generalizing feature over lookup-table memorization. It does not discover the modular arithmetic circuit. The distinction between delayed test **MSE** improvement and delayed classification accuracy should also be maintained. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/D36GrokkingDynamicalTransition.lean))

**D39/D42 — deterministic equivalents are not random-design risk theorems.**

D42 analyzes an explicitly defined Silverstein fixed-point functional, including a useful anisotropic risk optimization result. The supplied spectral formulas are not automatically the finite-sample test risk of an estimator trained on a random design.

There is even a derivative-sign typo in the D42 header: differentiating its displayed risk decomposition gives

\[
R_\Sigma'(\lambda)
=
\left(\sigma^2-\frac{r^2\lambda}{\gamma}\right)
\frac{d}{d\lambda}\left(\frac1{D_\Sigma}\right),
\]

without the additional minus sign advertised there. The optimization result itself is consistent with the corrected sign. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/D42AnisotropicDoubleDescent.lean))

**M34 — retrieval is not general in-context induction.**

The trained query is a key already present in the prompt, and the directly optimized full query-key matrix gives a convex log-sum-exp objective. The result supports learned associative retrieval. It does not establish discovery of a general task-solving algorithm by separately trained nonconvex query/key projections. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/M34SoftmaxICLFreshPrompt.lean))

**M35 — random initialization is discharged; population conditioning is not universally discharged.**

The concentration theorem is useful, but its high-probability convergence still fundamentally depends on positive population-kernel conditioning. Special positivity witnesses are not a distribution-wide lower bound for realistic datasets. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/M35RandomInitNTK.lean))

### 2.6 The NTK-versus-\(\mu P\) narrative is overextended

M01 correctly proves that for the isotropic update \(\Delta W=cI_n\), a unit Frobenius budget imposes \(c=1/\sqrt n\).

That does not prove that Euclidean geometry generally freezes feature learning.

For any \(x\) with \(\|x\|^2=n\), take

\[
\Delta W=\frac{xx^\top}{n}.
\]

Then

\[
\|\Delta W\|_F=1,
\qquad
\Delta W x=x.
\]

A Frobenius-unit step can therefore produce an order-one RMS feature perturbation.

The relevant distinction involves the **alignment, effective rank, initialization, parametrization, and actual gradient statistics**, not the norm alone.

Likewise, the depth-uniform modular estimate

\[
\|\Delta\Phi\|\le e^\eta-1
\]

assumes layerwise budgets \(O(\eta/L)\) and controlled operator norms. It is a deterministic composition theorem, not an automatic width-transfer or depth-transfer law for training. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/M01ModularOperatorGeometry.lean))

### 2.7 Residual boilerplate remains inside the active shelves

The previous archive operation removed the most repetitive stretch, but several active sequences still exhibit the same underlying production pattern.

| Modules | Pattern to refactor |
|---|---|
| `A17–A23` | Scalar activation inequalities lifted coordinatewise, followed by generic residual-envelope substitution |
| `O17–O23` | Hilbert-space nonexpansiveness, clipping, proximal and averaged-operator identities with loosely associated ML names |
| `D15–D23` | KL/Brier/Jensen identities, telescoping inequalities and unrelated ensemble consequences grouped into one module |
| `O15/O41/O45` | Affine-contraction inductions repeated under different norm representations |
| `M08–M14` | Optimization of prescribed macro scaling functions, frequently without a generative statistical model |
| `M24–M28` | General learning-theory infrastructure better treated as supporting mathematics unless directly instantiated |

For example, A20's vector softplus residual result is an application of A17's general residual-chain result. O22 specializes a firmly nonexpansive iteration to clipping, while D21 places a lookahead KL-regret theorem, Brier diversity identity, and damped resolvent estimate in one file. These are not three stages of a common learning theorem. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/A20RoPEMHAAndVecSoftplus.lean))

The administrative architecture also remains inconsistent:

- `O45` denotes asymmetric polar dynamics in the active catalog but FTRL in the historical frontier map.
- `O46` denotes polar two-cycles and historical FISTA.
- `M37` denotes Gaussian polar risk and historical rate-distortion.
- `D43` denotes moving shaped WD and historical spurious-feature dynamics.
- Several frontier references still point beyond the current active numbering.

The umbrella import file confirms the renumbered structure. Continuing to recycle identifiers makes theorem provenance progressively less reliable. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab.lean))

**Stop reclaiming identifiers.** Mathematical references should be immutable even when modules change shelves.

---

## 3. 🧭 Top 3 High-Leverage Blind Spots

### 1. A compositional theorem from actual network derivatives to finite-step optimizer behavior

**Priority: P0 — `A × C × O × D`.**

A43 exposes the central missing interface.

The repository can bound individual layer perturbations, prove spectral support optimality, derive conditional PL rates, and analyze scalar contraction dynamics.

It cannot yet routinely compose these into

\[
\text{architecture}
\Longrightarrow
\text{true end-to-end Jacobian}
\Longrightarrow
\text{optimizer alignment}
\Longrightarrow
\text{trajectory confinement}
\Longrightarrow
\text{loss reduction}.
\]

The reusable primitive should support

\[
J_\theta=D_\theta\Phi,
\qquad
K_\theta=J_\theta J_\theta^*,
\]

together with blockwise derivatives, adjoint propagation and a uniform nonlinear remainder estimate.

In particular, it should distinguish

\[
\sum_\ell Z_\ell^\top Z_\ell
\]

from the actual kernel contributions involving all downstream Jacobians.

An aggregate feature-frame condition is more useful than A43's requirement that every layer independently separate every token. It permits complementary representations across layers and potentially \(T>d\).

This would directly support residual-network conditioning, attention training, LoRA, modular optimizers, feature-learning regimes and NTK-to-nonlinear transitions.

### 2. A statistical theory of data-dependent nonlinear matrix update oracles

**Priority: P0 — `M × O × D`.**

M37 demonstrates why deterministic covariance identities are insufficient. The required interface is a joint law of the form

\[
(\widehat C_t,G_t,M_t,V_t)
\mid\mathcal F_{t-1},
\]

not four independent deterministic objects.

The key quantities are

\[
\mathbb E[\langle\nabla L(W_t),D_t\rangle_F
\mid\mathcal F_{t-1}]
\]

and

\[
\mathbb E[
\langle D_t,\nabla^2L(W_t)D_t\rangle_F
\mid\mathcal F_{t-1}].
\]

They must account for:

- Statistical dependence between gradients and activation covariance estimates.
- Bias introduced by nonlinear polar normalization.
- Momentum correlations.
- Rank-changing matrix states.
- Finite Newton–Schulz approximation.
- Estimation damping and spectral floors.

The existing O04 polynomial analysis already demonstrates that a practical quintic need not converge to an exact polar singular value of one. Recent primary work likewise establishes qualitative differences between exact polar dynamics and finite-iteration implementations. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/O04NewtonSchulzMuon.lean))

This blind spot affects MuonT, AdamT, Shampoo, SOAP, K-FAC, batch-size scaling and adaptive structured preconditioning simultaneously.

### 3. An observable theory of unprojected fiber motion and generalization

**Priority: P0 — `C × A35 × O37 × D`.**

The original research program needs a theorem in which \(S^-\) changes something that matters outside the training fiber.

Introduce separate realizations

\[
\Phi_{\rm tr}:\Theta\to\mathbb R^N,
\qquad
\Psi_{\rm te}:\Theta\to\mathbb R^M.
\]

For \(v\in\ker D\Phi_{\rm tr}\),

\[
D\Psi_{\rm te}[v]
\]

can be zero or nonzero.

This distinction separates genuine predictive change from internal symmetry.

The target should be a theorem for ordinary, unprojected discrete training that estimates

\[
\Psi_{\rm te}(\theta_T)-\Psi_{\rm te}(\theta_0)
\]

using the induced slow motion along the training fiber, with quantitative control of the residual normal displacement.

Existing work on reshuffling-induced implicit regularization and post-interpolation SGD already studies related slow dynamics. The repository's differentiated contribution should be an explicit **symmetric versus skew geometric decomposition connected to a held-out observable**, not another generic averaging theorem. ([arxiv.org](https://arxiv.org/abs/2101.12176))

Until such a result exists, the framework has no rigorous basis for treating holonomy as a generalization mechanism.

---

## 4. 📋 Actionable Handoff Block (Ready to Paste Back into the Research System)

### Immediate repository decisions

| Priority | Action |
|---|---|
| **P0** | Reopen `M37-R`, `D43-R` and `O46-R` against their original mathematical specifications. Retain their verified subresults. |
| **P0** | Rename `A43.preNorm_attn_orth_pl_lower` to indicate a residual-feature gradient proxy. Require an actual adjoint-gradient theorem before restoring PL terminology. |
| **P0** | Withdraw B06's advertised convexity, unconditional matrix selection and uniqueness claims. |
| **P0** | Repair `M36`'s autonomous post-crossing existence gap and add the stationary mixed-gate NFA counterexample. |
| **P0** | Replace P01's Gaussian `EXACT_INSTANCE` tags with conditional risk-functional interpretations. |
| **P1** | Add the Kantorovich extremizer, universal balance necessity, and martingale variance recursion to the existing O45 research program. |
| **P1** | Consolidate recurrence, spectral-basis, Frobenius-inner-product and matrix-derivative helpers into common interfaces. |
| **P1** | Separate `IsSupportPolar`, canonical compact polar, and finite polynomial spectral oracle specifications. |
| **P1** | Move generic optimizer, information-theoretic and classical probability results to Support unless a downstream ML theorem actually consumes them. |
| **P1** | Freeze number reclamation. Maintain permanent module identifiers plus historical aliases. |
| **P2** | Stop adding unrelated Level-2 frontier categories until at least one end-to-end theorem crosses architecture, optimizer and statistical pillars. |

### Mandatory evidence policy

Every public research milestone should record two independent judgments:

| Field | Allowed values |
|---|---|
| Mathematical completion | `IDENTITY`, `CONDITIONAL`, `CONCRETE_INSTANCE`, `FULL_TARGET`, `REFUTED` |
| Paper correspondence | `EXACT_INSTANCE`, `CONDITIONAL_TRANSFER`, `COUNTEREXAMPLE`, `EMPIRICAL_HYPOTHESIS`, `ANALOGY` |

A milestone cannot be `FULL_TARGET` if its missing obligations include any of the following:

- Existence of a trajectory, optimizer, minimizer or admissible extremizer.
- Derivation of an assumed behavioral inequality from the concrete model.
- Identification of a supplied proxy with an actual derivative.
- Probability-law construction or expectation identities necessary to interpret a stochastic claim.
- A converse indispensable to an advertised classification.
- A measure-zero argument indispensable to an almost-everywhere result.

A counterexample must also name the exact proposition being refuted and identify whether that proposition was stated by the external paper or introduced by the repository.

### Exactly three new conjectures for `CONJECTURES.md`

These are new research targets, separate from the outstanding completion obligations above.

---

**Conjecture 1 — `A-ATTN-TRUE-PL`: Aggregate token-frame conditioning and finite-step asymmetric polar training**

**Target pillar:** `A` — `A43 × A39 × C04 × O07 × O45`  
**Priority:** P0  
**Difficulty:** High

**Exact mathematical claim.**

Let \(d,T,L\ge1\), \(\epsilon>0\), and consider a fixed-query-key pre-norm residual attention network with trainable value matrices:

\[
X_{\ell+1}
=
X_\ell+\frac1L W_\ell Z_\ell(X_\ell),
\qquad \ell=0,\ldots,L-1,
\]

where \(X_\ell\in\mathbb R^{d\times T}\), and \(Z_\ell\) consists of the actual A43 attended averages after tokenwise \(\mathrm{RMSNorm}_\epsilon\), using fixed attention bilinear matrices \(B_\ell\).

Set

\[
\mathcal L(W)=\frac12\|X_L(W)-Y_*\|_F^2,
\]

\[
M=\sqrt{dT},
\qquad
K=\sqrt{\frac{T}{\epsilon}}
\left(1+4d\max_\ell\|B_\ell\|_F\right).
\]

Assume only the following initial aggregate feature-frame condition for some \(\sigma>0\):

\[
\frac1L\sum_{\ell=0}^{L-1}
Z_\ell(X_0)^\top Z_\ell(X_0)
\succeq \sigma^2I_T.
\]

At optimizer iteration \(t\), let \(H_{\ell,t},R_{\ell,t}\) be arbitrary commuting SPD factors satisfying

\[
rI\preceq R_{\ell,t}\preceq I,
\qquad
lI\preceq H_{\ell,t}^{-1}R_{\ell,t}\preceq uI,
\]

where \(0<r\le1\) and \(0<l\le u\). Define

\[
\rho=r\frac{2\sqrt{lu}}{l+u},
\qquad
q=\frac{\rho\sigma^2}{16M},
\qquad
R_*=\frac{q}{16KM}.
\]

Then:

1. **True local PL inequality.** Whenever
   \[
   \max_\ell\|W_\ell\|_{\rm op}\le R_*,
   \]
   the actual end-to-end gradients satisfy
   \[
   \boxed{
   \sum_\ell\|\nabla_{W_\ell}\mathcal L(W)\|_F^2
   \ge
   \frac{\sigma^2}{2L}\mathcal L(W).
   }
   \]

2. **Finite-step optimizer confinement and progress.** Starting from \(W_{\ell,0}=0\), let

   \[
   W_{\ell,t+1}
   =
   W_{\ell,t}
   -
   h\,\operatorname{polar}
   (\nabla_{W_\ell}\mathcal L(W_t)H_{\ell,t})
   R_{\ell,t}.
   \]

   Write \(e_t=\|X_L(W_t)-Y_*\|_F\). If

   \[
   0<e_0\le\frac{qR_*}{4},
   \qquad
   0<h<\frac{qe_0}{4M^2},
   \]

   then the first hitting time

   \[
   \tau_h=\inf\{t:e_t\le4hM^2/q\}
   \]

   satisfies

   \[
   \boxed{
   \tau_h\le
   \left\lceil\frac{2e_0}{hq}\right\rceil,
   \qquad
   \max_{t\le\tau_h,\ell}\|W_{\ell,t}\|_{\rm op}\le R_*.
   }
   \]

   Before hitting that neighborhood,

   \[
   e_{t+1}\le e_t-\frac{hq}{2}.
   \]

**Why grounded in real ML.**

This would establish a genuine multi-layer attention optimization result using the true backpropagated gradient and data-dependent asymmetric spectral updates. It also replaces individually full-rank token matrices with complementary representations across depth.

Unlike existing shallow-transformer convergence analyses, the proposed theorem explicitly exploits a depth-aggregated feature frame and a non-Euclidean, time-varying optimizer. ([arxiv.org](https://arxiv.org/abs/2311.01575))

**Suggested proof route.**

Establish

\[
\|Z_\ell(X)\|_F\le M,\qquad
\|Z_\ell(X)-Z_\ell(X')\|_F\le K\|X-X'\|_F.
\]

At zero initialization the end-to-end Jacobian satisfies

\[
J_0J_0^*\succeq\frac{\sigma^2}{L}I.
\]

Control \(J_W-J_0\) by downstream Jacobian products. Combine the resulting true-gradient lower bound with O45's alignment inequality and an integrated output perturbation estimate along the actual optimizer step.

**Subtlest hidden assumption.**

The aggregate frame must be established for actual attention features, not assumed permanently along training. Require a concrete witness with \(T>d\), where no individual layer has full token rank. A minimal candidate is \(d=1,T=2\), unequal positive input tokens, and alternating uniform and nonuniform attention matrices.

The fixed-step theorem promises approach to an \(O(h)\) neighborhood, not exact convergence. This distinction is necessary for normalized polar descent.

---

**Conjecture 2 — `M-SAMPLE-POLAR`: Same-batch covariance estimation breaks the Gaussian batch-size no-go through posterior spectral shrinkage**

**Target pillar:** `M` — `M37 × O45 × O07 × D42`  
**Priority:** P0  
**Difficulty:** High

**Exact mathematical claim.**

Let \(m\ge1,\ n\ge2,\ N\ge n\). Fix a design matrix

\[
X\in\mathbb R^{n\times N},
\qquad
S=\frac1NXX^\top\succ0
\]

with at least two distinct eigenvalues.

Let the unknown parameter error \(E\in\mathbb R^{m\times n}\) have independent \(N(0,\sigma_w^2)\) entries, and let the label-noise matrix \(\Xi\in\mathbb R^{m\times N}\) have independent \(N(0,\sigma_\varepsilon^2)\) entries, independent of \(E\), with both variances positive.

Form the actual same-batch gradient

\[
G=\frac1N(EX-\Xi)X^\top.
\]

For fixed \(b\ge0\), define

\[
D_a=\operatorname{polar}(GS^{-a})S^{-b},
\qquad
a\in[0,b+1],
\]

and the one-step isotropic held-out risk

\[
\mathcal R_N(a,h)
=
\frac12\mathbb E\|E-hD_a\|_F^2.
\]

Write

\[
\delta_N=\frac{\sigma_\varepsilon^2}
{N\sigma_w^2}
\]

and, for unequal eigenvalues \(s_i>s_j\),

\[
p_{ij}(\delta_N)
=
\frac{\log(s_i+\delta_N)-\log(s_j+\delta_N)}
{\log s_i-\log s_j}.
\]

Let \(p_-\) and \(p_+\) be respectively the minimum and maximum of these pairwise slopes.

Then:

1. **Exact posterior identity**
   \[
   \boxed{
   \mathbb E[E\mid G,X]=G(S+\delta_N I)^{-1}.
   }
   \]

2. **Tall/square exponent localization.** If \(m\ge n\), every minimizer of \(\mathcal R_N(a,h)\) for fixed \(h>0\), and every minimizer after optimizing \(h>0\), belongs to

   \[
   \boxed{
   [b+p_-,\,b+p_+].
   }
   \]

   The same localization holds for arbitrary rectangular shape when \(b=0\).

3. **Exact two-eigenvalue law.** If \(S\) has exactly two distinct eigenvalues \(s_H>s_L\), in the regimes of part 2 the unique optimal inner exponent is

   \[
   \boxed{
   a_N^*
   =
   b+
   \frac{\log((s_H+\delta_N)/(s_L+\delta_N))}
   {\log(s_H/s_L)}.
   }
   \]

   For designs replicated to increase \(N\) while preserving \(S\),

   \[
   a_N^*\nearrow b+1.
   \]

4. **Wide-matrix correction.** If \(m<n\) and \(b>0\), every minimizer lies strictly below \(b+p_+\), both for fixed \(h>0\) and after optimizing \(h>0\).

**Why grounded in real ML.**

This directly models the fact that an optimizer may derive its preconditioner and its gradient from the same input batch. It provides a concrete mechanism through which larger batches can favor stronger inner preconditioning even after learning-rate optimization—something the current separable Gaussian M37 surrogate cannot express.

It also supplies a testable distinction between tall attention projections and wide MLP down-projections. Toner's actual algorithm estimates input moments online and reports a larger preferred inner exponent at larger batches. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

**Suggested proof route.**

Conditioning on \(G,X\) reduces the alignment target to

\[
\left\langle
G(S+\delta_NI)^{-1}S^{-b},
\operatorname{polar}(GS^{-a})
\right\rangle_F.
\]

For two distinct eigenvalues, the posterior target is proportional to \(GS^{-a_N^*}\), so support optimality provides the candidate optimizer directly.

For a general spectrum, investigate the Hessian of the column-scaling functional

\[
d\longmapsto
\|A\operatorname{diag}(d)\|_*.
\]

At positive \(d\), its homogeneity and off-diagonal second-derivative signs should yield a weighted graph-Laplacian representation. This would control the sign of the alignment derivative outside the interval of pairwise slopes.

For the wide case, M37's projector derivative applies to the curvature cost

\[
\operatorname{tr}(S^{-2b}\Pi_a),
\]

which is now generically **increasing** in \(a\), reversing the sign of the original loss-energy model.

**Subtlest hidden assumption.**

The asserted batch monotonicity holds at fixed empirical spectrum \(S\), not automatically over independently resampled random designs. The evaluation covariance is identity, whereas \(S\) is the training-design covariance. Replacing the held-out metric by \(S\), introducing an EMA, or changing the prior on \(E\) changes the posterior alignment target.

This is a controlled mechanism theorem, not a claim that it explains Toner's empirical result.

---

**Conjecture 3 — `D-ORDER-OBS`: Unprojected epoch-order holonomy produces a measurable held-out prediction gap**

**Target pillar:** `D` — `C04 × C05 × A35 × O37 × M07`  
**Priority:** P0+ — highest foundational unification value  
**Difficulty:** Very high

**Exact mathematical claim.**

Let

\[
\Phi:\mathbb R^p\to\mathbb R^q
\]

be \(C^3\), and let

\[
\mathcal M=\Phi^{-1}(0)
\]

be a nonempty regular embedded submanifold with a uniform tubular neighborhood of positive radius.

Assume on that neighborhood:

- The first three derivatives of \(\Phi\) are uniformly bounded.
- The nearest-point projection \(\Pi\) is \(C^2\) with uniformly bounded first and second derivatives.
- On \(\mathcal M\),
  \[
  D\Phi(z)D\Phi(z)^\top\succeq\kappa I_q
  \]
  for some \(\kappa>0\).

Fix \(N\ge3\) costates \(a_1,\ldots,a_N\in\mathbb R^q\) satisfying

\[
\sum_{i=1}^N a_i=0.
\]

Define the component losses and descent fields

\[
\ell_i(\theta)=\frac12\|\Phi(\theta)-a_i\|^2,
\]

\[
F_i(\theta)=D\Phi(\theta)^\top(a_i-\Phi(\theta)).
\]

Let \(\pi_k\) be independent epoch permutations with common law \(\nu\), allowing deterministic permutations as point-mass laws. Starting at \(\theta_0=z_0\in\mathcal M\), perform each epoch by ordinary Euler SGD:

\[
\theta_{k,0}=\theta_k,
\]

\[
\theta_{k,j+1}
=
\theta_{k,j}+\eta F_{\pi_k(j+1)}(\theta_{k,j}),
\qquad
\theta_{k+1}=\theta_{k,N}.
\]

No projection is performed by the optimizer.

Define the proposed slow vector field

\[
\boxed{
b_\nu(z)=
-\frac12\sum_{i=1}^N S_z^+(a_i,a_i)
-
\mathbb E_{\pi\sim\nu}
\sum_{i<j}
S_z^-(a_{\pi(i)},a_{\pi(j)}).
}
\]

Let \(z(s)\) solve

\[
\dot z(s)=b_\nu(z(s)),\qquad z(0)=z_0.
\]

For every fixed slow-time horizon \(T>0\), there exist \(C_T,\eta_0>0\) such that for every \(0<\eta\le\eta_0\),

\[
\boxed{
\mathbb E\max_{0\le k\le\lfloor T/\eta^2\rfloor}
\|\theta_k-z(k\eta^2)\|^2
\le C_T\eta^2.
}
\]

For every Lipschitz held-out prediction map \(\Psi\) on the relevant tube,

\[
\mathbb E\max_{k\le T/\eta^2}
\|\Psi(\theta_k)-\Psi(z(k\eta^2))\|^2
\le C_T\operatorname{Lip}(\Psi)^2\eta^2.
\]

The theorem must include the following concrete nonzero observable witness.

Let

\[
f_{W,\varphi}(x)=R_\varphi Wx,\qquad
W\in\mathbb R^{2\times2},
\]

where \(R_\varphi\) is the ordinary planar rotation. Use

\[
\Phi(W,\varphi)=f_{W,\varphi}(e_1),
\qquad
\Psi(W,\varphi)=f_{W,\varphi}(e_2).
\]

Initialize

\[
W_0=[0,e_1],\qquad \varphi_0=0,
\]

with component targets

\[
a_1=e_1,\quad
a_2=e_2,\quad
a_3=-e_1-e_2.
\]

For deterministic forward order \((1,2,3)\) and reverse order \((3,2,1)\), prove that the corresponding slow limits satisfy

\[
\varphi_+(s)=s,\qquad
\varphi_-(s)=-s,
\]

while both training outputs converge uniformly to zero over bounded slow-time intervals.

For the held-out target \(e_2\),

\[
L_{\rm te}=\frac12\|\Psi-e_2\|^2,
\]

the limiting risks satisfy

\[
\boxed{
L_{\rm te}^{+}(s)=1-\sin s,\qquad
L_{\rm te}^{-}(s)=1+\sin s.
}
\]

In particular, at \(s=\pi/2\), the two training orders have identical limiting training predictions but held-out losses \(0\) and \(2\).

**Why grounded in real ML.**

This would turn the repository's defining vertical-coupling tensor into an actual prediction about data order, optimizer trajectories and held-out performance.

It directly synthesizes A35's epoch-order expansions with O37's fiber tracking, while removing the artificial projection from the training algorithm. It also distinguishes order-induced skew drift from the symmetric implicit regularization already studied in the reshuffling literature. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/189a503/TheoryLab/NNSubRiemannian/A35HolonomyOrderVariance.lean))

**Suggested proof route.**

Expand one epoch:

\[
\theta_{k+1}-\theta_k
=
-N\eta J_k^\top\Phi(\theta_k)
+\eta^2
\sum_{i<j}DF_{\pi_k(j)}F_{\pi_k(i)}
+O(\eta^3).
\]

On the zero fiber,

\[
P_V DF_jF_i=S_z(a_j,a_i).
\]

Using \(\sum_i a_i=0\) yields exactly the proposed symmetric/skew decomposition.

The normal component should remain \(O(\eta)\) because each epoch combines an \(O(\eta)\) normal contraction with an \(O(\eta^2)\) forcing. The centered permutation-dependent tangential increments are \(O(\eta^2)\), yielding accumulated root-mean-square fluctuations \(O(\eta)\) on the \(\eta^{-2}\) epoch horizon.

For the concrete witness,

\[
S_z^+=0,\qquad
S_z^-(e_1,e_2)=-e_\varphi,
\]

and

\[
\sum_{i<j}\det(a_i,a_j)=1.
\]

Order reversal changes the sign of the angular drift while leaving the aggregate training objective unchanged.

**Subtlest hidden assumption.**

The individual component gradients must remain nonzero on the aggregate optimum manifold. If every example is individually interpolated, then \(F_i(z)=0\) for every \(i\), and the proposed order-induced drift vanishes identically.

The witness deliberately models balanced label perturbations or conflicting component objectives. It must not be marketed as a theorem about arbitrary noiseless interpolation. The projection is permitted as an analytical device only; inserting it into the optimizer would remove the principal research contribution.

---

**Final sequencing decision:** repair the existing P01 closure claims before admitting another promoted paper module. Then prioritize `D-ORDER-OBS` for theoretical unity, `A-ATTN-TRUE-PL` for architecture-to-optimizer fidelity, and `M-SAMPLE-POLAR` for direct empirical relevance.

The success criterion for the next research cycle should be **three complete chains from concrete model assumptions to observable conclusions**, not another increase in module count or theorem count.
