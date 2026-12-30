# External Review — theory-lean-lab

- **Submitted**: 2026-12-30 12:29:06 (America/Los_Angeles)
- **Target**: `main @ 6c4ab69`
- **Scope**: `papers`
- **Model**: ChatGPT
- **Reviewer**: Anonymous

---

## 1. 🔴 Red-Flag Audit (Boilerplate, Trivial Wrappers & Over-Strong Assumptions)

**Referee verdict: Major revision required for the P-track mathematical claims. Retain O45, but downgrade several of its advertised conclusions. Do not promote the four queued conjectures in their current formulations.**

I checked Toner v1 against the supplied signatures, the public O45 source, and the relevant upstream definitions and theorem statements. The central problem is not proof integrity. It is **semantic inflation between verified propositions, their mathematical interpretations, and their claimed explanations of experimental results**.

### 1.1 P01 — Verdict on every major positive and adversarial claim

| Claim | Verdict | Mathematical assessment |
|---|---|---|
| Weighted spectral-norm interpretation | 🟢 Correct | Exact for fixed SPD geometry and matched factors. Already substantially established in GO-MUON. |
| Unique steepest-descent direction | 🔴 False as stated | Rank-deficient gradients generally admit multiple maximizing polar completions. |
| Universal positive alignment for asymmetric polar | 🟢 Correct | Valid for arbitrary rectangular shapes and ranks under the stated simultaneous diagonalization assumptions. |
| Universal first-order *loss* descent | 🟠 Overstated | Alignment is with the supplied momentum matrix, not necessarily the current gradient. |
| Non-monotonicity iff \(a\ne b\) | 🟠 Repairable | Requires non-scalar \(C\), positive dimensions, and specification of the pairing. The general theorem is not what O45 currently exports. |
| Asymmetry destroys all convex-duality approaches | 🔴 False | An exact weighted monotonicity structure survives. |
| \(a=1/2\) uniquely whitens gradient noise | 🟠 Conditional | Correct under a particular noise covariance model, not implied by the quadratic objective. |
| Shaped WD inverse eigenmode envelope | 🟢 Correct with qualifications | Fixed geometry, bounded forcing, appropriate initialization for invariance, and the non-oscillatory regime. |
| Shaped WD contradicts Toner's coordinate derivation | 🔴 Incorrect interpretation | The derivation and the inverse-envelope calculation are mathematically compatible. |
| Shaped WD enforces an inverse spectral-norm ball | 🔴 False | Explicit counterexample below. |
| Shaped WD explains observed divergence | 🔴 Unsupported causality | A possible mechanism, not an established diagnosis. |
| AdamT defeated by O38 | 🔴 Invalid theorem transfer | The effective preconditioned matrix is misidentified, and O38 does not analyze the complete adaptive algorithm. |
| One-sided preconditioning breaks balance | 🟢 Existentially correct | The witness works. The claimed baseline preservation law is substantially overgeneralized. |
| Rank-one mean spike is an unisolated confounder | 🟢 Valid experimental criticism | The empirical statistic is correct, but the proposed RMSNorm explanation is unsupported. |
| Wide-matrix analytical omission | 🟠 Mischaracterized | The paper explicitly identifies and analyzes this limitation. |
| O05 explains increasing batch-size gains | 🔴 Unsupported | Neither the stochastic model nor the optimizer-dependent critical batch-size comparison has been established. |

The distinction matters because Toner itself is more careful than the P01 report in several places: it explicitly separates the fixed-coordinate derivation from the practical algorithm, recognizes the limitations of its wide-matrix analysis, and leaves the batch-size mechanism open. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

### 1.2 O45 — Exact theorem-statement audit

| Lean theorem | Actual mathematical content | Referee assessment |
|---|---|---|
| `asymmetric_polar_universal_descent` | Positive trace pairing for two commuting SPD factors | **Keep.** General, reusable, non-vacuous. Rename to emphasize source alignment. |
| `symmetric_polar_monotone_1x2` | Monotonicity of a normalized weighted two-vector away from zero | **Refactor.** A low-dimensional specialization of convex support-function monotonicity. |
| `asymmetric_polar_symm_jac_det` | Four scalar partial derivatives and a symmetric-Jacobian determinant identity | **Keep as a separation lemma.** Does not itself establish the advertised global operator dichotomy. |
| `asymmetric_polar_equilibration_and_three_line_intersection` | Algebraic comparison of explicitly defined scalar rates | **Demote.** The weakest theorem in the module. |
| `right_precond_noise_whitening_unique` | Spectral functional calculus applied to an assumed covariance | **Supporting lemma.** No actual random variable, gradient estimator, or stochastic training process occurs. |
| `anisotropic_shaped_wd_inverse_ball` | Geometric transient bounds, conditional invariance, Frobenius aggregation | **Keep, but refactor.** The underlying recurrence is essentially O15 applied per eigenmode. |
| `anisotropic_shaped_wd_divergence` | Exact homogeneous recurrence with an expanding multiplier | **Supporting lemma.** Missing a nonzero-mode hypothesis and a literal divergence conclusion. |
| `one_sided_right_precond_breaks_balance_2x2` | A symbolic counterexample for a specific orthogonal costate | **Keep.** Correct and useful, but existential rather than a general impossibility theorem. |
| `o45_asymmetric_polar_and_shaped_wd_witness` | Rational examples and numerical sanity checks | **Regression test, not independent research content.** |

There are four specific formalization issues.

**(a) `IsRectPolar` is not the canonical compact-SVD polar map.**

O07 requires a contraction \(P\), a PSD factor \(S\), the factorization \(G=PS\), and isometry on the support of \(S\). These are sufficient for the trace theorem and spectral optimization, but they do not uniquely determine \(P\) on the nullspace. O07 does separately establish existence for arbitrary rectangular matrices, so the polar-decomposition hypothesis is not vacuous. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/main/TheoryLab/NNSubRiemannian/O07ModularSteepestDescent.lean))

For example,

\[
G=\operatorname{diag}(1,0),\qquad
P_z=\operatorname{diag}(1,z),\qquad |z|\le1
\]

gives equally optimal spectral support directions.

This matters for future trajectory theorems: different valid polar selections can generate different trajectories. Toner defines the zero-completion polar using nonzero singular values. Introduce a separate canonical-polar predicate or function.

**(b) The three-line theorem is mostly mathematical bookkeeping.**

The signature defines

\[
\dot x:=-\frac{\kappa^{1-a-b}x}{\rho},
\qquad
\dot y:=-\frac{y}{\rho}
\]

and then proves the resulting proportional-rate identity. It does not establish that a gradient-flow solution exists, that its derivative has this form, or even that \(\rho\) is the normalization generated by the proposed optimizer. The final intersection equivalence is elementary linear arithmetic. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/main/TheoryLab/NNSubRiemannian/O45AsymmetricPolarAndShapedWD.lean))

Furthermore, equal proportional decay rates imply preservation of the relative amplitude \(x/y\), **not convergence toward equal amplitudes**.

Replace “phase diagram” and “equilibration” with “instantaneous relative-rate identity” until there is a dynamical theorem.

**(c) O15 → O41 → O45 repeats the same affine-contraction proof.**

O15 already supplies the geometric envelope over a general real normed space. O41 specializes it to spectral bounds, and O45 repeats the induction after projecting onto eigenvectors. The genuinely new content is the spectral rescaling \(r_i/r_i^2\), not another proof of geometric-series induction. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/main/TheoryLab/NNSubRiemannian/O15SignSGDCritDampAndWDEnvelope.lean))

Extract one generic affine forced-recurrence primitive covering negative multipliers and variable coefficients.

**(d) The divergence witness is not a divergence theorem.**

Its final conjunct is simply

\[
1<|1-3|.
\]

The general divergence theorem proves the multiplier formula but permits \((W_0q_i)=0\), in which case the mode remains identically zero. It also does not conclude `Tendsto ... atTop`. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/main/TheoryLab/NNSubRiemannian/O45AsymmetricPolarAndShapedWD.lean))

This is a documentation/conclusion mismatch, not a proof defect.

### 1.3 Non-monotonicity: correct obstruction, wrong interpretation

The Jacobian calculation is correct, including the exact determinant. The rational witness is also correct:

\[
32(-1/10)+5(1/5)=-11/5.
\]

However, the atlas statement is false for \(C=cI\), including the one-dimensional input case: all positive powers then differ only by scalars.

The correct general result is stronger and cleaner than the existing Jacobian argument.

Let \(H,R\succ0\) commute, define

\[
D(M)=\operatorname{polar}(MH)R,\qquad T=H^{-1}R.
\]

For positive matrix dimensions, the correct dichotomy is

\[
\boxed{
D\text{ is Frobenius-monotone}
\iff T=\alpha I\text{ for some }\alpha>0.
}
\]

**Direct proof of necessity, without Jacobians.** Choose a unit vector \(z\) that is not an eigenvector of \(T\), let \(v=Tz/\|Tz\|\), and fix a unit output vector \(w\). Set

\[
M_1=twz^\top H^{-1},
\qquad M_2=wv^\top H^{-1}.
\]

The monotonicity pairing is

\[
(tz-v)^\top T(z-v).
\]

Its coefficient of \(t\) is

\[
z^\top Tz-\|Tz\|<0.
\]

Consequently, sufficiently large \(t\) gives a counterexample in **every output dimension**, not merely \(1\times2\).

Sufficiency follows from the convexity of \(M\mapsto\|MH\|_*\).

This proof should replace the low-dimensional determinant as the flagship statement.

But P01 misses the following much more consequential identity:

\[
\boxed{
D(M)T^{-1}
=\operatorname{polar}(MH)H
\in\partial\|MH\|_*.
}
\]

Therefore,

\[
\langle M_1-M_2,
(D(M_1)-D(M_2))T^{-1}\rangle_F\ge0.
\]

**The asymmetric operator is monotone in a different fixed Hilbert metric.**

For Toner,

\[
T=C^{a-b},\qquad T^{-1}=C^{b-a}.
\]

Hence asymmetry rules out an exact convex support-oracle interpretation under the original Frobenius pairing. It does **not** destroy all convex geometry, all monotonicity-based analysis, or all preconditioned convergence approaches.

The assertion that the skew obstruction rules out essentially every standard proof technique should be removed.

There is also a sharp, quantitative replacement for the binary monotonicity story. If \(\ell=\lambda_{\min}(T)\) and \(u=\lambda_{\max}(T)\), then

\[
\boxed{
\frac{2\sqrt{\ell u}}{\ell+u}\|MR\|_*
\le \langle M,D(M)\rangle_F
\le\|MR\|_*.
}
\]

Indeed, decompose \(MH=\sum_i\sigma_i u_i v_i^\top\). Then

\[
\|MR\|_*\le\sum_i\sigma_i\|Tv_i\|,
\qquad
\langle M,D(M)\rangle
=\sum_i\sigma_i v_i^\top Tv_i.
\]

The bound follows from

\[
T^2\preceq(\ell+u)T-\ell uI
\]

and AM–GM. Rank-one inputs attain the lower constant.

For the power family, this gives the explicit approximate-oracle factor

\[
\frac{2\kappa(C)^{|a-b|/2}}
{1+\kappa(C)^{|a-b|}}.
\]

**This is a substantially more useful theorem for O46 than another curl witness.** It quantifies exactly how much first-order alignment can be lost as a function of asymmetry and conditioning.

### 1.4 Shaped weight decay: correct inverse envelope, false contradiction

Write

\[
d_i=\eta\lambda r_i^2,\quad
w_{t,i}=W_tq_i,\quad o_{t,i}=O_tq_i.
\]

The recurrence is

\[
w_{t+1,i}=(1-d_i)w_{t,i}-\eta s r_i o_{t,i}.
\]

For \(\|o_{t,i}\|\le1\), the sharp worst-case limiting radius over arbitrary bounded forcing is

\[
R_i^*=\frac{\eta s r_i}{1-|1-d_i|},
\qquad 0<d_i<2.
\]

Thus the complete stability picture is:

| Regime | Correct conclusion |
|---|---|
| \(0<d_i\le1\) | \(R_i^*=s/(\lambda r_i)\) |
| \(1<d_i<2\) | Stable oscillatory dynamics, but \(R_i^*=\eta s r_i/(2-d_i)\) |
| \(d_i=2\) | Homogeneous period two; bounded forcing can cause resonant growth |
| \(d_i>2\) | Homogeneous divergence if the initial mode is nonzero |

Three corrections are mandatory.

**First: forward invariance is not finite-time absorption.**

For the scalar recurrence

\[
x_{t+1}=(1-d)x_t+d,\qquad 0<d<1,
\]

starting from \(x_0>1\), one has \(x_t>1\) at every finite time, despite \(x_t\to1\).

O45 proves conditional forward invariance and a transient envelope. Every slightly enlarged ball is absorbing, but the exact closed ball need not be.

**Second: the operator-norm claim in P01 §3 is false.**

Normalize

\[
X_t=\frac{\lambda}{s}W_tR,\qquad
A=\eta\lambda R^2.
\]

Then

\[
X_{t+1}=X_t(I-A)-O_tA.
\]

Choose

\[
A=\operatorname{diag}(1,1/2),\quad X_0=(0,0),
\]

and

\[
O_0=(0,-1),\qquad O_1=(-1,0).
\]

These are genuine compact-polar row directions of norm one. Nevertheless,

\[
X_1=(0,1/2),\qquad X_2=(1,1/4),
\]

so

\[
\|X_2\|_{\rm op}=\frac{\sqrt{17}}4>1.
\]

Moreover, \(\sqrt2\) is not a dimension-independent upper bound. With \(n\) widely separated decay timescales, sequentially saturating slow modes before faster ones can approach \(\sqrt n\).

The atlas correctly mentions a Frobenius bound, while P01 §3 contradicts that qualification by reinstating the false operator bound. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/main/topics/01_nn_subriemannian/papers/P01_Toner_2612.47176.md))

**Third: there is no contradiction with Toner's derivation.**

Toner differentiates the original penalty

\[
\frac{\lambda}{2}\|\widetilde WR\|_F^2
\]

in transformed coordinates and maps the resulting gradient step back. This yields \(-\eta\lambda WR^2\) exactly. The paper explicitly identifies stronger decay in small-eigenvalue directions. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

The apparent contradiction arises from confusing three distinct objects:

- a constraint on the **instantaneous update**;
- a penalty on the **original parameters**;
- an invariant set for a **forced discrete dynamical system**.

The fact that their associated powers of \(R\) differ is a useful observation, not a mathematical inconsistency in the paper.

### 1.5 The Figure 3 divergence diagnosis fails a numerical sanity check

The implemented factor is

\[
r_i^2=
\frac{(c_i/\bar c+\epsilon)^{-2b}}
{\frac1n\sum_j(c_j/\bar c+\epsilon)^{-2b}}.
\]

Consequently,

\[
r_{\max}^2\le n.
\]

At the 512K reference learning rate in Toner's modded-nanoGPT sweep,

\[
\eta=0.025,\qquad\lambda=0.05.
\]

For the width-768 input matrices,

\[
\eta\lambda r_{\max}^2
\le0.025(0.05)(768)=0.96.
\]

**Pure shaped-WD instability is impossible on those matrices at that setting, regardless of \(b\).**

The width-3072 MLP down-projection could cross the threshold, but would require

\[
r_{\max}^2>1600,
\]

i.e. one mode carrying more than 52% of the normalized squared-factor trace.

The relevant widths, rates, and divergent configurations are provided in Table 6 and Figures 3 and 12. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

At the default \(b=1/8\), Jensen's inequality additionally gives

\[
r_{\max}^2\le
\left(\frac{1+\epsilon}{\epsilon}\right)^{1/4}
=1001^{1/4}\approx5.625.
\]

The default configuration is nowhere near this particular instability threshold in the reported sweep.

The correct research claim is:

> Shaped weight decay creates a testable discrete instability mechanism in sufficiently concentrated inverse spectra. Its contribution to the observed divergences has not been established.

Log the actual \(\eta_t\lambda r_{\max,t}^2\), the unstable eigenspaces, and the associated weight projections before assigning causality.

### 1.6 AdamT versus O38: the attack targets the wrong matrix

O38 proves a Rayleigh-quotient obstruction for diagonal congruence preconditioning when the extreme eigenvectors have exactly flat coordinate magnitudes. Generic delocalization is not equivalent to this hypothesis. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/main/TheoryLab/NNSubRiemannian/O38NonCommutingAdam.lean))

More seriously, P01 incorrectly transfers that result to \(C^{3/4}\).

Consider one output row, a quadratic gradient \(G=eC\), no momentum, a frozen positive diagonal Adam denominator \(D\), and \(H=C^{-1/4}\). Ignoring scalar normalization and damping, AdamT's adaptive update is

\[
eCHD^{-1}H.
\]

The effective linear operator is similar to

\[
D^{-1/2}HCHD^{-1/2}
=
D^{-1/2}C^{1/2}D^{-1/2}.
\]

It is **not** similar in general to the claimed \(D^{-1/2}C^{3/4}D^{-1/2}\).

For the exactly flat eigenmode example, O38 therefore supplies a frozen-state lower bound of

\[
\kappa_{\rm effective}\ge\sqrt{\kappa(C)},
\]

not \(\kappa(C)^{3/4}\). Taking \(D=I\) attains this lower bound in the idealized model.

Thus the two dense factors already provide a genuine conditioning improvement over the original \(C\), even when the diagonal component cannot improve the remaining condition number.

Additional problems:

- Elementwise squaring of \(GH\) is the correct coordinatewise second-moment operation for Adam applied in those fixed transformed coordinates.
- The cross terms are not intrinsically spurious.
- SOAP's basis is obtained from gradient Gram matrices, not generally the eigenbasis of the activation covariance \(C\).
- O30's rank-collapse witness concerns an instantaneous sign matrix, not arbitrary stateful Adam trajectories.
- AdamT's Frobenius normalization preserves the adaptive step's magnitude while retaining its changed direction; it does not erase the preconditioning effect. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

**Delete “AdamT defeated by O38.”** Replace it with a narrowly scoped conditioning obstruction for the diagonal component of a frozen transformed optimizer.

### 1.7 Balance breaking: O45 is correct, but the characterization of E07 is not

The actual `E07.muon_polar_preserves_balance` assumes

\[
W_1=r_0Q_1,\qquad W_2=r_0Q_2,
\qquad Q_1,Q_2\in O(r),
\]

with invertible costate \(U\).

This is substantially stronger than general two-layer balance. Furthermore, the theorem establishes one-step preservation for arbitrary step size and decay, not invariance of the orthogonal-scaled subclass under indefinite iteration. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/main/TheoryLab/NNSubRiemannian/E07OptimizerEquilibrium.lean))

Here is an explicit counterexample to the stronger baseline claim.

Take

\[
W_1=W_2=S=\operatorname{diag}(2,1),
\quad
U=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
\]

Initially, balance is exact. Both ordinary polar directions are \(U\), because

\[
\operatorname{polar}(SU)
=\operatorname{polar}(US)=U.
\]

With the repository's positive-step convention,

\[
W_1'=W_2'=S+\eta U.
\]

But

\[
\begin{aligned}
C_{\rm bal}'
&=(S+\eta U)(S+\eta U)^\top
 -(S+\eta U)^\top(S+\eta U)\\
&=2\eta(US-SU)\\
&=-2\eta
\begin{pmatrix}0&1\\1&0\end{pmatrix}
\ne0.
\end{aligned}
\]

**Ordinary, unpreconditioned Muon already breaks general balance at first order.**

The O45 witness correctly isolates an additional second-order breakdown at the identity, where ordinary Muon would preserve balance. That is its precise contribution.

Nor does the O45 witness establish vertical fiber drift or holonomy. At the identity, both layer increments equal \(UR\), which is itself a horizontal tangent direction for the ordinary matrix-product realization. The imbalance appears through the quadratic Euler remainder.

A failure of a discrete conservation law is not automatically evidence of a vertical tangent component.

---

## 2. ⚖️ First-Principles Critique of Core Assumptions & Architecture

### 2.1 The framework conflates five different geometries

P01 repeatedly treats the following as if they represented a single mathematical structure:

1. Input second moment \(C=\mathbb E[xx^\top]\).
2. Gradient-noise covariance.
3. Loss Hessian.
4. Fisher/Gauss–Newton geometry.
5. The norm defining the optimizer's instantaneous update budget.

These are different objects. Their approximate alignment is an empirical or model-dependent property requiring a theorem.

Even under K-FAC,

\[
F\approx C\otimes C_\delta
\]

induces a **Frobenius-type quadratic geometry**

\[
\|C_\delta^{1/2}DC^{1/2}\|_F^2.
\]

Replacing the Frobenius norm by an operator norm and discarding the left factor is a deliberate geometric modification, not a consequence of K-FAC.

Similarly, an isotropic RMS-to-RMS norm does not require that the actual input distribution be isotropic. It is a distribution-independent worst-case budget.

The weighted spectral oracle is also not a novel discovery of P01 or O45. GO-MUON already establishes the more general matched two-sided oracle, including its rank-deficient selection issue and a cached-geometry analysis. Toner explicitly attributes its matched result to that work. ([arxiv.org](https://arxiv.org/abs/2608.09763))

**The prospective novelty is the asymmetric mismatch, quantitative oracle degradation, and resulting dynamics—not the matched coordinate pullback.**

### 2.2 The assumed stochastic noise law does not follow from the quadratic model

This is the most serious problem in the positive audit.

Consider Gaussian linear regression,

\[
x\sim N(0,C),\qquad
y=w_*^\top x+\varepsilon,
\]

where \(\varepsilon\) is independent, centered, with variance \(\sigma_\varepsilon^2\).

Let \(e=w-w_*\). The single-example gradient is

\[
g=x(x^\top e-\varepsilon).
\]

Gaussian fourth-moment calculation gives

\[
\boxed{
\operatorname{Cov}(g)
=
(e^\top Ce+\sigma_\varepsilon^2)C
+
Cee^\top C.
}
\]

Therefore,

\[
C^{-1/2}\operatorname{Cov}(g)C^{-1/2}
=
(e^\top Ce+\sigma_\varepsilon^2)I
+
C^{1/2}ee^\top C^{1/2}.
\]

The extra rank-one term remains.

Thus even in the simplest Gaussian regression model proposed by P01, the stochastic gradient is not generally whitened at \(a=1/2\).

The approximation is justified near a well-specified optimum with dominant independent homoscedastic residual noise, or under an explicit exogenous covariance assumption.

Furthermore, Toner's actual damped factor satisfies

\[
H_{1/2}CH_{1/2}
=
\bar c\,C(C+\epsilon\bar c I)^{-1},
\]

which is not exactly isotropic for non-scalar \(C\) and positive damping. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

There is a deeper conceptual problem: multiplying an individual mode's signal and noise by the same positive scalar leaves its pre-polar signal-to-noise ratio unchanged.

Any benefit of \(a=1/2\) must arise through **cross-mode competition inside the nonlinear polar operation**, not direct improvement of individual mode SNR.

O45's whitening identity establishes none of that competition.

### 2.3 The batch-size explanation is currently circular

`O05.critical_batch_size_and_pareto_law` optimizes a scalar quadratic lower bound on expected SGD progress:

\[
\eta g^2-\frac L2\eta^2(g^2+\sigma^2/B).
\]

It then derives a hyperbolic efficiency law under the assumed proxy. It does not analyze stochastic polar updates. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/main/TheoryLab/NNSubRiemannian/O05AdaptiveAndCriticalBatch.lean))

The proposed transfer fails immediately in the noise-dominated limit:

\[
\operatorname{polar}(B^{-1/2}\Xi)
=\operatorname{polar}(\Xi).
\]

Consequently, the stochastic polar update need not have variance decaying as \(1/B\), even when the gradient estimator does.

P01 additionally contradicts itself: §1.3 claims preconditioning **raises** the critical batch size, whereas the support matrix claims it **reduces** it.

Neither direction follows from O05.

There is relevant empirical evidence beyond the paper's formal analysis: the authors' accompanying research blog reports noise-placement interventions in which adding noise in low-energy directions substantially reduces the matched-preconditioning advantage. That supports investigating directional noise sensitivity, but does not establish the proposed \(a=1/2\) mechanism or critical-batch law. ([mohamad-amin.github.io](https://mohamad-amin.github.io/blog/toner/))

The reported 22.5% token-saving estimate also depends on a transferred efficiency model and extrapolation. The paper's own sensitivity analysis gives alternative estimates of 20.1–26.4%, without quantifying seed variability. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

### 2.4 The most important missing distinction: optimizer geometry versus optimizer dynamics

The non-monotonicity theorem does not imply rotational training trajectories.

For the deterministic quadratic

\[
L(W)=\tfrac12\|(W-W_*)C^{1/2}\|_F^2
\]

with fixed geometry, exact polar, no momentum and no WD, write \(E=W-W_*\). The update is

\[
E_{t+1}
=
E_t-\eta\operatorname{polar}(E_tC^{1-a})C^{-b}.
\]

Now define

\[
Y_t=E_tC^b.
\]

Then, for arbitrary matrix dimensions and without any commutation assumption on \(E_t\),

\[
\boxed{
Y_{t+1}
=
Y_t-\eta\operatorname{polar}
\left(Y_tC^{1-a-b}\right).
}
\]

This is an exact conjugacy to ordinary polar descent on a different right-quadratic geometry.

Its consequences are decisive:

- For every pair satisfying \(a+b=1\), the transformed dynamics are isotropic polar descent.
- The deterministic transformed curvature depends on the exponent sum, not independently on the asymmetry.
- The line \(a=b\) has no special dynamical status in this transformed quadratic model.
- A nonzero curl in momentum space does not establish a new dynamical instability.

The continuous-time version is even clearer:

\[
\frac{d}{dt}L(W_t)
=
-\langle\nabla L(W_t),D_{a,b}(\nabla L(W_t))\rangle_F<0
\]

away from the optimum. Nonconstant periodic orbits are impossible in this setting.

Conversely, discrete two-cycles already occur without asymmetry:

\[
x_{t+1}=x_t-\eta\operatorname{sign}(x_t),
\qquad 0<x_0<\eta.
\]

O46 must therefore distinguish **ordinary fixed-step polar overshoot** from any genuinely new asymmetry-induced effect.

There is a related overstatement in the O44 transfer. Its actual theorem assumes a restricted step size, a positive initial determinant, and a nonzero traceless-symmetric component, with a conclusion of hitting \(\det R_t\le0\), not necessarily crossing strictly below zero. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/main/TheoryLab/NNSubRiemannian/O44NonAlignedAndMomentumMuon.lean))

Whitening does not eliminate the underlying two-dimensional polar fact that a positive-determinant orthogonal update is a rotation and therefore has zero traceless-symmetric component. It changes the coordinates in which that freezing occurs.

### 2.5 The time-dependent coordinate objection is only half correct

The product-rule identity

\[
\dot W=\dot{\widetilde W}R+WR^{-1}\dot R
\]

is correct. But it is not evidence that Algorithm 1 accidentally omitted a physical drift force.

Toner explicitly defines a raw-coordinate optimization algorithm with evolving input statistics rather than claiming exact equivalence to a single fixed-coordinate optimizer throughout training. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

The exact discrete transformation is

\[
\widetilde W_{t+1}
=
(\widetilde W_t+\Delta W_tR_t^{-1})
R_tR_{t+1}^{-1}.
\]

Likewise, if raw momentum satisfies \(P_t=\mu P_{t-1}+G_t\), its transformed representation obeys

\[
P_tH_t=
\mu(P_{t-1}H_{t-1})H_{t-1}^{-1}H_t+G_tH_t.
\]

The transport is already implicit in recomputing the current transformed momentum from the raw state.

The genuinely difficult issue arises with nonlinear optimizer states, particularly Adam's second moment. A diagonal second-moment representation generally cannot be transported exactly under a dense change of basis without reconstructing discarded cross moments.

That is the right structural obstruction to pursue.

### 2.6 The mean-spike interpretation confuses feature means and token means

Appendix E.1 reports that at a particular checkpoint of the 130M Muon-trained model, the mean contribution

\[
\frac{(q_1^\top\bar x)^2}{c_1}
\]

is 96.3–98.4% across attention layers 2–32. The reduction from 140.1 to 18.8 concerns layer 16 specifically. The paper also reports persistence of gains under architecture modifications targeting attention and residual sinks. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

The criticism that a mean-only preconditioner has not been isolated is legitimate.

The claimed explanation through A15 and D03 is not.

A15 studies the within-token scalar feature mean

\[
\mu_{\rm feature}(x)=\frac1d\sum_j x_j,
\]

while the empirical spike concerns the across-token vector mean

\[
\bar x=\mathbb E_{\rm token}[x].
\]

These are different quantities. A representation can have zero feature mean for every token and an arbitrarily strong common vector offset across tokens. LayerNorm need not remove that offset.

Moreover, D03's mean-conservation result assumes symmetric token-averaging dynamics. Causal attention with learned value projections does not generally satisfy that model. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/main/TheoryLab/NNSubRiemannian/A15MoDGELURMSNorm.lean))

The proposed computational saving also needs correction:

- Estimating and storing a mean direction costs \(O(n)\) per input vector and \(O(n)\) storage.
- Applying a rank-one correction to an \(m\times n\) gradient costs \(O(mn)\), not \(O(n)\).
- Full factor computation costs \(O(n^3)\), independently of the additional factor-application cost.

The wide MLP down-projection accounts for \(64/67\) of the cubic factor-computation term in Marin, but the paper explicitly derives its projector-dependent response. This is an opportunity for deeper analysis, not a missing mathematical case. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

### 2.7 Pre-formalization verdict on the four queued conjectures

**O46 — Highest research potential; currently underspecified.**

The deterministic conjugacy above already resolves a substantial portion of the proposed mystery.

A Pareto frontier requires explicit objectives: expected loss decrease, asymptotic risk, stationary variance, time-to-accuracy, or compute-normalized progress. These are inequivalent.

There is also no universal \(b_{\max}(\kappa)\) independent of learning rate, decay coefficient, normalization, damping, and spectral multiplicities.

**Recommendation:** retain the non-aligned discrete-dynamics problem, but separate it from the stochastic hyperparameter-selection problem.

**O47 — Part (a) repairable; part (b) false under the natural interpretation.**

For fixed right preconditioners \(R_1,R_2\), at \(W_1=W_2=I\), choosing an arbitrary orthogonal costate \(U\) forces the second-order balance condition

\[
UR_1^2U^\top=R_2^2.
\]

Requiring this for every \(U\) forces \(R_1=R_2=cI\).

This gives a clean universal obstruction.

However, the proposed metric-coupled balance is simply ordinary balance in the transformed factors

\[
Z_1=G^{-1}W_1R_{\rm in}^{-1},
\qquad
Z_2=R_{\rm out}W_2G.
\]

If the proposed update reduces to ordinary Muon when the metrics are identity, the counterexample in §1.7 disproves universal preservation.

**Recommendation:** pause the positive preservation claim. A meaningful replacement must specify a new update, an explicit balancing retraction, or a restricted invariant manifold.

**M37 — Two elementary identities bundled with an unsupported slowdown theorem.**

For fixed SPD layer metrics, defining

\[
B_\ell=C_{\ell+1}^{-1/2}W_\ell C_\ell^{1/2}
\]

immediately gives telescoping composition. Applying M01 to the transformed chain is largely a coordinate substitution, not a new theory.

For the exact spiked model,

\[
C=\sigma^2I+\mu^2uu^\top,\qquad \|u\|=1,\quad\sigma>0,
\]

functional calculus gives

\[
C^{-a}
=
\sigma^{-2a}\left[
I-
\left(1-(1+\mu^2/\sigma^2)^{-a}\right)uu^\top
\right].
\]

The rank-one equivalence is immediate, including the necessary scalar factor. Isotropy of the orthogonal compression alone is insufficient unless \(u\) is also an eigenvector.

The claimed exact \(\mu/\sigma\) slowdown is false in general. For example, with \(E_0=I\) and diagonal \(C\succ0\),

\[
\operatorname{polar}(E_0C)=I
\]

regardless of \(\mu/\sigma\). Every tail coordinate receives the same raw parameter step.

**Recommendation:** demote the two identities. Replace the slowdown target with a perturbation or statistical-performance theorem.

**D43 — False as a universal finite-time SNR theorem.**

The strongest direct counterargument is stochastic.

Suppose \(O_tq_i\) are centered, temporally independent innovations with second moment \(v_i\), and keep the geometry fixed. For \(0<d_i<2\),

\[
\begin{aligned}
\lim_{t\to\infty}\mathbb E\|W_tq_i\|^2
&=
\frac{\eta^2s^2r_i^2v_i}
{1-(1-\eta\lambda r_i^2)^2}\\
&=
\boxed{\frac{\eta s^2v_i}
{\lambda(2-\eta\lambda r_i^2)}}.
\end{aligned}
\]

The leading \(r_i^2\) dependence cancels.

For small learning rates, the stationary variance is approximately independent of \(r_i\). At larger learning rates, increasing \(r_i\) can actually increase it.

Even at the first step from zero, the tail response scales as \(\eta s r_i\), which is larger than the isotropic response whenever \(r_i>1\).

**The inverse deterministic envelope and stochastic variance filtering are fundamentally different phenomena.**

O41's spiked-gradient comparison also concerns a particular diagonal gradient and normalized-Frobenius baseline, not a theorem about stochastic activation-covariance tail modes. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/main/TheoryLab/NNSubRiemannian/O41MuonMultiStepTrajectories.lean))

D43 requires a genuine signal model, gradient-feedback dynamics, a noise model, matched comparison budgets, and a defined SNR observable.

---

## 3. 🧭 Top 3 High-Leverage Blind Spots

### 1. A joint stochastic theory of nonlinear matrix update oracles

**Priority: highest. Pillars O × D × M.**

Current primitives primarily handle either scalar stochastic-gradient variance or deterministic spectral operators. Their composition is the missing mathematics.

The required object is a conditional stochastic oracle

\[
D_t=
\mathcal P\big((G_t+Z_t)H_t\big)R_t,
\]

where \(Z_t\), the empirical activation covariance, and the momentum state may be statistically dependent.

The library should support quantitative bounds on

\[
\mathbb E[\langle G_t,D_t\rangle\mid\mathcal F_{t-1}],
\qquad
\mathbb E[\|D_tC_t^{1/2}\|_F^2\mid\mathcal F_{t-1}].
\]

Together, these determine the exact expected one-step progress on a quadratic:

\[
\mathbb E[\Delta L]
=
-\eta\,\mathbb E\langle G,D\rangle
+\frac{\eta^2}{2}
\mathbb E\|DC^{1/2}\|_F^2.
\]

The essential difficulties are:

- nonlinear normalization bias;
- dependence between preconditioner estimation and gradient noise;
- row-space leverage for wide matrices;
- singular-value-dependent sensitivity;
- momentum-induced temporal correlations.

This would connect the optimizer pillar to empirical batch-size, preconditioning, and noise-location studies without assuming their conclusions.

### 2. Noncommuting, time-varying matrix recurrences with quantitative implementation error

**Priority: highest. Pillars O × D.**

The common structure behind shaped WD, stale K-FAC, EMA covariance estimates, rotating Hessians, approximate whitening, and momentum is

\[
X_{t+1}=X_tA_t+B_t,
\qquad [A_t,A_s]\ne0.
\]

The library needs a reusable theory of:

- ordered matrix-product contractions;
- moving quadratic metrics;
- variation-dependent amplification;
- spectral projector drift;
- operator-norm versus Frobenius-norm reachable sets;
- nonlinear oracle approximation coupled to the recurrence.

Exact polar analysis alone is particularly brittle. Toner's practical nanoGPT implementation uses finite Newton–Schulz iterations, and recent primary work shows that finite polar approximations can qualitatively alter dynamics on simple quadratics. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

A key distinction:

\[
\mathcal P(X)=U\operatorname{diag}(1_{\sigma_i>0})V^\top,
\]

whereas finite polynomial orthogonalization gives

\[
\mathcal P_k(X)
=
U\operatorname{diag}(p_k(\sigma_i))V^\top
\]

after the appropriate normalization.

The latter need not have operator norm at most one and can strongly suppress very small singular directions.

Consequently, O45's exact-polar geometry and its `SpecLe O 1` recurrence hypothesis do not automatically transfer to Algorithm 1.

### 3. A realization-level composition theorem connecting local update geometry to end-to-end loss

**Priority: high. Pillars A × M × C × O.**

The current framework frequently moves directly from a layer-local norm theorem to claims about deep-network stability, representation learning, or sample efficiency.

The missing primitive is an end-to-end perturbation decomposition with controlled remainder:

\[
f_{\theta+\Delta\theta}(x)-f_\theta(x)
=
\sum_{\ell=1}^{L}
J_{\ell\to L}(x)\Delta W_\ell h_{\ell-1}(x)
+\mathcal R(x).
\]

The central quadratic form involves cross-layer terms

\[
\mathbb E\left[
\left\langle
J_{\ell\to L}\Delta W_\ell h_{\ell-1},
J_{k\to L}\Delta W_k h_{k-1}
\right\rangle
\right],
\]

not merely the separate quantities

\[
\|\Delta W_\ell C_\ell^{1/2}\|_{\rm op}.
\]

This is where the sub-Riemannian, architecture, and optimizer pillars should genuinely meet.

The target should distinguish:

- function-changing and function-preserving parameter directions;
- first-order horizontal motion and second-order discretization drift;
- local activation perturbation and propagated output perturbation;
- training-distribution and held-out-distribution geometry.

Without this bridge, the framework risks becoming a large catalogue of individually correct local inequalities whose relationship to learned functions is unspecified.

---

## 4. 📋 Actionable Handoff Block (Ready to Paste Back into the Research System)

**Immediate repository decisions**

| Item | Action |
|---|---|
| `P01 §1.2–1.3` | Replace causal explanations with explicitly conditional stochastic hypotheses. |
| `P01 §2.1` | Remove the contradiction claim. Retain the inverse eigenmode-envelope calculation. |
| `P01 §2.2` | Add the weighted-monotonicity identity and the sharp approximate-oracle factor. |
| `P01 §2.4` | Withdraw the O38 defeat claim. Correct the effective exponent to \(1/2\) in the idealized frozen AdamT model. |
| `P01 §2.5` | Reclassify wide-matrix treatment as an acknowledged limitation rather than an analytical omission. |
| `P01 §3` | Delete the false global inverse operator-norm bound. Distinguish \(d=2\) from \(d>2\). |
| `B01` | Mark **PARTIAL** until the arbitrary-dimensional monotonicity biconditional is exported. |
| `B02` | Rename to “fixed-geometry eigenmode envelope and homogeneous instability.” |
| `B03` | Rename to “power whitening under proportional covariance.” |
| `B04` | Retain the existential counterexample; remove general balance-preservation implications. |
| `O45` | Keep the source-alignment theorem, differential obstruction, and symbolic balance witness. Demote scalar bookkeeping. |
| `O46` | Replace with the precise discrete mode-selection problem below. |
| `O47` | Pause positive all-order preservation; retain the universal obstruction as a standalone lemma. |
| `M37` | Remove the exact slowdown claim. Archive static metric conjugation and exact spike functional calculus as supporting lemmas. |
| `D43` | Withdraw universal SNR improvement. Replace with a moving-geometry amplification problem. |

**Refactor rules**

- Introduce separate `IsSupportPolar`, `IsCanonicalPolar`, and `IsApproxSpectralOracle` interfaces.
- Consolidate O15/O41/O45 affine-contraction arguments into a single normed-space recurrence primitive.
- Require every trajectory theorem to specify optimizer state, initialization, geometry evolution, polar selection, and step schedule.
- Require every P-track support/attack entry to carry one evidence tag: `EXACT_INSTANCE`, `CONDITIONAL_TRANSFER`, `COUNTEREXAMPLE`, `EMPIRICAL_HYPOTHESIS`, or `ANALOGY`.
- Do not count arithmetic witnesses, coordinate substitutions, or intersections of independently defined parameter equalities as flagship discoveries.
- Use fully qualified module names or stable identifiers during renumbering. `CONJECTURES.md` currently contains both a historical acceleration entry and the newly queued asymmetric-polar entry under O46. ([raw.githubusercontent.com](https://raw.githubusercontent.com/Qiwei-Di123/theory-lean-lab/main/topics/01_nn_subriemannian/CONJECTURES.md))

**Exactly three replacement conjectures for `CONJECTURES.md`:**

### Conjecture 1 — `O46-R`: Generic two-cycle selection in wide asymmetric polar descent

**Target pillar:** `O` — `O41 × O44 × O45 × E07`  
**Research priority:** P0  
**Difficulty:** High

**Exact mathematical claim.**

Let \(1\le m<n\), \(C\succ0\), and let \(H,R\succ0\) be fixed spectral functions of \(C\). Let \(\eta,\lambda,s>0\), and define

\[
\Lambda=\eta\lambda R^2,\qquad
K=RCH,\qquad
B=2I-\Lambda.
\]

Assume

\[
0\prec\Lambda\prec I
\]

and that \(KB^{-1}\) has simple spectrum.

Consider the deterministic zero-target quadratic iteration with canonical polar:

\[
W_{t+1}
=
W_t(I-\Lambda)
-\eta s\,\operatorname{polar}(W_tCH)R.
\]

Set \(Y_t=W_tR^{-1}\). Then for Lebesgue-almost every \(W_0\), there exists a row-isometry \(P_\infty\in\mathbb R^{m\times n}\) such that

\[
P_\infty P_\infty^\top=I_m,
\]

\[
P_\infty^\top P_\infty
=
\Pi_{\mathrm{top}\,m}(KB^{-1}),
\]

and

\[
\boxed{
(-1)^tY_t
\longrightarrow
\eta s\,P_\infty B^{-1}.
}
\]

In particular, the asymptotic behavior is a two-cycle selecting the top \(m\) effective modes, rather than arbitrary rotational recurrence induced by \(a\ne b\).

**Why grounded in real ML.**

This directly addresses Toner's wide down-projections, asymmetric input geometry, shaped decay, and fixed-step oscillations. It goes beyond existing quadratic nonconvergence results by identifying the selected limiting subspace and amplitude. Related alternating-sign techniques occur in the analysis of quadratic SAM dynamics. ([arxiv.org](https://arxiv.org/abs/2610.27747))

**Suggested mathematical entry point.**

The transformed recurrence is

\[
Y_{t+1}=Y_t(I-\Lambda)-\eta s\,\operatorname{polar}(Y_tK).
\]

With \(Z_t=Y_tK^{1/2}\), define the convex even function

\[
g(Z)=\tfrac12\|Z\Lambda^{1/2}\|_F^2
+\eta s\|ZK^{1/2}\|_*.
\]

Then

\[
Z_t-Z_{t+1}\in\partial g(Z_t).
\]

The potential

\[
V(Z)=\|Z\|_F^2-g(Z)
\]

satisfies

\[
V(Z_{t+1})-V(Z_t)
\le
-\tfrac12\|(Z_t+Z_{t+1})\Lambda^{1/2}\|_F^2.
\]

Thus asymptotic sign reversal is accessible through a direct Lyapunov argument. The genuinely difficult work is convergence to one orbit and exclusion of nonprincipal invariant subspaces.

**Subtlest hidden assumption:** Full-row-rank initialization does not automatically establish full-row-rank trajectories or avoidance of lower-dimensional stationary sets. The almost-everywhere argument must explicitly handle the nonsmooth rank-deficient locus. Nonzero targets and momentum are separate extensions.

### Conjecture 2 — `D43-R`: Sharp operator amplification under moving shaped weight decay

**Target pillar:** `D` — `O15 × O41 × O45 × O39`  
**Research priority:** P0  
**Difficulty:** Medium-high

**Exact mathematical claim.**

Fix \(T\ge1\), \(\Gamma\ge1\), and \(0<\eta\lambda<1\), \(s>0\). Consider arbitrary finite positive dimensions and the recurrence

\[
W_{t+1}
=
W_t(I-A_t)-\eta sO_tR_t,
\qquad W_0=0,
\]

where

\[
A_t=\eta\lambda R_t^2,\qquad
R_t\succ0,\qquad
0\prec A_t\preceq I,
\]

\[
\operatorname{tr}(R_t^2)=n,\qquad
\|O_t\|_{\rm op}\le1.
\]

Assume controlled one-sided relative metric variation:

\[
A_{t+1}\preceq\gamma_t A_t,\qquad
\gamma_t\ge1,\qquad
\prod_{t=0}^{T-2}\gamma_t\le\Gamma.
\]

Define the worst-case normalized terminal amplification

\[
\mathcal A(T,\Gamma)
=
\sup_{m,n,R_\bullet,O_\bullet}
\frac{\lambda}{s}
\|W_TR_{T-1}\|_{\rm op}.
\]

Then there exists a universal constant \(c>0\) such that

\[
\boxed{
c\sqrt{\Gamma\log(1+T/\Gamma)}
\le
\mathcal A(T,\Gamma)
\le
\sqrt{2\Gamma\log(1+T/\Gamma)}.
}
\]

In particular, frozen geometry has worst-case amplification of order \(\sqrt{\log(1+T)}\) when dimension and spectral range are unrestricted.

**Why grounded in real ML.**

This replaces the false operator-norm absorbing ball with a quantitative stability theorem for adaptive, potentially noncommuting preconditioning. The frozen case connects directly to established sharp quadratic gradient-descent path-length bounds; the moving case is the substantive extension. ([jmlr.org](https://www.jmlr.org/papers/volume22/19-979/19-979.pdf))

**Suggested mathematical entry point.**

Normalize

\[
F_t=\frac{\sqrt{\lambda/\eta}}sW_t.
\]

Then

\[
F_{t+1}=F_t(I-A_t)-O_tA_t^{1/2}.
\]

For a terminal unit test vector \(v\), propagate backward:

\[
y_0=A_{T-1}^{1/2}v,
\qquad
y_{k+1}=(I-A_{T-1-k})y_k.
\]

Writing

\[
b_k=\|A_{T-1-k}^{1/2}y_k\|,
\]

the desired upper bound reduces to establishing

\[
\sum_{k<T}b_k^2\le1,
\qquad
\sum_{k<T}(k+1)b_k^2\le\Gamma
\]

through ordinary and inverse-metric energy dissipation.

For the lower bound, investigate geometrically separated eigenmode timescales with an admissible terminal metric change.

**Subtlest hidden assumption:** The lower bound is a worst-case statement over dimensions, spectra, and admissible forcing. It is not a prediction that a learned gradient sequence realizes adversarial forcing. Fixed dimension, fixed damping, and bounded condition number can substantially tighten it.

### Conjecture 3 — `M37-R`: Rectangularity-dependent optimal preconditioning and a batch-size no-go theorem

**Target pillar:** `M` — `M01 × O05 × O07 × O45`  
**Research priority:** P0  
**Difficulty:** Medium-high

**Exact mathematical claim.**

Let \(C\succ0\) be non-scalar. Let \(X,Z\in\mathbb R^{m\times n}\) have independent standard Gaussian entries, independent of each other. Interpret \(X\) as the current loss-energy error,

\[
X=(W-W_*)C^{1/2}.
\]

For batch size \(B\ge1\), noise strength \(\tau>0\), and fixed \(0\le b<1/2\), define

\[
G_B=(X+\tau B^{-1/2}Z)C^{1/2},
\]

\[
D_{a,b}
=
\operatorname{polar}(G_BC^{-a})C^{-b},
\qquad a\in[0,1].
\]

For deterministic step size \(h>0\), define expected post-step risk

\[
\mathcal R_B(a,h)
=
\frac12\mathbb E
\|X-hD_{a,b}C^{1/2}\|_F^2.
\]

Let

\[
\mathcal S_B(h)
=
\arg\min_{a\in[0,1]}\mathcal R_B(a,h).
\]

Then:

- **Tall or square regime:** if \(m\ge n\),

  \[
  \mathcal S_B(h)=\{b\}.
  \]

- **Wide regime:** if \(m<n\),

  \[
  \mathcal S_B(h)\subset(b,1].
  \]

- **Batch comparative statics:** for fixed \(h\) and \(B_2>B_1\),

  \[
  \max\mathcal S_{B_2}(h)
  \le
  \min\mathcal S_{B_1}(h).
  \]

- **Learning-rate-optimized no-go:** the set

  \[
  \arg\min_{a\in[0,1]}
  \inf_{h>0}\mathcal R_B(a,h)
  \]

  is independent of \(B\).

**Why grounded in real ML.**

This isolates whether Toner's stronger-inner-than-outer optimum could arise solely from rectangular matrix geometry and the proposed proportional Gaussian noise model.

It predicts a meaningful asymmetry advantage on wide matrices, but also predicts that the simplified one-step Gaussian model cannot explain a shift toward larger optimal inner exponents at larger batch sizes after unrestricted learning-rate tuning. The empirical shift is reported in Toner's exponent sweeps. ([arxiv.org](https://arxiv.org/pdf/2612.47176v1))

**Suggested mathematical entry point.**

Let \(N\) be a standard Gaussian matrix and define

\[
P_a=\operatorname{polar}(NC^{1/2-a}).
\]

Gaussian conditioning reduces the risk to

\[
\mathcal R_B(a,h)
=
\frac{mn}{2}
-h(1+\tau^2/B)^{-1/2}f(a)
+\frac{h^2}{2}g(a),
\]

where

\[
f(a)=\mathbb E\langle NC^{1/2-b},P_a\rangle_F,
\]

\[
g(a)=\mathbb E\operatorname{tr}
(C^{1-2b}P_a^\top P_a).
\]

The alignment term is maximized at \(a=b\). The decisive object is therefore the wide-matrix projector

\[
\Pi_a=P_a^\top P_a.
\]

In the eigenbasis of \(C\), its associated curvature cost satisfies the derivative identity

\[
g'(a)=-
\mathbb E\sum_{i,j}
(c_i^{1-2b}-c_j^{1-2b})
(\log c_i-\log c_j)
|(\Pi_a)_{ij}|^2.
\]

For wide matrices, this is strictly negative under the stated Gaussian and non-scalar assumptions. For full-column-rank matrices, \(\Pi_a=I\), so the curvature cost is constant.

This provides a concrete route to a geometry-dependent explanation of asymmetric preconditioning, rather than assuming that whitening is automatically optimal.

**Subtlest hidden assumption:** The Gaussian model imposes isotropic loss-energy errors and a common proportional covariance structure on signal and noise. Real training violates both through learned representations, nonstationary momentum, data-dependent covariance estimation, and heterogeneous teacher spectra. The no-go conclusion is scientifically useful precisely because it identifies which simplified explanation is insufficient.

**Final research sequencing:** formalize the general weighted-monotonicity and sharp alignment results first, then `M37-R`, then `D43-R`, and finally the generic convergence component of `O46-R`. Do not resume O47's positive preservation claim until the ordinary-Muon counterexample has been explicitly incorporated into the specification.
