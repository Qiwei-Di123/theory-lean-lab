# Topic 01: Neural Network Sub-Riemannian Geometry & Holonomy Drift

> Origin: Distilled from the user's mathematical exploration (`Discuss neural network mathematical essence`).

## 1. Core Setting
A neural network architecture specifies a realization map from continuous parameters to functions:
$$\Phi : \Theta \subseteq \mathbb{R}^P \to \mathcal{F}(X, Y)$$
Under gradient evolution for an arbitrary loss $\mathcal{L}_t$ with costate / functional gradient $u(t) = -\nabla_f \mathcal{L}_t(f) \in L^2(\mu)^*$, parameter evolution is a **driftless control-affine system**:
$$\dot\theta(t) = D\Phi(\theta(t))^* u(t) =: X_{u(t)}(\theta(t)), \qquad y(t) = \Phi(\theta(t)).$$

## 2. Decomposition & Vertical Second-Order Coupling Tensor
At any regular parameter $\theta \in \Theta$:
- **Vertical fiber (gauge / internal representation space)**: $V_\theta := \ker D\Phi(\theta)$
- **Horizontal distribution (instantaneous gradient directions)**: $H_\theta := \operatorname{im} D\Phi(\theta)^* = V_\theta^\perp$
- **NTK / 2nd-order kernel**: $K_\theta^{(2)}(a, b) := \langle X_a(\theta), X_b(\theta) \rangle_\Theta$
- For $h_a(\theta) = \langle a, \Phi(\theta) \rangle$, define the **vertical second-order coupling tensor**:
$$S_\theta(a, b) := P_{V_\theta}\big((\nabla^2 h_a(\theta)) X_b(\theta)\big) = S_\theta^+(a, b) + S_\theta^-(a, b)$$
where $S_\theta^+$ is symmetric in $(a, b)$ and $S_\theta^-$ is skew-symmetric in $(a, b)$.

## 3. Core Theoretical Claims to Test & Verify in Lean 4
1. **Closure / Riemannian Submersion**: Gradient flow closes locally on $M = \Phi(\Theta)$ iff $S_\theta^+ \equiv 0$.
2. **Holonomy & 2nd-Order Feature Learning**: Vertical Lie bracket $P_V[X_u, X_v] = -2 S_\theta^-(u, v)$, and a small control loop shifts $K_\theta^{(2)}$ by $-4\,\delta A\,\langle S_\theta^+, S_\theta^-\rangle_\Theta$.
3. **Mirror Descent / Hessian Geometry Obstruction**: On closed invertible regions ($g = (K^{(2)})^{-1}$), $P_H[X_u, X_v] \equiv 0 \iff g = \nabla^2 \psi$ (static mirror-descent potential exists).
4. **2-Layer Matrix Factorization ($\Phi(W_1, W_2) = W_2 W_1$) Trichotomy**: Exact Lyapunov equation $\{M_s, W_1 W_1^\top + W_2^\top W_2\} = [C, M_a]$ with imbalance $C = W_1 W_1^\top - W_2^\top W_2$, separating diagonal linear, balanced ($C = cI_r$), and unbalanced ($C \neq cI_r$) regimes.
5. **RMSNorm / LayerNorm Radial Fiber Theorem**: Radial vertical direction $V_{\text{rad}} = (W, 0)$ satisfies $\langle V_{\text{rad}}, S^+ \rangle = -K_W^{(2)}$ and $\langle V_{\text{rad}}, S^- \rangle \equiv 0$.

## 4. Guardrails for Formalization
- Start with finite-dimensional real Euclidean / matrix settings (`Fin n`, `Matrix`, `EuclideanSpace`) where every derivative and inner product is completely rigorous and checkable in Mathlib4 without axiomatizing infinite-dimensional manifolds.
- Never hide smoothness, full-rank, or invertibility assumptions — make every required hypothesis explicit in both Lean and `DIGEST.md`.
- **No Castles in the Air (Grounding Guardrail)**: Every new conjecture must correspond to a genuine neural-network component, optimization mechanism, or observable phenomenon, and serve as a reusable primitive for building rigorous counterparts to real ML papers later. Always include concrete finite-dimensional witnesses (and sharp counterexamples when regularity assumptions fail).

## 5. Five-Pillar Foundation Roadmap (Balanced Theory Library)
To build a comprehensive, well-balanced foundation library rather than over-specializing in a single sub-branch, exploration follows these five pillars and strict priority rules:

1. **Pillar 1 — General Sub-Riemannian Base (`C03–C06, E06`)**: *Established* for Euclidean gradient flow; generalize to non-Euclidean steepest descent in Pillar 3 (`F05`).
2. **Pillar 2 — Pure Linear Matrix Factorization Geometry (`C01–C02, E05, E09–E24`, optional wrap-up `E25`)**: **CLOSED / COMPLETE**. Do **NOT** queue further pure linear matrix-cone or curvature extensions (`E26+`) unless directly required to close a lemma in another pillar.
3. **Pillar 4 — PRIORITY 1: Nonlinear & Core Architecture Primitives (`F01–F03`)**:
   - `F01`: Softmax Information Geometry & Attention Coupling (Fisher-Rao, log-sum-exp, entropy collapse vs. QK-Norm lower bounds).
   - `F02`: Multi-Neuron Nonlinear Competition (`m ≥ 2` cross-neuron `S⁺/S⁻`, symmetry-breaking bifurcation, feature specialization).
   - `F03`: Deep Residual Chains / ResNet Propagation & Branch-Scaling Geometry (`1/√L` vs. `1/L`, non-degenerate NTK, bounded curvature vs. product networks).
4. **Pillar 3 — PRIORITY 2: Stateful Optimizers, Non-Euclidean Geometry & Large-Step Stability (`F04–F06`)**:
   - `F04`: Heavy-Ball Momentum & Stateful EMA AdamW Equilibrium Dynamics.
   - `F05`: Non-Euclidean Steepest-Descent Sub-Riemannian Framework (Muon / Finsler / `ℓ_∞` base & artificial rotational speedup).
   - `F06`: Large-Step Stability & Edge of Stability (EoS) Self-Stabilization Boundary.
5. **Pillar 5 — PRIORITY 3 (Interleaved): Long-Time Dynamics Tools (`F07` + interleaved lemmas)**:
   - Upgrade instantaneous/local derivatives to global-in-time ODE bounds: saddle escape timescales (staircase learning) and slow-manifold drift along zero-loss fibers (late-stage implicit regularization / Grokking counterpart).
