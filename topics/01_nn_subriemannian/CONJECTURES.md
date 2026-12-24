# Conjecture & Verification Queue — Topic 01 (`01_nn_subriemannian`)

Legend:
- `🟢 VERIFIED` — `lake build` 0 sorry, 0 custom axioms, and Auditor confirmed `MATCHES`
- `🟡 NEEDS_FIX` — Lean exposed a missing hypothesis, sign error, or gap in the informal derivation
- `🔴 REFUTED` — Concrete counterexample found (disproved)
- `⚪ QUEUED` — Ready for the next exploration/verification round

---

## Tier 1: Finite-Dimensional Core Identities (Start Here)

- [x] `🟢 VERIFIED` **C01 — Matrix Factorization $W_2 W_1$ Balance Conservation & Imbalance Invariance**:
  For $\Phi(W_1, W_2) = W_2 W_1$, prove the exact algebraic identity that along any horizontal (gradient-flow) tangent vector $(\dot W_1, \dot W_2) = (W_2^\top U, U W_1^\top)$, the imbalance matrix $C = W_1 W_1^\top - W_2^\top W_2$ has zero time derivative ($\dot C = 0$). *(Verified in `TheoryLab/NNSubRiemannian/C01MatrixFactorization.lean`, commit `843dede`, GitHub Actions run `51454022342`: 0 `sorry`, 0 custom axioms, `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, Auditor fidelity: `MATCHES`. Also proves `realize_adjoint`, `hasDerivAt_realize_entry`, `hasDerivAt_imbalance_entry_eq_zero`, `imbalance_const_of_horizFlow_open`, `imbalance_const_of_horizFlow`, and `balanced_preserved_of_horizFlow`.)*

- [x] `🟢 VERIFIED` **C02 — Matrix Factorization $W_2 W_1$ Exact Lyapunov Holonomy Equation**:
  Verify the exact Lyapunov identity $\{M_s, W_1 W_1^\top + W_2^\top W_2\} = [C, M_a]$ for the vertical projection of the horizontal Lie bracket $[X_U, X_V]$ in $\Phi(W_1, W_2) = W_2 W_1$, and prove the balanced specialization: when $C = c I_r$, $[C, M_a] = 0$ so $M_s = 0$ (holonomy stays inside skew-symmetric $O(r)$ gauge symmetry). *(Verified in `TheoryLab/NNSubRiemannian/C02LyapunovHolonomy.lean`, commit `c122a2c`, GitHub Actions run `51458618076`: 0 `sorry`, 0 custom axioms, `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, Auditor fidelity: `MINOR_DIFF` — explicitly surfaces two hidden regularity conditions: (1) full rank `IsUnit (W₁ W₁ᵀ) ∧ IsUnit (W₂ᵀ W₂)` is needed to guarantee $P_V[X_U, X_V] \in \mathcal{G}_\theta = \{(-MW_1, W_2M)\}$, proved necessary via Lean counterexample `rank_deficient_non_gauge_counterexample`; (2) for literal $M_s = 0$ when $C = c I_r$, need $c \neq 0$ or `IsUnit G` (otherwise $M_s$ can lie in the dead kernel $Z_{M_s}=0$), while the geometric $O(r)$ statement $Z_M = Z_{M_a}$ holds unconditionally! Also proves `unbalanced_holonomy_non_skew_witness` with $M_s \neq 0$.)*

- [x] `🟢 VERIFIED` **C03 — RMSNorm / 0-Homogeneous Radial Vertical Fiber Identity**:
  For a 0-homogeneous map $\Phi(\lambda W, \theta_{\text{rest}}) = \Phi(W, \theta_{\text{rest}})$ ($\lambda > 0$), formalize Euler's theorem $D_W \Phi(W)[W] = 0$ (so $V_{\text{rad}} = (W, 0) \in V_\theta$), and prove the scaling identities $\langle V_{\text{rad}}, S^+(a, b) \rangle = -K_W^{(2)}(a, b)$ and $\langle V_{\text{rad}}, S^-(u, v) \rangle = 0$. *(Verified in `TheoryLab/NNSubRiemannian/SubmersionBase.lean` & `C03RadialFiber.lean`, commit `d0a0475`, GitHub Actions run `51464014777`: 2479 jobs, 0 `sorry`, 0 custom axioms, `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, Auditor fidelity: `MATCHES`. Explicitly requires local `ContDiffAt ℝ 2 Φ θ` for the coupling identities and global ray 0-homogeneity `∀ c > 0, ∀ x, Φ (scaleW c x) = Φ x` — note real RMSNorm with `ε > 0` breaks exact 0-homogeneity. Also proves continuous gradient-flow norm conservation `norm_sq_W_const_of_horizFlow_open`, exact (-1)-homogeneity `horizField_scaleW`, Euler gradient identity `fderiv_horizField_rad`, and concrete witness `rmsnorm_radial_witness` on `ℝ² × ℝ` at `θ₀ = ((1,0),1)`; minor note: witness docstring cites `= -1 < 0` while theorem proves `= -ntk2W` symbolically without asserting `ntk2W = 1`.)*

- [x] `🟢 VERIFIED` **C04 — Proposition 1 (Function-Space Closure / Riemannian Submersion)**:
  In finite-dimensional $\mathbb{R}^P \to \mathbb{R}^N$, prove $(L_V K_\theta^{(2)})(a, b) = 2\langle V, S_\theta^+(a, b)\rangle$ for every $V \in V_\theta = \ker D\Phi(\theta)$, establishing that $K_\theta^{(2)}$ is constant along vertical fibers iff $S_\theta^+ \equiv 0$. *(Verified in `TheoryLab/NNSubRiemannian/C04ClosureSubmersion.lean`, commit `1efbb0c`, GitHub Actions run `51470781569`: 2482 jobs, 0 `sorry`, 0 warnings, 0 custom axioms, `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, Auditor fidelity: `MINOR_DIFF` — exact identity `L_V K^{(2)}(a,b) = 2⟨V, S⁺(a,b)⟩` and infinitesimal iff hold for any complete real Hilbert space `E` and `C²` map `Φ`; explicitly surfaces two hidden conditions: (1) **fiber connectedness** (`ntk2_const_along_vertical_curve` holds on each differentiable curve / connected component), and (2) **submersion regularity** `Function.Surjective (fderiv ℝ Φ θ)` (with `[FiniteDimensional ℝ F]` for Mathlib's IFT) is necessary for the converse, proved via the globally `C²` polynomial counterexample `non_submersion_singleton_fiber_counterexample` (`Φ(x₀,x₁)=(x₀x₁+x₁²,x₀)` at `0`, singleton fiber `{0}`, yet `L_{e₂} K^{(2)}(e₁,e₂) = 1 ≠ 0` and `S⁺ ≠ 0`). Also proves `hasDerivAt_scalarFun_horizFlow`, C03+C04 bridge `fderiv_ntk2_rad_eq_neg_two_ntk2W`, and positive submersion witness `radialSq_submersion_witness`.)*

- [x] `🟢 VERIFIED` **C05 — Proposition 2 (Horizontal Curvature & Holonomy Shift)**:
  Prove $P_V[X_u, X_v] = -2 S_\theta^-(u, v)$ (checking the exact sign and factor of 2!) and the resulting infinitesimal NTK holonomy shift formula involving $\langle S^+, S^- \rangle$. *(Verified in `TheoryLab/NNSubRiemannian/C05HolonomyShift.lean`, commit `d2b5286`, GitHub Actions run `51474396976`: 2483 jobs, 0 `sorry`, 0 warnings, 0 custom axioms, `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, Auditor fidelity: `MINOR_DIFF` — exact Lie bracket convention `[X,Y]f = X(Yf)-Y(Xf)` verified in `lieBracket_scalar_action`; exact identities `P_V[X_u,X_v] = -2 S⁻(u,v)` and `L_{δA·P_V[X_u,X_v]} K^{(2)}(a,b) = -4 δA ⟨S⁺(a,b), S⁻(u,v)⟩` hold with zero weakening under `ContDiffAt ℝ 2 Φ θ`. Minor diff honestly noted: (1) explicitly isolates the horizontal return term `P_H[X_u,X_v]` needed to close the loop in function space (`fderiv_ntk2_lieBracket_decomp`, `closedLoop2`); (2) proves the rigorous 2nd-order loop limit via the 2nd-order Taylor flow step `flowStep2` rather than a Picard-Lindelöf exact ODE flow (equivalent up to `o(t²)` for `C¹` fields). Also proves C03+C05 radial orthogonality `inner_rad_lieBracket_eq_zero` and non-zero witness `holonomy_shift_witness` on `ℝ³ → ℝ²` with `⟨S⁺, S⁻⟩ = 1/4`.)*

- [ ] `⚪ QUEUED` **C06 — Proposition 3 (Mirror Descent / Hessian Integrability Obstruction)**:
  On a closed, invertible region where $g = (K^{(2)})^{-1}$, prove the identity relating the horizontal Lie bracket $P_H[X_{e_j}, X_{e_k}]$ to $\partial_b g_{ac} - \partial_c g_{ab}$ (vanishing iff $g$ is locally Hessian $\nabla^2 \psi$).

---

## Tier 2: Next Theoretical Exploration Branches (After Tier 1)

- [ ] `⚪ QUEUED` **E01 — 2-Layer Nonlinear Net ($f_\theta(x) = \sum a_j \sigma(w_j^\top x)$)**:
  Derive explicit $S^+, S^-$ and check in Lean how activation curvature $\sigma''$ creates non-zero $\langle S^+, S^- \rangle$.
- [ ] `⚪ QUEUED` **E02 — Discrete SGD / Mini-Batch BCH Vertical Drift**:
  Derive the deterministic vertical drift field induced by mini-batch noise covariance via Baker-Campbell-Hausdorff expansion and verify the finite-dimensional matrix algebra in Lean.
- [ ] `⚪ QUEUED` **E03 — Full Transformer Block (`RMSNorm + Attention + SwiGLU + Residual`)**:
  Compute explicit $S^+, S^-$ structure and test which components drive holonomy vs. radial scaling.
