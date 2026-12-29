# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: Pillar `D` (Long-Time Dynamics & Generalization) Deep Audit
> **Primary Audit Criteria**:
> - Evaluate whether dynamics, phase transitions, generalization, alignment, and SSL modules transcend 1D/linear toy models, and pinpoint missing nonlinear multi-step & OOD bridges.
> - Inspect the exact Lean `theorem` declarations below: highlight the strongest genuine milestones vs. repetitive wrappers or overly narrow assumptions;
> - Propose the 3 highest-value Level 2+ deep frontier conjectures for this pillar.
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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `da3e8df`, committed `2026-12-29 06:53:19 +0000`)
- **Generated**: `2026-12-29 06:58 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 255 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `255` Lean files (`230,329` lines), **`1575`** public `theorem` declarations, **`893`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=55 (Architecture) | `O`=56 (Optimizers) | `D`=55 (Dynamics & Generalization) | `M`=56 (Macro Effective Theory) | Base=2

---
## All 55 Modules in Pillar `D` — Exact Lean Theorem Signatures (Proof Bodies Stripped)

### `D01` — D01: Long-Time Dynamics — Saddle Escape Timescales & Zero-Loss Fiber Drift (Grokking)
*File*: `TheoryLab/NNSubRiemannian/D01LongTimeDynamics.lean` (647 lines | 8 theorems, 3 lemmas, 2 defs)

```lean
theorem depth1_exponential_no_plateau {y_star ε : ℝ} (hε : 0 < ε) (hε_half : ε < y_star / 2) :
    let y : ℝ → ℝ := fun t => y_star - (y_star - ε) * Real.exp (-t)
    let T₁ : ℝ := Real.log (2 * (y_star - ε) / y_star)
    (y 0 = ε) ∧
    (∀ t : ℝ, HasDerivAt y (y_star - y t) t) ∧
    (0 < T₁ ∧ T₁ < Real.log 2) ∧
    (y T₁ = y_star / 2)

theorem depth2_logistic_exact_timescale {y_star ε : ℝ} (hε : 0 < ε) (hε_lt : ε < y_star) :
    (logisticFlow y_star ε 0 = ε) ∧
    (∀ t : ℝ, 0 < logisticFlow y_star ε t ∧ logisticFlow y_star ε t < y_star) ∧
    (∀ t : ℝ, HasDerivAt (logisticFlow y_star ε)
      (2 * logisticFlow y_star ε t * (y_star - logisticFlow y_star ε t)) t) ∧
    (ε < y_star / 2 →
      let T₂ := Real.log ((y_star - ε) / ε) / (2 * y_star)
      0 < T₂ ∧ logisticFlow y_star ε T₂ = y_star / 2)

theorem depth2_staircase_mode_separation {y₂ ε : ℝ} (hε : 0 < ε) (hε_small : ε < y₂ / 2) :
    let y₁ : ℝ := 2 * y₂
    let T₁ : ℝ := Real.log ((y₁ - ε) / ε) / (2 * y₁)
    logisticFlow y₁ ε T₁ = y₁ / 2 ∧
    logisticFlow y₂ ε T₁ / y₂ < Real.sqrt (ε * (y₁ - ε)) / (y₂ - ε)

theorem depthGe3_powerlaw_escape_bounds {L : ℕ} (hL : 3 ≤ L) {y_star ε T : ℝ}
    (hε : 0 < ε) (hε_half : ε < y_star / 2) (hT : 0 < T)
    {y : ℝ → ℝ}
    (hcont : ContinuousOn y (Set.Icc 0 T))
    (hode : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt y ((L : ℝ) * (y t) ^ (2 - 2 / (L : ℝ)) * (y_star - y t)) t)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, 0 < y t)
    (hy_lt : ∀ t ∈ Set.Ioo 0 T, y t < y_star / 2)
    (hy0 : y 0 = ε) (hyT : y T = y_star / 2) :
    let α : ℝ := 1 - 2 / (L : ℝ)
    let gap : ℝ := ε ^ (-α) - (y_star / 2) ^ (-α)
    gap / (((L : ℝ) - 2) * y_star) < T ∧
    T < 2 * (gap / (((L : ℝ) - 2) * y_star))

theorem variational_nuclear_norm_balance_bound {n : Type*} [Fintype n] [DecidableEq n]
    {W₁ W₂ Q S : Matrix n n ℝ}
    (hpol : IsPolarDecomp (W₂ * W₁) Q S) :
    (frobNormSq W₁ + frobNormSq W₂ = 2 * Matrix.trace S + frobNormSq (W₁ - W₂ᵀ * Q)) ∧
    (2 * Matrix.trace S ≤ frobNormSq W₁ + frobNormSq W₂) ∧
    (frobNormSq W₁ + frobNormSq W₂ = 2 * Matrix.trace S ↔ W₁ = W₂ᵀ * Q) ∧
    (W₁ = W₂ᵀ * Q → imbalance W₁ W₂ = 0)

theorem fiber_projected_wd_conservation_and_lyapunov
    {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    [DecidableEq m] [DecidableEq r] [DecidableEq n]
    {W₁ : ℝ → Matrix r n ℝ} {W₂ : ℝ → Matrix m r ℝ} {lam t : ℝ}
    (hW₁ : ∀ i j, HasDerivAt (fun s => W₁ s i j)
      (((-lam) • (imbalance (W₁ t) (W₂ t) * W₁ t)) i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun s => W₂ s i j)
      ((lam • (W₂ t * imbalance (W₁ t) (W₂ t))) i j) t) :
    (∀ i j, HasDerivAt (fun s => (W₂ s * W₁ s) i j) 0 t) ∧
    HasDerivAt (fun s => (1 / 2 : ℝ) * (frobNormSq (W₁ s) + frobNormSq (W₂ s)))
      (-lam * frobNormSq (imbalance (W₁ t) (W₂ t))) t

theorem scalar_grokking_fiber_drift_exact {p lam s₀ : ℝ}
    (hp : 0 < p) (hlam : 0 < lam) (hs₀ : 2 * p ≤ s₀) :
    let r₀ : ℝ := (s₀ - 2 * p) / (s₀ + 2 * p)
    let s : ℝ → ℝ := fun t =>
      2 * p * (1 + r₀ * Real.exp (-(8 * lam * p * t))) /
        (1 - r₀ * Real.exp (-(8 * lam * p * t)))
    (0 ≤ r₀ ∧ r₀ < 1) ∧
    (s 0 = s₀) ∧
    (∀ t : ℝ, 0 ≤ t → 2 * p ≤ s t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt s (-2 * lam * (s t ^ 2 - 4 * p ^ 2)) t) ∧
    (Tendsto s atTop (𝓝 (2 * p))) ∧
    (Tendsto (fun t => s t ^ 2 - 4 * p ^ 2) atTop (𝓝 0))

theorem longTime_d01_witnesses :
    ((1 / 1000 : ℝ) ^ (-(1 / 3 : ℝ)) - 1 = 9) ∧
    (let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
     let W₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 2]
     W₂ * W₁ = 1 ∧
     frobNormSq W₁ + frobNormSq W₂ = 17 / 2 ∧
     frobNormSq (W₁ - W₂ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 9 / 2) ∧
    (((17 / 4 : ℝ) - 2) / ((17 / 4 : ℝ) + 2) = 9 / 25)

```

### `D02` — D02 (Pillar 5.2): Global Lazy-vs-Rich Phase Transition & Uniform NTK Trajectory Bounds
*File*: `TheoryLab/NNSubRiemannian/D02LazyRichPhaseTransition.lean` (440 lines | 5 theorems, 1 lemmas, 1 defs)

```lean
theorem lazyRich_global_ntk_drift_bounds {α y_star : ℝ} (hα : 0 < α) (hy : 0 < y_star) :
    let K0 := scalarImbalNTK α 0
    let Kstar := scalarImbalNTK α y_star
    let relDrift := (Kstar - K0) / K0
    (K0 = α ^ 2) ∧
    (relDrift = Real.sqrt (1 + 4 * y_star ^ 2 / α ^ 4) - 1) ∧
    (0 < relDrift ∧ relDrift < 2 * y_star ^ 2 / α ^ 4) ∧
    (2 * y_star / α ^ 2 - 1 < relDrift)

theorem lazyRich_universal_arsinh_escape_bounds {α y_star T : ℝ}
    (hα : 0 < α) (hy : 0 < y_star) (hT : 0 < T)
    {y : ℝ → ℝ}
    (hcont : ContinuousOn y (Set.Icc 0 T))
    (hode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt y (scalarImbalNTK α (y t) * (y_star - y t)) t)
    (hy_pos : ∀ t ∈ Set.Ioo 0 T, 0 < y t)
    (hy_lt : ∀ t ∈ Set.Ioo 0 T, y t < y_star / 2)
    (hy0 : y 0 = 0) (hyT : y T = y_star / 2) :
    Real.arsinh (y_star / α ^ 2) / (2 * y_star) < T ∧
    T < Real.arsinh (y_star / α ^ 2) / y_star

theorem lazyRich_global_trajectory_sandwich_and_error {α y_star : ℝ}
    (hα : 0 < α) (hy : 0 < y_star)
    {y : ℝ → ℝ}
    (hode : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (scalarImbalNTK α (y t) * (y_star - y t)) t)
    (hy_bounds : ∀ t : ℝ, 0 ≤ t → 0 ≤ y t ∧ y t ≤ y_star)
    (hy0 : y 0 = 0) :
    ∀ t : ℝ, 0 ≤ t →
      (y_star * (1 - Real.exp (-(α ^ 2) * t)) ≤ y t) ∧
      (y t ≤ y_star * (1 - Real.exp (-(scalarImbalNTK α y_star) * t))) ∧
      (y t - y_star * (1 - Real.exp (-(α ^ 2) * t)) ≤ 2 * y_star ^ 3 / α ^ 4)

theorem lazyRich_global_parameter_travel_dichotomy {α y_star : ℝ}
    (hα : 0 < α) (hy : 0 < y_star) :
    let Kstar := scalarImbalNTK α y_star
    let w1 := Real.sqrt ((Kstar + α ^ 2) / 2)
    let w2 := Real.sqrt ((Kstar - α ^ 2) / 2)
    let travel := (w1 - α) ^ 2 + w2 ^ 2
    (w1 ^ 2 - w2 ^ 2 = α ^ 2) ∧
    (w1 ^ 2 + w2 ^ 2 = Kstar) ∧
    (w1 * w2 = y_star) ∧
    (travel = 2 * w1 * w2 ^ 2 / (w1 + α)) ∧
    (travel < 2 * y_star ^ 2 / α ^ 2) ∧
    (2 * y_star < w1 ^ 2 + w2 ^ 2 ∧ w1 ^ 2 + w2 ^ 2 < 2 * y_star + α ^ 2)

theorem lazyRich_d02_witnesses :
    (let K0 := scalarImbalNTK 10 0
     let Kstar := scalarImbalNTK 10 1
     (Kstar - K0) / K0 < 1 / 5000 ∧
     2 * (1 : ℝ) ^ 3 / (10 : ℝ) ^ 4 = 1 / 5000 ∧
     2 * (1 : ℝ) ^ 2 / (10 : ℝ) ^ 2 = 1 / 50) ∧
    (let K0 := scalarImbalNTK (1 / 10) 0
     let Kstar := scalarImbalNTK (1 / 10) 1
     199 < (Kstar - K0) / K0 ∧
     2 < Kstar ∧ Kstar < 2 + 1 / 100)

```

### `D03` — D03 (Pillar 5.3): Spherical Feature Alignment (Rayleigh-Oja) & Attention Rank Collapse
*File*: `TheoryLab/NNSubRiemannian/D03SphericalAlignmentAndCollapse.lean` (531 lines | 6 theorems, 1 lemmas, 5 defs)

```lean
theorem oja_spherical_flow_exact_solution {n : ℕ} (lam w₀ : Fin n → ℝ)
    (hw : ∑ j : Fin n, (w₀ j) ^ 2 = 1) :
    (∀ i : Fin n, ojaFlow lam w₀ 0 i = w₀ i) ∧
    (∀ t : ℝ, ∑ i : Fin n, (ojaFlow lam w₀ t i) ^ 2 = 1) ∧
    (∀ t : ℝ, ∀ i : Fin n,
      HasDerivAt (fun s => ojaFlow lam w₀ s i)
        ((lam i - rayleighQ lam (ojaFlow lam w₀ t)) * ojaFlow lam w₀ t i) t) ∧
    (∀ t : ℝ,
      HasDerivAt (fun s => rayleighQ lam (ojaFlow lam w₀ s))
        (2 * ∑ i : Fin n,
          (lam i - rayleighQ lam (ojaFlow lam w₀ t)) ^ 2 * (ojaFlow lam w₀ t i) ^ 2) t)

theorem oja_global_exponential_alignment {n : ℕ} {lam w₀ : Fin n → ℝ}
    (hw : ∑ j : Fin n, (w₀ j) ^ 2 = 1) {i₀ : Fin n} (hi₀ : w₀ i₀ ≠ 0)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ i : Fin n, i ≠ i₀ → lam i + Δ ≤ lam i₀) :
    (∀ t : ℝ, 0 ≤ t →
      1 - (ojaFlow lam w₀ t i₀) ^ 2 ≤
        ((1 - (w₀ i₀) ^ 2) / (w₀ i₀) ^ 2) * Real.exp (-(2 * Δ) * t)) ∧
    Tendsto (fun t => (ojaFlow lam w₀ t i₀) ^ 2) atTop (𝓝 1)

theorem pairwise_sq_norm_sum_eq_four_T_var {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Fin T → E) :
    ∑ i : Fin T, ∑ j : Fin T, ‖x i - x j‖ ^ 2 = 4 * (T : ℝ) * tokenVar x

theorem token_consensus_mean_and_variance_ode {T : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → Fin T → E} {A : ℝ → Fin T → Fin T → ℝ} {t : ℝ}
    (hsym : ∀ i j : Fin T, A t i j = A t j i)
    (hode : ∀ i : Fin T,
      HasDerivAt (fun s => x s i) (∑ j : Fin T, A t i j • (x t j - x t i)) t) :
    HasDerivAt (fun s => tokenMean (x s)) 0 t ∧
    HasDerivAt (fun s => tokenVar (x s))
      (-(1 / 2 : ℝ) * ∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2) t

theorem attention_rank_collapse_exponential_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → Fin T → E} {A : ℝ → Fin T → Fin T → ℝ} {m : ℝ} (hm : 0 < m)
    (hsym : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin T, A t i j = A t j i)
    (hfloor : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin T, i ≠ j → m ≤ A t i j)
    (hode : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin T,
      HasDerivAt (fun s => x s i) (∑ j : Fin T, A t i j • (x t j - x t i)) t) :
    (∀ t : ℝ, 0 ≤ t → tokenVar (x t) ≤ tokenVar (x 0) * Real.exp (-(2 * (T : ℝ) * m) * t)) ∧
    Tendsto (fun t => tokenVar (x t)) atTop (𝓝 0)

theorem spherical_collapse_d03_witnesses :
    (let lam : Fin 2 → ℝ := ![3, 1]
     let w₀ : Fin 2 → ℝ := ![3 / 5, 4 / 5]
     (∑ j : Fin 2, (w₀ j) ^ 2 = 1) ∧
     ∀ t : ℝ, 0 ≤ t → 1 - (ojaFlow lam w₀ t 0) ^ 2 ≤ (16 / 9 : ℝ) * Real.exp (-4 * t)) ∧
    (let x₀ : Fin 2 → ℝ := ![1, -1]
     tokenMean x₀ = 0 ∧ tokenVar x₀ = 1 ∧
     ∑ i : Fin 2, ∑ j : Fin 2, ‖x₀ i - x₀ j‖ ^ 2 = 8)

```

### `D04` — D04 (Pillar 5.4): Long-Time Learning-Rate Schedules, PL Convergence & WSD Noise Floor
*File*: `TheoryLab/NNSubRiemannian/D04LearningRateSchedulesAndStability.lean` (388 lines | 5 theorems, 1 lemmas, 3 defs)

```lean
theorem pl_global_exponential_convergence {L L' : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hL_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ L t)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt L (L' t) t)
    (hPL : ∀ t : ℝ, 0 ≤ t → L' t ≤ -(2 * μ) * L t) :
    (∀ t : ℝ, 0 ≤ t → L t ≤ L 0 * Real.exp (-(2 * μ) * t)) ∧
    Tendsto L atTop (𝓝 0)

theorem lr_schedule_convergence_vs_stagnation {η : ℕ → ℝ} {lam x₀ : ℝ}
    (hlam : 0 < lam)
    (hη0 : ∀ k, 0 ≤ η k * lam) (hη1 : ∀ k, η k * lam ≤ 1) :
    (∀ N : ℕ, |lrGDIter η lam x₀ N| ≤
      |x₀| * Real.exp (-lam * ∑ k ∈ Finset.range N, η k)) ∧
    (Tendsto (fun N => ∑ k ∈ Finset.range N, η k) atTop atTop →
      Tendsto (lrGDIter η lam x₀) atTop (𝓝 0)) ∧
    (∀ B : ℝ, 0 < x₀ → (∀ N, ∑ k ∈ Finset.range N, η k * lam ≤ B) →
      ∀ N : ℕ, (1 - B) * x₀ ≤ lrGDIter η lam x₀ N)

theorem wsd_stable_noise_floor_and_decay_drop {η lam σsq v₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hσ : 0 < σsq) :
    (0 < stableNoiseFloor η lam σsq) ∧
    (∀ n : ℕ, noisyVarIter (fun _ => η) lam σsq v₀ n =
      stableNoiseFloor η lam σsq + (1 - η * lam) ^ (2 * n) * (v₀ - stableNoiseFloor η lam σsq)) ∧
    Tendsto (noisyVarIter (fun _ => η) lam σsq v₀) atTop (𝓝 (stableNoiseFloor η lam σsq)) ∧
    (∀ η_low : ℝ, 0 < η_low → η_low < η →
      stableNoiseFloor η_low lam σsq < stableNoiseFloor η lam σsq)

theorem wsd_inverse_decay_exact_telescoping {lam σsq v₀ : ℝ} (hlam : 0 < lam)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    let η : ℕ → ℝ := fun k => 1 / (lam * ((k + k₀ : ℕ) : ℝ))
    (∀ n : ℕ, (((n + k₀ - 1 : ℕ) : ℝ) ^ 2) * noisyVarIter η lam σsq v₀ n =
      (((k₀ - 1 : ℕ) : ℝ) ^ 2) * v₀ + (n : ℝ) * (σsq / lam ^ 2)) ∧
    Tendsto (noisyVarIter η lam σsq v₀) atTop (𝓝 0)

theorem lrSchedule_d04_witnesses :
    (stableNoiseFloor (1 / 2) 1 1 = 1 / 3 ∧
     stableNoiseFloor (1 / 10) 1 1 = 1 / 19 ∧
     stableNoiseFloor (1 / 10) 1 1 < stableNoiseFloor (1 / 2) 1 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      noisyVarIter (fun k => 1 / (1 * ((k + 1 : ℕ) : ℝ))) 1 1 5 n = 1 / (n : ℝ))

```

### `D05` — D05 (`D × M04` | Fills `D-4` Generalization + Upgrades `M-4` Scaling Laws): — Minimum-Norm Interpolation, Benign Overfitting & Chinchilla Compute-Optimal Frontier
*File*: `TheoryLab/NNSubRiemannian/D05GeneralizationAndChinchilla.lean` (1493 lines | 9 theorems, 8 lemmas, 4 defs)

```lean
theorem minNormInterp_exact_and_optimal {ι_n ι_p : Type*} [Fintype ι_n] [Fintype ι_p]
    [DecidableEq ι_n]
    (X : Matrix ι_n ι_p ℝ) (G : Matrix ι_n ι_n ℝ) (y : ι_n → ℝ)
    (hXG : (X * Xᵀ) * G = 1) :
    let wHat := minNormInterp X G y
    X *ᵥ wHat = y ∧
    (∀ w : ι_p → ℝ, X *ᵥ w = y →
      w ⬝ᵥ w = wHat ⬝ᵥ wHat + (w - wHat) ⬝ᵥ (w - wHat)) ∧
    (∀ w : ι_p → ℝ, X *ᵥ w = y → wHat ⬝ᵥ wHat ≤ w ⬝ᵥ w) ∧
    (∀ w : ι_p → ℝ, X *ᵥ w = y → (w ⬝ᵥ w = wHat ⬝ᵥ wHat ↔ w = wHat))

theorem excess_risk_bias_variance_decomp {ι_n ι_p S : Type*}
    [Fintype ι_n] [Fintype ι_p] [Fintype S] [DecidableEq ι_n] [DecidableEq ι_p]
    (SigmaM : Matrix ι_p ι_p ℝ) (hSigmaM : SigmaMᵀ = SigmaM)
    (X : Matrix ι_n ι_p ℝ) (G : Matrix ι_n ι_n ℝ)
    (hXG : (X * Xᵀ) * G = 1) (hGX : G * (X * Xᵀ) = 1)
    (wStar : ι_p → ℝ) (σ : ℝ)
    (wt : S → ℝ) (ε : S → ι_n → ℝ)
    (hsum : ∑ s : S, wt s = 1)
    (hmean : ∀ i : ι_n, ∑ s : S, wt s * ε s i = 0)
    (hcov : ∀ i j : ι_n, ∑ s : S, wt s * (ε s i * ε s j) = if i = j then σ ^ 2 else 0) :
    let B := Xᵀ * G
    let bias := ((1 - rowProj X G) *ᵥ wStar) ⬝ᵥ (SigmaM *ᵥ ((1 - rowProj X G) *ᵥ wStar))
    let varTerm := σ ^ 2 * Matrix.trace (G * X * SigmaM * Xᵀ * G)
    (∑ s : S, wt s * excessRisk SigmaM (minNormInterp X G (X *ᵥ wStar + ε s)) wStar =
      bias + varTerm) ∧
    ((∀ v : ι_p → ℝ, 0 ≤ v ⬝ᵥ (SigmaM *ᵥ v)) → 0 ≤ bias ∧ 0 ≤ varTerm)

theorem exists_isotropic_noise_ensemble {n : ℕ} (hn : 0 < n) (σ : ℝ) :
    ∃ (wt : Fin n × Bool → ℝ) (ε : Fin n × Bool → Fin n → ℝ),
      (∑ s, wt s = 1) ∧
      (∀ i, ∑ s, wt s * ε s i = 0) ∧
      (∀ i j, ∑ s, wt s * (ε s i * ε s j) = if i = j then σ ^ 2 else 0)

theorem isotropic_varTrace_bounds {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hXG : (X * Xᵀ) * G = 1) (hGX : G * (X * Xᵀ) = 1) (σ : ℝ) :
    (σ ^ 2 * Matrix.trace (G * X * (1 : Matrix (Fin p) (Fin p) ℝ) * Xᵀ * G) =
      σ ^ 2 * Matrix.trace G) ∧
    (∀ (s_min : ℝ) (u : Fin n → ℝ), 0 < s_min → u ⬝ᵥ u = 1 →
      (X * Xᵀ) *ᵥ u = (s_min ^ 2) • u →
      σ ^ 2 / s_min ^ 2 ≤ σ ^ 2 * Matrix.trace G) ∧
    (∀ (c₁ : ℝ), 0 < c₁ → 0 < p →
      (∀ v : Fin n → ℝ, c₁ * (p : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((X * Xᵀ) *ᵥ v)) →
      σ ^ 2 * Matrix.trace G ≤ σ ^ 2 * ((n : ℝ) / (c₁ * (p : ℝ))))

theorem bartlett_benign_overfitting_variance_bound {n k q : ℕ}
    (Z_head : Matrix (Fin n) (Fin k) ℝ) (lam_head : Fin k → ℝ)
    (Z_tail : Matrix (Fin n) (Fin q) ℝ) (lam_tail : Fin q → ℝ)
    (hlam_head : ∀ j : Fin k, 0 < lam_head j)
    (hlam_tail : ∀ j : Fin q, 0 ≤ lam_tail j)
    {μ_min μ_max c_z C_z c_μ : ℝ}
    (hμ_min : 0 < μ_min) (hμ_max : μ_min ≤ μ_max)
    (hc_z : 0 < c_z) (hC_z : 0 ≤ C_z) (hc_μ : 0 < c_μ) (hn : 0 < n)
    (hA_tail_lo : ∀ v : Fin n → ℝ,
      μ_min * (v ⬝ᵥ v) ≤
        v ⬝ᵥ ((Z_tail * Matrix.diagonal lam_tail * Z_tailᵀ) *ᵥ v))
    (hA_tail_hi : ∀ v : Fin n → ℝ,
      v ⬝ᵥ ((Z_tail * Matrix.diagonal lam_tail * Z_tailᵀ) *ᵥ v) ≤
        μ_max * (v ⬝ᵥ v))
    (hZ_head_lo : ∀ v : Fin k → ℝ,
      c_z * (n : ℝ) * (v ⬝ᵥ v) ≤ (Z_head *ᵥ v) ⬝ᵥ (Z_head *ᵥ v))
    (hz_tail_hi : ∀ j : Fin q,
      (fun i => Z_tail i j) ⬝ᵥ (fun i => Z_tail i j) ≤ C_z * (n : ℝ))
    (hμ_tail : c_μ * (∑ j : Fin q, lam_tail j) ≤ μ_min)
    (σ : ℝ) :
    let X : Matrix (Fin n) (Fin k ⊕ Fin q) ℝ :=
      fun i j => Sum.elim (fun r => Z_head i r * Real.sqrt (lam_head r))
                          (fun s => Z_tail i s * Real.sqrt (lam_tail s)) j
    let SigmaM : Matrix (Fin k ⊕ Fin q) (Fin k ⊕ Fin q) ℝ :=
      Matrix.diagonal (Sum.elim lam_head lam_tail)
    let S1 : ℝ := ∑ j : Fin q, lam_tail j
    let S2 : ℝ := ∑ j : Fin q, (lam_tail j) ^ 2
    ∃ G : Matrix (Fin n) (Fin n) ℝ,
      (X * Xᵀ) * G = 1 ∧ G * (X * Xᵀ) = 1 ∧
      σ ^ 2 * Matrix.trace (G * X * SigmaM * Xᵀ * G) ≤
        σ ^ 2 * ((μ_max / (μ_min * c_z)) * ((k : ℝ) / (n : ℝ)) +
                 (C_z / c_μ ^ 2) * ((n : ℝ) * S2 / S1 ^ 2))

theorem chinchilla_scaling_law {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    let γ : ℝ := (b - 1) / a
    let p : ℕ := Nat.ceil (b / a)
    let c_cap_lo : ℝ := (2 : ℝ) ^ (-b)
    let c_cap_hi : ℝ := 1 + 1 / (b - 1)
    let c_opt_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_opt_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (0 < b - 1 ∧ 0 < γ ∧ 0 < c_cap_lo ∧ 0 < c_cap_hi ∧ 0 < c_opt_lo ∧ 0 < c_opt_hi) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ T : ℝ, 1 ≤ T → ∀ M : ℕ,
      capTimeLoss a b N M T ≤
        c_cap_hi * (N : ℝ) ^ (-(b - 1)) + c_opt_hi * T ^ (-γ)) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ T : ℝ, 1 ≤ T → ∀ M : ℕ,
      max (2 * N) (2 * Nat.ceil (T ^ (1 / a))) ≤ M →
      (1 / 2) * (c_cap_lo * (N : ℝ) ^ (-(b - 1)) + c_opt_lo * T ^ (-γ)) ≤
        capTimeLoss a b N M T)

theorem chinchilla_compute_optimal_allocation {A B a b C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 1 < b) (hC : 0 < C) :
    let α : ℝ := b - 1
    let β : ℝ := (b - 1) / a
    let r : ℝ := (a * A / B) ^ (1 / (α + β))
    let Nstar : ℝ := r * C ^ (1 / (a + 1))
    let Tstar : ℝ := r⁻¹ * C ^ (a / (a + 1))
    let fstar : ℝ := (a + 1) * a ^ (-a / (a + 1)) * A ^ (1 / (a + 1)) *
        B ^ (a / (a + 1)) * C ^ (-(b - 1) / (a + 1))
    (0 < Nstar ∧ 0 < Tstar ∧ Nstar * Tstar = C) ∧
    (a * A * Nstar ^ (-α) = B * Tstar ^ (-β)) ∧
    (A * Nstar ^ (-α) + B * Tstar ^ (-β) = fstar) ∧
    (∀ N T : ℝ, 0 < N → 0 < T → N * T = C →
      fstar ≤ A * N ^ (-α) + B * T ^ (-β) ∧
      (A * N ^ (-α) + B * T ^ (-β) = fstar ↔ N = Nstar ∧ T = Tstar)) ∧
    (a = 1 → Nstar / Tstar = (A / B) ^ (1 / (b - 1)))

theorem spiked_benign_overfitting_family {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {M : ℝ} (hM : 0 < M) (σ : ℝ) :
    let Z_head : Matrix (Fin n) (Fin 1) ℝ :=
      fun i _ => if i.1 = 0 then Real.sqrt (n : ℝ) else 0
    let Z_tail : Matrix (Fin n) (Fin (n * m)) ℝ :=
      fun i j => if i = (finProdFinEquiv.symm j).1 then Real.sqrt (n : ℝ) else 0
    let X : Matrix (Fin n) (Fin 1 ⊕ Fin (n * m)) ℝ :=
      fun i j => Sum.elim (fun _ => Z_head i 0 * Real.sqrt M)
                          (fun s => Z_tail i s * Real.sqrt (1 / (m : ℝ))) j
    let SigmaM : Matrix (Fin 1 ⊕ Fin (n * m)) (Fin 1 ⊕ Fin (n * m)) ℝ :=
      Matrix.diagonal (Sum.elim (fun _ => M) (fun _ => 1 / (m : ℝ)))
    ∃ G : Matrix (Fin n) (Fin n) ℝ,
      (X * Xᵀ) * G = 1 ∧ G * (X * Xᵀ) = 1 ∧
      σ ^ 2 * Matrix.trace (G * X * SigmaM * Xᵀ * G) ≤
        σ ^ 2 * (1 / (n : ℝ) + 1 / (m : ℝ))

theorem generalizationScaling_d05_witnesses (σ y : ℝ) :
    (let X2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 10 : ℝ)]
     let G2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (100 : ℝ)]
     (X2 * X2ᵀ) * G2 = 1 ∧ G2 * (X2 * X2ᵀ) = 1 ∧
     σ ^ 2 * Matrix.trace (G2 * X2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * X2ᵀ * G2) = 101 * σ ^ 2) ∧
    (let X1 : Matrix (Fin 1) (Fin 100) ℝ := fun _ _ => 1
     let G1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![(1 / 100 : ℝ)]
     (X1 * X1ᵀ) * G1 = 1 ∧
     X1 *ᵥ minNormInterp X1 G1 ![y] = ![y] ∧
     σ ^ 2 * Matrix.trace (G1 * X1 * (1 : Matrix (Fin 100) (Fin 100) ℝ) * X1ᵀ * G1) = σ ^ 2 / 100) ∧
    (∃ (X : Matrix (Fin 10) (Fin 1 ⊕ Fin (10 * 100)) ℝ)
       (SigmaM : Matrix (Fin 1 ⊕ Fin (10 * 100)) (Fin 1 ⊕ Fin (10 * 100)) ℝ)
       (G : Matrix (Fin 10) (Fin 10) ℝ),
      (X * Xᵀ) * G = 1 ∧ G * (X * Xᵀ) = 1 ∧
      σ ^ 2 * Matrix.trace (G * X * SigmaM * Xᵀ * G) ≤ (11 / 100 : ℝ) * σ ^ 2) ∧
    ((1 : ℝ) * (10 : ℝ) ^ (-(1 : ℝ)) + (1 : ℝ) * (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 ∧
     (1 / 5 : ℝ) < (1 : ℝ) * (1 : ℝ) ^ (-(1 : ℝ)) + (1 : ℝ) * (100 : ℝ) ^ (-(1 : ℝ)))

```

### `D06` — D06 (`D01 × D02` | Upgrades `D-1 → ✅`): Multi-Mode Staircase Learning, Sequential Plateaus & Multi-Mode Rich-vs-Lazy Phase Separation
*File*: `TheoryLab/NNSubRiemannian/D06MultiModeStaircaseAndRichLazy.lean` (329 lines | 4 theorems, 0 lemmas, 1 defs)

```lean
theorem multimode_logistic_loss_global {r : ℕ} (σ ε : Fin r → ℝ)
    (hε : ∀ k, 0 < ε k) (hε_lt : ∀ k, ε k < σ k) :
    (∀ k t, 0 < logisticFlow (σ k) (ε k) t ∧ logisticFlow (σ k) (ε k) t < σ k) ∧
    (∀ t : ℝ, HasDerivAt (multiModeLoss σ ε)
      (-2 * ∑ k : Fin r, logisticFlow (σ k) (ε k) t *
        (σ k - logisticFlow (σ k) (ε k) t) ^ 2) t) ∧
    Tendsto (multiModeLoss σ ε) atTop (𝓝 0)

theorem multimode_staircase_plateau_separation {σ_i σ_j ε : ℝ}
    (hε : 0 < ε) (hσ_j : 0 < σ_j) (hε_half : ε < σ_j / 2)
    (hgap : 4 * σ_j ≤ σ_i) (hε_small : ε ≤ σ_j ^ 2 / (σ_i + 2 * σ_j)) :
    let t_mid := Real.log ((σ_i - ε) / ε) / σ_i
    (logisticFlow σ_i ε t_mid = σ_i - ε) ∧
    (logisticFlow σ_j ε t_mid < σ_j / 2)

theorem multimode_lazyRich_separation {r : ℕ} (hr : 0 < r)
    (σ α : Fin r → ℝ) (hσ : ∀ k, 0 < σ k) (hα : ∀ k, 0 < α k) :
    (∀ {α_min : ℝ}, 0 < α_min → (∀ k, α_min ≤ α k) →
      (∑ k : Fin r, (scalarImbalNTK (α k) (σ k) - scalarImbalNTK (α k) 0)) /
          (∑ k : Fin r, scalarImbalNTK (α k) 0) <
        2 * (∑ k : Fin r, (σ k) ^ 2) / α_min ^ 4 ∧
      (∑ k : Fin r,
        ((Real.sqrt ((scalarImbalNTK (α k) (σ k) + (α k) ^ 2) / 2) - α k) ^ 2 +
         (Real.sqrt ((scalarImbalNTK (α k) (σ k) - (α k) ^ 2) / 2)) ^ 2)) <
        (2 / α_min ^ 2) * ∑ k : Fin r, (σ k) ^ 2) ∧
    (∀ {α_max : ℝ}, (∀ k, α k ≤ α_max) →
      2 * (∑ k : Fin r, σ k) - (r : ℝ) * α_max ^ 2 <
        ∑ k : Fin r, (scalarImbalNTK (α k) (σ k) - scalarImbalNTK (α k) 0) ∧
      2 * (∑ k : Fin r, σ k) <
        ∑ k : Fin r,
          (Real.sqrt ((scalarImbalNTK (α k) (σ k) + (α k) ^ 2) / 2) ^ 2 +
           Real.sqrt ((scalarImbalNTK (α k) (σ k) - (α k) ^ 2) / 2) ^ 2) ∧
      ∑ k : Fin r,
          (Real.sqrt ((scalarImbalNTK (α k) (σ k) + (α k) ^ 2) / 2) ^ 2 +
           Real.sqrt ((scalarImbalNTK (α k) (σ k) - (α k) ^ 2) / 2) ^ 2) <
        2 * (∑ k : Fin r, σ k) + (r : ℝ) * α_max ^ 2)

theorem multimode_staircase_d06_witness :
    (let t_mid := Real.log ((4 - (1 / 100 : ℝ)) / (1 / 100 : ℝ)) / 4
     logisticFlow 4 (1 / 100) t_mid = 399 / 100 ∧
     logisticFlow 1 (1 / 100) t_mid < 1 / 2) ∧
    (let σ : Fin 2 → ℝ := ![4, 1]
     let αL : Fin 2 → ℝ := ![10, 10]
     let αR : Fin 2 → ℝ := ![1 / 10, 1 / 10]
     (∑ k : Fin 2, (scalarImbalNTK (αL k) (σ k) - scalarImbalNTK (αL k) 0)) /
         (∑ k : Fin 2, scalarImbalNTK (αL k) 0) < 34 / 10000 ∧
     (998 / 100 : ℝ) <
       ∑ k : Fin 2, (scalarImbalNTK (αR k) (σ k) - scalarImbalNTK (αR k) 0))

```

### `D07` — D07 (`D01 × D02 × D05 × O08` | Deepens `D-1`, `D-4`, `D-5`): — Multi-Mode Uniform-in-Time NTK Trajectory Error & Quantitative Grokking Generalization-Delay Separation
*File*: `TheoryLab/NNSubRiemannian/D07MultiModeNTKErrorAndGrokking.lean` (451 lines | 4 theorems, 1 lemmas, 3 defs)

```lean
theorem multimode_ntk_uniform_trajectory_error {r : ℕ}
    (σ α : Fin r → ℝ) (α_min : ℝ) (y : Fin r → ℝ → ℝ)
    (hα_min : 0 < α_min) (hα : ∀ k, α_min ≤ α k) (hσ : ∀ k, 0 < σ k)
    (hode : ∀ k t, 0 ≤ t → HasDerivAt (y k) (scalarImbalNTK (α k) (y k t) * (σ k - y k t)) t)
    (hy_bounds : ∀ k t, 0 ≤ t → 0 ≤ y k t ∧ y k t ≤ σ k)
    (hy0 : ∀ k, y k 0 = 0) :
    ∀ t : ℝ, 0 ≤ t →
      (∀ k, modeNTKFlow (α k) (σ k) t ≤ y k t ∧
        y k t ≤ σ k * (1 - Real.exp (-(scalarImbalNTK (α k) (σ k)) * t))) ∧
      (0 ≤ ∑ k : Fin r, (y k t - modeNTKFlow (α k) (σ k) t)) ∧
      (∑ k : Fin r, (y k t - modeNTKFlow (α k) (σ k) t) ≤
        2 * (∑ k : Fin r, (σ k) ^ 3) / α_min ^ 4) ∧
      (∑ k : Fin r, (y k t - modeNTKFlow (α k) (σ k) t) ^ 2 ≤
        4 * (∑ k : Fin r, (σ k) ^ 6) / α_min ^ 8)

theorem grokking_continuous_two_timescale_window {d_s d_n : ℕ}
    (w_s0 w_s_star : Fin d_s → ℝ) (w_n0 : Fin d_n → ℝ)
    {σ_s σ_n μ lam δ ε_test : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hδ : 0 < δ) (hε : 0 < ε_test)
    (hL0_gt : δ < (1 / 2 : ℝ) * vecSqNorm (fun i => w_s0 i - w_s_star i))
    (hV0_gt : ε_test < σ_n ^ 2 * vecSqNorm w_n0) :
    let L₀ := (1 / 2 : ℝ) * vecSqNorm (fun i => w_s0 i - w_s_star i)
    let V₀ := σ_n ^ 2 * vecSqNorm w_n0
    let w : ℝ → Fin d_s ⊕ Fin d_n → ℝ := fun t =>
      Sum.elim (fun i => w_s_star i + Real.exp (-μ * t) * (w_s0 i - w_s_star i))
               (fun j => Real.exp (-lam * t) * w_n0 j)
    let trainLoss : ℝ → ℝ := fun t =>
      (1 / 2 : ℝ) * vecSqNorm (fun i => w t (Sum.inl i) - w_s_star i)
    let Rtest : ℝ → ℝ := fun t =>
      excessRisk (splitDiagCov σ_s σ_n) (w t) (Sum.elim w_s_star (fun _ => 0))
    let t_mem := Real.log (L₀ / δ) / (2 * μ)
    let t_gen := Real.log (V₀ / ε_test) / (2 * lam)
    0 < t_mem ∧ 0 < t_gen ∧
    (∀ t : ℝ, Rtest t = 2 * σ_s ^ 2 * L₀ * Real.exp (-2 * μ * t) + V₀ * Real.exp (-2 * lam * t)) ∧
    (∀ t : ℝ, t_mem ≤ t → trainLoss t ≤ δ) ∧
    (∀ t : ℝ, max t_mem t_gen ≤ t → Rtest t ≤ 2 * σ_s ^ 2 * δ + ε_test) ∧
    (∀ t : ℝ, t_mem ≤ t → t < t_gen → trainLoss t ≤ δ ∧ ε_test < Rtest t) ∧
    (t_gen / t_mem = (μ / lam) * (Real.log (V₀ / ε_test) / Real.log (L₀ / δ)))

theorem grokking_discrete_adamw_separation
    {η μ lam L₀ V₀ δ ε_test σ_s : ℝ}
    (hη : 0 < η) (hμ : 0 < μ) (hlam : 0 < lam)
    (hημ : η * μ < 1) (hηlam : η * lam < 1)
    (hδ : 0 < δ) (hε : 0 < ε_test) (hL0 : δ < L₀) (hV0 : ε_test < V₀) :
    let L : ℕ → ℝ := fun n => (1 - η * μ) ^ (2 * n) * L₀
    let V : ℕ → ℝ := fun n => (1 - η * lam) ^ (2 * n) * V₀
    let n_mem := Real.log (L₀ / δ) / (2 * η * μ)
    let n_gen_hi := Real.log (V₀ / ε_test) / (2 * η * lam)
    let n_gen_lo := (1 - η * lam) * Real.log (V₀ / ε_test) / (2 * η * lam)
    (∀ n : ℕ, n_mem ≤ (n : ℝ) → L n ≤ δ) ∧
    (∀ n : ℕ, n_gen_hi ≤ (n : ℝ) → V n ≤ ε_test) ∧
    (∀ n : ℕ, (n : ℝ) < n_gen_lo → ε_test < 2 * σ_s ^ 2 * L n + V n) ∧
    (n_gen_lo / n_mem = (1 - η * lam) * (μ / lam) * (Real.log (V₀ / ε_test) / Real.log (L₀ / δ)))

theorem grokking_ntk_d07_witness :
    (let σ : Fin 2 → ℝ := fun i => match i with | 0 => 2 | 1 => 1
     2 * (∑ k : Fin 2, (σ k) ^ 3) / (10 : ℝ) ^ 4 = 9 / 5000 ∧
     4 * (∑ k : Fin 2, (σ k) ^ 6) / (10 : ℝ) ^ 8 = 13 / 5000000) ∧
    (let t_mem := Real.log ((1 / 2 : ℝ) / (1 / 100)) / (2 * 1)
     let t_gen := Real.log ((10 : ℝ) / 1) / (2 * (1 / 100))
     t_mem < 2 ∧ 100 < t_gen ∧ 50 < t_gen / t_mem ∧
     (1 / 2 : ℝ) * Real.exp (-2 * 1 * 2) ≤ 1 / 100 ∧
     1 < (10 : ℝ) * Real.exp (-2 * (1 / 100) * 2)) ∧
    ((1 - (1 / 10 : ℝ) * 1) ^ (2 * 20) * (1 / 2 : ℝ) < 1 / 100 ∧
     9 < (1 - (1 / 10 : ℝ) * (1 / 100)) ^ (2 * 20) * (10 : ℝ))

```

### `D08` — D08 (`D01 × D04 × M04 × D05` | Deepens `D-1`, `D-3`, `D-5`): — Multi-Mode Depth-`L` Power-Law Staircase Hierarchy & Spectral-Bias Optimal Early Stopping
*File*: `TheoryLab/NNSubRiemannian/D08PowerLawStaircaseAndSpectralBias.lean` (424 lines | 5 theorems, 1 lemmas, 5 defs)

```lean
theorem multimode_depthGe3_powerlaw_staircase {L r : ℕ} (hL : 3 ≤ L)
    {σ T : Fin r → ℝ} {ε : ℝ} {y : Fin r → ℝ → ℝ}
    (hε : 0 < ε) (hε_half : ∀ k, ε < σ k / 2) (hT : ∀ k, 0 < T k)
    (hcont : ∀ k, ContinuousOn (y k) (Set.Icc 0 (T k)))
    (hode : ∀ k, ∀ t ∈ Set.Ioo 0 (T k),
      HasDerivAt (y k) ((L : ℝ) * (y k t) ^ (2 - 2 / (L : ℝ)) * (σ k - y k t)) t)
    (hy_pos : ∀ k, ∀ t ∈ Set.Icc 0 (T k), 0 < y k t)
    (hy_lt : ∀ k, ∀ t ∈ Set.Ioo 0 (T k), y k t < σ k / 2)
    (hy0 : ∀ k, y k 0 = ε) (hyT : ∀ k, y k (T k) = σ k / 2) :
    (∀ k, powerLawTLow L (σ k) ε < T k ∧ T k < powerLawTHigh L (σ k) ε) ∧
    (∀ i j : Fin r, 4 * σ j < σ i →
      2 * (σ j / 2) ^ (-(1 - 2 / (L : ℝ))) ≤ ε ^ (-(1 - 2 / (L : ℝ))) →
      powerLawTHigh L (σ i) ε < powerLawTLow L (σ j) ε ∧ T i < T j)

theorem spectralRisk_endpoints_and_halflife {ι : Type*} [Fintype ι]
    {lam cSq : ι → ℝ} {σSq : ℝ} (hlam : ∀ k, 0 < lam k) :
    spectralRisk lam cSq σSq 0 = ∑ k, cSq k ∧
    Tendsto (spectralRisk lam cSq σSq) atTop (𝓝 ((Fintype.card ι : ℝ) * σSq)) ∧
    (∀ k, 1 - Real.exp (-lam k * modeHalfLife (lam k)) = 1 / 2) ∧
    (∀ i j, lam j < lam i → modeHalfLife (lam i) < modeHalfLife (lam j))

theorem spectralRisk_deriv_and_ushape {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam cSq : ι → ℝ} {σSq : ℝ}
    (hlam : ∀ k, 0 < lam k) (hc : ∀ k, 0 ≤ cSq k) (hσ : 0 < σSq) :
    (∀ t : ℝ, HasDerivAt (spectralRisk lam cSq σSq) (spectralRiskDeriv lam cSq σSq t) t) ∧
    ((∃ k₀, 0 < cSq k₀) → spectralRiskDeriv lam cSq σSq 0 < 0) ∧
    (∀ t : ℝ, spectralRiskDeriv lam cSq σSq t = 0 ↔
      ∑ k, (cSq k + σSq) * lam k * Real.exp (-2 * lam k * t) =
      σSq * ∑ k, lam k * Real.exp (-lam k * t)) ∧
    (∃ T_over : ℝ, 0 < T_over ∧ ∀ t ≥ T_over, 0 < spectralRiskDeriv lam cSq σSq t)

theorem spectralRisk_isotropic_global_opt {ι : Type*} [Fintype ι] [Nonempty ι]
    {l c s : ℝ} (hl : 0 < l) (hc : 0 < c) (hs : 0 < s) :
    let t_star := Real.log ((c + s) / s) / l
    let R_star := (Fintype.card ι : ℝ) * (c * s / (c + s))
    0 < t_star ∧
    spectralRisk (fun _ : ι => l) (fun _ : ι => c) s t_star = R_star ∧
    (∀ t : ℝ, R_star ≤ spectralRisk (fun _ : ι => l) (fun _ : ι => c) s t) ∧
    (∀ t : ℝ, spectralRisk (fun _ : ι => l) (fun _ : ι => c) s t = R_star ↔ t = t_star) ∧
    R_star < (Fintype.card ι : ℝ) * c ∧
    R_star < (Fintype.card ι : ℝ) * s

theorem staircase_spectralBias_d08_witness :
    powerLawTHigh 3 10 (1 / 8) < powerLawTLow 3 2 (1 / 8) ∧
    spectralRisk (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (2 : ℝ)) 1 0 = 4 ∧
    spectralRisk (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (2 : ℝ)) 1 (Real.log 3) = 4 / 3 ∧
    spectralRiskDeriv (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (2 : ℝ)) 1 0 = -8 ∧
    0 < spectralRiskDeriv (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (2 : ℝ)) 1 (Real.log 4)

```

### `D09` — D09 (`D04 × D05 × O01 × M04` | Deepens `D-3`, `D-4`, `D-5`): — `SWA` vs. `EMA` Variance-Reduction Crossover & Exact Optimal Ridge Double-Descent Suppression
*File*: `TheoryLab/NNSubRiemannian/D09SWARidgeDoubleDescent.lean` (472 lines | 6 theorems, 1 lemmas, 7 defs)

```lean
theorem uncorrelated_linear_var {S : Type*} [Fintype S] (p : S → ℝ)
    (ξ : ℕ → S → ℝ) (σsq : ℝ) (K : ℕ) (w : ℕ → ℝ)
    (hvar : ∀ k, k < K → ensVar p (ξ k) = σsq)
    (hcov : ∀ i j, i < K → j < K → i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) :
    ensVar p (fun ω => ∑ k ∈ Finset.range K, w k * ξ k ω) =
      (∑ k ∈ Finset.range K, (w k) ^ 2) * σsq

theorem swa_vs_ema_variance_crossover {S : Type*} [Fintype S] (p : S → ℝ)
    (ξ : ℕ → S → ℝ) {β σsq : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hσ : 0 ≤ σsq)
    (hvar : ∀ k, ensVar p (ξ k) = σsq)
    (hcov : ∀ i j, i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) :
    (∀ K : ℕ, 1 ≤ K →
      ensVar p (fun ω => swaAvg (fun k => ξ k ω) K) = σsq / (K : ℝ)) ∧
    (∀ K : ℕ,
      ensVar p (fun ω => emaIter β 0 (fun k => ξ k ω) K) = emaVarFactorFinite β K * σsq ∧
      emaVarFactorFinite β K * σsq ≤ emaVarFactor β * σsq ∧
      (0 < β → 0 < σsq → emaVarFactorFinite β K * σsq < emaVarFactor β * σsq)) ∧
    Tendsto (fun K : ℕ => emaVarFactorFinite β K * σsq) atTop (nhds (emaVarFactor β * σsq)) ∧
    (0 < σsq → ∀ K : ℕ, 1 ≤ K →
      (σsq / (K : ℝ) < emaVarFactor β * σsq ↔ (1 + β) / (1 - β) < (K : ℝ)))

theorem ar1_bias_variance_exact {S : Type*} [Fintype S] (p : S → ℝ)
    (ξ : ℕ → S → ℝ) {α σsq : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (wstar w₀ : ℝ)
    (hpsum : ∑ ω : S, p ω = 1)
    (hmean : ∀ k, ∑ ω : S, p ω * ξ k ω = 0)
    (hvar : ∀ k, ensVar p (ξ k) = σsq)
    (hcov : ∀ i j, i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) :
    ∀ K : ℕ,
      (∀ ω, ar1Iter α wstar (fun k => ξ k ω) w₀ K - wstar =
        (1 - α) ^ K * (w₀ - wstar) + emaIter (1 - α) 0 (fun k => ξ k ω) K) ∧
      ensVar p (fun ω => ar1Iter α wstar (fun k => ξ k ω) w₀ K - wstar) =
        (1 - α) ^ (2 * K) * (w₀ - wstar) ^ 2 +
          (α / (2 - α)) * (1 - (1 - α) ^ (2 * K)) * σsq

theorem modeRidgeRisk_deriv_and_opt_gap {s bsq σsq lam : ℝ}
    (hs : 0 < s) (hden : s + lam ≠ 0) :
    HasDerivAt (modeRidgeRisk s bsq σsq) (2 * s * (lam * bsq - σsq) / (s + lam) ^ 3) lam ∧
    (0 < s * bsq + σsq →
      modeRidgeRisk s bsq σsq lam - (σsq * bsq) / (s * bsq + σsq) =
        s * (lam * bsq - σsq) ^ 2 / ((s + lam) ^ 2 * (s * bsq + σsq)))

theorem ridgeRisk_opt_and_double_descent_suppression {d : ℕ} (hd : 0 < d)
    (s bsq : Fin d → ℝ) {σsq : ℝ} (hs : ∀ k, 0 < s k) (hσ : 0 ≤ σsq) :
    (HasDerivAt (ridgeRisk s bsq σsq)
      (-2 * σsq * ∑ k : Fin d, (s k)⁻¹ ^ 2) 0 ∧
      (0 < σsq → -2 * σsq * ∑ k : Fin d, (s k)⁻¹ ^ 2 < 0)) ∧
    (∀ lam : ℝ, 0 ≤ lam → (∀ k, 0 < s k * bsq k + σsq) →
      ∑ k : Fin d, (σsq * bsq k) / (s k * bsq k + σsq) ≤ ridgeRisk s bsq σsq lam) ∧
    (∀ b : ℝ, 0 < b → 0 < σsq →
      let R := ridgeRisk s (fun _ => b) σsq
      let lamStar := σsq / b
      (R lamStar = ∑ k : Fin d, (σsq * b) / (s k * b + σsq)) ∧
      (∀ lam : ℝ, 0 ≤ lam → R lamStar ≤ R lam ∧ (lam ≠ lamStar → R lamStar < R lam)) ∧
      (R lamStar < R 0) ∧
      (R lamStar < ∑ _k : Fin d, b))

theorem swa_ridge_d09_witness :
    ((1 + (99 / 100 : ℝ)) / (1 - 99 / 100) = 199 ∧
     emaVarFactor (99 / 100) < (1 / 100 : ℝ) ∧
     (1 / 200 : ℝ) < emaVarFactor (99 / 100)) ∧
    (let s : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 1 / 100
     let R := ridgeRisk s (fun _ => 1) (1 / 4)
     R 0 = 101 / 4 ∧
     R (1 / 4) = 151 / 130 ∧
     R (1 / 4) < 2 ∧
     20 * R (1 / 4) < R 0)

```

### `D10` — D10 (`D04 × D09 × O03 × O06` | Deepens `D-1`, `D-3`, `D-5`): — Discrete Ornstein–Uhlenbeck (`OU`) Fluctuation–Dissipation Law, Finite-Step Sharpness Repulsion & Basin-Stability Dic
*File*: `TheoryLab/NNSubRiemannian/D10OUFluctuationDissipation.lean` (274 lines | 4 theorems, 1 lemmas, 2 defs)

```lean
theorem ou_mse_and_stationary_energy {S : Type*} [Fintype S] (p : S → ℝ)
    (ξ : ℕ → S → ℝ) {η lam σsq : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (heos : η * lam < 2) (x₀ : ℝ)
    (hpsum : ∑ ω : S, p ω = 1)
    (hmean : ∀ j, ∑ ω : S, p ω * ξ j ω = 0)
    (hvar : ∀ j, ensVar p (ξ j) = σsq)
    (hcov : ∀ i j, i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) :
    (∀ k : ℕ,
      ensVar p (fun ω => ouIter η lam (fun j => ξ j ω) x₀ k) =
        (1 - η * lam) ^ (2 * k) * x₀ ^ 2 +
          (η * σsq / (lam * (2 - η * lam))) * (1 - (1 - η * lam) ^ (2 * k))) ∧
    Tendsto (fun k : ℕ => (1 / 2 : ℝ) * lam *
      ensVar p (fun ω => ouIter η lam (fun j => ξ j ω) x₀ k))
      atTop (𝓝 (ouStatEnergy η lam σsq))

theorem ou_gibbs_equipartition_limit (lam σsq : ℝ) :
    Tendsto (fun η : ℝ => ouStatEnergy η lam σsq / η) (𝓝[>] 0) (𝓝 (σsq / 4))

theorem ou_sharpness_repulsion_and_basin_dichotomy {η σsq : ℝ} (hη : 0 < η) (hσ : 0 < σsq) :
    (∀ lam₁ lam₂ : ℝ, lam₁ < lam₂ → η * lam₂ < 2 →
      ouStatEnergy η lam₁ σsq < ouStatEnergy η lam₂ σsq) ∧
    Tendsto (fun lam : ℝ => ouStatEnergy η lam σsq) (𝓝[<] (2 / η)) atTop ∧
    (∀ lam_flat lam_sharp : ℝ, 0 < lam_flat → η * lam_flat < 2 → 2 ≤ η * lam_sharp →
      |1 - η * lam_flat| < 1 ∧ 1 ≤ |1 - η * lam_sharp| ∧
      (2 < η * lam_sharp → Tendsto (fun k : ℕ => |1 - η * lam_sharp| ^ k) atTop atTop)) ∧
    (∀ lam_min lam_max : ℝ, 0 < lam_min → lam_min < lam_max → η * lam_max ≤ 1 →
      ∀ k : ℕ, 1 ≤ k → (1 - η * lam_max) ^ (2 * k) < (1 - η * lam_min) ^ (2 * k))

theorem ou_sharpness_d10_witness :
    (ouStatEnergy (1 / 10) 1 2 = 1 / 19 ∧
     ouStatEnergy (1 / 10) 15 2 = 1 / 5 ∧
     ouStatEnergy (1 / 10) 15 2 / ouStatEnergy (1 / 10) 1 2 = 19 / 5) ∧
    (|(1 - (1 / 5 : ℝ) * 1)| = 4 / 5 ∧
     |(1 - (1 / 5 : ℝ) * 15)| = 2 ∧
     Tendsto (fun k : ℕ => |(1 - (1 / 5 : ℝ) * 15)| ^ k) atTop atTop)

```

### `D11` — D11 (`D03 × D04 × D09 × O12` | Deepens `D-2`, `D-3`, `D-5`): — Neural Collapse Simplex `ETF`, Cosine Schedule Reflection Symmetry & `EMA` Drift-Lag vs. Variance Pareto
*File*: `TheoryLab/NNSubRiemannian/D11NeuralCollapseCosineEMA.lean` (316 lines | 4 theorems, 0 lemmas, 1 defs)

```lean
theorem neural_collapse_etf_bound_and_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hK : 2 ≤ K) (μ : Fin K → E)
    (hsum : ∑ c : Fin K, μ c = 0) (hunit : ∀ c : Fin K, ‖μ c‖ = 1) :
    (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, inner ℝ (μ i) (μ j) = -(K : ℝ)) ∧
    (∃ i j : Fin K, i ≠ j ∧ -1 / ((K : ℝ) - 1) ≤ inner ℝ (μ i) (μ j)) ∧
    ((∀ i j : Fin K, i ≠ j → inner ℝ (μ i) (μ j) = -1 / ((K : ℝ) - 1)) →
      ∀ i j : Fin K, i ≠ j → ‖μ i - μ j‖ ^ 2 = 2 * (K : ℝ) / ((K : ℝ) - 1))

theorem cosineLR_reflection_symmetry_and_avg {η_min η_max T : ℝ} (hT : 0 < T) :
    (∀ t : ℝ, cosineLR η_min η_max T t + cosineLR η_min η_max T (T - t) = η_max + η_min) ∧
    (∀ N : ℕ, 1 ≤ N →
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        cosineLR η_min η_max T (T * (2 * (k : ℝ) + 1) / (2 * (N : ℝ))) =
        (η_max + η_min) / 2)

theorem ema_linear_drift_lag_and_pareto {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (v m₀ : ℝ) :
    let lagInf : ℝ := (β / (1 - β)) * v
    (∀ k : ℕ, v * (k : ℝ) - emaDrift β v m₀ k = lagInf + β ^ k * (-m₀ - lagInf)) ∧
    ((β / (1 - β)) * ((1 - β) / (1 + β)) = β / (1 + β) ∧ β / (1 + β) < 1 / 2)

theorem neural_collapse_cosine_ema_d11_witness :
    ((∀ i j : Fin 3, i ≠ j →
        inner ℝ (canonETF 3 i) (canonETF 3 j) = -1 / 2 ∧
        ‖canonETF 3 i - canonETF 3 j‖ ^ 2 = 3) ∧
     (∀ i j : Fin 4, i ≠ j →
        inner ℝ (canonETF 4 i) (canonETF 4 j) = -1 / 3 ∧
        ‖canonETF 4 i - canonETF 4 j‖ ^ 2 = 8 / 3)) ∧
    (cosineLR (1 / 10) 1 100 25 + cosineLR (1 / 10) 1 100 75 = 11 / 10) ∧
    (((9 / 10 : ℝ) / (1 - 9 / 10)) * 1 = 9 ∧
     (1 - (9 / 10 : ℝ)) / (1 + 9 / 10) = 1 / 19 ∧
     ((9 / 10 : ℝ) / (1 - 9 / 10)) * ((1 - 9 / 10) / (1 + 9 / 10)) < 1 / 2)

```

### `D12` — D12 (`D01 × D05 × A04 × M02` | Deepens `D-1`, `D-4`, `D-5`): — Catastrophic Forgetting Exact Law, `EWC` Fisher Pareto & Logistic Max-Margin Dominance
*File*: `TheoryLab/NNSubRiemannian/D12ForgettingEWCAndMaxMargin.lean` (448 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem catastrophic_forgetting_exact_law {n₁ n₂ d : ℕ}
    (X₁ : Matrix (Fin n₁) (Fin d) ℝ) (X₂ : Matrix (Fin n₂) (Fin d) ℝ)
    (w₁ : Fin d → ℝ) (y₁ : Fin n₁ → ℝ) :
    (∀ α : Fin n₂ → ℝ,
      let w₂ := w₁ + X₂ᵀ.mulVec α
      X₁.mulVec w₂ - X₁.mulVec w₁ = (X₁ * X₂ᵀ).mulVec α ∧
      taskForgettingSq X₁ w₁ w₂ = ∑ i : Fin n₁, ((X₁ * X₂ᵀ).mulVec α i) ^ 2) ∧
    ((∀ α : Fin n₂ → ℝ, X₁.mulVec (w₁ + X₂ᵀ.mulVec α) = X₁.mulVec w₁) ↔ X₁ * X₂ᵀ = 0) ∧
    (X₁.mulVec w₁ = y₁ → ∀ α : Fin n₂ → ℝ,
      let w₂ := w₁ + X₂ᵀ.mulVec α
      ∑ i : Fin n₁, (X₁.mulVec w₂ i - y₁ i) ^ 2 =
        ∑ i : Fin n₁, ((X₁ * X₂ᵀ).mulVec α i) ^ 2)

theorem ewc_forgetting_plasticity_pareto {d : ℕ}
    (F w₁ w₂ : Fin d → ℝ) (hF : ∀ i, 0 < F i) {lam : ℝ} (hlam : 0 ≤ lam) :
    let wstar := ewcOpt F w₁ w₂ lam
    (∀ w : Fin d → ℝ,
      ewcLoss F w₁ w₂ lam w = ewcLoss F w₁ w₂ lam wstar +
        (1 / 2) * ∑ i : Fin d, (1 + lam * F i) * (w i - wstar i) ^ 2) ∧
    (∀ w : Fin d → ℝ, ewcLoss F w₁ w₂ lam wstar ≤ ewcLoss F w₁ w₂ lam w ∧
      (ewcLoss F w₁ w₂ lam w = ewcLoss F w₁ w₂ lam wstar → w = wstar)) ∧
    (∀ i : Fin d,
      F i * (wstar i - w₁ i) ^ 2 = F i * (w₂ i - w₁ i) ^ 2 / (1 + lam * F i) ^ 2 ∧
      (wstar i - w₂ i) ^ 2 = (lam * F i) ^ 2 * (w₂ i - w₁ i) ^ 2 / (1 + lam * F i) ^ 2 ∧
      |wstar i - w₁ i| + |wstar i - w₂ i| = |w₂ i - w₁ i| ∧
      (0 < lam → F i * |wstar i - w₁ i| = lam⁻¹ * |wstar i - w₂ i|)) ∧
    (∀ (lam₁ lam₂ : ℝ) (i : Fin d), 0 ≤ lam₁ → lam₁ < lam₂ → w₁ i ≠ w₂ i →
      F i * (ewcOpt F w₁ w₂ lam₂ i - w₁ i) ^ 2 < F i * (ewcOpt F w₁ w₂ lam₁ i - w₁ i) ^ 2 ∧
      (ewcOpt F w₁ w₂ lam₁ i - w₂ i) ^ 2 < (ewcOpt F w₁ w₂ lam₂ i - w₂ i) ^ 2)

theorem logistic_max_margin_dominance {N d : ℕ} (hN : 0 < N)
    (z : Fin N → Fin d → ℝ) :
    (∀ w : Fin d → ℝ,
      Real.log (1 + Real.exp (-datasetMargin hN z w)) ≤ logisticLoss z w ∧
      logisticLoss z w ≤ (N : ℝ) * Real.log (1 + Real.exp (-datasetMargin hN z w))) ∧
    (∀ (uStar u : Fin d → ℝ) (R : ℝ),
      0 ≤ datasetMargin hN z u →
      datasetMargin hN z u < datasetMargin hN z uStar →
      Real.log (2 * (N : ℝ)) / (datasetMargin hN z uStar - datasetMargin hN z u) < R →
      logisticLoss z (fun j => R * uStar j) < logisticLoss z (fun j => R * u j))

theorem forgetting_ewc_margin_d12_witness :
    (let X₁ : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 0]]
      let X₂_orth : Matrix (Fin 1) (Fin 2) ℝ := ![![0, 1]]
      let X₂_corr : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
      (∀ α : Fin 1 → ℝ, taskForgettingSq X₁ 0 (0 + X₂_orthᵀ.mulVec α) = 0) ∧
      taskForgettingSq X₁ 0 (0 + X₂_corrᵀ.mulVec ![2]) = 4) ∧
    (let F : Fin 2 → ℝ := ![9, 1]
      let wstar := ewcOpt F 0 (fun _ => 1) 1
      wstar ⟨0, by norm_num⟩ = 1 / 10 ∧
      wstar ⟨1, by norm_num⟩ = 1 / 2 ∧
      F ⟨0, by norm_num⟩ * (wstar ⟨0, by norm_num⟩ - 0) ^ 2 = 9 / 100 ∧
      F ⟨1, by norm_num⟩ * (wstar ⟨1, by norm_num⟩ - 0) ^ 2 = 1 / 4) ∧
    (let z : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, -1]]
      let u1 : Fin 2 → ℝ := ![1, 0]
      let u2 : Fin 2 → ℝ := ![1 / 2, 0]
      logisticLoss z (fun j => 3 * u1 j) < logisticLoss z (fun j => 3 * u2 j))

```

### `D13` — D13 (`D01 × D04 × A01 × A04 × M13` | Deepens `D-2`, `D-3`, `D-4`): — `DPO` Optimal Gibbs Policy & `Z`-Cancellation, Softmax Temperature Limits & Bregman Three-Point Identity
*File*: `TheoryLab/NNSubRiemannian/D13DPOBregmanAndTemperature.lean` (336 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem dpo_optimal_policy_and_loss {K : ℕ} (hK : 0 < K)
    (piRef r : Fin K → ℝ) (hRef : ∀ i, 0 < piRef i) {β : ℝ} (hβ : 0 < β) :
    let Z := dpoZ piRef r β
    let piStar := dpoOptPolicy piRef r β
    (0 < Z ∧ (∀ i, 0 < piStar i) ∧ ∑ i : Fin K, piStar i = 1) ∧
    (rlhfObj piRef r β piStar = β * Real.log Z) ∧
    (∀ pi : Fin K → ℝ, (∀ i, 0 < pi i) → ∑ i : Fin K, pi i = 1 →
      rlhfObj piRef r β piStar - rlhfObj piRef r β pi =
        β * ∑ i : Fin K, pi i * Real.log (pi i / piStar i) ∧
      rlhfObj piRef r β pi ≤ rlhfObj piRef r β piStar ∧
      (rlhfObj piRef r β pi = rlhfObj piRef r β piStar → pi = piStar)) ∧
    ((∀ i, r i = β * Real.log (piStar i / piRef i) + β * Real.log Z) ∧
      (∀ w l, r w - r l = β * (Real.log (piStar w / piRef w) - Real.log (piStar l / piRef l))))

theorem softmax_temperature_bounds {K : ℕ} (hK : 0 < K) (z : Fin K → ℝ) :
    (∀ τ : ℝ, (∀ i, 0 < tempSoftmax z τ i) ∧ ∑ i : Fin K, tempSoftmax z τ i = 1) ∧
    (∀ τ : ℝ, 0 < τ → ∀ i j : Fin K, z i < z j ↔ tempSoftmax z τ i < tempSoftmax z τ j) ∧
    (∀ i j : Fin K, z j < z i →
      Tendsto (fun τ : ℝ => tempSoftmax z τ j / tempSoftmax z τ i) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i : Fin K, Tendsto (fun τ : ℝ => tempSoftmax z τ i) atTop (𝓝 (1 / (K : ℝ))))

theorem bregman_three_point_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (g : E → E) (x y z : E) :
    (bregmanDiv ψ g x y + bregmanDiv ψ g y z - bregmanDiv ψ g x z =
      inner ℝ (g z - g y) (x - y)) ∧
    (let ψq : E → ℝ := fun u => ‖u‖ ^ 2 / 2;
      bregmanDiv ψq id x y = ‖x - y‖ ^ 2 / 2 ∧
      ‖x - y‖ ^ 2 + ‖y - z‖ ^ 2 - ‖x - z‖ ^ 2 = 2 * inner ℝ (z - y) (x - y))

theorem dpo_temp_bregman_d13_witness :
    (let piRef : Fin 2 → ℝ := fun _ => 1 / 2
      let r : Fin 2 → ℝ := ![Real.log 3, 0]
      dpoZ piRef r 1 = 2 ∧
      dpoOptPolicy piRef r 1 ⟨0, by norm_num⟩ = 3 / 4 ∧
      dpoOptPolicy piRef r 1 ⟨1, by norm_num⟩ = 1 / 4 ∧
      rlhfObj piRef r 1 piRef < rlhfObj piRef r 1 (dpoOptPolicy piRef r 1)) ∧
    (let z : Fin 2 → ℝ := ![2, 0];
      tempSoftmax z 1 ⟨1, by norm_num⟩ / tempSoftmax z 1 ⟨0, by norm_num⟩ = Real.exp (-2) ∧
      tempSoftmax z 2 ⟨1, by norm_num⟩ / tempSoftmax z 2 ⟨0, by norm_num⟩ = Real.exp (-1)) ∧
    (bregmanDiv (fun u : ℝ => u ^ 2 / 2) id 3 1 = 2 ∧
      bregmanDiv (fun u : ℝ => u ^ 2 / 2) id 3 1 + bregmanDiv (fun u : ℝ => u ^ 2 / 2) id 1 0 -
        bregmanDiv (fun u : ℝ => u ^ 2 / 2) id 3 0 = -2)

```

### `D14` — D14 (`D01 × D04 × D06 × D11 × O14` | Deepens `D-1`, `D-3`, `D-4`, `D-5`): — Linear Cooldown Variance Law, Spectral-Bias Time Ratio & Model-Soup Diversity Gain
*File*: `TheoryLab/NNSubRiemannian/D14CooldownSpectralSoup.lean` (326 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem linear_cooldown_variance_law {η0 : ℝ} (hη0 : 0 < η0) {T : ℕ} (hT : 1 ≤ T) :
    let S1 := ∑ t ∈ Finset.range T, linCooldown η0 T t
    let S2 := ∑ t ∈ Finset.range T, linCooldown η0 T t ^ 2
    S1 = η0 * ((T : ℝ) + 1) / 2 ∧
    S2 = η0 ^ 2 * (((T : ℝ) + 1) * (2 * (T : ℝ) + 1)) / (6 * (T : ℝ)) ∧
    S2 / S1 ^ 2 = 2 * (2 * (T : ℝ) + 1) / (3 * (T : ℝ) * ((T : ℝ) + 1)) ∧
    S2 / S1 ^ 2 < 4 / (3 * (T : ℝ)) ∧
    (2 ≤ T → 1 / (T : ℝ) < S2 / S1 ^ 2) ∧
    linCooldown η0 T (T - 1) ^ 2 = η0 ^ 2 / (T : ℝ) ^ 2

theorem spectral_bias_time_ratio {r0 ε lamJ lamK : ℝ}
    (hε : 0 < ε) (hr : ε < r0) (hlamJ : 0 < lamJ) (hlam : lamJ < lamK) :
    let tK := Real.log (r0 / ε) / lamK
    let tJ := Real.log (r0 / ε) / lamJ
    (0 < tK ∧ tK < tJ) ∧
    (modeResidual r0 lamK tK = ε ∧ modeResidual r0 lamJ tJ = ε) ∧
    (∀ t : ℝ, tK < t → modeResidual r0 lamK t < ε) ∧
    (tJ / tK = lamK / lamJ ∧ 1 < lamK / lamJ) ∧
    (∀ t : ℝ, 0 < t → modeResidual r0 lamK t < modeResidual r0 lamJ t)

theorem model_soup_diversity_gain {E F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {M : ℕ} (A : E →ₗ[ℝ] F) (b : F) (p : Fin M → ℝ) (w : Fin M → E)
    (hp_nn : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin M, p m = 1) :
    let wBar : E := ∑ m : Fin M, p m • w m
    (∑ m : Fin M, p m * ‖A (w m) - b‖ ^ 2 - ‖A wBar - b‖ ^ 2 =
      ∑ m : Fin M, p m * ‖A (w m) - A wBar‖ ^ 2) ∧
    (‖A wBar - b‖ ^ 2 ≤ ∑ m : Fin M, p m * ‖A (w m) - b‖ ^ 2) ∧
    ((∃ m : Fin M, 0 < p m ∧ A (w m) ≠ A wBar) →
      ‖A wBar - b‖ ^ 2 < ∑ m : Fin M, p m * ‖A (w m) - b‖ ^ 2)

theorem cooldown_spectral_soup_d14_witness :
    (let S1 := ∑ t ∈ Finset.range 10, linCooldown 1 10 t
     let S2 := ∑ t ∈ Finset.range 10, linCooldown 1 10 t ^ 2
     S1 = 11 / 2 ∧ S2 = 77 / 20 ∧ S2 / S1 ^ 2 = 7 / 55 ∧
     1 / 10 < S2 / S1 ^ 2 ∧ S2 / S1 ^ 2 < 2 / 15 ∧
     linCooldown 1 10 9 ^ 2 = 1 / 100) ∧
    (let tK := Real.log (Real.exp 2 / 1) / 4
     let tJ := Real.log (Real.exp 2 / 1) / 1
     tK = 1 / 2 ∧ tJ = 2 ∧ tJ / tK = 4 ∧
     modeResidual (Real.exp 2) 4 tK = 1 ∧ modeResidual (Real.exp 2) 1 tJ = 1) ∧
    (let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
     let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
     let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0, e1]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let wBar := ∑ m : Fin 2, p m • w m
     ∑ m : Fin 2, p m * ‖w m‖ ^ 2 = 1 ∧ ‖wBar‖ ^ 2 = 1 / 2 ∧
     ‖wBar‖ ^ 2 < ∑ m : Fin 2, p m * ‖w m‖ ^ 2)

```

### `D15` — D15 (`D04 × D13 × A01 × A04 × M14 × M15` | Deepens `D-2`, `D-3`, `D-4`): — Discrete KL Data Processing Inequality, `InfoNCE` Contrastive Margin & Robbins–Monro Harmonic Schedule
*File*: `TheoryLab/NNSubRiemannian/D15KLDPIInfoNCEAndRobbinsMonro.lean` (542 lines | 5 theorems, 0 lemmas, 6 defs)

```lean
theorem log_sum_ineq {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i)
    (hA : 0 < ∑ i ∈ s, a i) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) ∧
    ((∃ i₀ ∈ s, 0 < a i₀ ∧ a i₀ / b i₀ ≠ (∑ i ∈ s, a i) / (∑ i ∈ s, b i)) →
      (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) <
        ∑ i ∈ s, a i * Real.log (a i / b i))

theorem kl_data_processing_ineq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : ι → κ → ℝ) (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hT_nn : ∀ i j, 0 ≤ T i j)
    (hT_row : ∀ i, ∑ j : κ, T i j = 1)
    (hTp : ∀ j, 0 < markovPush T p j)
    (hTq : ∀ j, 0 < markovPush T q j) :
    klDiv p p = 0 ∧
    (∑ i : ι, p i = ∑ i : ι, q i → 0 ≤ klDiv p q) ∧
    klDiv (markovPush T p) (markovPush T q) ≤ klDiv p q

theorem infonce_margin_and_mi_bound {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ)
    (s : Fin K → ℝ) (i₀ : Fin K) :
    (0 < infoNCEProb τ s i₀ ∧ infoNCEProb τ s i₀ ≤ 1 ∧ 0 ≤ infoNCELoss τ s i₀ ∧
      (2 ≤ K → 0 < infoNCELoss τ s i₀)) ∧
    (∀ c : ℝ, infoNCELoss τ (fun j => s j + c) i₀ = infoNCELoss τ s i₀) ∧
    ((∀ j : Fin K, s j = s i₀) →
      infoNCEProb τ s i₀ = 1 / (K : ℝ) ∧ infoNCELoss τ s i₀ = Real.log (K : ℝ)) ∧
    (∀ m : ℝ, (∀ j : Fin K, j ≠ i₀ → m ≤ s i₀ - s j) →
      infoNCELoss τ s i₀ ≤ Real.log (1 + ((K : ℝ) - 1) * Real.exp (-m / τ))) ∧
    Tendsto (fun x : ℝ => Real.log (1 + ((K : ℝ) - 1) * Real.exp (-x))) atTop (nhds 0) ∧
    (Real.log (K : ℝ) - infoNCELoss τ s i₀ = Real.log ((K : ℝ) * infoNCEProb τ s i₀) ∧
      Real.log (K : ℝ) - infoNCELoss τ s i₀ ≤ Real.log (K : ℝ) ∧
      (0 ≤ Real.log (K : ℝ) - infoNCELoss τ s i₀ ↔ 1 / (K : ℝ) ≤ infoNCEProb τ s i₀))

theorem robbins_monro_harmonic_bounds :
    (∀ m : ℕ, 1 + (m : ℝ) / 2 ≤ harmonicSum (2 ^ m)) ∧
    (∀ T : ℕ, 1 ≤ T → invSqSum T ≤ 2 - 1 / (T : ℝ) ∧ invSqSum T < 2) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ T : ℕ,
      ∑ k ∈ Finset.range T, γ ^ k = (1 - γ ^ T) / (1 - γ) ∧
      ∑ k ∈ Finset.range T, γ ^ k ≤ 1 / (1 - γ) ∧
      (0 < γ ∨ T = 0 → ∑ k ∈ Finset.range T, γ ^ k < 1 / (1 - γ)))

theorem kl_infonce_rm_d15_witness :
    (let T : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
     let p : Fin 2 → ℝ := ![4 / 5, 1 / 5]
     let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     markovPush T p 0 = 13 / 20 ∧ markovPush T p 1 = 7 / 20 ∧
     klDiv (markovPush T p) (markovPush T q) < klDiv p q) ∧
    (let s : Fin 4 → ℝ := ![Real.log 3, 0, 0, 0]
     infoNCEProb 1 s 0 = 1 / 2 ∧
     infoNCELoss 1 s 0 = Real.log 2 ∧
     Real.log (1 + ((4 : ℝ) - 1) * Real.exp (-Real.log 3 / 1)) = Real.log 2 ∧
     Real.log (4 : ℝ) - infoNCELoss 1 s 0 = Real.log 2) ∧
    (3 ≤ harmonicSum 16 ∧ invSqSum 16 ≤ 31 / 16 ∧ invSqSum 16 < 2)

```

### `D16` — D16 (`D04 × D13 × D15 × A01 × O17` | Deepens `D-1`, `D-3`, `D-4`, `D-5`): — Hilbert Strong-Convexity ⇒ `PL` Linear Rate & `κ log(1/ε)` Complexity, and Arbitrary-`K` `Hedge` `O(√T l
*File*: `TheoryLab/NNSubRiemannian/D16StrongConvPLAndHedge.lean` (347 lines | 3 theorems, 1 lemmas, 3 defs)

```lean
theorem hilbert_strong_convex_implies_pl_and_linear_rate :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (x y g : E) (fx fy μ : ℝ),
      0 < μ → fx + inner ℝ g (y - x) + (μ / 2) * ‖y - x‖ ^ 2 ≤ fy →
      2 * μ * (fx - fy) ≤ ‖g‖ ^ 2) ∧
    (∀ (fVal gNormSq : ℕ → ℝ) (fStar μ L : ℝ),
      0 < μ → μ ≤ L →
      fStar ≤ fVal 0 →
      (∀ t : ℕ, fVal (t + 1) ≤ fVal t - (1 / (2 * L)) * gNormSq t) →
      (∀ t : ℕ, 2 * μ * (fVal t - fStar) ≤ gNormSq t) →
      ∀ T : ℕ,
        fVal T - fStar ≤ (1 - μ / L) ^ T * (fVal 0 - fStar) ∧
        fVal T - fStar ≤ Real.exp (-(T : ℝ) / (L / μ)) * (fVal 0 - fStar) ∧
        (∀ ε : ℝ, 0 < ε → 0 < fVal 0 - fStar →
          (L / μ) * Real.log ((fVal 0 - fStar) / ε) ≤ (T : ℝ) →
          fVal T - fStar ≤ ε))

theorem hedge_online_regret_bound {K : ℕ} (hK : 1 ≤ K) (ℓ : ℕ → Fin K → ℝ)
    (hℓ0 : ∀ t i, 0 ≤ ℓ t i) (hℓ1 : ∀ t i, ℓ t i ≤ 1) :
    (∀ (η : ℝ) (T : ℕ) (iStar : Fin K), 0 < η →
      (∑ t ∈ Finset.range T, ∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) -
        (∑ t ∈ Finset.range T, ℓ t iStar) ≤
        Real.log (K : ℝ) / η + η * (T : ℝ) / 2) ∧
    (2 ≤ K → ∀ T : ℕ, 1 ≤ T → ∀ iStar : Fin K,
      let ηStar := Real.sqrt (2 * Real.log (K : ℝ) / (T : ℝ))
      (∑ t ∈ Finset.range T, ∑ i : Fin K, hedgeP ηStar ℓ t i * ℓ t i) -
        (∑ t ∈ Finset.range T, ℓ t iStar) ≤
        Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ)))

theorem sc_pl_hedge_d16_witness :
    ((∀ T : ℕ, (1 - (1 : ℝ) / 10) ^ T ≤ Real.exp (-(T : ℝ) / 10)) ∧
     (9 / 10 : ℝ) ^ 23 < 1 / 10) ∧
    (∀ (ℓ : ℕ → Fin 4 → ℝ), (∀ t i, 0 ≤ ℓ t i) → (∀ t i, ℓ t i ≤ 1) →
      ∀ iStar : Fin 4,
        (∑ t ∈ Finset.range 16, ∑ i : Fin 4, hedgeP (1 / 2) ℓ t i * ℓ t i) -
          (∑ t ∈ Finset.range 16, ℓ t iStar) ≤ 2 * Real.log 4 + 4 ∧
        (∑ t ∈ Finset.range 8, ∑ i : Fin 4, hedgeP (Real.sqrt (2 * Real.log 4 / 8)) ℓ t i * ℓ t i) -
          (∑ t ∈ Finset.range 8, ℓ t iStar) ≤ 4 * Real.sqrt (Real.log 4))

```

### `D17` — D17 (`D04 × D05 × D13 × D15 × A04 × O18` | Deepens `D-1`, `D-3`, `D-4`, `D-5`): — Strictly Proper Cross-Entropy Scoring Rule, `Bousquet–Elisseeff` Uniform Stability & `Θ(√T)` Inver
*File*: `TheoryLab/NNSubRiemannian/D17ProperStabilityAndSqrtLR.lean` (249 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem cross_entropy_strictly_proper {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : ι, p i = 1) (hsq : ∑ i : ι, q i = 1) :
    crossEnt p q - crossEnt p p = klDiv p q ∧
    crossEnt p p ≤ crossEnt p q ∧
    (crossEnt p q = crossEnt p p ↔ q = p)

theorem uniform_stability_and_contraction :
    (∀ {n : ℕ}, 1 ≤ n → ∀ (ℓRepl ℓEmp : Fin n → ℝ) (β : ℝ),
      (∀ i, |ℓRepl i - ℓEmp i| ≤ β) →
      |(1 / (n : ℝ)) * ∑ i : Fin n, (ℓRepl i - ℓEmp i)| ≤ β) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) (η μ : ℝ),
      ‖(x - (η * μ) • x) - (y - (η * μ) • y)‖ = |1 - η * μ| * ‖x - y‖ ∧
      (0 ≤ η * μ → η * μ ≤ 2 → ‖(x - (η * μ) • x) - (y - (η * μ) • y)‖ ≤ ‖x - y‖) ∧
      (0 < η * μ → η * μ < 2 → x ≠ y → ‖(x - (η * μ) • x) - (y - (η * μ) • y)‖ < ‖x - y‖))

theorem inv_sqrt_schedule_sandwich (T : ℕ) :
    Real.sqrt (T : ℝ) ≤ invSqrtSum T ∧
    invSqrtSum T ≤ 2 * Real.sqrt (T : ℝ) ∧
    (∀ ε : ℝ, 0 < ε →
      ∑ t ∈ Finset.range T, (1 : ℝ) / Real.sqrt (ε + cumEnergy (fun _ => (1 : ℝ)) (t + 1)) ≤
        2 * Real.sqrt (T : ℝ))

theorem proper_stab_sqrt_d17_witness :
    (let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     let q : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
     crossEnt p q - crossEnt p p = (1 / 4) * Real.log 2 ∧
     crossEnt p p < crossEnt p q) ∧
    (∀ ℓRepl ℓEmp : Fin 100 → ℝ, (∀ i, |ℓRepl i - ℓEmp i| ≤ 1 / 50) →
      |(1 / (100 : ℝ)) * ∑ i : Fin 100, (ℓRepl i - ℓEmp i)| ≤ 1 / 50) ∧
    (4 ≤ invSqrtSum 16 ∧ invSqrtSum 16 ≤ 8)

```

### `D18` — D18 (`D01 × D04 × D15 × D16 × D17 × O19 × M16 × M17` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — Strictly Proper `Brier` Scoring Rule & `Gini–TV–KL` Calibration Chain, and Hilb
*File*: `TheoryLab/NNSubRiemannian/D18BrierAndPolyakRuppert.lean` (297 lines | 3 theorems, 0 lemmas, 2 defs)

```lean
theorem brier_strictly_proper_and_kl_bound {K : ℕ} (hK : 1 ≤ K) (p q : Fin K → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i)
    (hsp : ∑ i : Fin K, p i = 1) (hsq : ∑ i : Fin K, q i = 1) :
    (brierLoss p q - brierLoss p p = ∑ i : Fin K, (p i - q i) ^ 2) ∧
    (brierLoss p p ≤ brierLoss p q ∧ (brierLoss p q = brierLoss p p ↔ q = p)) ∧
    (brierLoss p p = 1 - collProb p ∧ 0 ≤ brierLoss p p ∧ brierLoss p p ≤ 1 - 1 / (K : ℝ)) ∧
    (∑ i : Fin K, (p i - q i) ^ 2 ≤ 2 * tvDist p q ∧
      ∑ i : Fin K, (p i - q i) ^ 2 ≤ 4 * (tvDist p q) ^ 2) ∧
    ((∀ i, 0 < p i) → (∀ i, 0 < q i) → brierLoss p q - brierLoss p p ≤ 4 * klDiv p q)

theorem hilbert_polyak_ruppert_and_psgd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (xStar : E) {T : ℕ} (hT : 1 ≤ T) :
    ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t - xStar‖ ^ 2 =
      ‖avgIter x T - xStar‖ ^ 2 +
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t - avgIter x T‖ ^ 2) ∧
    (‖avgIter x T - xStar‖ ^ 2 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t - xStar‖ ^ 2) ∧
    (∀ (f : E → ℝ) (g : ℕ → E) {C D G : ℝ},
      0 < C → ‖xStar‖ ≤ C → 0 < D → 0 < G →
      let η := D / (G * Real.sqrt T)
      ‖x 0 - xStar‖ ≤ D →
      (∀ t < T, ‖g t‖ ≤ G) →
      (∀ t < T, x (t + 1) = gradClip C (x t - η • g t)) →
      f (avgIter x T) ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f (x t) →
      (∀ t < T, f (x t) - f xStar ≤ inner ℝ (g t) (x t - xStar)) →
      f (avgIter x T) - f xStar ≤ D * G / Real.sqrt T)

theorem brier_pr_d18_witness :
    (let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     let q : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
     brierLoss p p = 5 / 8 ∧ brierLoss p q = 2 / 3 ∧
     brierLoss p q - brierLoss p p = 1 / 24 ∧
     tvDist p q = 1 / 6 ∧
     (1 / 24 : ℝ) ≤ 4 * (tvDist p q) ^ 2) ∧
    (let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t =>
       if t = 0 then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 3]
       else (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 1]
     (1 / 2 : ℝ) * ∑ t ∈ Finset.range 2, ‖x t‖ ^ 2 = 10 ∧
     ‖avgIter x 2‖ ^ 2 = 8 ∧
     (1 / 2 : ℝ) * ∑ t ∈ Finset.range 2, ‖x t - avgIter x 2‖ ^ 2 = 2)

```

### `D19` — D19 (`D15 × D16 × D17 × D18 × M16 × M17 × M18` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — Joint Convexity of Discrete `KL`, `Jensen–Shannon` Divergence `[0, log 2]` & `TV` San
*File*: `TheoryLab/NNSubRiemannian/D19KLConvJSDAndMurphy.lean` (431 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem kl_jointly_convex {ι : Type*} [Fintype ι]
    (p₁ p₂ q₁ q₂ : ι → ℝ) {lam : ℝ}
    (hp₁ : ∀ i, 0 < p₁ i) (hp₂ : ∀ i, 0 < p₂ i)
    (hq₁ : ∀ i, 0 < q₁ i) (hq₂ : ∀ i, 0 < q₂ i)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    klDiv (fun i => lam * p₁ i + (1 - lam) * p₂ i)
          (fun i => lam * q₁ i + (1 - lam) * q₂ i) ≤
      lam * klDiv p₁ q₁ + (1 - lam) * klDiv p₂ q₂

theorem jsd_identity_and_bounds {K : ℕ} (hK : 1 ≤ K) (p q : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : Fin K, p i = 1) (hsq : ∑ i : Fin K, q i = 1) :
    jsd p q = shannonEnt (mixDist p q) - (shannonEnt p + shannonEnt q) / 2 ∧
    jsd p q = jsd q p ∧
    (0 ≤ jsd p q ∧ jsd p q ≤ Real.log 2) ∧
    (1 / 4 : ℝ) * (tvDist p q) ^ 2 ≤ jsd p q

theorem brier_murphy_decomp {N B : ℕ} (hN : 1 ≤ N)
    (bin : Fin N → Fin B) (y : Fin N → ℝ) (f : Fin B → ℝ)
    (hbin_y : ∀ i : Fin N, y i = 0 ∨ y i = 1) :
    let yBar : ℝ := (∑ i : Fin N, y i) / (N : ℝ)
    let REL : ℝ := (1 / (N : ℝ)) * ∑ b : Fin B, binCount bin b * (f b - binMean bin y b) ^ 2
    let RES : ℝ := (1 / (N : ℝ)) * ∑ b : Fin B, binCount bin b * (binMean bin y b - yBar) ^ 2
    let UNC : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, (y i - yBar) ^ 2
    (∀ y₀ f₀ : ℝ, brierLoss ![y₀, 1 - y₀] ![f₀, 1 - f₀] =
      2 * (f₀ - y₀) ^ 2 + 2 * y₀ * (1 - y₀)) ∧
    ((1 / (N : ℝ)) * ∑ i : Fin N, (f (bin i) - y i) ^ 2 = REL - RES + UNC) ∧
    (0 ≤ REL ∧ 0 ≤ RES ∧ UNC = yBar * (1 - yBar) ∧ 0 ≤ UNC ∧ UNC ≤ 1 / 4)

theorem kl_jsd_murphy_d19_witness :
    (let p₁ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     let p₂ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
     let q₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let q₂ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     klDiv (fun i => (1 / 2 : ℝ) * p₁ i + (1 - 1 / 2) * p₂ i)
           (fun i => (1 / 2 : ℝ) * q₁ i + (1 - 1 / 2) * q₂ i) ≤
       (1 / 2 : ℝ) * klDiv p₁ q₁ + (1 - 1 / 2) * klDiv p₂ q₂) ∧
    (let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     let q : Fin 2 → ℝ := ![3 / 4, 1 / 4]
     tvDist p q = 1 / 2 ∧ (1 / 16 : ℝ) ≤ jsd p q ∧ jsd p q ≤ Real.log 2) ∧
    (let bin : Fin 4 → Fin 2 := ![0, 0, 1, 1]
     let y : Fin 4 → ℝ := ![1, 0, 1, 1]
     let f : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     (1 / 4 : ℝ) * ∑ i : Fin 4, (f (bin i) - y i) ^ 2 = 3 / 16 ∧
     (1 / 4 : ℝ) * ∑ b : Fin 2, binCount bin b * (f b - binMean bin y b) ^ 2 = 1 / 16 ∧
     (1 / 4 : ℝ) * ∑ b : Fin 2, binCount bin b * (binMean bin y b - 3 / 4) ^ 2 = 1 / 16 ∧
     (1 / 4 : ℝ) * ∑ i : Fin 4, (y i - 3 / 4) ^ 2 = 3 / 16)

```

### `D20` — D20 (`D15 × D16 × D17 × D18 × D19 × M17 × M20 × O21` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **20th `D` Milestone**): — Shannon `Entropy Chain Rule` & Conditional Entropy, `J
*File*: `TheoryLab/NNSubRiemannian/D20ChainRuleJSDAndProxIter.lean` (317 lines | 4 theorems, 0 lemmas, 1 defs)

```lean
theorem entropy_chain_rule_and_cond {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Fin m × Fin n → ℝ) (hp : ∀ ij, 0 < p ij) (hsp : ∑ ij : Fin m × Fin n, p ij = 1) :
    finEnt p = finEnt (margX p) + condEnt p ∧
    klDiv p (prodDist p) = finEnt (margY p) - condEnt p ∧
    (0 ≤ condEnt p ∧ condEnt p ≤ finEnt (margY p)) ∧
    (condEnt p = finEnt (margY p) ↔ ∀ i j, p (i, j) = margX p i * margY p j)

theorem jsd_kl_upper_and_pinning {K : ℕ} (hK : 1 ≤ K) (p q : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : Fin K, p i = 1) (hsq : ∑ i : Fin K, q i = 1) :
    jsd p q ≤ (klDiv p q + klDiv q p) / 4 ∧
    (jsd p q = 0 ↔ p = q)

theorem hilbert_prox_iter_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E → E) (x : ℕ → E) (xStar : E) {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (hzero : T xStar = 0) (steps : ℕ)
    (hstep : ∀ t < steps, x (t + 1) + η • T (x (t + 1)) = x t)
    (hsm : ∀ u : E, μ * ‖u - xStar‖ ^ 2 ≤ inner ℝ (T u - T xStar) (u - xStar)) :
    ‖x steps - xStar‖ ≤ (1 / (1 + η * μ)) ^ steps * ‖x 0 - xStar‖ ∧
    ‖x steps - xStar‖ ≤
      Real.exp (-(steps : ℝ) * (η * μ / (1 + η * μ))) * ‖x 0 - xStar‖

theorem chain_jsd_prox_d20_witness :
    (let p_corr : Fin 2 × Fin 2 → ℝ := fun ij => if ij.1 = ij.2 then 3 / 8 else 1 / 8
     finEnt p_corr = finEnt (margX p_corr) + condEnt p_corr ∧
     condEnt p_corr < finEnt (margY p_corr)) ∧
    (let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     let q : Fin 2 → ℝ := ![3 / 4, 1 / 4]
     0 < jsd p q ∧ jsd p q ≤ (klDiv p q + klDiv q p) / 4) ∧
    (let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t =>
       if t = 0 then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![9, 18]
       else if t = 1 then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 6]
       else (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 2]
     ‖x 2‖ ≤ (1 / (1 + (1 : ℝ) * 2)) ^ 2 * ‖x 0‖ ∧
     ‖x 2‖ ^ 2 = (1 / 3 : ℝ) ^ 4 * ‖x 0‖ ^ 2)

```

### `D21` — D21 (`D15 × D18 × D19 × D20 × O20 × O21 × O22 × M20` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — `KL` Mirror-Descent Telescoping Regret (`log K / η`), Exact `Brier` Ensemble Di
*File*: `TheoryLab/NNSubRiemannian/D21KLMirrorBrierSoupAndDamped.lean` (303 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem kl_mirror_descent_regret {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η)
    (ℓ : ℕ → Fin K → ℝ) (p : ℕ → Fin K → ℝ) (u : Fin K → ℝ) (T : ℕ)
    (hp0_pos : ∀ i, 0 < p 0 i) (hsp0 : ∑ i : Fin K, p 0 i = 1)
    (hu_pos : ∀ i, 0 < u i) (hsu : ∑ i : Fin K, u i = 1)
    (hstep : ∀ t < T, p (t + 1) = klProxDist (p t) (ℓ t) η) :
    (∀ t < T, η * ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i =
      klDiv u (p t) - klDiv u (p (t + 1)) - klDiv (p (t + 1)) (p t)) ∧
    (∑ t ∈ Finset.range T, ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i ≤ klDiv u (p 0) / η) ∧
    ((p 0 = fun _ => 1 / (K : ℝ)) →
      ∑ t ∈ Finset.range T, ∑ i : Fin K, (p (t + 1) i - u i) * ℓ t i ≤ Real.log K / η)

theorem brier_ensemble_jensen_gain {M K : ℕ}
    (w : Fin M → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hsw : ∑ s : Fin M, w s = 1)
    (p : Fin K → ℝ) (hsp : ∑ i : Fin K, p i = 1)
    (q : Fin M → Fin K → ℝ) :
    let qBar : Fin K → ℝ := fun i => ∑ s : Fin M, w s * q s i
    ((∑ s : Fin M, w s * brierLoss p (q s)) - brierLoss p qBar =
      ∑ s : Fin M, w s * ∑ i : Fin K, (q s i - qBar i) ^ 2) ∧
    brierLoss p qBar ≤ ∑ s : Fin M, w s * brierLoss p (q s)

theorem damped_prox_linear_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E → E) (xStar x u : E) {lam η μ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hη : 0 < η) (hμ : 0 < μ)
    (hzero : T xStar = 0) (hu : u + η • T u = x)
    (hsm : μ * ‖u - xStar‖ ^ 2 ≤ inner ℝ (T u - T xStar) (u - xStar)) :
    let x' := (1 - lam) • x + lam • u
    let ρ := 1 - lam + lam / (1 + η * μ)
    ‖x' - xStar‖ ≤ ρ * ‖x - xStar‖ ∧ 0 < ρ ∧ ρ < 1

theorem mirror_brier_damped_d21_witness :
    (let p0 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ℓ : ℕ → Fin 2 → ℝ := fun _ => ![0, 1]
     let p : ℕ → Fin 2 → ℝ := fun t => if t = 0 then p0 else klProxDist p0 (ℓ 0) (Real.log 2)
     ∑ t ∈ Finset.range 1, ∑ i : Fin 2, (p (t + 1) i - p0 i) * ℓ t i ≤ 1) ∧
    (let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let q : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
     ∀ p : Fin 2 → ℝ, ∑ i : Fin 2, p i = 1 →
       (∑ s : Fin 2, w s * brierLoss p (q s)) -
         brierLoss p (fun i => ∑ s : Fin 2, w s * q s i) = 1 / 2) ∧
    (let ρ := 1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) / (1 + (1 : ℝ) * 2)
     ρ = 2 / 3 ∧ ρ < 1)

```

### `D22` — D22 (`D15 × D18 × D20 × D21 × O20 × O22 × O23 × A22 × M22` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — Perturbed `Boltzmann` `KL`-Drift Stability, `Mann`-Averaged `gradClip ∘ c
*File*: `TheoryLab/NNSubRiemannian/D22BoltzmannDriftMannAndMaxGap.lean` (279 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem perturbed_klprox_kl_drift {K : ℕ} (hK : 1 ≤ K) (q g g' : Fin K → ℝ) (η δ : ℝ)
    (hq : ∀ i, 0 < q i) (hη : 0 < η) (hdiff : ∀ i, |g i - g' i| ≤ δ) :
    let p := klProxDist q g η
    let p' := klProxDist q g' η
    0 ≤ klDiv p p' ∧ klDiv p p' ≤ 2 * η * δ

theorem mann_clip_center_iteration {d : ℕ} (hd : 1 ≤ d) {C lam : ℝ} (hC : 0 < C)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x => (1 - lam) • x + lam • gradClip C (centerVec x)
    (∀ x y : EuclideanSpace ℝ (Fin d), ‖T x - T y‖ ≤ ‖x - y‖) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin d), ‖xStar‖ ≤ C → vecMean xStar = 0 → T xStar = xStar) ∧
    (∀ x xStar : EuclideanSpace ℝ (Fin d), ‖xStar‖ ≤ C → vecMean xStar = 0 →
      ‖T x - xStar‖ ≤ ‖x - xStar‖) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), vecMean (T x) = (1 - lam) * vecMean x) ∧
    (∀ (t : ℕ) (x : EuclideanSpace ℝ (Fin d)), vecMean (T^[t] x) = (1 - lam) ^ t * vecMean x)

theorem boltzmann_entropy_and_max_gap {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℝ) (zMax : ℝ)
    {β : ℝ} (hβ : 0 < β) (hle : ∀ i : Fin K, z i ≤ zMax) (heq : ∃ i₀ : Fin K, z i₀ = zMax) :
    let pStar := smaxVec (fun i => β * z i)
    (0 ≤ finEnt pStar ∧ finEnt pStar ≤ Real.log K) ∧
    (0 ≤ zMax - ∑ i : Fin K, pStar i * z i ∧
      zMax - ∑ i : Fin K, pStar i * z i ≤ Real.log K / β)

theorem boltzmann_drift_mann_maxgap_d22_witness :
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let g : Fin 2 → ℝ := ![0, 0]
     let g' : Fin 2 → ℝ := ![2, 2]
     0 ≤ klDiv (klProxDist q g (1 / 2)) (klProxDist q g' (1 / 2)) ∧
     klDiv (klProxDist q g (1 / 2)) (klProxDist q g' (1 / 2)) ≤ 2) ∧
    (let e := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 3) := e ![1, 4, 7]
     let xStar : EuclideanSpace ℝ (Fin 3) := e ![-3, 0, 3]
     let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
       fun u => (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • gradClip 5 (centerVec u)
     vecMean x = 4 ∧ vecMean (T x) = 2 ∧ vecMean (T^[2] x) = 1 ∧
     ‖T x - xStar‖ ≤ ‖x - xStar‖) ∧
    (let z : Fin 4 → ℝ := ![1, 2, 3, 5]
     let pStar := smaxVec (fun i => (10 : ℝ) * z i)
     (0 ≤ finEnt pStar ∧ finEnt pStar ≤ Real.log 4) ∧
     (0 ≤ 5 - ∑ i : Fin 4, pStar i * z i ∧
       5 - ∑ i : Fin 4, pStar i * z i ≤ Real.log 4 / 10))

```

### `D23` — D23 (`D13 × D15 × D21 × D22 × A23 × O24 × M22 × M23` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — Exact Discrete `Hoeffding` Lemma (via `A23` Softmax Exponential Tilting), `n`-S
*File*: `TheoryLab/NNSubRiemannian/D23HoeffdingChernoffAndGibbs.lean` (522 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem discrete_hoeffding_lemma {K : ℕ} (hK : 1 ≤ K) (p v : Fin K → ℝ) (a b : ℝ)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hv : ∀ i : Fin K, a ≤ v i ∧ v i ≤ b) :
    (∀ t : ℝ, HasDerivAt (cgfVec p v) (∑ i : Fin K, tiltVec p v t i * v i) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s => ∑ i : Fin K, tiltVec p v s i * v i)
      (discVar (tiltVec p v t) v) t ∧ discVar (tiltVec p v t) v ≤ (b - a) ^ 2 / 4) ∧
    (∀ t : ℝ, cgfVec p v t - t * ∑ i : Fin K, p i * v i ≤ t ^ 2 * (b - a) ^ 2 / 8)

theorem hoeffding_chernoff_tail_and_iid_mgf {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    (p v : Fin K → ℝ) (a b ε : ℝ)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hab : a < b) (hv : ∀ i : Fin K, a ≤ v i ∧ v i ≤ b) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * v i
    (∑ i ∈ Finset.univ.filter (fun i : Fin K => μ + ε ≤ v i), p i ≤
      Real.exp (-2 * ε ^ 2 / (b - a) ^ 2)) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin K => ε ≤ |v i - μ|), p i ≤
      2 * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2)) ∧
    (∀ t : ℝ, ∑ x : Fin n → Fin K, (∏ j : Fin n, p (x j)) *
        Real.exp (t * ((∑ j : Fin n, v (x j)) / (n : ℝ) - μ)) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ)))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |(∑ j : Fin n, v (x j)) / (n : ℝ) - μ|),
        ∏ j : Fin n, p (x j) ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2))

theorem boltzmann_gibbs_free_energy_hoeffding {K : ℕ} (hK : 1 ≤ K) (q r : Fin K → ℝ)
    (a b β : ℝ) (hq : ∀ i, 0 < q i) (hsq : ∑ i : Fin K, q i = 1)
    (hr : ∀ i : Fin K, a ≤ r i ∧ r i ≤ b) (hβ : 0 < β) :
    0 ≤ cgfVec q r β / β - ∑ i : Fin K, q i * r i ∧
    cgfVec q r β / β - ∑ i : Fin K, q i * r i ≤ β * (b - a) ^ 2 / 8

theorem hoeffding_chernoff_gibbs_d23_witness :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let v : Fin 2 → ℝ := ![-1, 1]
    (cgfVec p v 1 = Real.log ((Real.exp 1 + Real.exp (-1)) / 2) ∧ cgfVec p v 1 ≤ 1 / 2) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => (1 / 2 : ℝ) ≤ |v i - 0|), p i ≤
      2 * Real.exp (-(1 / 8))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin 16 → Fin 2 =>
        (1 / 2 : ℝ) ≤ |(∑ j : Fin 16, v (x j)) / 16 - 0|), ∏ j : Fin 16, p (x j) ≤
      2 * Real.exp (-2)) ∧
    (0 ≤ cgfVec p v 1 ∧ cgfVec p v 1 ≤ 1 / 2)

```

### `D24` — D24 (`D04 × D22 × D23 × O25 × A24 × M23 × M24` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **130th Lean File Milestone!**): — Multi-Step `Muon` Exponential Spectral Convergence R
*File*: `TheoryLab/NNSubRiemannian/D24MuonExpRateAttnHoeffdingAndRMSDecay.lean` (284 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_excess_spectral_exp_rate {m n : Type*} [Fintype m] [Fintype n]
    (W U : ℕ → Matrix m n ℝ) {η lam R₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hR₀ : 1 / lam ≤ R₀) :
    let env : ℕ → ℝ := fun t => (1 - η * lam) ^ t * R₀ + (1 - (1 - η * lam) ^ t) / lam
    (∀ t : ℕ, env t - 1 / lam = (1 - η * lam) ^ t * (R₀ - 1 / lam)) ∧
    (∀ t : ℕ, SpecLe (W t) (1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam))) ∧
    (∀ t : ℕ, ∀ ε : ℝ, 0 < ε →
      R₀ - 1 / lam ≤ ε * Real.exp ((t : ℝ) * (η * lam)) →
      SpecLe (W t) (1 / lam + ε))

theorem attn_klprox_iid_score_noise_concentration {T d n K : ℕ}
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (p ξ : Fin K → ℝ) (η δ ε B : ℝ)
    (hq : ∀ j, 0 < q j) (hη : 0 < η) (hV : ∀ j, ‖V j‖ ≤ B)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin T → ℝ, (∀ j, |g j - g' j| ≤ |ξbar x|) →
        ‖(∑ j : Fin T, klProxDist q g η j • V j) -
          (∑ j : Fin T, klProxDist q g' η j • V j)‖ ≤
          2 * B * Real.sqrt (η * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))) ∧
    (1 - 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k))

theorem rmsnorm_eps_tail_and_geometric_decay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    (∀ R : ℝ, 0 < R → ∀ x : E, R ≤ ‖x‖ → ε / (‖x‖ ^ 2 + ε) ≤ ε / R ^ 2) ∧
    (∀ α : ℝ, 0 < α → ∀ x : E, x ≠ 0 → ∀ t : ℕ,
      ε / (‖((1 + α) ^ t) • x‖ ^ 2 + ε) < ((1 + α) ^ (2 * t))⁻¹ * (ε / ‖x‖ ^ 2))

theorem muon_attn_rms_d24_witness :
    (let env : ℕ → ℝ := fun t => (1 - (1 / 2 : ℝ) * (1 / 2)) ^ t * 4 +
       (1 - (1 - (1 / 2 : ℝ) * (1 / 2)) ^ t) / (1 / 2)
     env 2 - 2 = 9 / 8 ∧ env 2 - 2 ≤ 2 * Real.exp (-(1 / 2 : ℝ))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![-4, 3]]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ξ : Fin 2 → ℝ := ![-1, 1]
     let ξbar : (Fin 8 → Fin 2) → ℝ := fun x => (∑ k : Fin 8, ξ (x k)) / (8 : ℝ)
     (∀ x : Fin 8 → Fin 2, |ξbar x| ≤ 1 / 2 →
       ∀ g' : Fin 2 → ℝ, (∀ j, |![(0 : ℝ), 0] j - g' j| ≤ |ξbar x|) →
         ‖(∑ j : Fin 2, klProxDist q ![0, 0] (1 / 8) j • V j) -
           (∑ j : Fin 2, klProxDist q g' (1 / 8) j • V j)‖ ≤ 5 / 2) ∧
     (∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Fin 2 => (1 / 2 : ℝ) ≤ |ξbar x|),
         ∏ k : Fin 8, p (x k) ≤ 2 * Real.exp (-1))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     (1 / 4 : ℝ) / (‖((1 + 1 : ℝ) ^ 1) • x‖ ^ 2 + 1 / 4) = 1 / 401 ∧
     (1 / 4 : ℝ) / (‖((1 + 1 : ℝ) ^ 1) • x‖ ^ 2 + 1 / 4) < ((1 + 1 : ℝ) ^ 2)⁻¹ * ((1 / 4 : ℝ) / ‖x‖ ^ 2))

```

### `D25` — D25 (`D23 × D24 × O26 × A25 × M24` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`): — High-Probability `Multi-Head` Attention Score-Noise Concentration, `Muon` `Pre-Norm` Stack Expone
*File*: `TheoryLab/NNSubRiemannian/D25MHAConcMuonStackRateAndRoPE.lean` (487 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem mha_iid_score_noise_concentration {H T d_v d_o n K : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o)))
    (L : Fin H → ℝ) (p ξ : Fin K → ℝ) (η₀ δ ε B : ℝ)
    (hq : ∀ h j, 0 < q h j) (hη₀ : 0 < η₀) (hL_nn : ∀ h, 0 ≤ L h)
    (hWO : ∀ h u, ‖W_O h u‖ ≤ L h * ‖u‖) (hV : ∀ h j, ‖V h j‖ ≤ B)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin H → Fin T → ℝ, (∀ h j, |g h j - g' h j| ≤ |ξbar x|) →
        ‖(∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) η₀ j • V h j)) -
          (∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) η₀ j • V h j))‖ ≤
          2 * B * (∑ h : Fin H, L h) * Real.sqrt (η₀ * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))) ∧
    (1 - 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k))

theorem muon_prenorm_stack_entry_bound {T d L : ℕ} {ε η lam R₀ : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (W_V U : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hW0 : ∀ ℓ, SpecLe (W_V ℓ 0) R₀) (hR₀ : 1 / lam ≤ R₀)
    (hU : ∀ ℓ t, SpecLe (U ℓ t) 1)
    (hstep : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η * lam) • W_V ℓ t + η • U ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let h := fun t => prenormCausalStack ε (1 / (L : ℝ)) (z t) (V_step t) h₀
    let h' := fun t => prenormCausalStack ε (1 / (L : ℝ)) (z t) (V_step t) h₀'
    let B_t : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t ℓ, SpecLe (W_V ℓ t) (B_t t)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_t t) ∧
    (∀ t : ℕ, ∀ ε_m : ℝ, 0 < ε_m → R₀ - 1 / lam ≤ ε_m * Real.exp ((t : ℝ) * (η * lam)) →
      ∀ i : Fin T, ‖h t L i‖ ≤ ‖h₀ i‖ + (1 / lam + ε_m)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem rope_iid_qk_noise_concentration {T d n K : ℕ}
    (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R_pos : ℤ → (E ≃ₗᵢ[ℝ] E))
    (hadd : ∀ a b : ℤ, ∀ x : E, R_pos a (R_pos b x) = R_pos (a + b) x)
    (hzero : ∀ x : E, R_pos 0 x = x)
    (q_pr : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (pos : Fin T → ℤ) (q : E) (k : Fin T → E)
    (p ξ : Fin K → ℝ) (s η δ ε B : ℝ)
    (hq_pr : ∀ j, 0 < q_pr j) (hη : 0 < η) (hV : ∀ j, ‖V j‖ ≤ B)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ m : Fin n, ξ (x m)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ (q' : E) (k' : Fin T → E),
        (∀ j, |s| * (‖q - q'‖ * ‖k j‖ + ‖q'‖ * ‖k j - k' j‖) ≤ |ξbar x|) →
        ∀ Δ : ℤ,
          let g : Fin T → ℝ := fun j =>
            s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q) (R_pos (pos j + Δ) (k j))
          let g' : Fin T → ℝ := fun j =>
            s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q') (R_pos (pos j + Δ) (k' j))
          ‖(∑ j : Fin T, klProxDist q_pr g η j • V j) -
            (∑ j : Fin T, klProxDist q_pr g' η j • V j)‖ ≤
            2 * B * Real.sqrt (η * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ m : Fin n, p (x m) ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))) ∧
    (1 - 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ m : Fin n, p (x m))

theorem mha_muon_rope_d25_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → Fin 2 → ℝ := fun _ => ![1 / 2, 1 / 2]
     let g : Fin 2 → Fin 2 → ℝ := fun _ => ![0, 0]
     let V : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![![e ![3, 4], e ![-4, 3]], ![e ![0, 5], e ![5, 0]]]
     let W_O : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ => (1 / 2 : ℝ) • LinearMap.id
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ξ : Fin 2 → ℝ := ![-1, 1]
     let ξbar : (Fin 8 → Fin 2) → ℝ := fun x => (∑ k : Fin 8, ξ (x k)) / (8 : ℝ)
     (∀ x : Fin 8 → Fin 2, |ξbar x| ≤ 1 / 2 →
       ∀ g' : Fin 2 → Fin 2 → ℝ, (∀ h j, |g h j - g' h j| ≤ |ξbar x|) →
         ‖(∑ h : Fin 2, W_O h (∑ j : Fin 2, klProxDist (q h) (g h) (1 / 8) j • V h j)) -
           (∑ h : Fin 2, W_O h (∑ j : Fin 2, klProxDist (q h) (g' h) (1 / 8) j • V h j))‖ ≤ 5 / 2) ∧
     (∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Fin 2 => (1 / 2 : ℝ) ≤ |ξbar x|),
         ∏ k : Fin 8, p (x k) ≤ 2 * Real.exp (-1))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let coeff : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => coeff t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let U : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ i : Fin 3,
       ‖prenormCausalStack (1 / 4) (1 / 4) (z 2) (V_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + (2 + 2 * Real.exp (-(1 / 2 : ℝ)))) ∧
     prenormCausalStack (1 / 4) (1 / 4) (z 2) (V_step 2) h₀' 4 0 =
       prenormCausalStack (1 / 4) (1 / 4) (z 2) (V_step 2) h₀ 4 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q_pr : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![-4, 3]]
     let pos : Fin 2 → ℤ := ![1000000, 1000001]
     let q : EuclideanSpace ℝ (Fin 2) := e ![1, 0]
     let k : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1]]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ξ : Fin 2 → ℝ := ![-1, 1]
     let ξbar : (Fin 8 → Fin 2) → ℝ := fun x => (∑ m : Fin 8, ξ (x m)) / (8 : ℝ)
     (∀ x : Fin 8 → Fin 2, |ξbar x| ≤ 1 / 2 →
       ∀ (q' : EuclideanSpace ℝ (Fin 2)) (k' : Fin 2 → EuclideanSpace ℝ (Fin 2)),
         (∀ j, ‖q - q'‖ * ‖k j‖ + ‖q'‖ * ‖k j - k' j‖ ≤ |ξbar x|) →
         let g : Fin 2 → ℝ := fun j =>
           inner ℝ (rot90DGroup (pos 0 + 500000) q) (rot90DGroup (pos j + 500000) (k j))
         let g' : Fin 2 → ℝ := fun j =>
           inner ℝ (rot90DGroup (pos 0 + 500000) q') (rot90DGroup (pos j + 500000) (k' j))
         ‖(∑ j : Fin 2, klProxDist q_pr g (1 / 8) j • V j) -
           (∑ j : Fin 2, klProxDist q_pr g' (1 / 8) j • V j)‖ ≤ 5 / 2) ∧
     (∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Fin 2 => (1 / 2 : ℝ) ≤ |ξbar x|),
         ∏ m : Fin 8, p (x m) ≤ 2 * Real.exp (-1)))

```

### `D26` — D26 (`D23 × D24 × O27 × A26` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — 138th Lean file): — High-Probability `MoE` Router Concentration, Dual-Ball `Muon` Full `Attn + MLP` Stack
*File*: `TheoryLab/NNSubRiemannian/D26MoEConcFullStackAndCERate.lean` (412 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem moe_iid_router_noise_concentration {E d n K : ℕ}
    (hE : 1 ≤ E) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin E → ℝ) (f : Fin E → EuclideanSpace ℝ (Fin d))
    (p ξ : Fin K → ℝ) (η δ ε B_e : ℝ)
    (hq : ∀ e, 0 < q e) (hη : 0 < η) (hF : ∀ e, ‖f e‖ ≤ B_e)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin E → ℝ, (∀ e, |g e - g' e| ≤ |ξbar x|) →
        ‖(∑ e : Fin E, klProxDist q g η e • f e) -
          (∑ e : Fin E, klProxDist q g' η e • f e)‖ ≤
          2 * B_e * Real.sqrt (η * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))) ∧
    (1 - 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k))

theorem muon_full_stack_dual_entry_bound {T d L : ℕ}
    {ε η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ, SpecLe (W_V ℓ 0) R_a) (hRa : 1 / lam_a ≤ R_a)
    (hUV : ∀ ℓ t, SpecLe (U_V ℓ t) 1)
    (hstepV : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η_a * lam_a) • W_V ℓ t + η_a • U_V ℓ t)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : 1 / lam_m ≤ R_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    let h := fun t => fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀
    let h' := fun t => fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀'
    let B_a : ℕ → ℝ := fun t => 1 / lam_a + Real.exp (-((t : ℝ) * (η_a * lam_a))) * (R_a - 1 / lam_a)
    let B_m : ℕ → ℝ := fun t => 1 / lam_m + Real.exp (-((t : ℝ) * (η_m * lam_m))) * (R_m - 1 / lam_m)
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_a t + B_m t) ∧
    (∀ t : ℕ, ∀ ε_a ε_m : ℝ, 0 < ε_a → 0 < ε_m →
      R_a - 1 / lam_a ≤ ε_a * Real.exp ((t : ℝ) * (η_a * lam_a)) →
      R_m - 1 / lam_m ≤ ε_m * Real.exp ((t : ℝ) * (η_m * lam_m)) →
      ∀ i : Fin T, ‖h t L i‖ ≤ ‖h₀ i‖ + (1 / lam_a + ε_a) + (1 / lam_m + ε_m)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem ce_loss_muon_exp_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    let B_t : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, SpecLe (W_lm t) (B_t t)) ∧
    (∀ t : ℕ, |ceLoss p (z t) - ceLoss p (z' t)| ≤ 2 * ε_h * B_t t)

theorem moe_muon_ce_d26_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
     let g : Fin 4 → ℝ := ![0, 0, 0, 0]
     let f : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![0, 5], e ![-4, 3], e ![5, 0]]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ξ : Fin 2 → ℝ := ![-1, 1]
     let ξbar : (Fin 8 → Fin 2) → ℝ := fun x => (∑ k : Fin 8, ξ (x k)) / (8 : ℝ)
     (∀ x : Fin 8 → Fin 2, |ξbar x| ≤ 1 / 2 →
       ∀ g' : Fin 4 → ℝ, (∀ e', |g e' - g' e'| ≤ |ξbar x|) →
         ‖(∑ e' : Fin 4, klProxDist q g (1 / 8) e' • f e') -
           (∑ e' : Fin 4, klProxDist q g' (1 / 8) e' • f e')‖ ≤ 5 / 2) ∧
     (∑ x ∈ Finset.univ.filter (fun x : Fin 8 → Fin 2 => (1 / 2 : ℝ) ≤ |ξbar x|),
         ∏ k : Fin 8, p (x k) ≤ 2 * Real.exp (-1))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let cA : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let cM : ℕ → ℝ := fun t => (7 / 8 : ℝ) ^ t * 6 + (1 - (7 / 8 : ℝ) ^ t) * 4
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => cA t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => cM t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ i : Fin 3,
       ‖fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + (2 + 2 * Real.exp (-(1 / 2 : ℝ))) + (4 + 2 * Real.exp (-(1 / 4 : ℝ)))) ∧
     fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (mlp_step 2) h₀' 4 0 =
       fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (mlp_step 2) h₀ 4 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let cL : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
       fun t => Matrix.of fun i j => if i.val = j.val then cL t else 0
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1, 1]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![1, 5 / 4]
     |ceLoss p ((W_lm 2).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)) -
       ceLoss p ((W_lm 2).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h'))| ≤ 1 + Real.exp (-(1 / 2 : ℝ)))

```

### `D27` — D27 (`D24 × D26 × O28 × A27 × D15` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — 142nd Lean file): — Exponential-Rate `Muon` Soft-Capped `CE` & `KL` Stability and Dual-Ball `Muon` 
*File*: `TheoryLab/NNSubRiemannian/D27MuonSoftcapKLExpAndMHARate.lean` (342 lines | 3 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_softcap_kl_exp_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h c β : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hc : 0 < c) (hβ : 0 < β)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, SpecLe (W_lm t) (B t)) ∧
    (∀ t : ℕ, ceLoss p (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c) ∧
    (∀ t : ℕ, |ceLoss p (fun j => logitSoftcap27 c (z t j)) -
      ceLoss p (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h * B t) ∧
    (∀ t : ℕ, |ceLoss p (fun j => β * z t j) -
      ceLoss p (fun j => β * z' t j)| ≤ 2 * β * ε_h * B t) ∧
    (∀ t : ℕ, |klDiv p (smaxVec (fun j => β * z t j)) -
      klDiv p (smaxVec (fun j => β * z' t j))| ≤ 2 * β * ε_h * B t)

theorem muon_full_mha_mlp_dual_entry_bound {H T d L : ℕ}
    {ε η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_a) (hRa : 1 / lam_a ≤ R_a)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_a * lam_a) • W_V ℓ hd t + η_a • U_V ℓ hd t)
    (W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : 1 / lam_m ≤ R_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (W_O : ℕ → Fin H → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (L_head : Fin H → ℝ) (hLh_nn : ∀ hd, 0 ≤ L_head hd)
    (hWO : ∀ ℓ hd u, ‖W_O ℓ hd u‖ ≤ L_head hd * ‖u‖)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let L_tot : ℝ := ∑ hd : Fin H, L_head hd
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    let h := fun t => fullMHABlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) W_O (mlp_step t) h₀
    let h' := fun t => fullMHABlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) W_O (mlp_step t) h₀'
    let B_a : ℕ → ℝ := fun t => 1 / lam_a + Real.exp (-((t : ℝ) * (η_a * lam_a))) * (R_a - 1 / lam_a)
    let B_m : ℕ → ℝ := fun t => 1 / lam_m + Real.exp (-((t : ℝ) * (η_m * lam_m))) * (R_m - 1 / lam_m)
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + L_tot * B_a t + B_m t) ∧
    (∀ t : ℕ, ∀ ε_a ε_m : ℝ, 0 < ε_a → 0 < ε_m →
      R_a - 1 / lam_a ≤ ε_a * Real.exp ((t : ℝ) * (η_a * lam_a)) →
      R_m - 1 / lam_m ≤ ε_m * Real.exp ((t : ℝ) * (η_m * lam_m)) →
      ∀ i : Fin T, ‖h t L i‖ ≤ ‖h₀ i‖ + L_tot * (1 / lam_a + ε_a) + (1 / lam_m + ε_m)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem muon_softcap_kl_mha_d27_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     ceLoss p (fun j => logitSoftcap27 2 (z 2 j)) ≤ Real.log 4 + 4 ∧
     |ceLoss p (fun j => logitSoftcap27 2 (z 2 j)) -
       ceLoss p (fun j => logitSoftcap27 2 (z' 2 j))| ≤ 1 + Real.exp (-(1 / 2 : ℝ)) ∧
     |klDiv p (smaxVec (fun j => 3 * z 2 j)) -
       klDiv p (smaxVec (fun j => 3 * z' 2 j))| ≤ 3 + 3 * Real.exp (-(1 / 2 : ℝ))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let cA : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let cM : ℕ → ℝ := fun t => (7 / 8 : ℝ) ^ t * 6 + (1 - (7 / 8 : ℝ) ^ t) * 4
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => cA t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ t => cM t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_O : ℕ → Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ _ => (1 / 2 : ℝ) • LinearMap.id
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ i : Fin 3,
       ‖fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) W_O (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + (2 + 2 * Real.exp (-(1 / 2 : ℝ))) + (4 + 2 * Real.exp (-(1 / 4 : ℝ)))) ∧
     (fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) W_O (mlp_step 2) h₀' 4 0 =
       fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) W_O (mlp_step 2) h₀ 4 0))

```

### `D28` — D28 (`D24 × D27 × O29 × A28 × D15` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — 146th Lean file): — Exponential-Rate `Muon` `Label-Smoothing` `CE`/`KL` Stability, Quintuple-Ball `
*File*: `TheoryLab/NNSubRiemannian/D28MuonLSKLExpAndSwiGLURate.lean` (505 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_ls_kl_exp_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h α c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let ps := smoothLabel α p
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, SpecLe (W_lm t) (B t)) ∧
    (∀ t : ℕ, |ceLoss ps (z t) - ceLoss ps (z' t)| ≤ 2 * ε_h * B t) ∧
    (∀ t : ℕ, 0 ≤ klDiv ps (smaxVec (z t))) ∧
    (∀ t : ℕ, |klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t))| ≤ 2 * ε_h * B t) ∧
    (∀ t : ℕ, ceLoss ps (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c) ∧
    (∀ t : ℕ, |ceLoss ps (fun j => logitSoftcap27 c (z t j)) -
      ceLoss ps (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h * B t)

theorem muon_concat_mha_swiglu_exp_entry_bound {H T d d_v d_ff L : ℕ}
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : 1 / lam_o ≤ R_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_v) (hRv : 1 / lam_v ≤ R_v)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_v * lam_v) • W_V ℓ hd t + η_v • U_V ℓ hd t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : 1 / lam_g ≤ R_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : 1 / lam_u ≤ R_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : 1 / lam_d ≤ R_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => fullMHACatBlockStack ε α α (z t) (V_step t) (WO_step t) (mlp_step t) h₀
    let h' := fun t => fullMHACatBlockStack ε α α (z t) (V_step t) (WO_step t) (mlp_step t) h₀'
    let B_o : ℕ → ℝ := fun t => 1 / lam_o + Real.exp (-((t : ℝ) * (η_o * lam_o))) * (R_o - 1 / lam_o)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v - 1 / lam_v)
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d - 1 / lam_d)
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_o t * Real.sqrt (H : ℝ) * B_v t + B_d t * B_g t * B_u t) ∧
    (∀ t : ℕ, ∀ ε_o ε_v ε_g ε_u ε_d : ℝ,
      0 < ε_o → 0 < ε_v → 0 < ε_g → 0 < ε_u → 0 < ε_d →
      R_o - 1 / lam_o ≤ ε_o * Real.exp ((t : ℝ) * (η_o * lam_o)) →
      R_v - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      R_g - 1 / lam_g ≤ ε_g * Real.exp ((t : ℝ) * (η_g * lam_g)) →
      R_u - 1 / lam_u ≤ ε_u * Real.exp ((t : ℝ) * (η_u * lam_u)) →
      R_d - 1 / lam_d ≤ ε_d * Real.exp ((t : ℝ) * (η_d * lam_d)) →
      ∀ i : Fin T, ‖h t L i‖ ≤
        ‖h₀ i‖ + (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) +
          (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem causal_softcap_uniform_anti_collapse {T : ℕ} {c : ℝ} (hc : 0 < c)
    (z : ℕ → Fin T → ℝ) (i j : Fin T) (hi : 1 ≤ i.val) (hj : j ≤ i) :
    ∀ t : ℕ,
      causalSmax (fun k => logitSoftcap27 c (z t k)) i j ≤
        Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) ∧
      Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) < 1 ∧
      (i.val : ℝ) / (Real.exp (2 * c) + (i.val : ℝ)) ≤
        1 - causalSmax (fun k => logitSoftcap27 c (z t k)) i j

theorem muon_ls_swiglu_d28_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let ps := smoothLabel (1 / 4) (![0, 0, 0, 1] : Fin 4 → ℝ)
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     |ceLoss ps (z 2) - ceLoss ps (z' 2)| ≤ 1 + Real.exp (-(1 / 2 : ℝ)) ∧
     |klDiv ps (smaxVec (z 2)) - klDiv ps (smaxVec (z' 2))| ≤ 1 + Real.exp (-(1 / 2 : ℝ)) ∧
     ceLoss ps (fun j => logitSoftcap27 2 (z 2 j)) ≤ Real.log 4 + 4) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_O0 : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 1 else 0
     let c1 : ℕ → ℝ := fun t => (1 / 2 : ℝ) ^ t * 2 + (1 - (1 / 2 : ℝ) ^ t) * 1
     let cD : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let rV : ℝ := 1 - 1 / (2 * Real.sqrt 2)
     let cV : ℕ → ℝ := fun t => rV ^ t * (2 * Real.sqrt 2) + (1 - rV ^ t) * Real.sqrt 2
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := fun _ t => c1 t • W_O0
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => cV t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ t => cD t • W_d0
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     let B1 : ℝ := 1 + Real.exp (-1)
     let Bv : ℝ := Real.sqrt 2 * (1 + Real.exp (-(1 / Real.sqrt 2)))
     let Bd : ℝ := 2 + 2 * Real.exp (-(1 / 2 : ℝ))
     (∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (WO_step 2) (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + B1 * Real.sqrt 2 * Bv + Bd * B1 * B1) ∧
     fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (WO_step 2) (mlp_step 2) h₀' 4 0 =
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (WO_step 2) (mlp_step 2) h₀ 4 0) ∧
    (∀ t : ℕ,
      causalSmax (fun k => logitSoftcap27 1 ((![0, 0, (t : ℝ) + 100] : Fin 3 → ℝ) k)) 2 2 ≤
        Real.exp 2 / (Real.exp 2 + 2) ∧
      2 / (Real.exp 2 + 2) ≤
        1 - causalSmax (fun k => logitSoftcap27 1 ((![0, 0, (t : ℝ) + 100] : Fin 3 → ℝ) k)) 2 2)

```

### `D29` — D29 (`D24 × D28 × O30 × A29` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **150th Lean File Milestone!**): — Exponential-Rate `Muon` `Z-Loss` Drift Control, Geometric `Z-Loss` Shi
*File*: `TheoryLab/NNSubRiemannian/D29MuonZLossExpAndGQAEntry.lean` (470 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_zloss_drift_exp_rate {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα : 0 < α_z)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, SpecLe (W_lm t) (B t)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j| ≤ R_h * B t) ∧
    (∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h * B t) ∧
    (∀ t : ℕ, zLoss α_z (z t) ≤ α_z * (Real.log (V : ℝ) + R_h * B t) ^ 2) ∧
    (∀ t : ℕ,
      ∑ j : Fin V, |(smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j| ≤
        2 + 2 * α_z * (Real.log (V : ℝ) + R_h * B t))

theorem zloss_shift_centering_exp_rate {V : ℕ} (hV : 1 ≤ V) {α_z η : ℝ}
    (hα : 0 < α_z) (_hη : 0 < η) (hηα : 2 * η * α_z ≤ 1)
    (z : Fin V → ℝ) (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hstep : ∀ t : ℕ, c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))) :
    (∀ t : ℕ, |lseVec (fun j => z j + c t)| ≤
      Real.exp (-((t : ℝ) * (2 * η * α_z))) * |lseVec z|) ∧
    (∀ t : ℕ, zLoss α_z (fun j => z j + c t) ≤
      Real.exp (-((t : ℝ) * (4 * η * α_z))) * zLoss α_z z) ∧
    (∀ t : ℕ, ∀ ε_z : ℝ, 0 < ε_z →
      |lseVec z| ≤ ε_z * Real.exp ((t : ℝ) * (2 * η * α_z)) →
      |lseVec (fun j => z j + c t)| ≤ ε_z)

theorem muon_gqa_swiglu_exp_entry_bound {H H_kv T d d_v d_ff L : ℕ}
    (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d)
    (grp : Fin H → Fin H_kv)
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : 1 / lam_o ≤ R_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : 1 / lam_v ≤ R_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : 1 / lam_g ≤ R_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : 1 / lam_u ≤ R_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : 1 / lam_d ≤ R_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => fullMHACatBlockStack ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀
    let h' := fun t => fullMHACatBlockStack ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀'
    let B_o : ℕ → ℝ := fun t => 1 / lam_o + Real.exp (-((t : ℝ) * (η_o * lam_o))) * (R_o - 1 / lam_o)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v - 1 / lam_v)
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d - 1 / lam_d)
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_o t * Real.sqrt (H : ℝ) * B_v t + B_d t * B_g t * B_u t) ∧
    (∀ t : ℕ, ∀ ε_o ε_v ε_g ε_u ε_d : ℝ,
      0 < ε_o → 0 < ε_v → 0 < ε_g → 0 < ε_u → 0 < ε_d →
      R_o - 1 / lam_o ≤ ε_o * Real.exp ((t : ℝ) * (η_o * lam_o)) →
      R_v - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      R_g - 1 / lam_g ≤ ε_g * Real.exp ((t : ℝ) * (η_g * lam_g)) →
      R_u - 1 / lam_u ≤ ε_u * Real.exp ((t : ℝ) * (η_u * lam_u)) →
      R_d - 1 / lam_d ≤ ε_d * Real.exp ((t : ℝ) * (η_d * lam_d)) →
      ∀ i : Fin T, ‖h t L i‖ ≤
        ‖h₀ i‖ + (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) +
          (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem muon_zloss_gqa_d29_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     |lseVec (z 2)| ≤ Real.log 4 + 1 + Real.exp (-(1 / 2 : ℝ)) ∧
     ∑ j : Fin 4, |(smaxVec (z 2) j - p j) + 2 * (1 / 4 : ℝ) * lseVec (z 2) * smaxVec (z 2) j| ≤
       2 + (Real.log 4 + 1 + Real.exp (-(1 / 2 : ℝ))) / 2) ∧
    (let z : Fin 4 → ℝ := ![2, 2, 2, 2]
     let c : ℕ → ℝ := Nat.rec 0 (fun _ ct => ct - (1 / 2 : ℝ) * (2 * (1 / 4 : ℝ) * (lseVec z + ct)))
     |lseVec (fun j => z j + c 4)| ≤ Real.exp (-1) * (2 + Real.log 4)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 1 else 0
     let c1 : ℕ → ℝ := fun t => (1 / 2 : ℝ) ^ t * 2 + (1 - (1 / 2 : ℝ) ^ t) * 1
     let cD : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := fun _ t => c1 t • W_O0
     let W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => c1 t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ t => cD t • W_d0
     let V_kv_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 4 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     let B1 : ℝ := 1 + Real.exp (-1)
     let Bd : ℝ := 2 + 2 * Real.exp (-(1 / 2 : ℝ))
     (((2 * 2 * 2 : ℕ) : ℝ) / ((4 * 2 * 2 : ℕ) : ℝ) = 1 / 2) ∧
     (∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 2 * B1 ^ 2 + Bd * B1 ^ 2) ∧
     fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) h₀' 4 0 =
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) h₀ 4 0)

```

### `D30` — D30 (`D29 × O31 × A30` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **30th `D` milestone, 154th Lean file!**): — Exponential-Rate `Muon` `CE + Z-Loss` Hessian Entry to Global PSD,
*File*: `TheoryLab/NNSubRiemannian/D30MuonZLossConvexifyAndSWAEntry.lean` (671 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_ce_zloss_hessian_exp_rate {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p_tgt i) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h * B t) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v| ≤
        ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + R_h * B t)) * ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ t : ℕ,
      2 * α_z * (Real.log (V : ℝ) + R_h / lam) < 1 →
      2 * α_z * R_h * (R₀ - 1 / lam) ≤
        (1 - 2 * α_z * (Real.log (V : ℝ) + R_h / lam)) * Real.exp ((t : ℝ) * (η * lam)) →
      ∀ v : Fin V → ℝ, 0 ≤ ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v)

theorem zloss_shift_convexification_exp_rate {V : ℕ} (hV : 1 ≤ V) {α_z η : ℝ}
    (hα : 0 < α_z) (hη : 0 < η) (hηα : 2 * η * α_z ≤ 1)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (z : Fin V → ℝ) (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hstep : ∀ t : ℕ, c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))) :
    (∀ t : ℕ, ∀ v : Fin V → ℝ, ceFisherQuad (fun j => z j + c t) v = ceFisherQuad z v) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (fun j => z j + c t) v + zLossHessQuad α_z (fun j => z j + c t) v| ≤
        ((1 / 2) + 2 * α_z * (1 + Real.exp (-((t : ℝ) * (2 * η * α_z))) * |lseVec z|)) *
          ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ t : ℕ, 2 * α_z * |lseVec z| ≤ Real.exp ((t : ℝ) * (2 * η * α_z)) →
      ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (fun j => z j + c t) v + zLossHessQuad α_z (fun j => z j + c t) v)

theorem muon_swa_gqa_swiglu_exp_entry_bound {H H_kv T d d_v d_ff L : ℕ} (W : ℕ)
    (hT : 1 ≤ T) (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d)
    (grp : Fin H → Fin H_kv)
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : 1 / lam_o ≤ R_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : 1 / lam_v ≤ R_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : 1 / lam_g ≤ R_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : 1 / lam_u ≤ R_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : 1 / lam_d ≤ R_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_window : ∀ t ℓ u u' i,
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => swaMHACatBlockStack W ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀
    let h' := fun t => swaMHACatBlockStack W ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀'
    let B_o : ℕ → ℝ := fun t => 1 / lam_o + Real.exp (-((t : ℝ) * (η_o * lam_o))) * (R_o - 1 / lam_o)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v - 1 / lam_v)
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d - 1 / lam_d)
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
      ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) ≤
      ((W + 1 : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_o t * Real.sqrt (H : ℝ) * B_v t + B_d t * B_g t * B_u t) ∧
    (∀ t : ℕ, ∀ ε_o ε_v ε_g ε_u ε_d : ℝ,
      0 < ε_o → 0 < ε_v → 0 < ε_g → 0 < ε_u → 0 < ε_d →
      R_o - 1 / lam_o ≤ ε_o * Real.exp ((t : ℝ) * (η_o * lam_o)) →
      R_v - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      R_g - 1 / lam_g ≤ ε_g * Real.exp ((t : ℝ) * (η_g * lam_g)) →
      R_u - 1 / lam_u ≤ ε_u * Real.exp ((t : ℝ) * (η_u * lam_u)) →
      R_d - 1 / lam_d ≤ ε_d * Real.exp ((t : ℝ) * (η_d * lam_d)) →
      ∀ i : Fin T, ‖h t L i‖ ≤
        ‖h₀ i‖ + (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) +
          (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)) ∧
    (∀ t K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t K j = h t K j) ∧
    (∀ t K i, (∀ j : Fin T, (i.val ≤ j.val + K * W ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
      h' t K i = h t K i)

theorem muon_zloss_convexify_swa_d30_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     (∀ v : Fin 4 → ℝ,
       |ceFisherQuad (z 2) v + zLossHessQuad (1 / 8) (z 2) v| ≤
         ((1 / 2) + (1 / 4) * (1 + Real.log 4 + 1 + Real.exp (-(1 / 2 : ℝ)))) *
           ∑ i : Fin 4, (v i) ^ 2) ∧
     (∀ v : Fin 4 → ℝ, 0 ≤ ceFisherQuad (z 2) v + zLossHessQuad (1 / 8) (z 2) v)) ∧
    (let z : Fin 2 → ℝ := ![-6, -6]
     let v : Fin 2 → ℝ := ![1, -1]
     let c : ℕ → ℝ := Nat.rec 0 (fun _ ct => ct - (1 / 2 : ℝ) * (2 * (1 / 4 : ℝ) * (lseVec z + ct)))
     ceFisherQuad (fun j => z j + c 0) v + zLossHessQuad (1 / 4) (fun j => z j + c 0) v < 0 ∧
     ∀ w : Fin 2 → ℝ,
       0 ≤ ceFisherQuad (fun j => z j + c 4) w + zLossHessQuad (1 / 4) (fun j => z j + c 4) w) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 1 else 0
     let c1 : ℕ → ℝ := fun t => (1 / 2 : ℝ) ^ t * 2 + (1 - (1 / 2 : ℝ) ^ t) * 1
     let cD : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := fun _ t => c1 t • W_O0
     let W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => c1 t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ t => cD t • W_d0
     let V_kv_step : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 5 → Fin 4 → Fin 5 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     let h_stale : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![999, 999], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     let h_fut : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![999, 999]]
     let B1 : ℝ := 1 + Real.exp (-1)
     let Bd : ℝ := 2 + 2 * Real.exp (-(1 / 2 : ℝ))
     (((min 5 (1 + 1) * 2 * 2 : ℕ) : ℝ) / ((5 * 4 * 2 : ℕ) : ℝ) = 1 / 5) ∧
     (∀ i : Fin 5,
       ‖swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 2 * B1 ^ 2 + Bd * B1 ^ 2) ∧
     (∀ t : ℕ,
       swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h_stale 1 2 =
         swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 1 2) ∧
     (∀ t : ℕ, ∀ j : Fin 5, j ≤ 3 →
       swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h_fut 4 j =
         swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 j))

```

### `D31` — D31 (`D30 × D24 × O32 × A31` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **158th Lean file!**): — Exponential-Rate `Muon` `SWA` Score-to-Output Jacobian, Finite-Time `β`-Scaled `
*File*: `TheoryLab/NNSubRiemannian/D31MuonSWAJacTempExpAndQKV.lean` (540 lines | 4 theorems, 1 lemmas, 0 defs)

```lean
theorem muon_swa_score_jacobian_exp_rate {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 R_x : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z u : Fin T → ℝ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let p : Fin T → ℝ := swaCausalSmax W z i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p j * (u j - μ)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (B_v t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => z k + s * u k) (V t) i) (D t) 0) ∧
    (∀ t : ℕ, ∀ c : ℝ, u = (fun _ => c) → D t = 0) ∧
    (∀ t : ℕ, (∀ j ∈ Win, u j = 0) → D t = 0) ∧
    (∀ t : ℕ, ‖D t‖ ≤ (R_x * B_v t / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ t : ℕ, ∀ ε_v : ℝ, 0 < ε_v →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖D t‖ ≤ (R_x * (1 / lam_v + ε_v) / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2))

theorem muon_temp_ce_zloss_hessian_exp_rate {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h β α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hβ : 0 < β) (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let zβ : ℕ → Fin V → ℝ := fun t k => β * z t k
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, |lseVec (zβ t)| ≤ Real.log (V : ℝ) + β * R_h * B t) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k)| ≤
        β ^ 2 * ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h * B t)) *
          ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ t : ℕ,
      2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) < 1 →
      2 * α_z * β * R_h * (R₀ - 1 / lam) ≤
        (1 - 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam)) * Real.exp ((t : ℝ) * (η * lam)) →
      ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k))

theorem muon_swa_qk_input_jacobian_exp_rate {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 R_x R_k δ_q : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q ≤ R_q0) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k ≤ R_k0) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z : ℕ → Fin T → ℝ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let B_q : ℕ → ℝ := fun t => 1 / lam_q + Real.exp (-((t : ℝ) * (η_q * lam_q))) * (R_q0 - 1 / lam_q)
    let B_k : ℕ → ℝ := fun t => 1 / lam_k + Real.exp (-((t : ℝ) * (η_k * lam_k))) * (R_k0 - 1 / lam_k)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (z t) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (u t j - μ t)) • V t j
    (∀ t : ℕ, ∀ j ∈ Win, |u t j| ≤ δ_q * R_k * B_q t * B_k t) ∧
    (∀ t : ℕ,
      ‖D t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        B_v t * B_q t * B_k t * δ_q) ∧
    (∀ t : ℕ, ∀ ε_q ε_k ε_v : ℝ, 0 < ε_q → 0 < ε_k → 0 < ε_v →
      R_q0 - 1 / lam_q ≤ ε_q * Real.exp ((t : ℝ) * (η_q * lam_q)) →
      R_k0 - 1 / lam_k ≤ ε_k * Real.exp ((t : ℝ) * (η_k * lam_k)) →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖D t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / lam_v + ε_v) * (1 / lam_q + ε_q) * (1 / lam_k + ε_k) * δ_q)

theorem muon_swa_jac_temp_d31_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD31 3 2
     let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((4 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * (1 / 2)) • W + (1 / 2 : ℝ) • E)
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![999, 999], e2 ![1, 0], e2 ![0, 1], e2 ![999, 999]]
     let Win := swaWin (T := 4) 1 2
     let p := swaCausalSmax 1 z 2
     let μ := ∑ j ∈ Win, p j * u j
     ‖∑ j ∈ Win, (p j * (u j - μ)) • rectMatToEuclLin (W_V 2) (x j)‖ ≤
       2 + 2 * Real.exp (-(1 / 2))) ∧
    (let E := rectEmbedD31 4 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
       Nat.rec ((2 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let h : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0]
     let z2 : Fin 4 → ℝ := fun k => (2 : ℝ) * (W_lm 2).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h) k
     ∀ v : Fin 4 → ℝ,
       0 ≤ ceFisherQuad z2 (fun k => (2 : ℝ) * v k) +
         zLossHessQuad (1 / 16) z2 (fun k => (2 : ℝ) * v k)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD31 3 2
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((2 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let z : ℕ → Fin 5 → ℝ := fun _ _ => 0
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let p : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (z t) 3
     let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
     ‖∑ j ∈ Win, (p 2 j * (u 2 j - μ 2)) • rectMatToEuclLin (W_Q 2) (x j)‖ ≤
       (1 + Real.exp (-1)) ^ 3 / 2)

```

### `D32` — D32 (`D31 × D24 × O33 × A32` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **162nd Lean file!**): — Exponential-Rate `Muon` Soft-Capped `SWA` `sech²`-Damped Jacobian, `RMSNorm-ε → 
*File*: `TheoryLab/NNSubRiemannian/D32MuonSoftcapRMSNormExp.lean` (445 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_softcap_swa_jacobian_exp_rate {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 c R_x κ : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z u : Fin T → ℝ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hκ : ∀ j ∈ swaWin W i, 1 / Real.cosh (z j / c) ^ 2 ≤ κ) :
    let Win := swaWin W i
    let zsc : Fin T → ℝ := fun k => logitSoftcap27 c (z k)
    let psc : Fin T → ℝ := swaCausalSmax W zsc i
    let w : Fin T → ℝ := fun k => (1 / Real.cosh (z k / c) ^ 2) * u k
    let μsc : ℝ := ∑ j ∈ Win, psc j * w j
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc j * (w j - μsc)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (B_v t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => logitSoftcap27 c (z k + s * u k)) (V t) i)
        (Dsc t) 0) ∧
    (∀ t : ℕ, ‖Dsc t‖ ≤ (R_x * κ * B_v t / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ t : ℕ, ∀ ε_v : ℝ, 0 < ε_v →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖Dsc t‖ ≤ (R_x * κ * (1 / lam_v + ε_v) / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2))

theorem muon_rmsnorm_linear_jacobian_exp_rate {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Drms
    (∀ t : ℕ, SpecLe (W t) (B t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))) (Dlin t) 0) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ B t * ‖v‖ / r) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ B t * ‖v‖ / Real.sqrt ε) ∧
    (v = x → ∀ t : ℕ, ‖Dlin t‖ ≤ B t * ε * ‖x‖ / r ^ 3) ∧
    (∀ t : ℕ, ∀ ε_w : ℝ, 0 < ε_w →
      R₀ - 1 / lam ≤ ε_w * Real.exp ((t : ℝ) * (η * lam)) →
      ‖Dlin t‖ ≤ (1 / lam + ε_w) * ‖v‖ / r)

theorem muon_softcap_swa_qkv_exp_rate {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 c R_x R_k δ_q κ : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q ≤ R_q0) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k ≤ R_k0) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z : ℕ → Fin T → ℝ)
    (hκ : ∀ t : ℕ, ∀ j ∈ swaWin W i, 1 / Real.cosh (z t j / c) ^ 2 ≤ κ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let B_q : ℕ → ℝ := fun t => 1 / lam_q + Real.exp (-((t : ℝ) * (η_q * lam_q))) * (R_q0 - 1 / lam_q)
    let B_k : ℕ → ℝ := fun t => 1 / lam_k + Real.exp (-((t : ℝ) * (η_k * lam_k))) * (R_k0 - 1 / lam_k)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let psc : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (fun m => logitSoftcap27 c (z t m)) i
    let w : ℕ → Fin T → ℝ := fun t j => (1 / Real.cosh (z t j / c) ^ 2) * u t j
    let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc t j * (w t j - μsc t)) • V t j
    (∀ t : ℕ,
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        B_v t * B_q t * B_k t * δ_q) ∧
    (∀ t : ℕ, ∀ ε_q ε_k ε_v : ℝ, 0 < ε_q → 0 < ε_k → 0 < ε_v →
      R_q0 - 1 / lam_q ≤ ε_q * Real.exp ((t : ℝ) * (η_q * lam_q)) →
      R_k0 - 1 / lam_k ≤ ε_k * Real.exp ((t : ℝ) * (η_k * lam_k)) →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / lam_v + ε_v) * (1 / lam_q + ε_q) * (1 / lam_k + ε_k) * δ_q)

theorem muon_softcap_rmsnorm_d32_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD32
     let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((4 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * (1 / 2)) • W + (1 / 2 : ℝ) • E)
     let z : Fin 4 → ℝ := ![0, 10, 10, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![999,999], e2 ![1,0], e2 ![0,1], e2 ![999,999]]
     let Win := swaWin (T := 4) 1 2
     let psc := swaCausalSmax 1 (fun k => logitSoftcap27 1 (z k)) 2
     let w : Fin 4 → ℝ := fun k => (1 / Real.cosh (z k / 1) ^ 2) * u k
     let μsc := ∑ j ∈ Win, psc j * w j
     ‖∑ j ∈ Win, (psc j * (w j - μsc)) • rectMatToEuclLin (W_V 2) (x j)‖ ≤
       4 * Real.exp (-20) * (2 + 2 * Real.exp (-(1 / 2)))) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD32
     let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((4 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * (1 / 2)) • W + (1 / 2 : ℝ) • E)
     let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
     let v_orth : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let D_orth := r⁻¹ • (v_orth - ((r ^ 2)⁻¹ * inner ℝ x v_orth) • x)
     let D_rad := r⁻¹ • (x - ((r ^ 2)⁻¹ * inner ℝ x x) • x)
     ‖rectMatToEuclLin (W 2) D_orth‖ ≤ (2 + 2 * Real.exp (-(1 / 2))) / Real.sqrt 2 ∧
     ‖rectMatToEuclLin (W 2) D_rad‖ ≤ (2 + 2 * Real.exp (-(1 / 2))) / (2 * Real.sqrt 2)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD32
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((2 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let z : ℕ → Fin 5 → ℝ := fun _ => ![0, 10, 10, 10, 0]
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let psc : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (fun m => logitSoftcap27 1 (z t m)) 3
     let w : ℕ → Fin 5 → ℝ := fun t j => (1 / Real.cosh (z t j / 1) ^ 2) * u t j
     let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
     ‖∑ j ∈ Win, (psc 2 j * (w 2 j - μsc 2)) • rectMatToEuclLin (W_Q 2) (x j)‖ ≤
       2 * Real.exp (-20) * (1 + Real.exp (-1)) ^ 3)

```

### `D33` — D33 (`D32 × D24 × O34 × A33` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **166th Lean file!**): — Exponential-Rate `Muon` Dimension-Free `SwiGLU` Jacobian, `Pre-Norm` `L`-Layer S
*File*: `TheoryLab/NNSubRiemannian/D33MuonSwiGLUPreNormExp.lean` (549 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_swiglu_jacobian_exp_rate {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g0 η_u lam_u R_u0 η_d lam_d R_d0 : ℝ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g0) (hRg0 : 1 / lam_g ≤ R_g0) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u0) (hRu0 : 1 / lam_u ≤ R_u0) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d0) (hRd0 : 1 / lam_d ≤ R_d0) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (u v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g0 - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u0 - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d0 - 1 / lam_d)
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t v k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t v k)))
    (∀ t : ℕ, SpecLe (W_gate t) (B_g t) ∧ SpecLe (W_up t) (B_u t) ∧ SpecLe (W_down t) (B_d t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swigluFFN (Wg t) (Wu t) (Wd t) (u + s • v)) (Dffn t) 0) ∧
    (∀ t : ℕ, ‖Dffn t‖ ≤ (9 / 4) * B_d t * B_g t * B_u t * ‖u‖ * ‖v‖) ∧
    (∀ t : ℕ, ∀ ε_g ε_u ε_d : ℝ, 0 < ε_g → 0 < ε_u → 0 < ε_d →
      R_g0 - 1 / lam_g ≤ ε_g * Real.exp ((t : ℝ) * (η_g * lam_g)) →
      R_u0 - 1 / lam_u ≤ ε_u * Real.exp ((t : ℝ) * (η_u * lam_u)) →
      R_d0 - 1 / lam_d ≤ ε_d * Real.exp ((t : ℝ) * (η_d * lam_d)) →
      ‖Dffn t‖ ≤ (9 / 4) * (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u) * ‖u‖ * ‖v‖)

theorem muon_prenorm_stack_exp_rate {m d L : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (G : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (D_F : ℕ → EuclideanSpace ℝ (Fin d))
    {η lam R₀ ε L_F : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (hLF : 0 ≤ L_F) (hL : 1 ≤ L)
    (x v : EuclideanSpace ℝ (Fin d))
    (hG_deriv : ∀ t : ℕ,
      HasDerivAt (fun s : ℝ => G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (D_F t) 0)
    (hG_bound : ∀ t : ℕ,
      ‖D_F t‖ ≤ L_F * ‖rectMatToEuclLin (W t)
        ((Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ •
          (v - ((Real.sqrt (‖x‖ ^ 2 + ε) ^ 2)⁻¹ * inner ℝ x v) • x))‖) :
    let α : ℝ := 1 / (L : ℝ)
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • D_F t
    (∀ t : ℕ, SpecLe (W t) (B t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (Dblock t) 0) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + L_F * B t / ((L : ℝ) * r)) * ‖v‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + L_F * B t / ((L : ℝ) * Real.sqrt ε)) * ‖v‖) ∧
    (∀ t : ℕ, (1 + L_F * B t / ((L : ℝ) * Real.sqrt ε)) ^ L ≤
      Real.exp (L_F * B t / Real.sqrt ε)) ∧
    (∀ t : ℕ, ∀ ε_w : ℝ, 0 < ε_w →
      R₀ - 1 / lam ≤ ε_w * Real.exp ((t : ℝ) * (η * lam)) →
      let Be : ℝ := 1 / lam + ε_w
      ‖Dblock t‖ ≤ (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) * ‖v‖ ∧
      (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (L_F * Be / Real.sqrt ε) ∧
      (∀ v_seq : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ ℓ < L, ‖v_seq (ℓ + 1)‖ ≤ (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) * ‖v_seq ℓ‖) →
        ‖v_seq L‖ ≤ Real.exp (L_F * Be / Real.sqrt ε) * ‖v_seq 0‖))

theorem muon_swiglu_prenorm_block_exp_rate {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g0 η_u lam_u R_u0 η_d lam_d R_d0 ε α : ℝ} {L : ℕ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g0) (hRg0 : 1 / lam_g ≤ R_g0) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u0) (hRu0 : 1 / lam_u ≤ R_u0) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d0) (hRd0 : 1 / lam_d ≤ R_d0) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (hε : 0 < ε) (hL : 1 ≤ L) (x v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g0 - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u0 - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d0 - 1 / lam_d)
    let K : ℕ → ℝ := fun t => (9 / 4) * B_d t * B_g t * B_u t
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let u : EuclideanSpace ℝ (Fin d) := rmsNormEpsVec ε x
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t Drms k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t Drms k)))
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • Dffn t
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • swigluFFN (Wg t) (Wu t) (Wd t) (rmsNormEpsVec ε (x + s • v)))
        (Dblock t) 0) ∧
    (∀ t : ℕ, ‖Dffn t‖ ≤ K t * ‖Drms‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + |α| * K t / r) * ‖v‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + |α| * K t / Real.sqrt ε) * ‖v‖) ∧
    (∀ t : ℕ, (1 + K t / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (K t / Real.sqrt ε)) ∧
    (∀ t : ℕ, ∀ ε_g ε_u ε_d : ℝ, 0 < ε_g → 0 < ε_u → 0 < ε_d →
      R_g0 - 1 / lam_g ≤ ε_g * Real.exp ((t : ℝ) * (η_g * lam_g)) →
      R_u0 - 1 / lam_u ≤ ε_u * Real.exp ((t : ℝ) * (η_u * lam_u)) →
      R_d0 - 1 / lam_d ≤ ε_d * Real.exp ((t : ℝ) * (η_d * lam_d)) →
      let Ke : ℝ := (9 / 4) * (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)
      ‖Dblock t‖ ≤ (1 + |α| * Ke / r) * ‖v‖ ∧
      ‖Dblock t‖ ≤ (1 + |α| * Ke / Real.sqrt ε) * ‖v‖ ∧
      (1 + Ke / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (Ke / Real.sqrt ε))

theorem muon_swiglu_prenorm_d33_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let Wg : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • rectEmbed32D33
    let Wu : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • rectSwap32D33
    let Wd : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectProj23D33
    let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    (Wg 0 ≠ Wu 0 ∧ ¬ SpecLe (Wg 0) 1 ∧ ¬ SpecLe (Wd 0) 2) ∧
    (let Lwg := rectMatToEuclLin (Wg 2)
     let Lwu := rectMatToEuclLin (Wu 2)
     let Lwd := rectMatToEuclLin (Wd 2)
     let Dffn2 := Lwd (e3 (fun k =>
       siluDeriv33 (Lwg x k) * (Lwg v k) * (Lwu x k) + silu28 (Lwg x k) * (Lwu v k)))
     ‖Dffn2‖ ≤ 243 / 16) ∧
    (let Wl : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectEmbed32D33
     let G : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
       fun _ y => rectMatToEuclLin rectProj23D33 y
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     let D_F2 := G 2 (rectMatToEuclLin (Wl 2) Drms)
     ‖v + (1 / (4 : ℝ)) • D_F2‖ ≤ 7 / 4 ∧ (7 / 4 : ℝ) ^ 4 ≤ Real.exp 3) ∧
    (let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let u := rmsNormEpsVec 1 x
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     let Lwg := rectMatToEuclLin (Wg 2)
     let Lwu := rectMatToEuclLin (Wu 2)
     let Lwd := rectMatToEuclLin (Wd 2)
     let Dffn2 := Lwd (e3 (fun k =>
       siluDeriv33 (Lwg u k) * (Lwg Drms k) * (Lwu u k) + silu28 (Lwg u k) * (Lwu Drms k)))
     ‖v + (1 / (4 : ℝ)) • Dffn2‖ ≤ 307 / 64 ∧
     (1 + (243 / 64 : ℝ)) ^ 4 ≤ Real.exp (243 / 16))

```

### `D34` — D34 (`D33 × D24 × O35 × A34` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **170th Lean file milestone!**): — Exponential-Rate `Muon` `QK-Norm` Score Sensitivity, Triple-Ball `QK-N
*File*: `TheoryLab/NNSubRiemannian/D34MuonQKNormRoPESWAExp.lean` (449 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_qknorm_logit_exp_rate {F d : ℕ}
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 ε s : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q ≤ R_q0) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k ≤ R_k0) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hε : 0 < ε) (hs : 0 < s)
    (x_q x_k δ_q δ_k : EuclideanSpace ℝ (Fin d)) :
    let B_q : ℕ → ℝ := fun t => 1 / lam_q + Real.exp (-((t : ℝ) * (η_q * lam_q))) * (R_q0 - 1 / lam_q)
    let B_k : ℕ → ℝ := fun t => 1 / lam_k + Real.exp (-((t : ℝ) * (η_k * lam_k))) * (R_k0 - 1 / lam_k)
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let k : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) x_k
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let v : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) δ_k
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → ℝ := fun t => Real.sqrt (‖k t‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rk t)⁻¹ • (v t - (((rk t) ^ 2)⁻¹ * inner ℝ (k t) (v t)) • k t)
    let dz : ℕ → ℝ :=
      fun t => (inner ℝ (Dq t) (rmsNormEpsVec ε (k t)) +
        inner ℝ (rmsNormEpsVec ε (q t)) (Dk t)) / s
    (∀ t : ℕ, SpecLe (W_Q t) (B_q t) ∧ SpecLe (W_K t) (B_k t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun τ : ℝ =>
        inner ℝ (rmsNormEpsVec ε (rectMatToEuclLin (W_Q t) (x_q + τ • δ_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin (W_K t) (x_k + τ • δ_k))) / s) (dz t) 0) ∧
    (∀ t : ℕ, |dz t| ≤ (B_q t * ‖δ_q‖ + B_k t * ‖δ_k‖) / (s * Real.sqrt ε)) ∧
    (∀ t : ℕ, ∀ ε_q ε_k : ℝ, 0 < ε_q → 0 < ε_k →
      R_q0 - 1 / lam_q ≤ ε_q * Real.exp ((t : ℝ) * (η_q * lam_q)) →
      R_k0 - 1 / lam_k ≤ ε_k * Real.exp ((t : ℝ) * (η_k * lam_k)) →
      |dz t| ≤ ((1 / lam_q + ε_q) * ‖δ_q‖ + (1 / lam_k + ε_k) * ‖δ_k‖) / (s * Real.sqrt ε))

theorem muon_qknorm_rope_swa_qkv_exp_rate {T F d d_v : ℕ} (W : ℕ) (i : Fin T)
    (ω : Fin F → ℝ) {ω_max ε s R_x δ_k_max : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q ≤ R_q0) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k ≤ R_k0) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos : Fin T → ℝ)
    (x_q δ_q : EuclideanSpace ℝ (Fin d))
    (x δ_k : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hδk : ∀ j ∈ swaWin W i, ‖δ_k j‖ ≤ δ_k_max) :
    let Win := swaWin W i
    let B_q : ℕ → ℝ := fun t => 1 / lam_q + Real.exp (-((t : ℝ) * (η_q * lam_q))) * (R_q0 - 1 / lam_q)
    let B_k : ℕ → ℝ := fun t => 1 / lam_k + Real.exp (-((t : ℝ) * (η_k * lam_k))) * (R_k0 - 1 / lam_k)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let k : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (x j)
    let v : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (δ_k j)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → Fin T → ℝ := fun t j => Real.sqrt (‖k t j‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => (rk t j)⁻¹ • (v t j - (((rk t j) ^ 2)⁻¹ * inner ℝ (k t j) (v t j)) • k t j)
    let zt : ℕ → ℝ → Fin T → ℝ := fun t τ j =>
      inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t + τ • u t)))
        (rmsNormEpsVec ε (k t j + τ • v t j)) / s
    let dz : ℕ → Fin T → ℝ := fun t j =>
      (inner ℝ (ropeF ω (pos i - pos j) (Dq t)) (rmsNormEpsVec ε (k t j)) +
        inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t))) (Dk t j)) / s
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (zt t 0) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * dz t j
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (dz t j - μ t)) • V t j
    (∀ t : ℕ, HasDerivAt (fun τ : ℝ => swaCausalAttnOut W (zt t τ) (V t) i) (Dout t) 0) ∧
    (∀ t : ℕ,
      ‖Dout t‖ ≤ (R_x * B_v t * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (s * Real.sqrt (2 * ε))) * (B_q t * ‖δ_q‖ + B_k t * δ_k_max)) ∧
    (∀ t : ℕ, ∀ ε_q ε_k ε_v : ℝ, 0 < ε_q → 0 < ε_k → 0 < ε_v →
      R_q0 - 1 / lam_q ≤ ε_q * Real.exp ((t : ℝ) * (η_q * lam_q)) →
      R_k0 - 1 / lam_k ≤ ε_k * Real.exp ((t : ℝ) * (η_k * lam_k)) →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖Dout t‖ ≤ (R_x * (1 / lam_v + ε_v) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (s * Real.sqrt (2 * ε))) * ((1 / lam_q + ε_q) * ‖δ_q‖ + (1 / lam_k + ε_k) * δ_k_max))

theorem qknorm_radial_scale_vanishing {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε s α : ℝ} (hε : 0 < ε) (hs : 0 < s) (hα : 0 < α)
    (q k : E) (hq : q ≠ 0) :
    let qα : E := α • q
    let rα : ℝ := Real.sqrt (‖qα‖ ^ 2 + ε)
    let Dq : E := rα⁻¹ • (qα - ((rα ^ 2)⁻¹ * inner ℝ qα qα) • qα)
    let dz : ℝ := inner ℝ Dq (rmsNormEpsVec ε k) / s
    HasDerivAt (fun τ : ℝ =>
      inner ℝ (rmsNormEpsVec ε ((1 + τ) • qα)) (rmsNormEpsVec ε k) / s) dz 0 ∧
    |dz| ≤ (ε * ‖qα‖ / rα ^ 3) / s ∧
    (ε * ‖qα‖ / rα ^ 3) / s ≤ ε / (s * α ^ 2 * ‖q‖ ^ 2)

theorem muon_qknorm_rope_swa_d34_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let W_Q : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • matId12D34
    let W_K : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • matSwap12D34
    let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectEmbed32D34
    let ω : Fin 1 → ℝ := ![1]
    let x_q : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let δ_q : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
    let δ_k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
    let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let Win := swaWin (T := 5) 1 3
    (W_Q 0 ≠ W_K 0 ∧ ¬ SpecLe (W_Q 0) 1 ∧ ¬ SpecLe (W_V 0) 2) ∧
    (let q := rectMatToEuclLin (W_Q 2) x_q
     let u := rectMatToEuclLin (W_Q 2) δ_q
     let k := fun j => rectMatToEuclLin (W_K 2) (x j)
     let v := fun j => rectMatToEuclLin (W_K 2) (δ_k j)
     let V := fun j => rectMatToEuclLin (W_V 2) (x j)
     let rq := Real.sqrt (‖q‖ ^ 2 + 1)
     let rk := fun j => Real.sqrt (‖k j‖ ^ 2 + 1)
     let Dq := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
     let Dk := fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
     let z0 := fun j =>
       inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k j)) / Real.sqrt 2
     let dz := fun j =>
       (inner ℝ (ropeF ω (pos 3 - pos j) Dq) (rmsNormEpsVec 1 (k j)) +
         inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (Dk j)) / Real.sqrt 2
     let p := swaCausalSmax 1 z0 3
     let μ := ∑ j ∈ Win, p j * dz j
     ‖∑ j ∈ Win, (p j * (dz j - μ)) • V j‖ ≤ (9 / 2) * Real.sqrt 2) ∧
    (∀ α : ℝ, α = 2 ∨ α = 4 →
      let qα : EuclideanSpace ℝ (Fin 2) := α • x_q
      let rα := Real.sqrt (‖qα‖ ^ 2 + 1)
      let Dq := rα⁻¹ • (qα - ((rα ^ 2)⁻¹ * inner ℝ qα qα) • qα)
      |inner ℝ Dq (rmsNormEpsVec 1 δ_q) / Real.sqrt 2| ≤ 1 / (Real.sqrt 2 * α ^ 2))

```

### `D35` — D35 (`D34 × D24 × O36 × A35` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **174th Lean file!**): — Exponential-Rate `LayerNorm-ε → Muon` Shift Annihilation, `QuickGELU(β)`-`MLP` L
*File*: `TheoryLab/NNSubRiemannian/D35MuonLayerNormQuickGELUExp.lean` (361 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_layernorm_linear_exp_rate {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hd : 1 ≤ d) (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    let xc := meanCenter35 x
    let vc := meanCenter35 v
    let rc := Real.sqrt (‖xc‖ ^ 2 + ε)
    let Dln := rc⁻¹ • (vc - ((rc ^ 2)⁻¹ * inner ℝ xc vc) • xc)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Dln
    (∀ t : ℕ, SpecLe (W t) (B t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun τ : ℝ => rectMatToEuclLin (W t) (layerNormEps35 ε (x + τ • v))) (Dlin t) 0) ∧
    (∀ c : ℝ, v = c • onesVec35 d → ∀ t : ℕ, Dlin t = 0) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ B t * ‖v‖ / rc) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ B t * ‖v‖ / Real.sqrt ε) ∧
    (∀ t : ℕ, ∀ ε_w : ℝ, 0 < ε_w →
      R₀ - 1 / lam ≤ ε_w * Real.exp ((t : ℝ) * (η * lam)) →
      ‖Dlin t‖ ≤ (1 / lam + ε_w) * ‖v‖ / Real.sqrt ε)

theorem muon_quickgelu_mlp_exp_rate {d d_ff : ℕ}
    (W_1 U_1 : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_2 U_2 : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_1 lam_1 R_10 η_2 lam_2 R_20 β : ℝ}
    (hη_1 : 0 < η_1) (hlam_1 : 0 < lam_1) (hηlam_1 : η_1 * lam_1 ≤ 1)
    (hW10 : SpecLe (W_1 0) R_10) (hR10 : 1 / lam_1 ≤ R_10) (hU1 : ∀ t, SpecLe (U_1 t) 1)
    (hstep1 : ∀ t, W_1 (t + 1) = (1 - η_1 * lam_1) • W_1 t + η_1 • U_1 t)
    (hη_2 : 0 < η_2) (hlam_2 : 0 < lam_2) (hηlam_2 : η_2 * lam_2 ≤ 1)
    (hW20 : SpecLe (W_2 0) R_20) (hR20 : 1 / lam_2 ≤ R_20) (hU2 : ∀ t, SpecLe (U_2 t) 1)
    (hstep2 : ∀ t, W_2 (t + 1) = (1 - η_2 * lam_2) • W_2 t + η_2 • U_2 t)
    (hβ : 0 < β) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let B_1 : ℕ → ℝ := fun t => 1 / lam_1 + Real.exp (-((t : ℝ) * (η_1 * lam_1))) * (R_10 - 1 / lam_1)
    let B_2 : ℕ → ℝ := fun t => 1 / lam_2 + Real.exp (-((t : ℝ) * (η_2 * lam_2))) * (R_20 - 1 / lam_2)
    let mlpQG : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t x => rectMatToEuclLin (W_2 t)
        (e fun k => quickGelu35 β (rectMatToEuclLin (W_1 t) x k))
    let mlpReLU : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t x => rectMatToEuclLin (W_2 t)
        (e fun k => max (rectMatToEuclLin (W_1 t) x k) 0)
    (∀ t : ℕ, SpecLe (W_1 t) (B_1 t) ∧ SpecLe (W_2 t) (B_2 t)) ∧
    (∀ t : ℕ, ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖mlpQG t x - mlpQG t y‖ ≤ (5 / 4) * B_1 t * B_2 t * ‖x - y‖) ∧
    (∀ t : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖mlpQG t x - mlpReLU t x‖ ≤ B_2 t * Real.sqrt (d_ff : ℝ) / β) ∧
    (∀ t : ℕ, ∀ ε_1 ε_2 : ℝ, 0 < ε_1 → 0 < ε_2 →
      R_10 - 1 / lam_1 ≤ ε_1 * Real.exp ((t : ℝ) * (η_1 * lam_1)) →
      R_20 - 1 / lam_2 ≤ ε_2 * Real.exp ((t : ℝ) * (η_2 * lam_2)) →
      (∀ x y, ‖mlpQG t x - mlpQG t y‖ ≤ (5 / 4) * (1 / lam_1 + ε_1) * (1 / lam_2 + ε_2) * ‖x - y‖) ∧
      (∀ x, ‖mlpQG t x - mlpReLU t x‖ ≤ (1 / lam_2 + ε_2) * Real.sqrt (d_ff : ℝ) / β))

theorem muon_alibi_swa_slope_exp_rate {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 R_x : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos z₀ : Fin T → ℝ) (m δ_m : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hpos : ∀ j ∈ swaWin W i, 0 ≤ pos i - pos j ∧ pos i - pos j ≤ (W : ℝ))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let z_m : Fin T → ℝ := fun j => z₀ j - m * (pos i - pos j)
    let u : Fin T → ℝ := fun j => -(δ_m * (pos i - pos j))
    let p : Fin T → ℝ := swaCausalSmax W z_m i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) := fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) := fun t => ∑ j ∈ Win, (p j * (u j - μ)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (B_v t)) ∧
    (∀ t : ℕ,
      ‖Dout t‖ ≤ (R_x * B_v t * (W : ℝ) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) * |δ_m|) ∧
    (∀ t : ℕ, ∀ ε_v : ℝ, 0 < ε_v →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖Dout t‖ ≤ (R_x * (1 / lam_v + ε_v) * (W : ℝ) *
        Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) * |δ_m|)

theorem muon_ln_qg_alibi_d35_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let W1 : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • rectEmbed32D35
    let W2 : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectProj23D35
    (¬ SpecLe (W1 0) 1 ∧ ¬ SpecLe (W2 0) 2) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖rectMatToEuclLin (W2 2) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 2) x k)) -
        rectMatToEuclLin (W2 2) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 2) y k))‖ ≤
        (45 / 8) * ‖x - y‖ ∧
      ‖rectMatToEuclLin (W2 2) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 2) x k)) -
        rectMatToEuclLin (W2 2) (e3 fun k => max (rectMatToEuclLin (W1 2) x k) 0)‖ ≤
        (30 / 17) * Real.sqrt 3) ∧
    (let WV : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectEmbed32D35
     let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
     let z₀ : Fin 5 → ℝ := fun _ => 0
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let Win := swaWin (T := 5) 1 3
     let z_m : Fin 5 → ℝ := fun j => z₀ j - (1 / 2) * (pos 3 - pos j)
     let u : Fin 5 → ℝ := fun j => -((1 : ℝ) * (pos 3 - pos j))
     let p := swaCausalSmax 1 z_m 3
     let μ := ∑ j ∈ Win, p j * u j
     ‖∑ j ∈ Win, (p j * (u j - μ)) • rectMatToEuclLin (WV 2) (x j)‖ ≤ 3)

```

### `D36` — D36 (`D-8` | Level-2 Frontier: Self-Supervised / Contrastive Learning & BYOL Anti-Collapse): — Hyperspherical InfoNCE Alignment-Uniformity, Simplex ETF Optimality, Dimensional-Coll
*File*: `TheoryLab/NNSubRiemannian/D36ContrastiveETFAndBYOL.lean` (718 lines | 5 theorems, 4 lemmas, 4 defs)

```lean
theorem infonce_alignment_uniformity_and_simplex_etf {K : ℕ} (hK : 2 ≤ K) {τ : ℝ} (hτ : 0 < τ) :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : Fin K → E),
      (∀ i, ‖u i‖ = 1) → (∀ i, ‖v i‖ = 1) →
      infoNCE u v τ =
        (1 / (2 * (K : ℝ) * τ)) * (∑ i : Fin K, ‖u i - v i‖ ^ 2) - 1 / τ +
        (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (∑ j : Fin K, Real.exp (⟪u j, v i⟫ / τ))) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (u : Fin K → E), (∀ i, ‖u i‖ = 1) →
      let lb := (K : ℝ) * ((K : ℝ) - 1) * Real.exp (-(1 / (((K : ℝ) - 1) * τ)))
      lb ≤ uniformity u τ ∧
      (uniformity u τ = lb ↔ ∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1))) ∧
      ((∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1))) →
        (∑ i : Fin K, u i = 0) ∧
        LinearIndependent ℝ (fun i : Fin (K - 1) => u ⟨i.val, by omega⟩)) ∧
      (Module.finrank ℝ E < K - 1 → lb < uniformity u τ)) ∧
    (∃ u : Fin K → EuclideanSpace ℝ (Fin K),
      (∀ i, ‖u i‖ = 1) ∧
      (∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1))) ∧
      uniformity u τ = (K : ℝ) * ((K : ℝ) - 1) * Real.exp (-(1 / (((K : ℝ) - 1) * τ))))

theorem symmetric_no_stopgrad_collapse {m d : ℕ}
    (W₁ W₂ : ℝ → Matrix (Fin m) (Fin d) ℝ) (SigmaM : Matrix (Fin d) (Fin d) ℝ)
    {σMin lam : ℝ}
    (hpsd : ∀ x : Fin d → ℝ, σMin * (∑ j : Fin d, x j ^ 2) ≤ ∑ j : Fin d, ∑ k : Fin d, x j * SigmaM j k * x k)
    (hW₁ : ∀ t i j, HasDerivAt (fun s => W₁ s i j) (-((W₁ t - W₂ t) * SigmaM) i j - lam * W₁ t i j) t)
    (hW₂ : ∀ t i j, HasDerivAt (fun s => W₂ s i j) (((W₁ t - W₂ t) * SigmaM) i j - lam * W₂ t i j) t) :
    (∀ t ≥ 0, frobSq (W₁ t - W₂ t) ≤ Real.exp (-2 * (2 * σMin + lam) * t) * frobSq (W₁ 0 - W₂ 0)) ∧
    (∀ t, W₁ = W₂ →
      frobSq (W₁ t) = Real.exp (-2 * lam * t) * frobSq (W₁ 0))

theorem byol_stopgrad_noether_and_anticollapse {m d : ℕ}
    (W : ℝ → Matrix (Fin m) (Fin d) ℝ) (P : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (SigmaM : Matrix (Fin d) (Fin d) ℝ) (hSigmaMsym : SigmaMᵀ = SigmaM)
    (hW : ∀ (t : ℝ) (i : Fin m) (j : Fin d),
      HasDerivAt (fun s => W s i j) (((((P t)ᵀ - (1 : Matrix (Fin m) (Fin m) ℝ)) * W t) * SigmaM) i j) t)
    (hP : ∀ (t : ℝ) (i j : Fin m),
      HasDerivAt (fun s => P s i j) ((((1 : Matrix (Fin m) (Fin m) ℝ) - P t) * (W t * SigmaM * (W t)ᵀ)) i j) t) :
    (∀ t, HasDerivAt (fun s => frobSq (W s))
      (2 * Matrix.trace (((P t)ᵀ - 1) * (W t * SigmaM * (W t)ᵀ))) t) ∧
    (∀ t, HasDerivAt (fun s => frobSq (W s) + 2 * Matrix.trace (P s)) 0 t) ∧
    (∀ t, frobSq (W t) + 2 * Matrix.trace (P t) = frobSq (W 0) + 2 * Matrix.trace (P 0)) ∧
    (∀ (t : ℝ) (lamP : ℝ) {r : ℕ} (B : Matrix (Fin d) (Fin r) ℝ),
      SigmaM = B * Bᵀ →
      (∀ x : Fin m → ℝ, (lamP - 1) * (∑ i : Fin m, x i ^ 2) ≤
        ∑ i : Fin m, ∑ j : Fin m, x i * (((P t)ᵀ - 1) i j) * x j) →
      2 * (lamP - 1) * Matrix.trace (W t * SigmaM * (W t)ᵀ) ≤
        2 * Matrix.trace (((P t)ᵀ - 1) * (W t * SigmaM * (W t)ᵀ)))

theorem byol_eigenmode_anticollapse (w p : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hw : ∀ t, HasDerivAt w ((p t - 1) * σ * w t) t)
    (hp : ∀ t, HasDerivAt p ((1 - p t) * σ * w t ^ 2) t) :
    (∀ t, p t + w t ^ 2 / 2 = p 0 + w 0 ^ 2 / 2) ∧
    (∀ t, HasDerivAt (fun s => w s ^ 2) (2 * (p t - 1) * σ * w t ^ 2) t) ∧
    (∀ t, 1 < p t → w t ≠ 0 → 0 < 2 * (p t - 1) * σ * w t ^ 2) ∧
    (∀ t, 1 < p 0 + w 0 ^ 2 / 2 → p t < 1 → 2 * (p 0 + w 0 ^ 2 / 2 - 1) < w t ^ 2)

theorem contrastive_etf_byol_d36_witness :
    let e2 : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]
    let uETF : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![e2 (1, 0), e2 (-1 / 2, Real.sqrt 3 / 2), e2 (-1 / 2, -(Real.sqrt 3 / 2))]
    let uCol : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![(WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1],
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![-1],
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]]
    let SigmaM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
    let P0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 2, 1 / 2]
    let W0 : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∀ i, ‖uETF i‖ = 1) ∧
    (∀ τ : ℝ, 0 < τ → uniformity uETF τ = 6 * Real.exp (-(1 / (2 * τ)))) ∧
    (∀ τ : ℝ, 0 < τ → 6 * Real.exp (-(1 / (2 * τ))) < uniformity uCol τ) ∧
    frobSq W0 + 2 * Matrix.trace P0 = 6 ∧
    2 * Matrix.trace ((P0ᵀ - 1) * (W0 * SigmaM * W0ᵀ)) = 3 / 2 ∧
    (2 * (P0 0 0 - 1) * SigmaM 0 0 * (W0 0 0) ^ 2 = 2) ∧
    (2 * (P0 1 1 - 1) * SigmaM 1 1 * (W0 1 1) ^ 2 = -(1 / 2))

```

### `D37` — D37 (`D-9` | Level-2 Frontier: Multi-Agent, Self-Play & Game-Theoretic Training Dynamics): — Bilinear Min-Max Games — Simultaneous-GDA Blowup, Continuous Hamiltonian Conservation, 
*File*: `TheoryLab/NNSubRiemannian/D37BilinearMinMaxAndExtragradient.lean` (869 lines | 8 theorems, 11 lemmas, 8 defs)

```lean
theorem simGDA_energy_blowup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (∀ z : (Fin m → ℝ) × (Fin n → ℝ),
      totalEnergy (simStep A η z) =
        totalEnergy z + η ^ 2 * (sqNorm (A *ᵥ z.2) + sqNorm (Aᵀ *ᵥ z.1))) ∧
    (0 < η → ∀ z : (Fin m → ℝ) × (Fin n → ℝ), (A *ᵥ z.2 ≠ 0 ∨ Aᵀ *ᵥ z.1 ≠ 0) →
      totalEnergy z < totalEnergy (simStep A η z)) ∧
    (∀ σ : ℝ,
      (∀ y, σ ^ 2 * sqNorm y ≤ sqNorm (A *ᵥ y)) →
      (∀ x, σ ^ 2 * sqNorm x ≤ sqNorm (Aᵀ *ᵥ x)) →
      ∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
        (1 + η ^ 2 * σ ^ 2) ^ t * totalEnergy z₀ ≤
          totalEnergy ((simStep A η)^[t] z₀)) ∧
    (0 < η → ∀ σ : ℝ, 0 < σ →
      (∀ y, σ ^ 2 * sqNorm y ≤ sqNorm (A *ᵥ y)) →
      (∀ x, σ ^ 2 * sqNorm x ≤ sqNorm (Aᵀ *ᵥ x)) →
      ∀ z₀ : (Fin m → ℝ) × (Fin n → ℝ), 0 < totalEnergy z₀ →
        Tendsto (fun t : ℕ => totalEnergy ((simStep A η)^[t] z₀)) atTop atTop)

theorem simGDA_orth_exact {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsOrthMatrix A)
    (η : ℝ) (z₀ : (Fin n → ℝ) × (Fin n → ℝ)) (t : ℕ) :
    totalEnergy ((simStep A η)^[t] z₀) = (1 + η ^ 2) ^ t * totalEnergy z₀

theorem continuousGDA_hamiltonian_and_nash {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ (x : ℝ → Fin m → ℝ) (y : ℝ → Fin n → ℝ),
      (∀ t i, HasDerivAt (fun s => x s i) (-(A *ᵥ y t) i) t) →
      (∀ t j, HasDerivAt (fun s => y s j) ((Aᵀ *ᵥ x t) j) t) →
      (∀ t, HasDerivAt (fun s => (1 / 2 : ℝ) * (sqNorm (x s) + sqNorm (y s))) 0 t) ∧
      (∀ t, totalEnergy (x t, y t) = totalEnergy (x 0, y 0)) ∧
      (0 < totalEnergy (x 0, y 0) →
        ¬ Tendsto (fun t : ℝ => totalEnergy (x t, y t)) atTop (nhds 0))) ∧
    (∀ (xs : Fin m → ℝ) (ys : Fin n → ℝ),
      ((∀ x y, bilinear A xs y ≤ bilinear A xs ys ∧ bilinear A xs ys ≤ bilinear A x ys) ↔
        (A *ᵥ ys = 0 ∧ Aᵀ *ᵥ xs = 0)) ∧
      (A *ᵥ ys = 0 ∧ Aᵀ *ᵥ xs = 0 → bilinear A xs ys = 0))

theorem altGDA_shadow_hamiltonian_conservation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (∀ z : (Fin m → ℝ) × (Fin n → ℝ), altHam A η (altStep A η z) = altHam A η z) ∧
    (∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
      altHam A η ((altStep A η)^[t] z₀) = altHam A η z₀) ∧
    (0 ≤ η → ∀ L : ℝ, 0 ≤ L → η * L < 2 →
      (∀ x y, |bilinear A x y| ≤ L * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y)) →
      ∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        (1 - η * L / 2) * totalEnergy z ≤ altHam A η z ∧
        altHam A η z ≤ (1 + η * L / 2) * totalEnergy z) ∧
    (0 ≤ η → ∀ L : ℝ, 0 ≤ L → η * L < 2 →
      (∀ x y, |bilinear A x y| ≤ L * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y)) →
      ∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
        (2 - η * L) / (2 + η * L) * totalEnergy z₀ ≤ totalEnergy ((altStep A η)^[t] z₀) ∧
        totalEnergy ((altStep A η)^[t] z₀) ≤ (2 + η * L) / (2 - η * L) * totalEnergy z₀)

theorem extragradient_exact_energy_and_phase_transition {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (∀ z : (Fin m → ℝ) × (Fin n → ℝ),
      totalEnergy (egStep A η z) =
        totalEnergy z
          - η ^ 2 * (sqNorm (Aᵀ *ᵥ z.1) + sqNorm (A *ᵥ z.2))
          + η ^ 4 * (sqNorm (A *ᵥ (Aᵀ *ᵥ z.1)) + sqNorm (Aᵀ *ᵥ (A *ᵥ z.2)))) ∧
    (∀ L : ℝ, 0 ≤ L →
      (∀ v, sqNorm (A *ᵥ v) ≤ L ^ 2 * sqNorm v) →
      (∀ u, sqNorm (Aᵀ *ᵥ u) ≤ L ^ 2 * sqNorm u) →
      ∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        totalEnergy (egStep A η z) ≤
          totalEnergy z - η ^ 2 * (1 - η ^ 2 * L ^ 2) *
            (sqNorm (Aᵀ *ᵥ z.1) + sqNorm (A *ᵥ z.2))) ∧
    (∀ L σ : ℝ, 0 < L → 0 ≤ σ → (0 < m ∨ 0 < n) → 0 < η → η < 1 / L →
      (∀ v, sqNorm (A *ᵥ v) ≤ L ^ 2 * sqNorm v) →
      (∀ u, sqNorm (Aᵀ *ᵥ u) ≤ L ^ 2 * sqNorm u) →
      (∀ v, σ ^ 2 * sqNorm v ≤ sqNorm (A *ᵥ v)) →
      (∀ u, σ ^ 2 * sqNorm u ≤ sqNorm (Aᵀ *ᵥ u)) →
      let ρ := 1 - η ^ 2 * (1 - η ^ 2 * L ^ 2) * σ ^ 2
      (∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        totalEnergy (egStep A η z) ≤ ρ * totalEnergy z ∧
        ρ ≤ 1 - η ^ 2 * σ ^ 2 + η ^ 4 * L ^ 4) ∧
      (∀ z₀ t, totalEnergy ((egStep A η)^[t] z₀) ≤ ρ ^ t * totalEnergy z₀) ∧
      (0 < σ → ∀ z₀, Tendsto (fun t : ℕ => totalEnergy ((egStep A η)^[t] z₀)) atTop (nhds 0))) ∧
    (∀ L : ℝ, 0 < L →
      η ^ 2 * (1 - η ^ 2 * L ^ 2) ≤ 1 / (4 * L ^ 2) ∧
      (η ^ 2 * (1 - η ^ 2 * L ^ 2) = 1 / (4 * L ^ 2) ↔ η ^ 2 = 1 / (2 * L ^ 2)))

theorem extragradient_orth_phase_transition {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsOrthMatrix A) (η : ℝ) (z₀ : (Fin n → ℝ) × (Fin n → ℝ)) :
    (∀ t : ℕ, totalEnergy ((egStep A η)^[t] z₀) = (1 - η ^ 2 + η ^ 4) ^ t * totalEnergy z₀) ∧
    (0 < η → η < 1 →
      Tendsto (fun t : ℕ => totalEnergy ((egStep A η)^[t] z₀)) atTop (nhds 0)) ∧
    ((egStep A 1)^[4] z₀ = z₀ ∧
      ∀ t : ℕ, totalEnergy ((egStep A 1)^[t] z₀) = totalEnergy z₀) ∧
    (1 < η → 0 < totalEnergy z₀ →
      Tendsto (fun t : ℕ => totalEnergy ((egStep A η)^[t] z₀)) atTop atTop)

theorem proximal_point_unconditional_contraction {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (x x' : Fin m → ℝ) (y y' : Fin n → ℝ)
    (hx : x' = x - η • (A *ᵥ y')) (hy : y' = y + η • (Aᵀ *ᵥ x')) :
    totalEnergy (x', y') + η ^ 2 * (sqNorm (A *ᵥ y') + sqNorm (Aᵀ *ᵥ x')) = totalEnergy (x, y) ∧
    (0 < η → (A *ᵥ y' ≠ 0 ∨ Aᵀ *ᵥ x' ≠ 0) → totalEnergy (x', y') < totalEnergy (x, y)) ∧
    (∀ σ : ℝ,
      (∀ v, σ ^ 2 * sqNorm v ≤ sqNorm (A *ᵥ v)) →
      (∀ u, σ ^ 2 * sqNorm u ≤ sqNorm (Aᵀ *ᵥ u)) →
      totalEnergy (x', y') ≤ (1 / (1 + η ^ 2 * σ ^ 2)) * totalEnergy (x, y))

theorem minmax_five_way_d37_witness :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let z0 : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 0], ![0, 0])
    let MP : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![-1, 1]]
    let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ((∀ t, totalEnergy ((simStep I2 (1 / 2))^[t] z0) = (5 / 4 : ℝ) ^ t) ∧
     2 < totalEnergy ((simStep I2 (1 / 2))^[4] z0)) ∧
    (∀ t : ℝ, totalEnergy (![Real.cos t, 0], ![Real.sin t, 0]) = 1) ∧
    (altStep I2 (1 / 2) z0 = (![1, 0], ![1 / 2, 0]) ∧
     totalEnergy (altStep I2 (1 / 2) z0) = 5 / 4 ∧
     ∀ t : ℕ, (3 / 5 : ℝ) ≤ totalEnergy ((altStep I2 (1 / 2))^[t] z0) ∧
              totalEnergy ((altStep I2 (1 / 2))^[t] z0) ≤ 5 / 3) ∧
    ((∀ t, totalEnergy ((egStep I2 (1 / 2))^[t] z0) = (13 / 16 : ℝ) ^ t) ∧
     totalEnergy ((egStep I2 (1 / 2))^[4] z0) < 1 / 2 ∧
     (egStep I2 1)^[4] z0 = z0 ∧
     (∀ t, totalEnergy ((egStep I2 2)^[t] z0) = (13 : ℝ) ^ t)) ∧
    ((![4 / 5, 0] : Fin 2 → ℝ) = z0.1 - (1 / 2 : ℝ) • (I2 *ᵥ ![2 / 5, 0]) ∧
     (![2 / 5, 0] : Fin 2 → ℝ) = z0.2 + (1 / 2 : ℝ) • (I2ᵀ *ᵥ ![4 / 5, 0]) ∧
     totalEnergy ((![4 / 5, 0] : Fin 2 → ℝ), (![2 / 5, 0] : Fin 2 → ℝ)) = 4 / 5) ∧
    (bilinear MP pStar pStar = 0 ∧
     (∀ p : Fin 2 → ℝ, p 0 + p 1 = 1 → bilinear MP p pStar = 0) ∧
     (∀ q : Fin 2 → ℝ, q 0 + q 1 = 1 → bilinear MP pStar q = 0) ∧
     (∀ p : Fin 2 → ℝ, p 0 + p 1 = 1 → p ≠ pStar →
       ∃ q : Fin 2 → ℝ, ((q 0 = 1 ∧ q 1 = 0) ∨ (q 0 = 0 ∧ q 1 = 1)) ∧
         bilinear MP p q = |p 0 - p 1| ∧ 0 < bilinear MP p q) ∧
     (∀ p : Fin 2 → ℝ, p 0 + p 1 = 1 →
       (∀ q : Fin 2 → ℝ, q 0 + q 1 = 1 → bilinear MP p q ≤ 0) → p = pStar) ∧
     totalEnergy (egStep MP (1 / 4) (![1, -1], ![0, 0])) = (13 / 16 : ℝ) * 2 ∧
     totalEnergy (egStep MP (1 / 2) (![1, -1], ![0, 0])) = 2 ∧
     totalEnergy (egStep MP 1 (![1, -1], ![0, 0])) = 13 * 2)

```

### `D38` — D38 (`D-6` | Level-2 Frontier: True Multi-Step Nonlinear Feature Learning & Circuit Formation): — 2-Layer Quadratic XOR Phase-Transition ODE, `k`-Sparse Parity Orthonormality, — 4-
*File*: `TheoryLab/NNSubRiemannian/D38NonlinearCircuitsXORParityAndFourier.lean` (829 lines | 5 theorems, 0 lemmas, 14 defs)

```lean
theorem quadratic_xor_loss_noether_and_escape :
    (∀ {m : ℕ} (a u v : Fin m → ℝ),
      xorPopLoss (quadNet a u v) =
        (1 / 2 : ℝ) * (quadBias a u v ^ 2 + (quadXorCoeff a u v - 1) ^ 2)) ∧
    (∀ {m : ℕ} (a u v : Fin m → ℝ) (j : Fin m),
      let c0 := quadBias a u v
      let c2 := quadXorCoeff a u v
      HasDerivAt (fun s => xorPopLoss (quadNet (Function.update a j s) u v))
        (c0 * ((u j) ^ 2 + (v j) ^ 2) + 2 * (c2 - 1) * u j * v j) (a j) ∧
      HasDerivAt (fun s => xorPopLoss (quadNet a (Function.update u j s) v))
        (2 * a j * (c0 * u j + (c2 - 1) * v j)) (u j) ∧
      HasDerivAt (fun s => xorPopLoss (quadNet a u (Function.update v j s)))
        (2 * a j * (c0 * v j + (c2 - 1) * u j)) (v j)) ∧
    (∀ {m : ℕ} (a u v : ℝ → Fin m → ℝ) (j : Fin m),
      (∀ t,
        let c0 := quadBias (a t) (u t) (v t)
        let c2 := quadXorCoeff (a t) (u t) (v t)
        HasDerivAt (fun s => a s j) (-(c0 * ((u t j) ^ 2 + (v t j) ^ 2) + 2 * (c2 - 1) * u t j * v t j)) t ∧
        HasDerivAt (fun s => u s j) (-(2 * a t j * (c0 * u t j + (c2 - 1) * v t j))) t ∧
        HasDerivAt (fun s => v s j) (-(2 * a t j * (c0 * v t j + (c2 - 1) * u t j))) t) →
      (∀ t, 2 * (a t j) ^ 2 - ((u t j) ^ 2 + (v t j) ^ 2) =
        2 * (a 0 j) ^ 2 - ((u 0 j) ^ 2 + (v 0 j) ^ 2)) ∧
      ((∀ t, quadBias (a t) (u t) (v t) = 0) →
        ∀ t, (u t j) ^ 2 - (v t j) ^ 2 = (u 0 j) ^ 2 - (v 0 j) ^ 2)) ∧
    (∀ α r : ℝ,
      let a := symXorA α
      let u := symXorU r
      let v := symXorV r
      let g := 4 * α * r ^ 2 - 1
      quadBias a u v = 0 ∧
      quadXorCoeff a u v = 4 * α * r ^ 2 ∧
      xorPopLoss (quadNet a u v) = (1 / 2 : ℝ) * g ^ 2 ∧
      let ga : Fin 2 → ℝ := fun j =>
        quadBias a u v * ((u j) ^ 2 + (v j) ^ 2) + 2 * (quadXorCoeff a u v - 1) * u j * v j
      let gu : Fin 2 → ℝ := fun j =>
        2 * a j * (quadBias a u v * u j + (quadXorCoeff a u v - 1) * v j)
      let gv : Fin 2 → ℝ := fun j =>
        2 * a j * (quadBias a u v * v j + (quadXorCoeff a u v - 1) * u j)
      ga 1 = -ga 0 ∧ gu 0 = gv 0 ∧ gu 1 = gu 0 ∧ gv 1 = -gu 0) ∧
    (∀ (r : ℝ → ℝ) (r0 T : ℝ),
      0 < r0 → r0 ≤ 1 / 2 → 0 ≤ T → r 0 = r0 → r T = 1 / 2 →
      (∀ t ∈ Set.Icc 0 T, 0 < r t ∧ r t ≤ 1 / 2 ∧
        HasDerivAt r (2 * (r t) ^ 2 * (1 - 4 * (r t) ^ 3)) t) →
      1 / (2 * r0) - 1 ≤ T ∧ T ≤ 1 / r0 - 2) ∧
    (∀ (s : ℝ → ℝ) (r0 T : ℝ),
      0 < r0 → r0 ≤ 1 / 2 → 0 ≤ T → s 0 = r0 → s T = 1 / 2 →
      (∀ t ∈ Set.Icc 0 T, 0 < s t ∧ s t ≤ 1 / 2 ∧
        HasDerivAt s (2 * s t * (1 - s t)) t) →
      (1 / 2 : ℝ) * Real.log (1 / (2 * r0)) ≤ T ∧ T ≤ Real.log (1 / (2 * r0))) ∧
    (∀ (r : ℝ → ℝ) (T t : ℝ),
      T ≤ t → 4 * (r T) ^ 3 = 1 / 2 →
      (∀ τ ∈ Set.Icc T t, 1 / 2 ≤ r τ ∧ 4 * (r τ) ^ 3 ≤ 1 ∧
        HasDerivAt r (2 * (r τ) ^ 2 * (1 - 4 * (r τ) ^ 3)) τ) →
      1 - 4 * (r t) ^ 3 ≤ (1 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * (t - T)))

theorem k_sparse_parity_orthonormality_and_blindness {d : ℕ} :
    (∀ (S T : Finset (Fin d)) (x : Fin d → Bool),
      parityChar S x * parityChar T x = parityChar (symmDiffSet S T) x) ∧
    (∀ S T : Finset (Fin d),
      ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, parityChar S x * parityChar T x =
        if S = T then 1 else 0) ∧
    (∀ (S : Finset (Fin d)) (F : Finset (Finset (Fin d))) (c : Finset (Fin d) → ℝ),
      S ∉ F →
      let g := fun x => ∑ T ∈ F, c T * parityChar T x
      ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x - parityChar S x) ^ 2 =
        ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x) ^ 2 + 1 ∧
      1 ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (g x - parityChar S x) ^ 2) ∧
    (∀ k : ℕ, (Finset.powersetCard k (Finset.univ : Finset (Fin d))).card = Nat.choose d k)

theorem relu_xor_four_neuron_exact_circuit :
    (∀ x₁ x₂ : ℝ, (x₁ = 1 ∨ x₁ = -1) → (x₂ = 1 ∨ x₂ = -1) → reluXor x₁ x₂ = x₁ * x₂) ∧
    (∀ w₀ w₁ w₂ : ℝ,
      xorPopLoss (fun x₁ x₂ => w₀ + w₁ * x₁ + w₂ * x₂) =
        (1 / 2 : ℝ) * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 + 1) ∧
      (1 / 2 : ℝ) ≤ xorPopLoss (fun x₁ x₂ => w₀ + w₁ * x₁ + w₂ * x₂))

theorem zp_modular_addition_fourier_circuit {p : ℕ} (hp : 3 ≤ p) :
    (∀ a b c : Fin p,
      ∑ k : Fin p, Real.cos (2 * Real.pi * (k.val : ℝ) * ((a.val : ℝ) + b.val - c.val) / p) =
        if (a.val + b.val) % p = c.val then (p : ℝ) else 0) ∧
    (∀ α β : ℝ,
      ∑ r : Fin 3,
        (Real.cos (α + 2 * Real.pi * (r.val : ℝ) / 3) +
         Real.cos (β - 2 * Real.pi * (r.val : ℝ) / 3)) ^ 2 =
        3 + 3 * Real.cos (α + β)) ∧
    (∀ a b c : Fin p,
      fourierQuadModAdd p a b c =
        (if (a.val + b.val) % p = c.val then (p : ℝ) else 0) - 1) ∧
    3 * (p - 1) < p * p

theorem nonlinear_circuits_d38_witness :
    (1 / (2 * (1 / 100 : ℝ)) - 1 = 49 ∧
     1 / (1 / 100 : ℝ) - 2 = 98 ∧
     Real.log (1 / (2 * (1 / 100 : ℝ))) < 4) ∧
    ((∀ w₀ w₁ w₂ : ℝ, (1 / 2 : ℝ) ≤ xorPopLoss (fun x₁ x₂ => w₀ + w₁ * x₁ + w₂ * x₂)) ∧
     reluXor 1 1 = 1 ∧ reluXor 1 (-1) = -1 ∧ reluXor (-1) 1 = -1 ∧ reluXor (-1) (-1) = 1) ∧
    (Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))).card = 6 ∧
    (3 * (5 - 1) = 12 ∧ 12 < 5 * 5 ∧
     fourierQuadModAdd 5 ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨1, by omega⟩ = 4 ∧
     fourierQuadModAdd 5 ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩ = -1)

```

### `D39` — D39 (`D-7` | Level-2 Frontier: Distribution Shift, OOD Generalization, Calibration & Spurious Shortcuts): — Spurious-Shortcut ERM vs. Group-DRO Minimax Optimality, Covariate/Label-
*File*: `TheoryLab/NNSubRiemannian/D39DistributionShiftDROAndCalibration.lean` (762 lines | 5 theorems, 0 lemmas, 7 defs)

```lean
theorem spurious_shortcut_erm_vs_invariant (mc ms vc vs ρ : ℝ)
    (hmc : 0 < mc) (hms : 0 < ms) (hvc : 0 ≤ vc) (hvs : 0 < vs) (hρ : |ρ| < 1) :
    let det : ℝ := spurDet mc ms vc vs ρ
    let wcERM : ℝ := mc * (ms ^ 2 * (1 - ρ ^ 2) + vs) / det
    let wsERM : ℝ := ρ * ms * vc / det
    let wcInv : ℝ := mc / (mc ^ 2 + vc)
    0 < det ∧
    (∀ wc ws : ℝ, trainRisk mc ms vc vs ρ wcERM wsERM ≤ trainRisk mc ms vc vs ρ wc ws ∧
      (trainRisk mc ms vc vs ρ wcERM wsERM = trainRisk mc ms vc vs ρ wc ws ↔
        wc = wcERM ∧ ws = wsERM)) ∧
    (wsERM = 0 ↔ ρ = 0 ∨ vc = 0) ∧
    (0 < ρ → 0 < vc → 0 < wsERM) ∧
    (0 < wcERM ∧ |wsERM / wcERM| = |ρ| * (ms / mc) * vc / (ms ^ 2 * (1 - ρ ^ 2) + vs)) ∧
    (HasDerivAt (fun t : ℝ => trainRisk mc ms vc vs ρ t 0) (-mc) 0 ∧
     HasDerivAt (fun t : ℝ => trainRisk mc ms vc vs ρ 0 t) (-(ρ * ms)) 0 ∧
     (|-(ρ * ms)| > |-mc| ↔ |ρ| * ms > mc)) ∧
    (∀ wc ws : ℝ, grpRisk mc ms vc vs (-1) wc ws - grpRisk mc ms vc vs 1 wc ws =
      2 * ws * ms * (1 - wc * mc)) ∧
    (1 - wcERM * mc = vc * (ms ^ 2 + vs) / det) ∧
    (0 < ρ → 0 < vc → grpRisk mc ms vc vs 1 wcERM wsERM < grpRisk mc ms vc vs (-1) wcERM wsERM) ∧
    (grpRisk mc ms vc vs 1 wcInv 0 = vc / (2 * (mc ^ 2 + vc)) ∧
     grpRisk mc ms vc vs (-1) wcInv 0 = vc / (2 * (mc ^ 2 + vc))) ∧
    (∀ wc ws : ℝ,
      grpRisk mc ms vc vs 1 wcInv 0 ≤
        max (grpRisk mc ms vc vs 1 wc ws) (grpRisk mc ms vc vs (-1) wc ws) ∧
      (grpRisk mc ms vc vs 1 wcInv 0 =
        max (grpRisk mc ms vc vs 1 wc ws) (grpRisk mc ms vc vs (-1) wc ws) ↔
          wc = wcInv ∧ ws = 0)) ∧
    (ρ ≠ 0 → 0 < vc →
      max (grpRisk mc ms vc vs 1 wcInv 0) (grpRisk mc ms vc vs (-1) wcInv 0) <
        max (grpRisk mc ms vc vs 1 wcERM wsERM) (grpRisk mc ms vc vs (-1) wcERM wsERM))

theorem group_dro_simplex_duality_and_worst_group {G : ℕ} (r : Fin (G + 1) → ℝ)
    (τ : ℝ) (hτ : 0 < τ) :
    let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty r
    let Z : ℝ := ∑ g : Fin (G + 1), Real.exp (r g / τ)
    let qτ : Fin (G + 1) → ℝ := fun g => Real.exp (r g / τ) / Z
    (∀ q : Fin (G + 1) → ℝ, (∀ g, 0 ≤ q g) → ∑ g, q g = 1 →
      ∑ g, q g * r g ≤ rMax) ∧
    (∃ q : Fin (G + 1) → ℝ, (∀ g, 0 ≤ q g) ∧ ∑ g, q g = 1 ∧
      ∑ g, q g * r g = rMax) ∧
    (∀ g, 0 < qτ g) ∧
    (∑ g, qτ g = 1) ∧
    (∀ q : Fin (G + 1) → ℝ, (∀ g, 0 ≤ q g) → ∑ g, q g = 1 →
      softDROObj r τ q = τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) - τ * klFin q qτ ∧
      softDROObj r τ q ≤ softDROObj r τ qτ ∧
      (softDROObj r τ q = softDROObj r τ qτ ↔ q = qτ)) ∧
    (rMax - τ * Real.log ((G + 1 : ℕ) : ℝ) ≤ τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) ∧
     τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) ≤ rMax)

theorem covariate_vs_label_shift_invariance_and_bbse
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : X → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 ≤ q x)
    (cond : X → Y → ℝ) (loss : ℝ → Y → ℝ)
    : (∀ f : X → ℝ,
        ∑ x : X, p x * ((q x / p x) * ∑ y : Y, cond x y * loss (f x) y) =
          ∑ x : X, q x * ∑ y : Y, cond x y * loss (f x) y) ∧
      (∀ fStar f : X → ℝ,
        (∀ x a, ∑ y : Y, cond x y * loss (fStar x) y ≤ ∑ y : Y, cond x y * loss a y) →
        (∑ x : X, p x * ∑ y : Y, cond x y * loss (fStar x) y ≤
          ∑ x : X, p x * ∑ y : Y, cond x y * loss (f x) y) ∧
        (∑ x : X, q x * ∑ y : Y, cond x y * loss (fStar x) y ≤
          ∑ x : X, q x * ∑ y : Y, cond x y * loss (f x) y)) ∧
      (∀ lik1 lik0 πp πq : ℝ, 0 < lik1 → 0 < lik0 → 0 < πp → πp < 1 → 0 < πq → πq < 1 →
        let post := fun π : ℝ => π * lik1 / (π * lik1 + (1 - π) * lik0)
        Real.log (post πq / (1 - post πq)) =
          Real.log (post πp / (1 - post πp)) +
          Real.log ((πq * (1 - πp)) / ((1 - πq) * πp))) ∧
      (∀ {k : ℕ} (C Cinv : Matrix (Fin k) (Fin k) ℝ) (πq : Fin k → ℝ),
        Cinv * C = 1 → Cinv.mulVec (C.mulVec πq) = πq)

theorem proper_scoring_calibration_brier_and_logloss
    : (∀ η p : ℝ,
        (η * (p - 1) ^ 2 + (1 - η) * p ^ 2) - (η * (η - 1) ^ 2 + (1 - η) * η ^ 2) =
          (p - η) ^ 2 ∧
        0 ≤ (p - η) ^ 2 ∧ ((p - η) ^ 2 = 0 ↔ p = η)) ∧
      (∀ η p : ℝ, 0 ≤ η → η ≤ 1 → 0 < p → p < 1 →
        let reg := (-η * Real.log p - (1 - η) * Real.log (1 - p)) -
                   (-η * Real.log η - (1 - η) * Real.log (1 - η))
        reg = klFin ![η, 1 - η] ![p, 1 - p] ∧ 0 ≤ reg ∧ (reg = 0 ↔ p = η)) ∧
      (∀ {Ω : Type*} [Fintype Ω] {K : ℕ}
        (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hsw : ∑ ω, w ω = 1)
        (y f : Ω → ℝ) (hy : ∀ ω, y ω = 0 ∨ y ω = 1)
        (bin : Ω → Fin K) (hconst : ∀ ω, f ω = binAvg w bin f (bin ω)),
        let bk := binMass w bin
        let pk := binAvg w bin f
        let yk := binAvg w bin y
        let ybar := ∑ ω, w ω * y ω
        let REL := ∑ k : Fin K, bk k * (pk k - yk k) ^ 2
        let RES := ∑ k : Fin K, bk k * (yk k - ybar) ^ 2
        let UNC := ybar * (1 - ybar)
        let ECE := ∑ k : Fin K, bk k * |pk k - yk k|
        ∑ ω : Ω, w ω * (f ω - y ω) ^ 2 = REL - RES + UNC ∧
        0 ≤ REL ∧ 0 ≤ RES ∧ 0 ≤ UNC ∧
        (REL = 0 ↔ ∀ k : Fin K, 0 < bk k → pk k = yk k) ∧
        ECE ≤ Real.sqrt REL)

theorem shift_dro_calibration_d39_witness :
    (spurDet 1 1 1 (1 / 4) (4 / 5) = 93 / 50 ∧
     grpRisk 1 1 1 (1 / 4) 1 (61 / 186) (40 / 93) = 3673 / 34596 ∧
     grpRisk 1 1 1 (1 / 4) (-1) (61 / 186) (40 / 93) = 7891 / 11532 ∧
     grpRisk 1 1 1 (1 / 4) 1 (1 / 2) 0 = 1 / 4 ∧
     grpRisk 1 1 1 (1 / 4) 1 (1 / 2) 0 <
       max (grpRisk 1 1 1 (1 / 4) 1 (61 / 186) (40 / 93))
           (grpRisk 1 1 1 (1 / 4) (-1) (61 / 186) (40 / 93))) ∧
    (let r : Fin 3 → ℝ := ![1, 3, 2]
     let Z : ℝ := ∑ g : Fin 3, Real.exp (r g / 1)
     3 - Real.log 3 ≤ Real.log (Z / 3) ∧ Real.log (Z / 3) ≤ 3) ∧
    (let C : Matrix (Fin 2) (Fin 2) ℝ := ![![4 / 5, 1 / 5], ![1 / 5, 4 / 5]]
     let Cinv : Matrix (Fin 2) (Fin 2) ℝ := ![![4 / 3, -1 / 3], ![-1 / 3, 4 / 3]]
     Cinv * C = 1 ∧ C.mulVec ![3 / 4, 1 / 4] = ![13 / 20, 7 / 20] ∧
     Cinv.mulVec ![13 / 20, 7 / 20] = ![3 / 4, 1 / 4] ∧
     (((1 / 4 : ℝ) * (1 / 4 - 0) ^ 2 + (3 / 4 : ℝ) * (1 / 4 - 1) ^ 2) -
      ((1 / 4 : ℝ) * (3 / 4 - 0) ^ 2 + (3 / 4 : ℝ) * (3 / 4 - 1) ^ 2)) = 1 / 4) ∧
    (let w : Fin 4 → ℝ := ![1 / 8, 3 / 8, 3 / 8, 1 / 8]
     let y : Fin 4 → ℝ := ![1, 0, 1, 0]
     ∑ ω : Fin 4, w ω * (![1 / 4, 1 / 4, 3 / 4, 3 / 4] ω - y ω) ^ 2 = 3 / 16 ∧
     ∑ ω : Fin 4, w ω * (![0, 0, 1, 1] ω - y ω) ^ 2 = 1 / 4 ∧
     ∑ ω : Fin 4, w ω * (![1 / 2, 1 / 2, 1 / 2, 1 / 2] ω - y ω) ^ 2 = 1 / 4)

```

### `D40` — D40 (`D-9` | Level-2 Deepening toward `SOLID`: Multi-Agent & Game-Theoretic Training Dynamics): — Exact Potential Games, Hedge/MWU Hoeffding Regret & Zero-Sum Minimax Convergence, 
*File*: `TheoryLab/NNSubRiemannian/D40PotentialHedgeReplicatorAndOMWU.lean` (1822 lines | 6 theorems, 13 lemmas, 23 defs)

```lean
theorem potential_game_lyapunov_and_pure_nash :
    (∀ {M : ℕ} {S : Fin M → Type}
      (u : (i : Fin M) → (∀ j, S j) → ℝ) (Φ : (∀ j, S j) → ℝ),
      IsExactPotential u Φ →
      (∀ i s s', u i s < u i (Function.update s i s') → Φ s < Φ (Function.update s i s')) ∧
      (∀ i s s' δ, δ ≤ u i (Function.update s i s') - u i s →
        δ ≤ Φ (Function.update s i s') - Φ s)) ∧
    (∀ {M : ℕ} {S : Fin M → Type} [∀ i, Fintype (S i)]
      (Φ : (∀ j, S j) → ℝ) (seq : ℕ → ∀ j, S j) (K : ℕ) (Φmin Φmax δ : ℝ),
      0 < δ → (∀ s, Φmin ≤ Φ s ∧ Φ s ≤ Φmax) →
      (∀ k < K, δ ≤ Φ (seq (k + 1)) - Φ (seq k)) →
      (K : ℝ) ≤ (Φmax - Φmin) / δ ∧ K ≤ Nat.floor ((Φmax - Φmin) / δ)) ∧
    (∀ {M : ℕ} {S : Fin M → Type} [∀ i, Fintype (S i)]
      (Φ : (∀ j, S j) → ℝ) (seq : ℕ → ∀ j, S j) (K : ℕ),
      (∀ k < K, Φ (seq k) < Φ (seq (k + 1))) →
      K < Fintype.card (∀ j, S j)) ∧
    (∀ {M : ℕ} {S : Fin M → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
      (u : (i : Fin M) → (∀ j, S j) → ℝ) (Φ : (∀ j, S j) → ℝ),
      IsExactPotential u Φ → ∃ s, IsPureNash u s) ∧
    ((∀ s, ¬ IsPureNash matchingPenniesU s) ∧
      ¬ ∃ Φ, IsExactPotential matchingPenniesU Φ)

theorem hedge_hoeffding_kl_regret_and_minimax :
    (∀ {n : ℕ} {p u : Fin n → ℝ} (hp : IsPosSimplex p) (hu : IsSimplex u)
      (ℓ : Fin n → ℝ) (η : ℝ),
      η * (∑ i, p i * ℓ i - ∑ i, u i * ℓ i) =
        klDiv u p - klDiv u (mwuStep p ℓ η) + (Real.log (mwuZ p ℓ η) + η * ∑ i, p i * ℓ i)) ∧
    (∀ {n : ℕ} (hn : 0 < n) (ℓ : ℕ → Fin n → ℝ) (η : ℝ) (T : ℕ) {u : Fin n → ℝ},
      0 < η → IsSimplex u → (∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
      hedgeRegret ℓ η T u ≤ Real.log (n : ℝ) / η + η * (T : ℝ) / 8) ∧
    (∀ {n : ℕ} (hn : 2 ≤ n) (T : ℕ) (hT : 1 ≤ T) (ℓ : ℕ → Fin n → ℝ) {u : Fin n → ℝ},
      IsSimplex u → (∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
      let ηStar := Real.sqrt (8 * Real.log (n : ℝ) / (T : ℝ))
      hedgeRegret ℓ ηStar T u ≤ Real.sqrt ((T : ℝ) * Real.log (n : ℝ) / 2)) ∧
    (∀ n : ℕ, Tendsto (fun T : ℕ => Real.sqrt (Real.log (n : ℝ) / (2 * (T : ℝ)))) atTop (nhds 0)) ∧
    (∀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
      (pSeq : ℕ → Fin m → ℝ) (qSeq : ℕ → Fin n → ℝ) (T : ℕ) (εm εn : ℝ),
      1 ≤ T →
      (∀ p, IsSimplex p →
        (∑ t ∈ Finset.range T, bilinearVal A (pSeq t) (qSeq t)) -
        (∑ t ∈ Finset.range T, bilinearVal A p (qSeq t)) ≤ εm) →
      (∀ q, IsSimplex q →
        (∑ t ∈ Finset.range T, bilinearVal A (pSeq t) q) -
        (∑ t ∈ Finset.range T, bilinearVal A (pSeq t) (qSeq t)) ≤ εn) →
      let pBar : Fin m → ℝ := fun i => (∑ t ∈ Finset.range T, pSeq t i) / (T : ℝ)
      let qBar : Fin n → ℝ := fun j => (∑ t ∈ Finset.range T, qSeq t j) / (T : ℝ)
      ∀ p q, IsSimplex p → IsSimplex q →
        bilinearVal A pBar q - bilinearVal A p qBar ≤ (εm + εn) / (T : ℝ))

theorem finite_pinsker {n : ℕ} {a b : Fin n → ℝ} (ha : IsSimplex a) (hb : IsPosSimplex b) :
    (l1Dist a b) ^ 2 / 2 ≤ klDiv a b

theorem replicator_kl_conservation_and_mwu_vs_mirrorprox :
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
      (p : ℝ → Fin m → ℝ) (q : ℝ → Fin n → ℝ) (pStar : Fin m → ℝ) (qStar : Fin n → ℝ) (vStar : ℝ),
      IsSimplex pStar → IsSimplex qStar →
      (∀ i, rowPayoff A qStar i = vStar) → (∀ j, colPayoff A pStar j = vStar) →
      (∀ t, IsPosSimplex (p t) ∧ IsPosSimplex (q t)) →
      (∀ t i, HasDerivAt (fun s => p s i) (p t i * (rowPayoff A (q t) i - bilinearVal A (p t) (q t))) t) →
      (∀ t j, HasDerivAt (fun s => q s j) (q t j * (-colPayoff A (p t) j + bilinearVal A (p t) (q t))) t) →
      (∀ t, HasDerivAt (fun s => klDiv pStar (p s) + klDiv qStar (q s)) 0 t) ∧
      (∀ t, klDiv pStar (p t) + klDiv qStar (q t) = klDiv pStar (p 0) + klDiv qStar (q 0)) ∧
      ((p 0 ≠ pStar ∨ q 0 ≠ qStar) → ∀ t, 0 < klDiv pStar (p t) + klDiv qStar (q t))) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ → Fin n → ℝ) (pStar : Fin n → ℝ),
      (∀ i j, A j i = -A i j) → IsSimplex pStar → (∀ i, rowPayoff A pStar i = 0) →
      (∀ t, IsPosSimplex (p t)) →
      (∀ t i, HasDerivAt (fun s => p s i) (symReplicatorRHS A (p t) i) t) →
      (∀ t, klDiv pStar (p t) = klDiv pStar (p 0)) ∧
      (∀ t, HasDerivAt (fun s => ∑ i, p s i) 0 t)) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p pStar : Fin m → ℝ) (q qStar : Fin n → ℝ)
      (vStar η : ℝ),
      IsPosSimplex p → IsPosSimplex q → IsSimplex pStar → IsSimplex qStar →
      (∀ i, rowPayoff A qStar i = vStar) → (∀ j, colPayoff A pStar j = vStar) →
      let pq' := gameMWU A η p q
      (klDiv pStar pq'.1 + klDiv qStar pq'.2) - (klDiv pStar p + klDiv qStar q) =
        Real.log (∑ i, p i * Real.exp (η * (rowPayoff A q i - bilinearVal A p q))) +
        Real.log (∑ j, q j * Real.exp (η * (bilinearVal A p q - colPayoff A p j))) ∧
      0 ≤ (klDiv pStar pq'.1 + klDiv qStar pq'.2) - (klDiv pStar p + klDiv qStar q) ∧
      (η ≠ 0 → ((∃ i, rowPayoff A q i ≠ bilinearVal A p q) ∨ (∃ j, colPayoff A p j ≠ bilinearVal A p q)) →
        0 < (klDiv pStar pq'.1 + klDiv qStar pq'.2) - (klDiv pStar p + klDiv qStar q))) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p pStar : Fin m → ℝ) (q qStar : Fin n → ℝ)
      (L η : ℝ),
      (∀ i j, |A i j| ≤ L) → 0 ≤ η →
      IsPosSimplex p → IsPosSimplex q → IsSimplex pStar → IsSimplex qStar →
      (∀ p', IsSimplex p' → bilinearVal A p' qStar ≤ bilinearVal A pStar qStar) →
      (∀ q', IsSimplex q' → bilinearVal A pStar qStar ≤ bilinearVal A pStar q') →
      let mid := gameMWU A η p q
      let nxt := mirrorProxMWU A η p q
      klDiv pStar nxt.1 + klDiv qStar nxt.2 ≤
        klDiv pStar p + klDiv qStar q -
        ((1 - η * L) / 2) *
          ((l1Dist mid.1 p) ^ 2 + (l1Dist nxt.1 mid.1) ^ 2 +
           (l1Dist mid.2 q) ^ 2 + (l1Dist nxt.2 mid.2) ^ 2))

theorem omwu_matching_pennies_phase_transition :
    (∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ r : ℂ, omwuCharPoly η r = 0 →
      Complex.normSq r = (1 + Real.sqrt (1 - 4 * η ^ 2)) / 2 ∨
      Complex.normSq r = (1 - Real.sqrt (1 - 4 * η ^ 2)) / 2) ∧
    (∀ r : ℂ, omwuCharPoly (1 / 2) r = 0 ↔ r = ⟨1 / 2, -1 / 2⟩) ∧
    Complex.normSq (⟨1 / 2, -1 / 2⟩ : ℂ) = 1 / 2 ∧
    (let rB : ℂ := ⟨1 / 2, -Real.sqrt 3 / 2⟩;
      omwuCharPoly (1 / Real.sqrt 3) rB = 0 ∧ Complex.normSq rB = 1 ∧ rB ^ 6 = 1) ∧
    (∀ η : ℝ, 0 < η →
      ((∀ r : ℂ, omwuCharPoly η r = 0 → Complex.normSq r < 1) ↔ η < 1 / Real.sqrt 3))

theorem game_dynamics_d40_witness :
    (IsExactPotential coordU coordPot ∧
      IsPureNash coordU (fun _ => 0) ∧ IsPureNash coordU (fun _ => 1) ∧
      ∀ s, ¬ IsPureNash matchingPenniesU s) ∧
    (∀ (ℓ : ℕ → Fin 2 → ℝ) {u : Fin 2 → ℝ}, IsSimplex u →
      (∀ t < 8, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
      hedgeRegret ℓ (Real.sqrt (8 * Real.log 2 / 8)) 8 u ≤ 2 * Real.sqrt (Real.log 2)) ∧
    (∀ (p : ℝ → Fin 3 → ℝ), (∀ t, IsPosSimplex (p t)) →
      (∀ t i, HasDerivAt (fun s => p s i) (symReplicatorRHS rpsMat (p t) i) t) →
      ∀ t, -(1 / 3 : ℝ) * ∑ i, Real.log (p t i) = -(1 / 3 : ℝ) * ∑ i, Real.log (p 0 i) ∧
        p t 0 * p t 1 * p t 2 = p 0 0 * p 0 1 * p 0 2) ∧
    (let p0 : Fin 2 → ℝ := ![3 / 4, 1 / 4];
      let q0 : Fin 2 → ℝ := ![1 / 2, 1 / 2];
      let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2];
      (∀ η : ℝ, 0 < η →
        let pq' := gameMWU mpMat η p0 q0;
        (klDiv pStar pq'.1 + klDiv pStar pq'.2) - (klDiv pStar p0 + klDiv pStar q0) =
          Real.log ((Real.exp (-η / 2) + Real.exp (η / 2)) / 2) ∧
        0 < (klDiv pStar pq'.1 + klDiv pStar pq'.2) - (klDiv pStar p0 + klDiv pStar q0)) ∧
      (let nxt := mirrorProxMWU mpMat (1 / 2) p0 q0;
        klDiv pStar nxt.1 + klDiv pStar nxt.2 < klDiv pStar p0 + klDiv pStar q0) ∧
      ((∀ r : ℂ, omwuCharPoly (1 / 2) r = 0 ↔ r = ⟨1 / 2, -1 / 2⟩) ∧
        Complex.normSq (⟨1 / 2, -1 / 2⟩ : ℂ) = 1 / 2))

```

### `D41` — D41 (`D-8` | Level-2 Deepening toward `SOLID`: Self-Supervised, Contrastive & Predictive — Representation Dynamics): — Barlow Twins / VICReg Whitening & Cubic Anti-Collapse ODE, — 
*File*: `TheoryLab/NNSubRiemannian/D41BarlowJEPAAndInfoNCESeparation.lean` (1657 lines | 4 theorems, 11 lemmas, 10 defs)

```lean
theorem barlow_vicreg_whitening_and_effective_rank :
    (∀ (d : ℕ) {lam : ℝ}, 0 < lam → ∀ C : Matrix (Fin d) (Fin d) ℝ,
      0 ≤ barlowLoss lam C ∧
      (barlowLoss lam C = 0 ↔ C = 1) ∧
      (1 : Matrix (Fin d) (Fin d) ℝ).rank = d) ∧
    (∀ {d : ℕ}, 0 < d → ∀ {γ ε : ℝ}, 0 < γ → 0 ≤ ε →
      (∀ σ : Fin d → ℝ, 0 ≤ vicregVar γ σ ∧ (vicregVar γ σ = 0 ↔ ∀ i, γ ≤ σ i)) ∧
      vicregVar (d

theorem mae_jepa_masked_prediction_and_ema_tracking :
    (∀ {m d N : ℕ} (Y : Matrix (Fin m) (Fin N) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
      (WStar : Matrix (Fin m) (Fin d) ℝ),
      (Y - WStar * X) * Xᵀ = 0 →
      (∀ W : Matrix (Fin m) (Fin d) ℝ,
        frobSq (Y - W * X) =
          frobSq (Y - WStar * X) + ((W - WStar) * (X * Xᵀ) * (W - WStar)ᵀ).trace ∧
        frobSq (Y - WStar * X) ≤ frobSq (Y - W * X)) ∧
      (IsUnit (X * Xᵀ).det →
        WStar = (Y * Xᵀ) * (X * Xᵀ)⁻¹ ∧
        ∀ W : Matrix (Fin m) (Fin d) ℝ,
          frobSq (Y - W * X) = frobSq (Y - WStar * X) ↔ W = WStar)) ∧
    (∀ {m r : ℕ} (SigmaY : Matrix (Fin m) (Fin m) ℝ),
      SigmaY.IsHermitian → (∀ x : Fin m → ℝ, 0 ≤ dotProduct x (SigmaY *ᵥ x)) → r ≤ m →
      ∃ (Ptop : Matrix (Fin m) (Fin m) ℝ) (T : Finset (Fin m)),
        Ptopᵀ = Ptop ∧ Ptop * Ptop = Ptop ∧ Ptop.trace = r ∧ T.card = r ∧
        (∀ P : Matrix (Fin m) (Fin m) ℝ, Pᵀ = P → P * P = P → P.trace ≤ r →
          (P * SigmaY).trace ≤ (Ptop * SigmaY).trace ∧
          ((1 - Ptop) * SigmaY).trace ≤ ((1 - P) * SigmaY).trace) ∧
        (∀ S : Finset (Fin m), S.card ≤ r →
          ∑ i ∈ S, SigmaY i i ≤ (Ptop * SigmaY).trace)) ∧
    (∀ {m r : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ),
      Uᵀ * U = 1 → U * Uᵀ = 1 → Antitone lam → (∀ i, 0 ≤ lam i) →
      ∀ P : Matrix (Fin m) (Fin m) ℝ, Pᵀ = P → P * P = P → P.trace ≤ r →
        (P * (U * Matrix.diagonal lam * Uᵀ)).trace ≤
          ∑ i : Fin m, if i.val < r then lam i else 0) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt Wo : ℕ → E) {τ : ℝ}, 0 ≤ τ → τ < 1 →
      (∀ k : ℕ, Wt (k + 1) = τ • Wt k + (1 - τ) • Wo k) →
      (∀ wStar : E, (∀ k : ℕ, Wo k = wStar) → ∀ k : ℕ,
        ‖Wt k - wStar‖ = τ ^ k * ‖Wt 0 - wStar‖) ∧
      (∀ δ : ℝ, 0 ≤ δ → (∀ k : ℕ, ‖Wo (k + 1) - Wo k‖ ≤ δ) → ∀ k : ℕ,
        ‖Wt k - Wo k‖ ≤ τ ^ k * ‖Wt 0 - Wo 0‖ + δ * (1 - τ ^ k) / (1 - τ)))

theorem infonce_temperature_sharpness_and_square_vs_etf_separation :
    (∀ {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      2 ≤ K → ∀ (u : Fin K → E), (∀ i, ‖u i‖ = 1) →
      ∃ mMax : ℝ,
        (∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ ≤ mMax) ∧
        (∃ i₀ j₀ : Fin K, i₀ ≠ j₀ ∧ ⟪u i₀, u j₀⟫ = mMax) ∧
        (∀ τ : ℝ, 0 < τ →
          mMax - τ * Real.log ((K : ℝ) * ((K : ℝ) - 1)) ≤ lseUniformity u τ ∧
          lseUniformity u τ ≤ mMax) ∧
        Tendsto (lseUniformity u) (𝓝[>] 0) (𝓝 mMax) ∧
        (∀ τ : ℝ, 2 ≤ τ →
          meanPairCos u ≤ lseUniformity u τ ∧
          lseUniformity u τ ≤ meanPairCos u + 2 / τ) ∧
        Tendsto (lseUniformity u) atTop (𝓝 (meanPairCos u)) ∧
        meanPairCos u = (‖∑ i : Fin K, u i‖ ^ 2 - (K : ℝ)) / ((K : ℝ) * ((K : ℝ) - 1)) ∧
        (meanPairCos u = -(1 / ((K : ℝ) - 1)) ↔ ∑ i : Fin K, u i = 0)) ∧
    ((∀ i : Fin 4, ‖square4 i‖ = 1) ∧
      (∑ i : Fin 4, square4 i = 0) ∧
      meanPairCos square4 = -(1 / 3 : ℝ) ∧
      Tendsto (lseUniformity square4) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (lseUniformity square4) atTop (𝓝 (-(1 / 3 : ℝ))) ∧
      (∀ i : Fin 4, ‖tetra4 i‖ = 1) ∧
      (∑ i : Fin 4, tetra4 i = 0) ∧
      meanPairCos tetra4 = -(1 / 3 : ℝ) ∧
      Tendsto (lseUniformity tetra4) (𝓝[>] 0) (𝓝 (-(1 / 3 : ℝ))) ∧
      Tendsto (lseUniformity tetra4) atTop (𝓝 (-(1 / 3 : ℝ))) ∧
      (∀ τ : ℝ, 0 < τ →
        D36.uniformity square4 τ = 4 * Real.exp (-(1 / τ)) + 8 ∧
        D36.uniformity tetra4 τ = 12 * Real.exp (-(1 / (3 * τ))) ∧
        D36.uniformity tetra4 τ < D36.uniformity square4 τ ∧
        infoNCE tetra4 tetra4 τ < infoNCE square4 square4 τ))

theorem ssl_barlow_jepa_infonce_d41_witness :
    (barlowLoss 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      barlowLoss 1 (Matrix.diagonal ![1, (0 : ℝ)]) = 1 ∧
      vicregVar 1 ![(0 : ℝ), 0] = 1 ∧
      vicregVar 1 ![(1 : ℝ), 1] = 0 ∧
      effectiveRank ![(1 : ℝ), 1] = 2 ∧
      effectiveRank ![(1 : ℝ), 0] = 1 ∧
      (let s : ℝ → ℝ := fun t => 1 / Real.sqrt (1 + 3 * Real.exp (-8 * t))
       s 0 = 1 / 2 ∧
       (∀ t : ℝ, HasDerivAt s (-4 * s t * (s t ^ 2 - 1)) t) ∧
       StrictMonoOn s (Set.Ici 0) ∧
       Tendsto s atTop (𝓝 1))) ∧
    (((Matrix.diagonal ![(1 : ℝ), 1, 0]) * Matrix.diagonal ![9, 4, 1]).trace = 13 ∧
      ((Matrix.diagonal ![(0 : ℝ), 1, 1]) * Matrix.diagonal ![9, 4, 1]).trace = 5 ∧
      let Sigma2 : Matrix (Fin 2) (Fin 2) ℝ := !![5, 3; 3, 5]
      let Peig : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
      let Pcoord : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
      Peigᵀ = Peig ∧ Peig * Peig = Peig ∧ Peig.trace = 1 ∧
      (Peig * Sigma2).trace = 8 ∧ (Pcoord * Sigma2).trace = 5) ∧
    ((let Wt : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k * 4
      (∀ k : ℕ, Wt (k + 1) = (1 / 2 : ℝ) • Wt k + (1 - 1 / 2) • (0 : ℝ)) ∧
      ‖Wt 3 - 0‖ = 1 / 2)) ∧
    (D36.uniformity tetra4 1 < D36.uniformity square4 1 ∧
      infoNCE tetra4 tetra4 1 < infoNCE square4 square4 1 ∧
      meanPairCos square4 = meanPairCos tetra4)

```

### `D42` — D42 (`D-6` | Level-2 Deepening): Exact Infinite-Width ReLU `TV¹` Representer Theorem, Homogeneous ReLU Noether Balance & Positive-Cone Coupled Flow, and Single-Frequency `ℤ_p` Grok
*File*: `TheoryLab/NNSubRiemannian/D42ReLUTV1NoetherAndGrokking.lean` (1165 lines | 4 theorems, 0 lemmas, 14 defs)

```lean
theorem relu_tv1_exact_representer_theorem {N : ℕ} (hN : 2 ≤ N)
    (x y : Fin (N + 1) → ℝ) (hx : ∀ i : Fin N, x i.castSucc < x i.succ) :
    (∀ (m : ℕ) (a w b : Fin m → ℝ) (c d : ℝ),
      (∀ i : Fin (N + 1), reluNet a w b c d (x i) = y i) →
      discreteTV1 x y ≤ ∑ k : Fin m, |a k * w k| ∧
      ∑ k : Fin m, |a k * w k| ≤ (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2) ∧
      (∑ k : Fin m, |a k * w k| = (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2) ↔
        ∀ k : Fin m, |a k| = |w k|)) ∧
    (∃ (a w b : Fin (N - 1) → ℝ) (c d : ℝ),
      (∀ i : Fin (N + 1), reluNet a w b c d (x i) = y i) ∧
      (∀ j : Fin (N - 1), |a j| = |w j|) ∧
      ∑ j : Fin (N - 1), |a j * w j| = discreteTV1 x y ∧
      (1 / 2 : ℝ) * ∑ j : Fin (N - 1), (a j ^ 2 + w j ^ 2) = discreteTV1 x y)

theorem relu_homogeneous_noether_and_positive_cone_flow :
    (∀ z : ℝ, z ≠ 0 → HasDerivAt relu (reluDeriv z) z ∧ z * reluDeriv z = relu z) ∧
    (∀ {m d S : ℕ} (x : Fin S → Fin d → ℝ) (r : ℝ → Fin S → ℝ)
      (a : Fin m → ℝ → ℝ) (W : Fin m → Fin d → ℝ → ℝ) (t₀ t₁ : ℝ),
      t₀ ≤ t₁ →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ (j : Fin m) (s : Fin S), ∑ i : Fin d, W j i t * x s i ≠ 0) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ j : Fin m,
        HasDerivAt (a j) (∑ s : Fin S, r t s * relu (∑ i : Fin d, W j i t * x s i)) t) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ (j : Fin m) (i : Fin d),
        HasDerivAt (W j i) (∑ s : Fin S,
          r t s * a j t * reluDeriv (∑ i' : Fin d, W j i' t * x s i') * x s i) t) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ j : Fin m,
        HasDerivAt (fun τ => a j τ ^ 2 - ∑ i : Fin d, W j i τ ^ 2) 0 t) ∧
      (∀ j : Fin m, a j t₁ ^ 2 - ∑ i : Fin d, W j i t₁ ^ 2 =
        a j t₀ ^ 2 - ∑ i : Fin d, W j i t₀ ^ 2)) ∧
    (∀ {m d : ℕ} (hd : 0 < d) (c : Fin d → ℝ)
      (a : Fin m → ℝ → ℝ) (W : Fin m → Fin d → ℝ → ℝ) (t : ℝ),
      let f : ℝ → Fin d → ℝ := fun τ i => ∑ j : Fin m, a j τ * W j i τ
      let R : Fin d → ℝ := fun i => c i - f t i
      (∀ j : Fin m,
        HasDerivAt (a j) ((∑ i : Fin d, R i * W j i t) / (2 * (d : ℝ))) t) →
      (∀ (j : Fin m) (i : Fin d),
        HasDerivAt (W j i) ((a j t * R i) / (2 * (d : ℝ))) t) →
      (∀ j : Fin m, HasDerivAt (fun τ => a j τ ^ 2 - ∑ i : Fin d, W j i τ ^ 2) 0 t) ∧
      HasDerivAt (fun τ => (1 / 2 : ℝ) * ∑ i : Fin d, (c i - f τ i) ^ 2)
        (-(∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
          a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ))) t ∧
      (-(∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
          a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ)) ≤ 0) ∧
      (((∃ i : Fin d, R i ≠ 0) ∧ (∃ j : Fin m, a j t ≠ 0)) →
        -(∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
          a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ)) < 0))

theorem zp_grokking_fourier_vs_memorizer_norm_crossover (p : ℕ) (hp : 5 ≤ p) :
    (∀ a b c : Fin p,
      fourierGen p a b c =
        Real.cos (2 * Real.pi * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) / (p : ℝ))) ∧
    (0 < 1 - Real.cos (2 * Real.pi / (p : ℝ)) ∧
     ∀ a b c : Fin p,
       (c.val = (a.val + b.val) % p → fourierGen p a b c = 1) ∧
       (c.val ≠ (a.val + b.val) % p →
         fourierGen p a b c ≤ Real.cos (2 * Real.pi / (p : ℝ)) ∧
         1 - Real.cos (2 * Real.pi / (p : ℝ)) ≤
           fourierGen p a b ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩ - fourierGen p a b c)) ∧
    fourierGenNormSq p ≤ 13 * (p : ℝ) ∧
    (∀ (S : Finset (Fin p × Fin p)) (mem : Fin p × Fin p → Fin p → ℝ),
      (∀ z ∉ S, ∀ c : Fin p, mem z c = 0) →
      (∀ z ∈ S, 1 ≤ mem z ⟨(z.1.val + z.2.val) % p, Nat.mod_lt _ (by omega)⟩) →
      (S.card : ℝ) ≤ ∑ z : Fin p × Fin p, ∑ c : Fin p, (mem z c) ^ 2 ∧
      (∀ z ∉ S, ∀ c : Fin p, mem z c = mem z ⟨(z.1.val + z.2.val) % p, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ α : ℝ, 0 < α → α * (p : ℝ) ^ 2 ≤ (S.card : ℝ) → 13 / α < (p : ℝ) →
        fourierGenNormSq p < ∑ z : Fin p × Fin p, ∑ c : Fin p, (mem z c) ^ 2))

theorem relu_tv1_noether_grokking_d42_witness :
    let x : Fin 4 → ℝ := ![0, 1, 2, 3]
    let y : Fin 4 → ℝ := ![0, 1, 0, 3]
    let cP : Fin 2 → ℝ := ![2, 1]
    let aP : Fin 2 → ℝ → ℝ := ![fun τ => 1 + τ / 4, fun _ => 1]
    let WP : Fin 2 → Fin 2 → ℝ → ℝ :=
      ![![fun τ => 1 + τ / 4, fun _ => 0], ![fun τ => τ / 4, fun _ => 1]]
    (discreteTV1 x y = 6 ∧
     (∀ (m : ℕ) (a w b : Fin m → ℝ) (c d : ℝ),
       (∀ i : Fin 4, reluNet a w b c d (x i) = y i) →
       (6 : ℝ) ≤ (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2)) ∧
     (∃ (a w b : Fin 2 → ℝ) (c d : ℝ),
       (∀ i : Fin 4, reluNet a w b c d (x i) = y i) ∧
       (1 / 2 : ℝ) * ∑ j : Fin 2, (a j ^ 2 + w j ^ 2) = 6)) ∧
    ((∀ j : Fin 2, HasDerivAt (fun τ => aP j τ ^ 2 - ∑ i : Fin 2, WP j i τ ^ 2) 0 0) ∧
     HasDerivAt (fun τ => (1 / 2 : ℝ) * ∑ i : Fin 2, (cP i - ∑ j : Fin 2, aP j τ * WP j i τ) ^ 2)
       (-3 / 4 : ℝ) 0) ∧
    (fourierGen 5 ⟨2, by norm_num⟩ ⟨4, by norm_num⟩ ⟨1, by norm_num⟩ = 1 ∧
     fourierGen 5 ⟨2, by norm_num⟩ ⟨4, by norm_num⟩ ⟨3, by norm_num⟩ ≤ Real.cos (2 * Real.pi / 5) ∧
     Real.cos (2 * Real.pi / 5) < 1) ∧
    (∀ (S : Finset (Fin 29 × Fin 29)) (mem : Fin 29 × Fin 29 → Fin 29 → ℝ),
      (∀ z ∉ S, ∀ c : Fin 29, mem z c = 0) →
      (∀ z ∈ S, 1 ≤ mem z ⟨(z.1.val + z.2.val) % 29, Nat.mod_lt _ (by norm_num)⟩) →
      421 ≤ S.card →
      fourierGenNormSq 29 < ∑ z : Fin 29 × Fin 29, ∑ c : Fin 29, (mem z c) ^ 2)

```

### `D43` — D43 (`D-7` | Level-2 Deepening toward `✅ SOLID`): Nonlinear Logistic Spurious-Shortcut — Equilibrium & Dynamics, Multi-Class Temperature-Scaling Calibration Optimality, and — Conti
*File*: `TheoryLab/NNSubRiemannian/D43SpuriousDynamicsTempScalingAndRadonNikodym.lean` (1244 lines | 4 theorems, 0 lemmas, 19 defs)

```lean
theorem spurious_logistic_shortcut_phase_and_dro {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    0 < bAsym p ∧ bInit p = 2 * bAsym p ∧ bStar p 0 = bInit p ∧
    (∀ a : ℝ, bAsym p < bStar p a) ∧
    StrictAnti (bStar p) ∧
    (∀ a : ℝ, 0 ≤ a → bAsym p < bStar p a ∧ bStar p a ≤ bInit p) ∧
    Tendsto (bStar p) atTop (𝓝 (bAsym p)) ∧
    (∀ a b : ℝ, b ≠ bStar p a → spurLogLoss p a (bStar p a) < spurLogLoss p a b) ∧
    (HasDerivAt (fun x => spurLogLoss p x 0) (-(1 / 2)) 0 ∧
     HasDerivAt (fun y => spurLogLoss p 0 y) (-(p - 1 / 2)) 0 ∧
     (∀ a b : ℝ, (deriv (fun x => spurLogLoss p x b) a) < 0) ∧
     (∀ a b : ℝ, 0 ≤ a → b ≤ bAsym p → deriv (fun y => spurLogLoss p a y) b < 0) ∧
     (∀ a b : ℝ, 0 < a → bInit p ≤ b → 0 < deriv (fun y => spurLogLoss p a y) b)) ∧
    (0 < aFlip p ∧ bStar p (aFlip p) = aFlip p ∧
     (∀ a : ℝ, a < aFlip p → a - bStar p a < 0) ∧
     (∀ a : ℝ, aFlip p < a → 0 < a - bStar p a)) ∧
    (∀ a b : ℝ, droLogLoss a 0 = logLoss a ∧ (b ≠ 0 → droLogLoss a 0 < droLogLoss a b))

theorem temperature_scaling_multiclass_calibration {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (z y : Fin N → Fin K → ℝ) (hy_sum : ∀ i, ∑ k : Fin K, y i k = 1) :
    (∀ β : ℝ, tempNLL β z y =
      (∑ i : Fin N, -∑ k : Fin K, y i k * Real.log (tempSoftmax β (z i) k)) / (N : ℝ)) ∧
    tempNLL 0 z y = Real.log (K : ℝ) ∧
    (∀ (β : ℝ) (c : Fin N → ℝ),
      tempNLL β (fun i k => z i k + c i) y = tempNLL β z y) ∧
    (∀ (β : ℝ), 0 < β → ∀ (i : Fin N) (k₁ k₂ : Fin K),
      tempSoftmax β (z i) k₁ > tempSoftmax β (z i) k₂ ↔ z i k₁ > z i k₂) ∧
    (∀ β : ℝ, HasDerivAt (fun t => tempNLL t z y) (tempNLLGrad β z y) β) ∧
    (∀ β : ℝ, HasDerivAt (fun t => tempNLLGrad t z y) (tempNLLHess β z) β) ∧
    (∀ β : ℝ, 0 ≤ tempNLLHess β z ∧
      (0 < tempNLLHess β z ↔ ∃ i : Fin N, ∃ k₁ k₂ : Fin K, z i k₁ ≠ z i k₂)) ∧
    ((∃ i : Fin N, ∃ k₁ k₂ : Fin K, z i k₁ ≠ z i k₂) →
      StrictMono (fun β => tempNLLGrad β z y) ∧
      (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 →
        ∀ β : ℝ, β ≠ βStar → tempNLL βStar z y < tempNLL β z y) ∧
      (0 < tempNLLGrad 1 z y →
        (∀ β : ℝ, 1 < β → tempNLL 1 z y < tempNLL β z y) ∧
        (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 → βStar < 1)) ∧
      (tempNLLGrad 1 z y < 0 →
        (∀ β : ℝ, β < 1 → tempNLL 1 z y < tempNLL β z y) ∧
        (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 → 1 < βStar))) ∧
    ((∑ i : Fin N, (∑ k : Fin K, z i k) / (K : ℝ)) / (N : ℝ) <
        (∑ i : Fin N, pMeanK (y i) (z i)) / (N : ℝ) →
      (∑ i : Fin N, pMeanK (y i) (z i)) / (N : ℝ) <
        (∑ i : Fin N, Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (z i)) / (N : ℝ) →
      ∃ βStar : ℝ, 0 < βStar ∧ tempNLLGrad βStar z y = 0 ∧
        ∀ β : ℝ, β ≠ βStar → tempNLL βStar z y < tempNLL β z y)

theorem covariate_shift_radon_nikodym_and_ess {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) :
    let w := iwDensity ν μ
    (∀ ℓ : α → ℝ, (Integrable (fun x => w x * ℓ x) μ ↔ Integrable ℓ ν) ∧
      ∫ x, w x * ℓ x ∂μ = ∫ x, ℓ x ∂ν) ∧
    (Integrable w μ ∧ ∫ x, w x ∂μ = 1) ∧
    (Integrable (fun x => w x ^ 2) μ →
      0 ≤ chiSqDiv ν μ ∧
      chiSqDiv ν μ = (∫ x, w x ^ 2 ∂μ) - 1 ∧
      (chiSqDiv ν μ = 0 ↔ ν = μ) ∧
      ∫ x, |w x - 1| ∂μ ≤ Real.sqrt (chiSqDiv ν μ) ∧
      (∀ (ℓ : α → ℝ) (M : ℝ), 0 ≤ M → AEStronglyMeasurable ℓ μ →
        (∀ᵐ x ∂μ, |ℓ x| ≤ M) →
        |∫ x, ℓ x ∂ν - ∫ x, ℓ x ∂μ| ≤ M * Real.sqrt (chiSqDiv ν μ)) ∧
      (∀ (ℓ : α → ℝ) (M : ℝ) (n : ℝ), 0 ≤ M → 0 < n →
        AEStronglyMeasurable ℓ μ → (∀ᵐ x ∂μ, |ℓ x| ≤ M) →
        (∫ x, (w x * ℓ x) ^ 2 ∂μ) / n ≤ M ^ 2 / contESS n (chiSqDiv ν μ))) ∧
    (∀ B : ℝ, (∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal B) →
      1 ≤ B ∧
      (∀ ℓ : α → ℝ, Integrable ℓ μ → (∀ᵐ x ∂μ, 0 ≤ ℓ x) → ∫ x, ℓ x ∂ν ≤ B * ∫ x, ℓ x ∂μ) ∧
      Integrable (fun x => w x ^ 2) μ ∧
      chiSqDiv ν μ ≤ B - 1 ∧
      (∀ n : ℝ, 0 < n → n / B ≤ contESS n (chiSqDiv ν μ) ∧ contESS n (chiSqDiv ν μ) ≤ n)) ∧
    (∀ (C M : ℝ) (ℓ : α → ℝ), 0 < C → 0 ≤ M →
      AEStronglyMeasurable ℓ μ → (∀ᵐ x ∂μ, |ℓ x| ≤ M) →
      let wC := fun x => min (w x) C
      ∫ x, (wC x) ^ 2 ∂μ ≤ C ∧
      |∫ x, wC x * ℓ x ∂μ - ∫ x, ℓ x ∂ν| ≤ M * ∫ x, (w x - wC x) ∂μ)

theorem shift_calibration_d43_witness :
    bStar (3 / 4) 0 = Real.log 3 ∧
    bAsym (3 / 4) = (1 / 2) * Real.log 3 ∧
    aFlip (3 / 4) = (1 / 2) * Real.log 5 ∧
    bStar (3 / 4) ((1 / 2) * Real.log 5) = (1 / 2) * Real.log 5 ∧
    (1 / 2) * Real.log 3 < bStar (3 / 4) 1 ∧
    droLogLoss 1 0 < droLogLoss 1 (bStar (3 / 4) 1) ∧
    (let z : Fin 1 → Fin 3 → ℝ := ![![2, 0, 0]]
     let y : Fin 1 → Fin 3 → ℝ := ![![3 / 4, 1 / 8, 1 / 8]]
     let βStar : ℝ := (1 / 2) * Real.log 6
     0 < βStar ∧ βStar < 1 ∧ 0 < tempNLLGrad 1 z y ∧
     tempNLLGrad βStar z y = 0 ∧ tempNLL βStar z y < tempNLL 1 z y) ∧
    (let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true
     let ν : Measure Bool := μ.withDensity (fun b => if b then ENNReal.ofReal (1 / 2) else ENNReal.ofReal (3 / 2))
     chiSqDiv ν μ = 1 / 4 ∧ contESS 100 (chiSqDiv ν μ) = 80)

```

### `D44` — D44 (`D-10` | New Level-2 Frontier: Deep Signal Propagation, Edge of Chaos & Dynamical Isometry): — Edge-of-Chaos Variance & Two-Sided `Θ(1/ℓ²)` ReLU Correlation Collapse, — Dynami
*File*: `TheoryLab/NNSubRiemannian/D44EdgeOfChaosIsometryAndLyapunov.lean` (918 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem edge_of_chaos_variance_and_relu_correlation :
    (∀ (sw2 sb2 q0 : ℝ), 0 ≤ sw2 → 0 ≤ sb2 → 0 ≤ q0 →
      let q := fun ℓ : ℕ => (reluVarStep sw2 sb2)^[ℓ] q0
      (sw2 < 2 →
        let qStar := sb2 / (1 - sw2 / 2)
        reluVarStep sw2 sb2 qStar = qStar ∧
        (∀ ℓ : ℕ, q ℓ - qStar = (sw2 / 2) ^ ℓ * (q0 - qStar)) ∧
        Tendsto q atTop (𝓝 qStar)) ∧
      (sw2 = 2 →
        (∀ ℓ : ℕ, q ℓ = q0 + (ℓ : ℝ) * sb2) ∧
        (sb2 = 0 → ∀ ℓ : ℕ, q ℓ = q0)) ∧
      (2 < sw2 → ∀ ℓ : ℕ, (sw2 / 2) ^ ℓ * q0 ≤ q ℓ)) ∧
    (∀ (V : ℝ → ℝ) (sw2 M2 : ℝ),
      0 ≤ sw2 → 0 < M2 → ContinuousOn V (Set.Ici 0) → V 0 = 0 →
      (∀ q : ℝ, 0 ≤ q → 0 ≤ V q ∧ V q ≤ q ∧ V q ≤ M2) →
      (sw2 < 1 → ∀ (q0 : ℝ), 0 ≤ q0 → ∀ ℓ : ℕ,
        (fun q => sw2 * V q)^[ℓ] q0 ≤ sw2 ^ ℓ * q0) ∧
      (1 < sw2 → ∀ δ : ℝ, 0 < δ → δ / sw2 < V δ →
        ∃ qStar ∈ Set.Icc δ (sw2 * M2), sw2 * V qStar = qStar)) ∧
    (gReLU 0 = 1 ∧ gReLU (Real.pi / 2) = 1 / Real.pi ∧ gReLU Real.pi = 0 ∧
     (∀ θ : ℝ, HasDerivAt gReLU (-(Real.pi - θ) * Real.sin θ / Real.pi) θ) ∧
     (∀ θ : ℝ, 0 < θ → θ < Real.pi → Real.cos θ < gReLU θ ∧ gReLU θ < 1)) ∧
    ((∀ (r c0 : ℝ), 0 ≤ r → r ≤ 1 → ∀ ℓ : ℕ,
        1 - (fun c => (1 - r) * c + r)^[ℓ] c0 = (1 - r) ^ ℓ * (1 - c0)) ∧
     (∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
        let ε := 1 - Real.cos θ
        let ε' := 1 - gReLU θ
        ε - 2 * ε ^ ((3 : ℝ) / 2) ≤ ε' ∧ ε' ≤ ε - (1 / 5) * ε ^ ((3 : ℝ) / 2)) ∧
     (∀ (ε : ℕ → ℝ), (∀ k, 0 < ε k ∧ ε k ≤ 1 / 16) →
        (∀ k, ε k - 2 * (ε k) ^ ((3 : ℝ) / 2) ≤ ε (k + 1) ∧
              ε (k + 1) ≤ ε k - (1 / 5) * (ε k) ^ ((3 : ℝ) / 2)) →
        ∀ ℓ : ℕ,
          1 / (1 / Real.sqrt (ε 0) + 2 * (ℓ : ℝ)) ^ 2 ≤ ε ℓ ∧
          ε ℓ ≤ 1 / (1 / Real.sqrt (ε 0) + (1 / 10) * (ℓ : ℝ)) ^ 2))

theorem dynamical_isometry_orthogonal_vs_product :
    (∀ (d : ℕ) (Ws : List (Matrix (Fin d) (Fin d) ℝ)),
      (∀ W ∈ Ws, W.transpose * W = 1) →
      let J := matProd Ws
      J.transpose * J = 1 ∧
      ∀ v : Fin d → ℝ, ∑ i : Fin d, (J.mulVec v i) ^ 2 = ∑ i : Fin d, (v i) ^ 2) ∧
    (∀ (L : ℕ) (a : ℝ), 0 ≤ a →
      let J := Matrix.diagonal ![(Real.exp a) ^ L, (Real.exp (-a)) ^ L]
      J.mulVec ![1, 0] = ![Real.exp ((L : ℝ) * a), 0] ∧
      J.mulVec ![0, 1] = ![0, Real.exp (-(L : ℝ) * a)] ∧
      Real.exp ((L : ℝ) * a) / Real.exp (-(L : ℝ) * a) = Real.exp (2 * (L : ℝ) * a)) ∧
    (∀ (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (B : ℕ → E →L[ℝ] E) (α : ℕ → ℝ) (R : ℝ) (L : ℕ) (v : E),
      0 ≤ R → (∀ k < L, ‖B k‖ ≤ R) → (∀ k < L, 0 ≤ α k ∧ α k * R ≤ 1) →
      let J := (List.range L).foldl (fun T k => (ContinuousLinearMap.id ℝ E + α k • B k).comp T)
        (ContinuousLinearMap.id ℝ E)
      (∏ k ∈ Finset.range L, (1 - α k * R)) * ‖v‖ ≤ ‖J v‖ ∧
      ‖J v‖ ≤ (∏ k ∈ Finset.range L, (1 + α k * R)) * ‖v‖) ∧
    (∀ (c R : ℝ) (L : ℕ), 0 ≤ c → 0 ≤ R → 1 ≤ L →
      (1 + c * R / Real.sqrt (L : ℝ)) ^ L ≤ Real.exp (c * R * Real.sqrt (L : ℝ)) ∧
      (1 + c * R / (L : ℝ)) ^ L ≤ Real.exp (c * R) ∧
      (2 * c * R ≤ (L : ℝ) → Real.exp (-2 * c * R) ≤ (1 - c * R / (L : ℝ)) ^ L))

theorem chaotic_maps_logistic_tent_and_lyapunov :
    (∀ (r x0 : ℝ), 0 < r → r ≤ 1 → 0 ≤ x0 → x0 ≤ 1 →
      (∀ n : ℕ, 0 ≤ (logistic r)^[n] x0 ∧ (logistic r)^[n] x0 ≤ x0 / (1 + (n : ℝ) * x0)) ∧
      Tendsto (fun n : ℕ => (logistic r)^[n] x0) atTop (𝓝 0)) ∧
    (∀ r : ℝ, 1 < r →
      let xStar := (r - 1) / r
      0 < xStar ∧ xStar < 1 ∧
      logistic r xStar = xStar ∧
      HasDerivAt (logistic r) (2 - r) xStar ∧
      (|2 - r| < 1 ↔ r < 3) ∧
      (r = 3 → deriv (logistic r) xStar = -1) ∧
      (3 < r → 1 < |deriv (logistic r) xStar|)) ∧
    ((∀ (θ : ℝ) (n : ℕ),
        (logistic 4)^[n] (Real.sin (Real.pi * θ) ^ 2) = Real.sin ((2 : ℝ) ^ n * Real.pi * θ) ^ 2) ∧
     (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        logistic 4 (Real.sin (Real.pi * x / 2) ^ 2) = Real.sin (Real.pi * tent x / 2) ^ 2)) ∧
    ((∀ (f f' : ℝ → ℝ) (n : ℕ) (x0 : ℝ), 0 < n →
        (∀ x : ℝ, HasDerivAt f (f' x) x) →
        (∀ k < n, f' (f^[k] x0) ≠ 0) →
        HasDerivAt (f^[n]) (∏ k ∈ Finset.range n, f' (f^[k] x0)) x0 ∧
        Real.log |deriv (f^[n]) x0| / (n : ℝ) =
          (∑ k ∈ Finset.range n, Real.log |f' (f^[k] x0)|) / (n : ℝ)) ∧
     (∀ x : ℝ, x ≠ 1 / 2 →
        HasDerivAt tent (if x < 1 / 2 then 2 else -2) x ∧
        Real.log |deriv tent x| = Real.log 2 ∧ 0 < Real.log 2))

theorem chaos_isometry_d44_witness :
    ((reluVarStep 1 0)^[4] 1 = 1 / 16 ∧
     (reluVarStep 2 0)^[4] 1 = 1 ∧
     (reluVarStep 4 0)^[4] 1 = 16 ∧
     (reluVarStep 2 (1 / 2))^[4] 1 = 3) ∧
    (0 < gReLU (Real.pi / 2) ∧ gReLU (Real.pi / 2) = 1 / Real.pi ∧ gReLU (Real.pi / 2) < 1) ∧
    ((let R : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]
      let J := matProd [R, R, R]
      ∑ i : Fin 2, (J.mulVec ![3, 4] i) ^ 2 = 25) ∧
     (let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 ^ 3, (2⁻¹ : ℝ) ^ 3]
      D.mulVec ![1, 0] 0 / D.mulVec ![0, 1] 1 = 64)) ∧
    (deriv (logistic 2) (1 / 2) = 0 ∧
     deriv (logistic 3) (2 / 3) = -1 ∧
     (logistic 4)^[2] (Real.sin (Real.pi / 8) ^ 2) = 1)

```

### `D45` — D45 (`D-11` | New Level-2 Frontier: Reversible Markov Mixing, Cheeger's Inequality & Cutoff Phenomena): — Dirichlet-Form Spectral Gap, Full Co-Area Cheeger `Φ²/2 ≤ γ ≤ 2Φ`, Couplin
*File*: `TheoryLab/NNSubRiemannian/D45MarkovMixingCheegerAndCutoff.lean` (1751 lines | 4 theorems, 0 lemmas, 16 defs)

```lean
theorem reversible_dirichlet_and_l2_mixing :
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ)
      (_hπnn : ∀ x, 0 ≤ π x) (_hPnn : ∀ x y, 0 ≤ P x y)
      (_hrow : ∀ x, ∑ y : S, P x y = 1) (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (f g : S → ℝ),
      piInner π (markovApply P f) g = piInner π f (markovApply P g) ∧
      dirichlet P π f = piInner π f f - piInner π f (markovApply P f) ∧
      0 ≤ dirichlet P π f ∧ dirichlet P π f ≤ 2 * piInner π f f ∧
      piInner π (markovApply P f) (markovApply P f) ≤ piInner π f f) ∧
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ) (γ : ℝ)
      (_hπpos : ∀ x, 0 < π x) (_hπsum : ∑ x : S, π x = 1)
      (_hPnn : ∀ x y, 0 ≤ P x y) (_hrow : ∀ x, ∑ y : S, P x y = 1)
      (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (_hγ0 : 0 ≤ γ) (_hγ2 : γ ≤ 2)
      (_hgap : ∀ f : S → ℝ, γ * piVar π f ≤ dirichlet P π f)
      (μ₀ : S → ℝ) (_hμnn : ∀ x, 0 ≤ μ₀ x) (_hμsum : ∑ x : S, μ₀ x = 1) (t : ℕ),
      let μt := (markovPush (lazyKernel P))^[t] μ₀
      chiSq μt π ≤ (1 - γ / 2) ^ t * chiSq μ₀ π ∧
      chiSq μt π ≤ Real.exp (-γ * (t : ℝ) / 2) * chiSq μ₀ π ∧
      2 * tvDist μt π ≤ Real.sqrt (chiSq μt π)) ∧
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (lam M : ℝ) (x₀ : S)
      (_hπnn : ∀ x, 0 ≤ π x) (_hπsum : ∑ x : S, π x = 1)
      (_hPnn : ∀ x y, 0 ≤ P x y) (_hrow : ∀ x, ∑ y : S, P x y = 1)
      (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (_hlam0 : 0 ≤ lam) (_hM : 0 < M)
      (_hmean : piMean π f = 0) (_hf_bdd : ∀ x, |f x| ≤ M) (_hf_att : |f x₀| = M)
      (_heig : ∀ x, markovApply P f x = lam * f x) (t : ℕ),
      let δ₀ : S → ℝ := fun x => if x = x₀ then 1 else 0
      lam ^ t / 2 ≤ tvDist ((markovPush P)^[t] δ₀) π)

theorem cheeger_inequality_full :
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ) (Φ γ : ℝ)
      (_hπpos : ∀ x, 0 < π x) (_hπsum : ∑ x : S, π x = 1)
      (_hPnn : ∀ x y, 0 ≤ P x y) (_hrow : ∀ x, ∑ y : S, P x y = 1)
      (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (_hΦnn : 0 ≤ Φ)
      (_hcheeg : ∀ A : Finset S, 0 < setMass π A → setMass π A ≤ 1 / 2 →
        Φ * setMass π A ≤ cutFlow P π A)
      (_hgap_le : ∀ f : S → ℝ, γ * piVar π f ≤ dirichlet P π f)
      (_hgap_att : ∃ A : Finset S, 0 < setMass π A ∧ setMass π A ≤ 1 / 2),
      (∀ A : Finset S, 0 < setMass π A → setMass π A ≤ 1 / 2 →
        γ ≤ 2 * (cutFlow P π A / setMass π A)) ∧
      (∀ f : S → ℝ, (Φ ^ 2 / 2) * piVar π f ≤ dirichlet P π f)) ∧
    (∀ {S : Type u} [Fintype S] (μ ν : S → ℝ) (Γ : S → S → ℝ),
      (∀ x y, 0 ≤ Γ x y) →
      (∀ x, ∑ y : S, Γ x y = μ x) →
      (∀ y, ∑ x : S, Γ x y = ν y) →
      tvDist μ ν ≤ ∑ x : S, ∑ y : S, if x ≠ y then Γ x y else 0)

theorem hypercube_walsh_mixing_and_cutoff :
    (∀ (d : ℕ) (_hd : 1 ≤ d),
      (∀ x y : Fin d → Bool, 0 ≤ cubeLazyKernel d x y) ∧
      (∀ x y : Fin d → Bool, cubeLazyKernel d x y = cubeLazyKernel d y x) ∧
      (∀ x : Fin d → Bool, ∑ y : Fin d → Bool, cubeLazyKernel d x y = 1) ∧
      (∀ S x : Fin d → Bool,
        markovApply (cubeLazyKernel d) (walshSign S) x =
          (1 - (hammingWeight S : ℝ) / (d : ℝ)) * walshSign S x)) ∧
    (∀ (d t : ℕ) (_hd : 1 ≤ d),
      let unif : (Fin d → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ d
      (∀ x : Fin d → Bool, cubeDist d t x = (markovPush (cubeLazyKernel d))^[t]
          (fun y => if y = (fun _ => false) then 1 else 0) x) ∧
      chiSq (cubeDist d t) unif =
        ∑ k ∈ Finset.range d, (Nat.choose d (k + 1) : ℝ) *
          (1 - ((k + 1 : ℕ) : ℝ) / (d : ℝ)) ^ (2 * t)) ∧
    (∀ (d t : ℕ) (c : ℝ) (_hd : 1 ≤ d) (_hc : 0 < c),
      (d : ℝ) * (Real.log d + c) / 2 ≤ (t : ℝ) →
      let unif : (Fin d → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ d
      chiSq (cubeDist d t) unif ≤ Real.exp (Real.exp (-c)) - 1 ∧
      2 * tvDist (cubeDist d t) unif ≤ Real.sqrt (Real.exp (Real.exp (-c)) - 1)) ∧
    (∀ (d t : ℕ) (c : ℝ) (_hd : 2 ≤ d) (_hc : 0 < c),
      (t : ℝ) ≤ ((d : ℝ) - 1) * (Real.log d - c) / 2 →
      let unif : (Fin d → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ d
      1 - 8 * Real.exp (-c) ≤ tvDist (cubeDist d t) unif)

theorem markov_cheeger_cutoff_d45_witness :
    (let π : Fin 2 → ℝ := fun _ => 1 / 2
     let P : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3 / 4 else 1 / 4
     (∀ f : Fin 2 → ℝ, (1 / 2 : ℝ) * piVar π f = dirichlet P π f) ∧
     cutFlow P π {0} / setMass π {0} = 1 / 4 ∧
     (1 / 4 : ℝ) ^ 2 / 2 ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 2 * (1 / 4)) ∧
    (let π : Fin 2 → ℝ := fun _ => 1 / 2
     let P : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 99 / 100 else 1 / 100
     (∀ f : Fin 2 → ℝ, (1 / 50 : ℝ) * piVar π f = dirichlet P π f) ∧
     (1 / 100 : ℝ) ^ 2 / 2 ≤ 1 / 50) ∧
    (chiSq (cubeDist 2 4) (fun _ => 1 / 4) = 1 / 128) ∧
    (∀ x : Fin 2 → Bool,
      markovApply (cubeLazyKernel 2) (walshSign (fun _ => false)) x = walshSign (fun _ => false) x ∧
      markovApply (cubeLazyKernel 2) (walshSign ![true, false]) x = (1 / 2) * walshSign ![true, false] x ∧
      markovApply (cubeLazyKernel 2) (walshSign (fun _ => true)) x = 0)

```

### `D46` — D46 (`D-12` | NEW Level-2 Frontier: Statistical-Physics Phase Transitions, Curie–Weiss Mean-Field Ising, Landau Critical Exponents & Glauber Critical Slowing Down)
*File*: `TheoryLab/NNSubRiemannian/D46CurieWeissIsingLandauAndCriticalSlowing.lean` (1359 lines | 4 theorems, 19 lemmas, 5 defs)

```lean
theorem curie_weiss_free_energy_and_self_consistency {β J h : ℝ} (hβ : 0 < β) :
    (∀ m ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (curieWeissFreeEnergy β J h) (-J * m - h + β⁻¹ * cwArtanh m) m ∧
      HasDerivAt (fun x => -J * x - h + β⁻¹ * cwArtanh x) (-J + β⁻¹ / (1 - m ^ 2)) m ∧
      (-J * m - h + β⁻¹ * cwArtanh m = 0 ↔ m = cwTanh (β * (J * m + h)))) ∧
    (∀ {N : ℕ}, 0 < N →
      ∀ fMin : ℝ,
      (∀ k ∈ Finset.range (N + 1),
        fMin ≤ curieWeissFreeEnergy β J h ((2 * (k : ℝ) - (N : ℝ)) / (N : ℝ))) →
      curieWeissZ N β J h ≤ ((N + 1 : ℕ) : ℝ) * Real.exp (-β * (N : ℝ) * fMin)) ∧
    (∀ {N : ℕ}, 0 < N →
      ∀ k ∈ Finset.range (N + 1),
        ((N + 1 : ℕ) : ℝ)⁻¹ *
          Real.exp (-β * (N : ℝ) * curieWeissFreeEnergy β J h ((2 * (k : ℝ) - (N : ℝ)) / (N : ℝ))) ≤
        curieWeissZ N β J h)

theorem curie_weiss_phase_transition_and_landau_exponents {β J : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) :
    (β * J ≤ 1 →
      (∀ m ∈ Set.Ioo (-1 : ℝ) 1, m ≠ 0 →
        curieWeissFreeEnergy β J 0 0 < curieWeissFreeEnergy β J 0 m) ∧
      (∀ m : ℝ, m = cwTanh (β * J * m) → m = 0)) ∧
    (1 < β * J →
      ∃ m_star ∈ Set.Ioo (0 : ℝ) 1,
        m_star = cwTanh (β * J * m_star) ∧
        (∀ m ∈ Set.Ioo (0 : ℝ) 1, m = cwTanh (β * J * m) → m = m_star) ∧
        (∀ m ∈ Set.Ioo (-1 : ℝ) 1, curieWeissFreeEnergy β J 0 m_star ≤ curieWeissFreeEnergy β J 0 m) ∧
        curieWeissFreeEnergy β J 0 (-m_star) = curieWeissFreeEnergy β J 0 m_star ∧
        curieWeissFreeEnergy β J 0 m_star < curieWeissFreeEnergy β J 0 0 ∧
        m_star ^ 2 ≤ 3 * (β * J - 1) ∧
        (β * J - 1 ≤ 1 / 4 →
          3 * (β * J - 1) / (1 + 36 * (β * J - 1) / 5) ≤ m_star ^ 2)) ∧
    (β * J = 1 →
      let f' : ℝ → ℝ := fun m => -J * m + β⁻¹ * cwArtanh m
      let f'' : ℝ → ℝ := fun m => -J + β⁻¹ / (1 - m ^ 2)
      let f''' : ℝ → ℝ := fun m => 2 * β⁻¹ * m / (1 - m ^ 2) ^ 2
      (f' 0 = 0 ∧ f'' 0 = 0 ∧ f''' 0 = 0 ∧
        HasDerivAt f''' (2 * β⁻¹) 0) ∧
      (∀ m ∈ Set.Ico (0 : ℝ) 1,
        (β⁻¹ / 3) * m ^ 3 ≤ β⁻¹ * cwArtanh m - J * m ∧
        β⁻¹ * cwArtanh m - J * m ≤ (β⁻¹ / 3) * m ^ 3 + β⁻¹ * m ^ 5 / (5 * (1 - m ^ 2)))) ∧
    (β * J < 1 →
      ∀ (mFn : ℝ → ℝ) (χ : ℝ),
        mFn 0 = 0 → HasDerivAt mFn χ 0 →
        (∀ᶠ h in nhds (0 : ℝ), mFn h = cwTanh (β * (J * mFn h + h))) →
        χ = β / (1 - β * J) ∧ χ = 1 / (β⁻¹ - J)) ∧
    (1 < β * J →
      let m_sp : ℝ := Real.sqrt (1 - (β * J)⁻¹)
      let h_sp : ℝ := J * m_sp - β⁻¹ * cwArtanh m_sp
      m_sp ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < h_sp ∧
      (∀ h : ℝ, |h| < h_sp →
        ∃ m_neg ∈ Set.Ioo (-1 : ℝ) (-m_sp), ∃ m_pos ∈ Set.Ioo m_sp 1,
          (-J * m_neg - h + β⁻¹ * cwArtanh m_neg = 0 ∧
            0 < -J + β⁻¹ / (1 - m_neg ^ 2)) ∧
          (-J * m_pos - h + β⁻¹ * cwArtanh m_pos = 0 ∧
            0 < -J + β⁻¹ / (1 - m_pos ^ 2))) ∧
      (∀ h : ℝ, h_sp < |h| →
        ∀ m₁ ∈ Set.Ioo (-1 : ℝ) 1, ∀ m₂ ∈ Set.Ioo (-1 : ℝ) 1,
          -J * m₁ - h + β⁻¹ * cwArtanh m₁ = 0 →
          -J * m₂ - h + β⁻¹ * cwArtanh m₂ = 0 → m₁ = m₂))

theorem glauber_critical_slowing_down_trichotomy :
    (∀ {κ : ℝ}, 0 ≤ κ → κ < 1 → ∀ (m : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt m (-m t + cwTanh (κ * m t)) t) →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ m t) →
      ∀ t : ℝ, 0 ≤ t → m t ≤ m 0 * Real.exp (-(1 - κ) * t)) ∧
    (∀ (m : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt m (-m t + cwTanh (m t)) t) →
      (∀ t : ℝ, 0 ≤ t → 0 < m t ∧ m t ≤ 1) →
      ∀ t : ℝ, 0 ≤ t →
        1 / Real.sqrt ((m 0)⁻¹ ^ 2 + (2 / 3) * t) ≤ m t ∧
        m t ≤ 1 / Real.sqrt ((m 0)⁻¹ ^ 2 + (2 / 7) * t)) ∧
    (∀ {κ m_star : ℝ}, 1 < κ → m_star ∈ Set.Ioo (0 : ℝ) 1 → m_star = cwTanh (κ * m_star) →
      (κ * (1 - m_star ^ 2) - 1 < 0) ∧
      (∀ (m : ℝ → ℝ) (t : ℝ), 0 ≤ t →
        (∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt m (-m s + cwTanh (κ * m s)) s) →
        (∀ s ∈ Set.Icc (0 : ℝ) t, 0 < m s ∧ m s ≤ m_star / 2) →
        let c : ℝ := cwTanh (κ * (m_star / 2)) / (m_star / 2) - 1
        0 < c ∧ m 0 * Real.exp (c * t) ≤ m t))

theorem curie_weiss_d46_witness :
    (HasDerivAt (fun m : ℝ => 2 * (1 : ℝ)⁻¹ * m / (1 - m ^ 2) ^ 2) 2 0 ∧
      (1 / 24 : ℝ) ≤ (1 : ℝ)⁻¹ * cwArtanh (1 / 2) - 1 * (1 / 2) ∧
      (1 : ℝ)⁻¹ * cwArtanh (1 / 2) - 1 * (1 / 2) ≤ 1 / 24 + 1 / 120) ∧
    (0 < (1 : ℝ) * Real.sqrt (1 - ((2 : ℝ) * 1)⁻¹) -
      (2 : ℝ)⁻¹ * cwArtanh (Real.sqrt (1 - ((2 : ℝ) * 1)⁻¹)) ∧
      ∃ m_star ∈ Set.Ioo (0 : ℝ) 1,
        m_star = cwTanh (2 * m_star) ∧
        curieWeissFreeEnergy 2 1 0 m_star < curieWeissFreeEnergy 2 1 0 0) ∧
    (Real.exp (-(1 / 2 : ℝ) * 20) < 1 / 1000 ∧
      (1 / 4 : ℝ) < 1 / Real.sqrt ((1 : ℝ)⁻¹ ^ 2 + (2 / 3) * 20)) ∧
    (curieWeissZ 2 1 1 0 = 2 + 2 * Real.exp 1 ∧
      (3 : ℝ)⁻¹ * Real.exp (-2 * curieWeissFreeEnergy 1 1 0 0) ≤ curieWeissZ 2 1 1 0)

```

### `D47` — D47 (`D-13` | NEW Level-2 Frontier: Contraction Theory, Planar Non-Oscillation & Kuramoto Synchronization)
*File*: `TheoryLab/NNSubRiemannian/D47ContractionKuramotoAndAdler.lean` (997 lines | 4 theorems, 2 lemmas, 5 defs)

```lean
theorem contraction_entrainment_and_bendixson :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (F : ℝ → E → E) (c : ℝ) (x y : ℝ → E),
      (∀ t : ℝ, 0 ≤ t → ∀ a b : E, inner ℝ (a - b) (F t a - F t b) ≤ -c * ‖a - b‖ ^ 2) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt x (F t (x t)) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt y (F t (y t)) t) →
      ∀ t : ℝ, 0 ≤ t → ‖x t - y t‖ ^ 2 ≤ Real.exp (-2 * c * t) * ‖x 0 - y 0‖ ^ 2) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (F : E → E) (c : ℝ) (xStar yStar : E),
      0 < c →
      (∀ a b : E, inner ℝ (a - b) (F a - F b) ≤ -c * ‖a - b‖ ^ 2) →
      F xStar = 0 → F yStar = 0 → xStar = yStar) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (F : ℝ → E → E) (d : ℝ → E) (c D : ℝ) (x y : ℝ → E),
      0 < c → 0 ≤ D →
      (∀ t : ℝ, 0 ≤ t → ∀ a b : E, inner ℝ (a - b) (F t a - F t b) ≤ -c * ‖a - b‖ ^ 2) →
      (∀ t : ℝ, 0 ≤ t → ‖d t‖ ≤ D) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt x (F t (x t) + d t) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt y (F t (y t)) t) →
      ∀ t : ℝ, 0 ≤ t →
        ‖x t - y t‖ ≤ Real.exp (-c * t) * ‖x 0 - y 0‖ + (D / c) * (1 - Real.exp (-c * t))) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (Φ : E → E) (c T : ℝ),
      0 < c → 0 < T →
      (∀ a b : E, ‖Φ a - Φ b‖ ≤ Real.exp (-c * T) * ‖a - b‖) →
      ∃! xStar : E, Φ xStar = xStar ∧
        ∀ x₀ : E, ∀ k : ℕ, ‖Φ^[k] x₀ - xStar‖ ≤ Real.exp (-c * (k : ℝ) * T) * ‖x₀ - xStar‖) ∧
    (∀ (f₁ f₂ ρ divRhoF : ℝ × ℝ → ℝ) (I : ℝ) (T : ℝ) (γ : ℝ → ℝ × ℝ),
      0 < T →
      (∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s => (γ s).1) (f₁ (γ t)) t ∧
        HasDerivAt (fun s => (γ s).2) (f₂ (γ t)) t) →
      I < 0 →
      (I = ∫ t in (0 : ℝ)..T,
        ρ (γ t) * (f₁ (γ t) * f₂ (γ t) - f₂ (γ t) * f₁ (γ t))) → False)

theorem kuramoto_gradient_order_and_hemisphere_locking {N : ℕ} (hN : 0 < N)
    (K : ℝ) (ω : Fin N → ℝ) (θ : ℝ → Fin N → ℝ)
    (hODE : ∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun s => θ s i) (kuramotoField N K ω (θ t) i) t) :
    (∀ t : ℝ,
      HasDerivAt (fun s => (1 / (N : ℝ)) * ∑ i : Fin N, θ s i)
        ((1 / (N : ℝ)) * ∑ i : Fin N, ω i) t) ∧
    (∀ t : ℝ,
      HasDerivAt (fun s => kuramotoPot N K ω (θ s))
        (-(∑ i : Fin N, (kuramotoField N K ω (θ t) i) ^ 2)) t) ∧
    (∀ ω₀ : ℝ, 0 < K → ω = (fun _ => ω₀) → ∀ t : ℝ,
      HasDerivAt (fun s => orderParamSq N (θ s))
        ((2 / ((N : ℝ) * K)) * ∑ i : Fin N, (kuramotoField N K ω (θ t) i - ω₀) ^ 2) t ∧
      0 ≤ (2 / ((N : ℝ) * K)) * ∑ i : Fin N, (kuramotoField N K ω (θ t) i - ω₀) ^ 2) ∧
    (∀ ω₀ δ : ℝ, 0 < K → 0 < δ → δ < Real.pi → ω = (fun _ => ω₀) →
      ∀ t : ℝ, 0 ≤ t →
      (∀ s ∈ Set.Icc 0 t, ∀ i j : Fin N, |θ s i - θ s j| ≤ Real.pi - δ) →
      phaseVar N (θ t) ≤
        Real.exp (-2 * K * (Real.sin δ / (Real.pi - δ)) * t) * phaseVar N (θ 0))

theorem adler_bifurcation_and_two_oscillator_period :
    (∀ (K : ℝ) (ω : Fin 2 → ℝ) (θ : ℝ → Fin 2 → ℝ),
      (∀ t i, HasDerivAt (fun s => θ s i) (kuramotoField 2 K ω (θ t) i) t) →
      ∀ t, HasDerivAt (fun s => θ s 0 - θ s 1)
        ((ω 0 - ω 1) - K * Real.sin (θ t 0 - θ t 1)) t) ∧
    (∀ dω K : ℝ, |dω| < K →
      let φStar := Real.arcsin (dω / K)
      let lam := Real.sqrt (K ^ 2 - dω ^ 2)
      0 < lam ∧
      (-Real.pi / 2 < φStar ∧ φStar < Real.pi / 2) ∧
      (dω - K * Real.sin φStar = 0 ∧
       HasDerivAt (fun φ => dω - K * Real.sin φ) (-lam) φStar) ∧
      (dω - K * Real.sin (Real.pi - φStar) = 0 ∧
       HasDerivAt (fun φ => dω - K * Real.sin φ) lam (Real.pi - φStar))) ∧
    (∀ dω K : ℝ, 0 < K → |dω| = K →
      let φc := if 0 ≤ dω then Real.pi / 2 else -Real.pi / 2
      dω - K * Real.sin φc = 0 ∧
      HasDerivAt (fun φ => dω - K * Real.sin φ) 0 φc) ∧
    (∀ dω K : ℝ, 0 ≤ K → K < dω →
      (∀ φ : ℝ, dω - K ≤ dω - K * Real.sin φ ∧ 0 < dω - K) ∧
      (∀ φ : ℝ, -Real.pi < φ → φ < Real.pi →
        HasDerivAt (adlerAntideriv dω K) (1 / (dω - K * Real.sin φ)) φ) ∧
      Tendsto (fun ε : ℝ => ∫ φ in (-Real.pi + ε)..(Real.pi - ε),
          1 / (dω - K * Real.sin φ))
        (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt (dω ^ 2 - K ^ 2))))

theorem contraction_kuramoto_d47_witness :
    (∀ x y : ℝ × ℝ,
      (x.1 - y.1) * ((-x.1 - x.2) - (-y.1 - y.2)) +
      (x.2 - y.2) * ((x.1 - x.2) - (y.1 - y.2)) =
      -((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) ∧
    (let θSplay : Fin 3 → ℝ := ![0, 2 * Real.pi / 3, 4 * Real.pi / 3]
     orderParamSq 3 θSplay = 0 ∧
     ∀ i : Fin 3, kuramotoField 3 1 (fun _ => 0) θSplay i = 0) ∧
    (Real.sin (Real.pi / 2) / (Real.pi - Real.pi / 2) = 2 / Real.pi) ∧
    (1 - 2 * Real.sin (Real.pi / 6) = 0 ∧
     HasDerivAt (fun φ => 1 - 2 * Real.sin φ) (-Real.sqrt 3) (Real.pi / 6) ∧
     1 - 2 * Real.sin (5 * Real.pi / 6) = 0 ∧
     HasDerivAt (fun φ => 1 - 2 * Real.sin φ) (Real.sqrt 3) (5 * Real.pi / 6) ∧
     2 * Real.pi / Real.sqrt ((2 : ℝ) ^ 2 - (1 : ℝ) ^ 2) = 2 * Real.pi / Real.sqrt 3)

```

### `D49` — D49 — Ergodic Theory (Kac, Koopman, Weyl), Robbins–Monro `O(1/t)` & TD(0) On- vs. Off-Policy Dichotomy (`D-14`)
*File*: `TheoryLab/NNSubRiemannian/D49ErgodicWeylRobbinsMonroAndTD0.lean` (774 lines | 4 theorems, 3 lemmas, 2 defs)

```lean
theorem kac_lemma_and_poincare_recurrence {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (A : Finset Ω) :
    (∀ x ∈ A, 1 ≤ firstRet e A x ∧ firstRet e A x ≤ Fintype.card Ω ∧
      e^[firstRet e A x] x ∈ A) ∧
    (letI

theorem koopman_mean_ergodic_and_weyl_equidistribution :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (U : E →ₗᵢ[ℝ] E) (f : E),
      ∃ p h : E, U p = p ∧ f = p + (h - U h) ∧ inner ℝ p (h - U h) = 0 ∧
        (∀ N : ℕ, 0 < N → ‖ergodicAvg U N f - p‖ ≤ 2 * ‖h‖ / (N : ℝ)) ∧
        Tendsto (fun N => ergodicAvg U N f) atTop (𝓝 p)) ∧
    (∀ (α : ℝ) (k : ℤ), Irrational α → k ≠ 0 →
      Real.sin (Real.pi * (k : ℝ) * α) ≠ 0 ∧
      (∀ N : ℕ, 0 < N →
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) * (α : ℂ))‖ ≤
          1 / ((N : ℝ) * |Real.sin (Real.pi * (k : ℝ) * α)|)) ∧
      Tendsto (fun N : ℕ =>
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) * (α : ℂ))‖) atTop (𝓝 0)) ∧
    (∀ (p : ℤ) (q : ℕ), 0 < q → ∀ N : ℕ, 0 < N →
      ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (n : ℂ) * ((p : ℂ) / (q : ℂ)))‖ = 1)

theorem robbins_monro_and_td0_dichotomy :
    (∀ (e : ℕ → ℝ) (c L σ α t₀ : ℝ),
      0 < c → 0 ≤ σ → 0 < α → 1 ≤ t₀ → 1 < 2 * c * α → 2 * c * α ≤ t₀ →
      L ^ 2 * α ^ 2 ≤ ((2 * c * α - 1) / 2) * t₀ →
      (∀ t, 0 ≤ e t) →
      (∀ t, e (t + 1) ≤ (1 - 2 * c * (α / ((t : ℝ) + t₀)) + L ^ 2 * (α / ((t : ℝ) + t₀)) ^ 2) * e t + (α / ((t : ℝ) + t₀)) ^ 2 * σ ^ 2) →
      let C := max (t₀ * e 0) (4 * α ^ 2 * σ ^ 2 / (2 * c * α - 1))
      ∀ t : ℕ, e t ≤ C / ((t : ℝ) + t₀)) ∧
    (∀ (e η : ℕ → ℝ) (c σ : ℝ),
      0 < c → 0 ≤ σ →
      (∀ t, 0 ≤ e t) →
      (∀ t, 0 ≤ η t ∧ c * η t ≤ 1) →
      Tendsto η atTop (𝓝 0) →
      Tendsto (fun T => ∑ t ∈ Finset.range T, η t) atTop atTop →
      (∀ t, e (t + 1) ≤ (1 - c * η t) * e t + (η t) ^ 2 * σ ^ 2) →
      Tendsto e atTop (𝓝 0)) ∧
    (∀ {n : ℕ} (P : Fin n → Fin n → ℝ) (π v : Fin n → ℝ) (γ : ℝ),
      (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
      (∀ i, 0 ≤ π i) → (∀ j, ∑ i, π i * P i j = π j) →
      0 ≤ γ → γ < 1 →
      (1 - γ) * ∑ i, π i * (v i) ^ 2 ≤ ∑ i, π i * v i * (v i - γ * ∑ j, P i j * v j) ∧
      ∑ i, π i * (γ * ∑ j, P i j * v j) ^ 2 ≤ γ ^ 2 * ∑ i, π i * (v i) ^ 2 ∧
      ∀ {d : ℕ} (Φ : Fin n → Fin d → ℝ) (θ : Fin d → ℝ) (η μ L_TD : ℝ),
        0 ≤ η →
        μ * ∑ a, (θ a) ^ 2 ≤ ∑ i, π i * (∑ a, Φ i a * θ a) ^ 2 →
        let g : Fin d → ℝ := fun a =>
          ∑ i, π i * Φ i a * ((∑ b, Φ i b * θ b) - γ * ∑ j, P i j * (∑ b, Φ j b * θ b))
        ∑ a, (g a) ^ 2 ≤ L_TD ^ 2 * ∑ a, (θ a) ^ 2 →
        ∑ a, (θ a - η * g a) ^ 2 ≤ (1 - 2 * η * μ * (1 - γ) + η ^ 2 * L_TD ^ 2) * ∑ a, (θ a) ^ 2) ∧
    (∀ (γ η θ₀ : ℝ) (θ : ℕ → ℝ),
      1 / 2 < γ → 0 < η → θ₀ ≠ 0 → θ 0 = θ₀ →
      (∀ t, θ (t + 1) = θ t + η * 1 * (γ * (2 * θ t) - 1 * θ t)) →
      (∀ t, θ t = (1 + η * (2 * γ - 1)) ^ t * θ₀) ∧
      Tendsto (fun t => |θ t|) atTop atTop)

theorem ergodic_rm_td0_d49_witness :
    (let e : ZMod 3 ≃ ZMod 3 := Equiv.addRight 1
     let A : Finset (ZMod 3) := {0, 2}
     ∑ x ∈ A, firstRet e A x = 3 ∧
     (∑ x ∈ A, (firstRet e A x : ℝ)) / (A.card : ℝ) = 3 / 2) ∧
    (let U : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
       { toFun

```

### `D50` — D50 (`D-15` | NEW Level-2 Frontier: Lorenz Dissipative Chaos, Hopf Bifurcations, Lotka–Volterra & SIR/SIS `R₀ = 1`)
*File*: `TheoryLab/NNSubRiemannian/D50LorenzHopfLotkaVolterraAndSIR.lean` (1001 lines | 4 theorems, 2 lemmas, 7 defs)

```lean
theorem lorenz_dissipation_absorbing_and_hopf
    (σ ρ β : ℝ) (hσ : 0 < σ) (hβ : 0 < β) :
    (∀ x y z : ℝ,
      deriv (fun u => (lorenzField σ ρ β (u, y, z)).1) x +
      deriv (fun u => (lorenzField σ ρ β (x, u, z)).2.1) y +
      deriv (fun u => (lorenzField σ ρ β (x, y, u)).2.2) z = -(σ + 1 + β) ∧
      Matrix.trace (lorenzJac σ ρ β x y z) = -(σ + 1 + β)) ∧
    -(σ + 1 + β) < 0 ∧
    (∀ V₀ : ℝ, 0 < V₀ →
      Tendsto (fun t : ℝ => V₀ * Real.exp (-(σ + 1 + β) * t)) atTop (nhds 0)) ∧
    (let c := min σ (min 1 (β / 2))
     let M := β * (ρ + σ) ^ 2
     0 < c ∧
     ∀ (x y z : ℝ → ℝ),
       (∀ τ : ℝ, 0 ≤ τ → HasDerivAt x (σ * (y τ - x τ)) τ) →
       (∀ τ : ℝ, 0 ≤ τ → HasDerivAt y (x τ * (ρ - z τ) - y τ) τ) →
       (∀ τ : ℝ, 0 ≤ τ → HasDerivAt z (x τ * y τ - β * z τ) τ) →
       (∀ τ : ℝ, 0 ≤ τ →
         HasDerivAt (fun r => lorenzLyapW σ ρ (x r, y r, z r))
           (-2 * (σ * (x τ) ^ 2 + (y τ) ^ 2 + β * (z τ - (ρ + σ) / 2) ^ 2 -
             β * (ρ + σ) ^ 2 / 4)) τ) ∧
       (∀ t : ℝ, 0 ≤ t →
         lorenzLyapW σ ρ (x t, y t, z t) ≤
           Real.exp (-2 * c * t) * lorenzLyapW σ ρ (x 0, y 0, z 0) +
             (M / (2 * c)) * (1 - Real.exp (-2 * c * t))) ∧
       (lorenzLyapW σ ρ (x 0, y 0, z 0) ≤ M / (2 * c) →
         ∀ t : ℝ, 0 ≤ t → lorenzLyapW σ ρ (x t, y t, z t) ≤ M / (2 * c)) ∧
       (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
         ∀ t : ℝ, T ≤ t → lorenzLyapW σ ρ (x t, y t, z t) ≤ M / (2 * c) + ε)) ∧
    (0 ≤ ρ → ρ < 1 →
      let c₀ := min (σ * (1 - ρ) / 2) (min ((1 - ρ) / 2) β)
      0 < c₀ ∧
      ∀ (x y z : ℝ → ℝ),
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt x (σ * (y τ - x τ)) τ) →
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt y (x τ * (ρ - z τ) - y τ) τ) →
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt z (x τ * y τ - β * z τ) τ) →
        (∀ t : ℝ, 0 ≤ t →
          lorenzLyapOrigin σ (x t, y t, z t) ≤
            Real.exp (-2 * c₀ * t) * lorenzLyapOrigin σ (x 0, y 0, z 0)) ∧
        Tendsto (fun t : ℝ => lorenzLyapOrigin σ (x t, y t, z t)) atTop (nhds 0)) ∧
    (ρ ≤ 1 → ∀ w : ℝ × ℝ × ℝ, lorenzField σ ρ β w = (0, 0, 0) ↔ w = (0, 0, 0)) ∧
    (1 < ρ →
      let r := Real.sqrt (β * (ρ - 1))
      lorenzField σ ρ β (r, r, ρ - 1) = (0, 0, 0) ∧
      lorenzField σ ρ β (-r, -r, ρ - 1) = (0, 0, 0) ∧
      r ≠ 0 ∧
      (∀ lam : ℝ, (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - lorenzJac σ ρ β r r (ρ - 1)).det =
        lorenzCharPoly σ ρ β lam) ∧
      (∀ lam : ℝ, (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - lorenzJac σ ρ β (-r) (-r) (ρ - 1)).det =
        lorenzCharPoly σ ρ β lam)) ∧
    (∀ ρ' : ℝ, 1 < ρ' →
      ((∃ ω : ℝ, 0 < ω ∧
        -ω ^ 3 + β * (σ + ρ') * ω = 0 ∧
        -(σ + β + 1) * ω ^ 2 + 2 * σ * β * (ρ' - 1) = 0) ↔
       β + 1 < σ ∧ ρ' = σ * (σ + β + 3) / (σ - β - 1))) ∧
    (β + 1 < σ → 1 < σ * (σ + β + 3) / (σ - β - 1))

theorem hopf_supercritical_and_subcritical_normal_forms :
    (∀ (μ ω : ℝ) (x y : ℝ → ℝ),
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt x (μ * x τ - ω * y τ - x τ * ((x τ) ^ 2 + (y τ) ^ 2)) τ) →
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt y (ω * x τ + μ * y τ - y τ * ((x τ) ^ 2 + (y τ) ^ 2)) τ) →
      let u : ℝ → ℝ := fun r => (x r) ^ 2 + (y r) ^ 2
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt u (2 * u τ * (μ - u τ)) τ) ∧
      (μ < 0 → ∀ t : ℝ, 0 ≤ t → u t ≤ Real.exp (2 * μ * t) * u 0) ∧
      (μ = 0 → 0 < u 0 → (∀ τ : ℝ, 0 ≤ τ → 0 < u τ) →
        ∀ t : ℝ, 0 ≤ t → u t = u 0 / (1 + 2 * u 0 * t)) ∧
      (0 < μ → 0 < u 0 → (∀ τ : ℝ, 0 ≤ τ → 0 < u τ) →
        (∀ t : ℝ, 0 ≤ t → u t = μ / (1 + (μ / u 0 - 1) * Real.exp (-2 * μ * t))) ∧
        Tendsto u atTop (nhds μ))) ∧
    (∀ (μ ω θ₀ : ℝ) (r : ℝ → ℝ) (t : ℝ),
      HasDerivAt r (r t * (μ - (r t) ^ 2)) t →
      let x := fun s => r s * Real.cos (ω * s + θ₀)
      let y := fun s => r s * Real.sin (ω * s + θ₀)
      HasDerivAt x (μ * x t - ω * y t - x t * ((x t) ^ 2 + (y t) ^ 2)) t ∧
      HasDerivAt y (ω * x t + μ * y t - y t * ((x t) ^ 2 + (y t) ^ 2)) t) ∧
    (∀ u : ℝ, 0 < u → 2 * u * (-(1 / 4 : ℝ) + u - u ^ 2) ≤ 0 ∧
      (2 * u * (-(1 / 4 : ℝ) + u - u ^ 2) = 0 ↔ u = 1 / 2)) ∧
    (∀ μ : ℝ, -(1 / 4 : ℝ) < μ → μ < 0 →
      let uMinus := (1 - Real.sqrt (1 + 4 * μ)) / 2
      let uPlus := (1 + Real.sqrt (1 + 4 * μ)) / 2
      0 < uMinus ∧ uMinus < uPlus ∧
      (∀ u : ℝ, 0 < u → u < uMinus → 2 * u * (μ + u - u ^ 2) < 0) ∧
      (∀ u : ℝ, uMinus < u → u < uPlus → 0 < 2 * u * (μ + u - u ^ 2)) ∧
      (∀ u : ℝ, uPlus < u → 2 * u * (μ + u - u ^ 2) < 0)) ∧
    (∀ μ : ℝ, 0 ≤ μ →
      let uPlus := (1 + Real.sqrt (1 + 4 * μ)) / 2
      0 < uPlus ∧
      (∀ u : ℝ, 0 < u → u < uPlus → 0 < 2 * u * (μ + u - u ^ 2)) ∧
      (∀ u : ℝ, uPlus < u → 2 * u * (μ + u - u ^ 2) < 0))

theorem lotka_volterra_and_sir_sis_thresholds :
    (∀ (α β γ δ : ℝ), 0 < α → 0 < β → 0 < γ → 0 < δ →
      (∀ x y : ℝ, 0 < x → 0 < y →
        lvH α β γ δ (γ / δ) (α / β) ≤ lvH α β γ δ x y ∧
        (lvH α β γ δ x y = lvH α β γ δ (γ / δ) (α / β) ↔ x = γ / δ ∧ y = α / β)) ∧
      (∀ (x y : ℝ → ℝ) (T : ℝ), 0 < T →
        (∀ τ ∈ Set.uIcc (0 : ℝ) T, 0 < x τ ∧ 0 < y τ) →
        (∀ τ ∈ Set.uIcc (0 : ℝ) T, HasDerivAt x (x τ * (α - β * y τ)) τ) →
        (∀ τ ∈ Set.uIcc (0 : ℝ) T, HasDerivAt y (y τ * (δ * x τ - γ)) τ) →
        IntervalIntegrable x MeasureTheory.volume 0 T →
        IntervalIntegrable y MeasureTheory.volume 0 T →
        (∀ τ ∈ Set.uIcc (0 : ℝ) T, lvH α β γ δ (x τ) (y τ) = lvH α β γ δ (x 0) (y 0)) ∧
        (x T = x 0 → y T = y 0 →
          (1 / T) * (∫ t in (0 : ℝ)..T, x t) = γ / δ ∧
          (1 / T) * (∫ t in (0 : ℝ)..T, y t) = α / β)) ∧
      (∀ ε : ℝ, 0 < ε → ε < α → γ / δ < (γ + ε) / δ ∧ (α - ε) / β < α / β)) ∧
    (∀ (β γ : ℝ), 0 < β → 0 < γ →
      let R₀ := β / γ
      ∀ (S I R : ℝ → ℝ),
        (∀ τ : ℝ, 0 ≤ τ → 0 < S τ) →
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt S (-β * S τ * I τ) τ) →
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt I (β * S τ * I τ - γ * I τ) τ) →
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt R (γ * I τ) τ) →
        (∀ t : ℝ, 0 ≤ t → S t + I t + R t = S 0 + I 0 + R 0) ∧
        (∀ t : ℝ, 0 ≤ t → sirInv β γ (S t) (I t) = sirInv β γ (S 0) (I 0)) ∧
        (0 < I 0 → (0 < β * S 0 * I 0 - γ * I 0 ↔ 1 < R₀ * S 0)) ∧
        (1 < R₀ * S 0 → ∀ t : ℝ, 0 ≤ t →
          I t ≤ S 0 + I 0 - (γ / β) * (1 + Real.log (R₀ * S 0)) ∧
          (I t = S 0 + I 0 - (γ / β) * (1 + Real.log (R₀ * S 0)) ↔ S t = 1 / R₀)) ∧
        (∀ t : ℝ, 0 ≤ t → S t = S 0 * Real.exp (-R₀ * (R t - R 0)))) ∧
    (∀ (β γ : ℝ), 0 < β → 0 < γ →
      let R₀ := β / γ
      ∀ (I : ℝ → ℝ),
        (∀ τ : ℝ, 0 ≤ τ → 0 < I τ) →
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt I (β * (1 - I τ) * I τ - γ * I τ) τ) →
        (R₀ ≠ 1 →
          ∀ t : ℝ, 0 ≤ t →
            I t = (R₀ - 1) / (R₀ + ((R₀ - 1) / I 0 - R₀) * Real.exp (-(β - γ) * t))) ∧
        (R₀ < 1 → Tendsto I atTop (nhds 0)) ∧
        (R₀ = 1 → (∀ t : ℝ, 0 ≤ t → I t = I 0 / (1 + β * I 0 * t)) ∧
          Tendsto I atTop (nhds 0)) ∧
        (1 < R₀ → Tendsto I atTop (nhds (1 - 1 / R₀))))

theorem chaos_hopf_sir_d50_witness :
    (Matrix.trace (lorenzJac 10 28 (8 / 3) 0 0 0) = -(41 / 3 : ℝ) ∧
     (10 : ℝ) * (10 + 8 / 3 + 3) / (10 - 8 / 3 - 1) = 470 / 19 ∧
     (470 / 19 : ℝ) < 28) ∧
    ((∀ t : ℝ, (1 : ℝ) / (1 + (1 / 4 - 1) * Real.exp (-2 * t)) =
       1 / (1 - (3 / 4 : ℝ) * Real.exp (-2 * t))) ∧
     Tendsto (fun t : ℝ => (1 : ℝ) / (1 - (3 / 4 : ℝ) * Real.exp (-2 * t))) atTop (nhds 1) ∧
     (∀ t : ℝ, (1 : ℝ) / (1 + 2 * 1 * t) = 1 / (1 + 2 * t))) ∧
    (2 * (1 / 2 : ℝ) * (-(1 / 4) + 1 / 2 - (1 / 2) ^ 2) = 0 ∧
     (1 - Real.sqrt (1 + 4 * (-(3 / 16 : ℝ)))) / 2 = 1 / 4 ∧
     (1 + Real.sqrt (1 + 4 * (-(3 / 16 : ℝ)))) / 2 = 3 / 4) ∧
    ((1 : ℝ) / 1 < (1 + 1 / 2) / 1 ∧ (2 - 1 / 2 : ℝ) / 1 < 2 / 1) ∧
    ((1 : ℝ) + 0 - (1 / 2) * (1 + Real.log (2 * 1)) = 1 - (1 + Real.log 2) / 2 ∧
     0 < 1 - (1 + Real.log 2) / 2 ∧
     (∀ t : ℝ, (2 - 1 : ℝ) / (2 + ((2 - 1) / (1 / 4) - 2) * Real.exp (-(2 - 1) * t)) =
       1 / (2 + 2 * Real.exp (-t))) ∧
     (∀ t : ℝ, (1 / 4 : ℝ) / (1 + 2 * (1 / 4) * t) = 1 / (4 + 2 * t)))

```

### `D51` — D51 (`D-16` | NEW Level-2 Frontier: Branching Processes & Percolation Threshold, Queueing Theory, Eigen Error Threshold & Braess's Paradox)
*File*: `TheoryLab/NNSubRiemannian/D51BranchingQueueingEigenAndBraess.lean` (1749 lines | 4 theorems, 23 lemmas, 20 defs)

```lean
theorem galton_watson_extinction_phase_transition :
    (∀ {K : ℕ} (p : Fin (K + 1) → ℝ), IsOffspringPMF p →
      (∃ k : Fin (K + 1), 2 ≤ (k : ℕ) ∧ 0 < p k) →
      StrictConvexOn ℝ (Set.Icc 0 1) (pgf p)) ∧
    (∀ {K : ℕ} (p : Fin (K + 1) → ℝ), IsOffspringPMF p →
      (gwMean p < 1 ∨ (gwMean p = 1 ∧ ∃ k : Fin (K + 1), (k : ℕ) ≠ 1 ∧ 0 < p k)) →
      (∀ s ∈ Set.Ico 0 1, s < pgf p s) ∧
      (∀ r ∈ Set.Icc 0 1, pgf p r = r ↔ r = 1) ∧
      Tendsto (gwIter p) atTop (nhds 1)) ∧
    (∀ {K : ℕ} (p : Fin (K + 1) → ℝ), IsOffspringPMF p →
      1 < gwMean p →
      ∃! q : ℝ, q ∈ Set.Ico 0 1 ∧ pgf p q = q ∧
        (q = 0 ↔ p ⟨0, Nat.succ_pos K⟩ = 0) ∧
        (∀ r ∈ Set.Icc 0 1, pgf p r = r → q ≤ r) ∧
        Tendsto (gwIter p) atTop (nhds q)) ∧
    (∀ (c : ℝ), 0 < c → c ≤ 1 →
      (∀ s ∈ Set.Ico 0 1, s < poisPgf c s) ∧
      (∀ r ∈ Set.Icc 0 1, poisPgf c r = r ↔ r = 1) ∧
      Tendsto (poisIter c) atTop (nhds 1)) ∧
    (∀ (c : ℝ), 1 < c →
      ∃! q : ℝ, q ∈ Set.Ioo 0 1 ∧ poisPgf c q = q ∧
        (∀ r ∈ Set.Icc 0 1, poisPgf c r = r → q ≤ r) ∧
        Tendsto (poisIter c) atTop (nhds q))

theorem queueing_mm1_mmc_and_little_law :
    (∀ (lam μ : ℝ), 0 < lam → 0 < μ →
      let ρ := lam / μ
      (∀ n, mm1Pi ρ n * lam = mm1Pi ρ (n + 1) * μ) ∧
      (ρ < 1 →
        HasSum (mm1Pi ρ) 1 ∧
        HasSum (fun n : ℕ => (n : ℝ) * mm1Pi ρ n) (ρ / (1 - ρ)) ∧
        HasSum (fun n : ℕ => ((n : ℝ) - ρ / (1 - ρ)) ^ 2 * mm1Pi ρ n) (ρ / (1 - ρ) ^ 2) ∧
        HasSum (fun n : ℕ => mm1Pi ρ n * (if 0 < n then μ else 0)) lam ∧
        (let L := ρ / (1 - ρ); let W := 1 / (μ - lam)
         let Lq := ρ ^ 2 / (1 - ρ); let Wq := ρ / (μ - lam)
         L = lam * W ∧ Lq = lam * Wq ∧ W = Wq + 1 / μ ∧ L = Lq + ρ)) ∧
      (1 ≤ ρ → ¬ ∃ π : ℕ → ℝ, (∀ n, 0 ≤ π n) ∧
        (∀ n, π n * lam = π (n + 1) * μ) ∧ HasSum π 1)) ∧
    (∀ (c : ℕ) (lam μ : ℝ), 0 < c → 0 < lam → 0 < μ →
      let a := lam / μ; let ρ := lam / ((c : ℝ) * μ)
      (∀ n, mmcWeight c a n * lam = mmcWeight c a (n + 1) * ((min (n + 1) c : ℝ) * μ)) ∧
      (ρ < 1 →
        0 < mmcZ c a ∧
        HasSum (mmcPi c a) 1 ∧
        HasSum (fun n : ℕ => mmcPi c a (c + n)) (erlangC c a) ∧
        HasSum (fun n : ℕ => mmcPi c a n * ((min n c : ℝ) * μ)) lam ∧
        (let Lq := erlangC c a * ρ / (1 - ρ); let L := Lq + a
         L = lam * (L / lam) ∧ Lq = lam * (Lq / lam))) ∧
      (1 ≤ ρ → ¬ ∃ π : ℕ → ℝ, (∀ n, 0 ≤ π n) ∧
        (∀ n, π n * lam = π (n + 1) * ((min (n + 1) c : ℝ) * μ)) ∧ HasSum π 1) ∧
      (∀ m n : ℕ, mmcWeight c a m * mmcRate c lam μ m n =
        mmcWeight c a n * mmcRate c lam μ n m) ∧
      (∀ (path : List ℕ) (s₀ s₁ : ℕ),
        mmcWeight c a s₀ * (List.zipWith (mmcRate c lam μ) (s₀ :: path) (path ++ [s₁])).prod =
        mmcWeight c a s₁ * (List.zipWith (mmcRate c lam μ) (s₁ :: path.reverse) (path.reverse ++ [s₀])).prod))

theorem eigen_replicator_mutator_error_threshold {σ μ : ℝ} (hσ : 1 < σ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (∀ (L : ℕ), let Q := (1 - μ) ^ L
      ((Q * σ > 1 ↔ (L : ℝ) < eigenLmax σ μ) ∧
       (Q * σ ≤ 1 ↔ eigenLmax σ μ ≤ (L : ℝ)))) ∧
    eigenLmax σ μ ≤ Real.log σ / μ ∧
    (∀ (Q : ℝ) (x : ℝ → ℝ) (t : ℝ), 0 < Q → Q ≤ 1 → 0 ≤ t →
      (∀ s ∈ Set.Icc 0 t, HasDerivAt x (eigenField σ Q (x s)) s) →
      (Q * σ < 1 → (∀ s ∈ Set.Icc 0 t, 0 ≤ x s) →
        x t ≤ x 0 * Real.exp ((Q * σ - 1) * t)) ∧
      (Q * σ = 1 → (∀ s ∈ Set.Icc 0 t, 0 < x s) →
        x t = x 0 / (1 + (σ - 1) * x 0 * t)) ∧
      (1 < Q * σ → (∀ s ∈ Set.Icc 0 t, 0 < x s) →
        let xStar := (Q * σ - 1) / (σ - 1)
        xStar ∈ Set.Ioc 0 1 ∧
        x t = xStar / (1 + (xStar / x 0 - 1) * Real.exp (-(Q * σ - 1) * t)))) ∧
    (∀ (Q : ℝ), 1 < Q * σ →
      let xStar := (Q * σ - 1) / (σ - 1)
      HasDerivAt (eigenField σ Q) (Q * σ - 1) 0 ∧
      HasDerivAt (eigenField σ Q) (-(Q * σ - 1)) xStar ∧
      Tendsto (fun t : ℝ => xStar / (1 + (xStar / (1 / 2) - 1) * Real.exp (-(Q * σ - 1) * t)))
        atTop (nhds xStar)) ∧
    (∀ (Q : ℝ), 0 < Q → Q ≤ 1 →
      (eigenMat σ Q).det = Q * σ ∧
      (eigenMat σ Q).trace = Q * σ + 1 ∧
      (∀ lam : ℝ, (Matrix.of ![![Q * σ - lam, 0], ![(1 - Q) * σ, 1 - lam]]).det =
        (Q * σ - lam) * (1 - lam)) ∧
      (eigenMat σ Q).mulVec ![0, 1] = ![0, 1] ∧
      (let xStar := (Q * σ - 1) / (σ - 1)
       (eigenMat σ Q).mulVec ![xStar, 1 - xStar] = (Q * σ) • ![xStar, 1 - xStar]))

theorem braess_paradox_and_d51_witness :
    (∀ (c x y z : ℝ), 0 ≤ c → IsBraessFlow x y z →
      braessTotalLatency c x y z - 3 / 2 = (x - y) ^ 2 / 2 + z ^ 2 / 2 + c * z ∧
      3 / 2 ≤ braessTotalLatency c x y z ∧
      (braessTotalLatency c x y z = 3 / 2 ↔ x = 1 / 2 ∧ y = 1 / 2 ∧ z = 0)) ∧
    (∀ (c : ℝ), 0 ≤ c → c < 1 / 2 →
      (∀ x y z : ℝ, IsBraessWardrop c x y z ↔ x = c ∧ y = c ∧ z = 1 - 2 * c) ∧
      braessTotalLatency c c c (1 - 2 * c) = 2 - c ∧
      3 / 2 < 2 - c ∧
      (2 - c) / (3 / 2) = 2 * (2 - c) / 3 ∧
      1 < 2 * (2 - c) / 3 ∧ 2 * (2 - c) / 3 ≤ 4 / 3) ∧
    (∀ (c : ℝ), 1 / 2 ≤ c →
      (∀ x y z : ℝ, IsBraessWardrop c x y z ↔ x = 1 / 2 ∧ y = 1 / 2 ∧ z = 0) ∧
      braessTotalLatency c (1 / 2) (1 / 2) 0 = 3 / 2) ∧
    (let pBin : Fin 3 → ℝ := ![1 / 4, 0, 3 / 4]
     let pCub : Fin 4 → ℝ := ![1 / 3, 0, 0, 2 / 3]
     let pCrit : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
     IsOffspringPMF pBin ∧ gwMean pBin = 3 / 2 ∧ pgf pBin (1 / 3) = 1 / 3 ∧
     IsOffspringPMF pCub ∧ gwMean pCub = 2 ∧
       pgf pCub ((Real.sqrt 3 - 1) / 2) = (Real.sqrt 3 - 1) / 2 ∧
       (Real.sqrt 3 - 1) / 2 ∈ Set.Ioo 0 1 ∧
     IsOffspringPMF pCrit ∧ gwMean pCrit = 1 ∧ (∀ r ∈ Set.Icc 0 1, pgf pCrit r = r ↔ r = 1) ∧
     poisPgf 2 (1 / 2) < 1 / 2 ∧
     mm1Pi (1 / 2) 0 = 1 / 2 ∧ ((1 / 2 : ℝ) / (1 - 1 / 2) = 1) ∧
       ((1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2) ∧
     mmcZ 2 1 = 3 ∧ erlangC 2 1 = 1 / 3 ∧
     eigenLmax 4 (1 / 2) = 2 ∧
     ((1 - (1 / 2 : ℝ)) ^ 1 * 4 = 2) ∧ ((1 - (1 / 2 : ℝ)) ^ 2 * 4 = 1) ∧
       ((1 - (1 / 2 : ℝ)) ^ 3 * 4 = 1 / 2) ∧
     IsBraessWardrop 0 0 0 1 ∧ braessTotalLatency 0 0 0 1 = 2 ∧
     IsBraessWardrop (1 / 4) (1 / 4) (1 / 4) (1 / 2) ∧
       braessTotalLatency (1 / 4) (1 / 4) (1 / 4) (1 / 2) = 7 / 4 ∧
     IsBraessWardrop (1 / 2) (1 / 2) (1 / 2) 0 ∧
       braessTotalLatency (1 / 2) (1 / 2) (1 / 2) 0 = 3 / 2)

```

### `D52` — D52 (`D-17` | NEW Level-2 Frontier: Li–Yorke Period-3 Chaos, Derrida REM Freezing Transition, Harris–FKG/Russo/Self-Duality Percolation & Abelian Sandpile / Moran Voter Dynamics)
*File*: `TheoryLab/NNSubRiemannian/D52LiYorkeREMFKGSandpile.lean` (1357 lines | 10 theorems, 7 lemmas, 18 defs)

```lean
theorem li_yorke_period_three_chaos {f : ℝ → ℝ} (hf : Continuous f) {p : ℝ}
    (hp3 : f^[3] p = p) (hp1 : f p ≠ p) :
    (∀ k : ℕ, 1 ≤ k → ∃ x : ℝ, f^[k] x = x ∧ ∀ d : ℕ, 1 ≤ d → d < k → f^[d] x ≠ x) ∧
    (∃ x y : ℝ,
      (∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ δ ≤ |f^[t] x - f^[t] y|) ∧
      (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ |f^[t] x - f^[t] y| < ε))

theorem derrida_rem_freezing_transition :
    (0 < remBetaC) ∧
    (∀ β : ℝ, 0 < β →
      IsLeast ((fun e => e - (1 / β) * remEntropy e) ''
        Set.Icc (-Real.sqrt (Real.log 2)) (Real.sqrt (Real.log 2))) (remFreeEnergy β)) ∧
    (∀ β : ℝ, 0 < β → HasDerivAt remFreeEnergy (remFreeEnergyDeriv β) β) ∧
    (remFreeEnergyDeriv remBetaC = 0) ∧
    (∀ β : ℝ, 0 < β → β < remBetaC → HasDerivAt remInternalEnergy (-1 / 2) β) ∧
    (∀ β : ℝ, remBetaC < β → HasDerivAt remInternalEnergy 0 β) ∧
    (∀ β : ℝ, remBetaC < β →
      remFreeEnergy β - remAnnealedFreeEnergy β = (β - remBetaC) ^ 2 / (4 * β) ∧
      0 < remFreeEnergy β - remAnnealedFreeEnergy β) ∧
    (∀ {M : ℕ} (hM : 1 ≤ M) (E : Fin M → ℝ) (β : ℝ),
      1 / (M : ℝ) ≤ ipr β E ∧ ipr β E ≤ 1 ∧
      HasDerivAt (fun t => ipr t E)
        (∑ i : Fin M, ∑ j : Fin M,
          gibbsProb β E i * gibbsProb β E j * (gibbsProb β E i - gibbsProb β E j) * (E j - E i)) β ∧
      (0 ≤ β → 0 ≤ ∑ i : Fin M, ∑ j : Fin M,
          gibbsProb β E i * gibbsProb β E j * (gibbsProb β E i - gibbsProb β E j) * (E j - E i)))

theorem harris_fkg_inequality :
    ∀ {n : ℕ} {p : ℝ}, 0 ≤ p → p ≤ 1 →
      ∀ {f g : (Fin n → Bool) → ℝ}, IsBoolMono f → IsBoolMono g →
        bernExp p f * bernExp p g ≤ bernExp p (fun ω => f ω * g ω)
  | 0, p, _, _, f, g, _, _ => by
    simp only [bernExp, bernWeight, Finset.prod_empty, one_mul, Fintype.sum_unique]
    exact le_of_eq (by ring)
  | n + 1, p, hp0, hp1, f, g, hf, hg => by
    let f0 : (Fin n → Bool) → ℝ := fun ω' => f (Fin.cons false ω')
    let f1 : (Fin n → Bool) → ℝ := fun ω' => f (Fin.cons true ω')
    let g0 : (Fin n → Bool) → ℝ := fun ω' => g (Fin.cons false ω')
    let g1 : (Fin n → Bool) → ℝ := fun ω' => g (Fin.cons true ω')
    have hf0 : IsBoolMono f0

theorem russo_differential_formula {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (fun t => bernExp t f)
      (∑ i : Fin n, bernExp p (fun ω => f (Function.update ω i true) - f (Function.update ω i false))) p

theorem self_dual_crossing_half {n : ℕ} (C : (Fin n → Bool) → Bool)
    (hdual : ∀ ω : Fin n → Bool, C (fun i => !ω i) = !(C ω)) :
    let pr : ℝ → ℝ := fun p => bernExp p (fun ω => if C ω then 1 else 0)
    pr (1 / 2) = 1 / 2 ∧
    (IsBoolMono (fun ω => if C ω then 1 else 0) →
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 / 2 → pr p ≤ 1 / 2 ∧ 1 / 2 ≤ pr (1 - p))

theorem harris_fkg_russo_and_duality :
    (∀ {n : ℕ} {p : ℝ}, 0 ≤ p → p ≤ 1 →
      ∀ {f g : (Fin n → Bool) → ℝ}, IsBoolMono f → IsBoolMono g →
        bernExp p f * bernExp p g ≤ bernExp p (fun ω => f ω * g ω)) ∧
    (∀ {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ),
      HasDerivAt (fun t => bernExp t f)
        (∑ i : Fin n, bernExp p (fun ω => f (Function.update ω i true) - f (Function.update ω i false))) p) ∧
    (∀ {n : ℕ} (C : (Fin n → Bool) → Bool),
      (∀ ω, C (fun i => !ω i) = !(C ω)) →
      bernExp (1 / 2) (fun ω => if C ω then 1 else 0) = 1 / 2)

theorem sandpile_confluence {n : ℕ} (G : SandpileGraph n) :
    ∀ (k : ℕ) {c s₁ s₂ : Fin n → ℕ},
      SandpileReachN G k c s₁ → G.IsStable s₁ →
      SandpileReach G c s₂ → G.IsStable s₂ → s₁ = s₂

theorem sandpile_terminates_unique {n : ℕ} (G : SandpileGraph n) (h : Fin n → ℕ)
    (hh : ∀ i : Fin n, ∑ j : Fin n, G.adj i j * h j + 1 ≤ G.deg i * h i) :
    ∀ c : Fin n → ℕ, ∃! s : Fin n → ℕ, SandpileReach G c s ∧ G.IsStable s

theorem moran_voter_exact {n : ℕ} (hn : 2 ≤ n) :
    (∀ k : ℕ, 1 ≤ k → k < n →
      moranP n k * ((k + 1 : ℕ) : ℝ) / n + moranP n k * ((k - 1 : ℕ) : ℝ) / n +
        (1 - 2 * moranP n k) * (k : ℝ) / n = (k : ℝ) / n) ∧
    (moranTime n 0 = 0 ∧ moranTime n n = 0) ∧
    (∀ k : ℕ, 1 ≤ k → k < n →
      1 + moranP n k * moranTime n (k + 1) + moranP n k * moranTime n (k - 1) +
        (1 - 2 * moranP n k) * moranTime n k = moranTime n k)

theorem sandpile_moran_and_d52_witness :
    (let t : ℝ → ℝ := fun x => 1 - |2 * x - 1|
     t^[3] (2 / 9) = 2 / 9 ∧ t (2 / 9) ≠ 2 / 9) ∧
    (remFreeEnergy (2 * remBetaC) - remAnnealedFreeEnergy (2 * remBetaC) =
      Real.sqrt (Real.log 2) / 4) ∧
    (bernExp (1 / 2) (fun ω : Fin 3 → Bool =>
      if (2 ≤ (if ω 0 then 1 else 0) + (if ω 1 then 1 else 0) + (if ω 2 then 1 else 0))
      then 1 else 0) = 1 / 2) ∧
    (let G : SandpileGraph 2 :=
       { adj

```

### `D54` — D54 (`D-18` | NEW Level-2 Frontier: Fluctuation Theorems & TUR, 1D/2D Ising & Wilson–Fisher RG, Fekete/Renewal/Kingman Coalescent & BKT / Lotka–Volterra Competition)
*File*: `TheoryLab/NNSubRiemannian/D54FluctuationRGCoalescentAndBKT.lean` (1834 lines | 4 theorems, 1 lemmas, 16 defs)

```lean
theorem ising_rg_kramers_wannier_and_wilson_fisher :
    (∀ K h : ℝ,
      isingLamP K h + isingLamM K h = (isingT K h).trace ∧
      isingLamP K h * isingLamM K h = (isingT K h).det ∧
      (isingT K h).det = 2 * Real.sinh (2 * K) ∧
      ∀ N : ℕ, ((isingT K h) ^ N).trace = isingLamP K h ^ N + isingLamM K h ^ N) ∧
    (∀ K : ℝ, 0 < K →
      isingLamP K 0 = 2 * Real.cosh K ∧
      isingLamM K 0 = 2 * Real.sinh K ∧
      isingLamM K 0 / isingLamP K 0 = Real.tanh K ∧
      0 < isingXi K ∧
      isingXi K ≤ (1 / 2 : ℝ) * Real.exp (2 * K) ∧
      (Real.exp (-2 * K) ≤ 1 / 2 → (1 / 4 : ℝ) * Real.exp (2 * K) ≤ isingXi K) ∧
      (∀ r : ℕ, Real.exp (-(r : ℝ) / isingXi K) = Real.tanh K ^ r)) ∧
    Tendsto isingXi atTop atTop ∧
    (∀ K : ℝ,
      isingT K 0 * isingT K 0 = (2 * Real.sqrt (Real.cosh (2 * K))) • isingT (isingRG K) 0 ∧
      Real.tanh (isingRG K) = Real.tanh K ^ 2 ∧
      (∀ t : ℕ, Real.tanh (isingRG^[t] K) = Real.tanh K ^ (2 ^ t)) ∧
      (0 ≤ K → Tendsto (fun t : ℕ => isingRG^[t] K) atTop (nhds 0))) ∧
    (∀ K : ℝ, 0 < K →
      0 < kwDual K ∧
      Real.sinh (2 * K) * Real.sinh (2 * kwDual K) = 1 ∧
      kwDual (kwDual K) = K ∧
      (kwDual K = K ↔ K = (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2))) ∧
    (∀ ε b u0 : ℝ, 0 < b → 0 < u0 →
      (ε < 0 →
        let u : ℝ → ℝ := fun t => u0 * Real.exp (ε * t) / (1 + (b * u0 / (-ε)) * (1 - Real.exp (ε * t)))
        (∀ t ≥ 0, 0 < u t ∧ u t ≤ u0 * Real.exp (ε * t) ∧ HasDerivAt u (ε * u t - b * u t ^ 2) t) ∧
        Tendsto u atTop (nhds 0)) ∧
      (ε = 0 →
        let u : ℝ → ℝ := fun t => u0 / (1 + b * u0 * t)
        (∀ t ≥ 0, 0 < u t ∧ HasDerivAt u (-b * u t ^ 2) t) ∧
        Tendsto u atTop (nhds 0)) ∧
      (0 < ε →
        let u : ℝ → ℝ := fun t => (ε / b) / (1 + (ε / (b * u0) - 1) * Real.exp (-ε * t))
        (∀ t ≥ 0, 0 < u t ∧ HasDerivAt u (ε * u t - b * u t ^ 2) t) ∧
        Tendsto u atTop (nhds (ε / b)) ∧
        HasDerivAt (fun v => ε * v - b * v ^ 2) (-ε) (ε / b)))

theorem fekete_renewal_and_kingman_coalescent.{u} {S : Type u} [Fintype S] :
    (∀ (a : ℕ → ℝ) (L : ℝ),
      (∀ m n, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n) →
      (∀ n, 1 ≤ n → L ≤ a n / (n : ℝ)) →
      Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop
        (nhds (sInf {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = a m / (m : ℝ)}))) ∧
    (∀ (p len : S → ℝ),
      (∀ s, 0 ≤ p s) → ∑ s, p s = 1 → (∀ s, 0 < len s) →
      let μ := ∑ s, p s * len s
      let V := ∑ s, p s * (len s - μ) ^ 2
      let pBias := fun s => p s * len s / μ
      0 < μ ∧
      (∀ s, 0 ≤ pBias s) ∧ ∑ s, pBias s = 1 ∧
      ∑ s, pBias s * len s = μ + V / μ ∧
      μ ≤ ∑ s, pBias s * len s ∧
      ((∑ s, pBias s * len s = μ) ↔ ∀ s, 0 < p s → len s = μ) ∧
      ∑ s, pBias s * (len s / 2) = μ / 2 + V / (2 * μ)) ∧
    (∀ (p : ℝ) (t : ℕ), geomRenewalCount p t = (t : ℝ) * p) ∧
    (∀ n : ℕ, 1 ≤ n → kingmanTMRCA n = 2 * (1 - 1 / (n : ℝ))) ∧
    Tendsto kingmanTMRCA atTop (nhds 2) ∧
    (∀ n : ℕ, kingmanVar n ≤ 4 / 3) ∧
    (∀ n : ℕ, 1 ≤ n →
      kingmanTotalBranch n = 2 * ∑ j ∈ Finset.range (n - 1), (1 : ℝ) / ((j : ℝ) + 1))

theorem bkt_rg_and_lotka_volterra_competition :
    (∀ (A : ℝ) (x y : ℝ → ℝ),
      (∀ ℓ, HasDerivAt x (-A * y ℓ ^ 2) ℓ) → (∀ ℓ, HasDerivAt y (-x ℓ * y ℓ) ℓ) →
      ∀ ℓ, x ℓ ^ 2 - A * y ℓ ^ 2 = x 0 ^ 2 - A * y 0 ^ 2) ∧
    (∀ A a c : ℝ, 0 < A → 0 < a → 0 < c →
      let x : ℝ → ℝ := fun ℓ => a * Real.cosh (a * ℓ + c) / Real.sinh (a * ℓ + c)
      let y : ℝ → ℝ := fun ℓ => (a / Real.sqrt A) / Real.sinh (a * ℓ + c)
      (∀ ℓ ≥ 0,
        0 < y ℓ ∧ x ℓ ^ 2 - A * y ℓ ^ 2 = a ^ 2 ∧
        HasDerivAt x (-A * y ℓ ^ 2) ℓ ∧ HasDerivAt y (-x ℓ * y ℓ) ℓ) ∧
      Tendsto x atTop (nhds a) ∧ Tendsto y atTop (nhds 0)) ∧
    (∀ A x0 : ℝ, 0 < A → 0 < x0 →
      let x : ℝ → ℝ := fun ℓ => x0 / (1 + x0 * ℓ)
      let y : ℝ → ℝ := fun ℓ => (x0 / Real.sqrt A) / (1 + x0 * ℓ)
      (∀ ℓ ≥ 0,
        x ℓ ^ 2 - A * y ℓ ^ 2 = 0 ∧
        HasDerivAt x (-A * y ℓ ^ 2) ℓ ∧ HasDerivAt y (-x ℓ * y ℓ) ℓ) ∧
      Tendsto x atTop (nhds 0) ∧ Tendsto y atTop (nhds 0)) ∧
    (∀ A b θ0 : ℝ, 0 < A → 0 < b → 0 < θ0 → θ0 < Real.pi →
      let x : ℝ → ℝ := fun ℓ => b * Real.cos (b * ℓ + θ0) / Real.sin (b * ℓ + θ0)
      let y : ℝ → ℝ := fun ℓ => (b / Real.sqrt A) / Real.sin (b * ℓ + θ0)
      let ℓStar := (Real.pi - θ0) / b
      (∀ ℓ, 0 ≤ ℓ → ℓ < ℓStar →
        0 < y ℓ ∧ x ℓ ^ 2 - A * y ℓ ^ 2 = -b ^ 2 ∧
        HasDerivAt x (-A * y ℓ ^ 2) ℓ ∧ HasDerivAt y (-x ℓ * y ℓ) ℓ) ∧
      Tendsto y (nhdsWithin ℓStar (Set.Iio ℓStar)) atTop) ∧
    (∀ r1 r2 α β : ℝ, 0 < r1 → 0 < r2 → 0 < α → 0 < β →
      (lvCompJac r1 r2 α β 0 0).trace = r1 + r2 ∧
      (lvCompJac r1 r2 α β 0 0).det = r1 * r2 ∧
      (lvCompJac r1 r2 α β 1 0).det = r1 * r2 * (β - 1) ∧
      (lvCompJac r1 r2 α β 0 1).det = r1 * r2 * (α - 1) ∧
      (α < 1 → β < 1 →
        let xStar := (1 - α) / (1 - α * β)
        let yStar := (1 - β) / (1 - α * β)
        0 < xStar ∧ 0 < yStar ∧
        (lvCompJac r1 r2 α β xStar yStar).trace < 0 ∧
        0 < (lvCompJac r1 r2 α β xStar yStar).det ∧
        ∀ (x y : ℝ → ℝ) (t : ℝ), 0 < x t → 0 < y t →
          HasDerivAt x (r1 * x t * (1 - x t - α * y t)) t →
          HasDerivAt y (r2 * y t * (1 - y t - β * x t)) t →
          let V := fun s =>
            (β / r1) * (x s - xStar - xStar * Real.log (x s / xStar)) +
            (α / r2) * (y s - yStar - yStar * Real.log (y s / yStar))
          0 ≤ V t ∧ (V t = 0 ↔ x t = xStar ∧ y t = yStar) ∧
          HasDerivAt V
            (-(β * (x t - xStar) ^ 2 + 2 * α * β * (x t - xStar) * (y t - yStar) +
              α * (y t - yStar) ^ 2)) t ∧
          (β * (x t - xStar) ^ 2 + 2 * α * β * (x t - xStar) * (y t - yStar) +
            α * (y t - yStar) ^ 2) ≥
            (1 - Real.sqrt (α * β)) * (β * (x t - xStar) ^ 2 + α * (y t - yStar) ^ 2)) ∧
      (1 < α → 1 < β →
        let xStar := (1 - α) / (1 - α * β)
        let yStar := (1 - β) / (1 - α * β)
        0 < xStar ∧ 0 < yStar ∧
        (lvCompJac r1 r2 α β xStar yStar).det < 0 ∧
        (lvCompJac r1 r2 α β 1 0).trace < 0 ∧ 0 < (lvCompJac r1 r2 α β 1 0).det ∧
        (lvCompJac r1 r2 α β 0 1).trace < 0 ∧ 0 < (lvCompJac r1 r2 α β 0 1).det) ∧
      (α < 1 → 1 < β →
        (lvCompJac r1 r2 α β 1 0).trace < 0 ∧ 0 < (lvCompJac r1 r2 α β 1 0).det ∧
        (lvCompJac r1 r2 α β 0 1).det < 0 ∧
        ∃ γ κ : ℝ, 0 < γ ∧ 0 < κ ∧
          ∀ (x y : ℝ → ℝ) (t : ℝ), 0 < x t → 0 < y t →
            HasDerivAt x (r1 * x t * (1 - x t - α * y t)) t →
            HasDerivAt y (r2 * y t * (1 - y t - β * x t)) t →
            HasDerivAt (fun s => Real.log (y s) - γ * Real.log (x s))
              ((r2 * (1 - y t - β * x t)) - γ * (r1 * (1 - x t - α * y t))) t ∧
            (r2 * (1 - y t - β * x t)) - γ * (r1 * (1 - x t - α * y t)) ≤ -κ))

theorem ness_rg_coalescent_bkt_d54_witness :
    (let J := ((2 : ℝ) - 1) / 3
     let D := ((2 : ℝ) + 1) / (2 * 9)
     let σdot := ((2 : ℝ) - 1) * Real.log (2 / 1)
     σdot * (2 * D) / J ^ 2 = 3 * Real.log 2 ∧ 2 < 3 * Real.log 2) ∧
    (∀ K : ℝ, ((isingT K 0) ^ 2).trace = 4 * Real.cosh (2 * K)) ∧
    (kwDual ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) = (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) ∧
    (let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let len : Fin 2 → ℝ := ![1, 3]
     ∑ s : Fin 2, p s * len s = 2 ∧
     ∑ s : Fin 2, (p s * len s / 2) * len s = 5 / 2) ∧
    (kingmanTMRCA 4 = 3 / 2 ∧ kingmanVar 4 ≤ 4 / 3 ∧ kingmanTotalBranch 4 = 11 / 3) ∧
    ((lvCompJac 1 1 (1 / 2) (1 / 2) (2 / 3) (2 / 3)).det = 1 / 3 ∧
     (lvCompJac 1 1 2 2 (1 / 3) (1 / 3)).det = -1 / 3)

```

### `D55` — D55 (`D-19` | NEW Level-2 Frontier: Birkhoff–Hilbert Projective Contraction & Perron–Frobenius, Turing (1952) Diffusion-Driven Instability, Subshift Topological Entropy & Artin–Maz
*File*: `TheoryLab/NNSubRiemannian/D55BirkhoffTuringSymbolicAndSBC.lean` (1900 lines | 5 theorems, 0 lemmas, 8 defs)

```lean
theorem birkhoff_hilbert_and_perron_frobenius {n : ℕ} (hn : 0 < n) :
    (∀ (x y z : Fin n → ℝ), (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, 0 < z i) →
      0 ≤ hilbertDist hn x y ∧
      (hilbertDist hn x y = 0 ↔ ∃ c : ℝ, 0 < c ∧ x = c • y) ∧
      hilbertDist hn x y = hilbertDist hn y x ∧
      hilbertDist hn x z ≤ hilbertDist hn x y + hilbertDist hn y z ∧
      ∀ a b : ℝ, 0 < a → 0 < b →
        hilbertDist hn (a • x) (b • y) = hilbertDist hn x y) ∧
    (∀ (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0 < A i j) →
      let κ := Real.tanh (birkhoffDiam hn A / 4)
      0 ≤ κ ∧ κ < 1 ∧
      (∀ (x y : Fin n → ℝ), (∀ i, 0 < x i) → (∀ i, 0 < y i) →
        hilbertDist hn (A.mulVec x) (A.mulVec y) ≤ κ * hilbertDist hn x y) ∧
      ∃ (lam : ℝ) (v : Fin n → ℝ),
        0 < lam ∧ (∀ i, 0 < v i) ∧ ∑ i, v i = 1 ∧ A.mulVec v = lam • v ∧
        (∀ (mu : ℝ) (w : Fin n → ℝ), (∀ i, 0 < w i) → A.mulVec w = mu • w →
          mu = lam ∧ ∃ c : ℝ, 0 < c ∧ w = c • v) ∧
        (∀ (x : Fin n → ℝ), (∀ i, 0 < x i) →
          (∀ t : ℕ, hilbertDist hn ((A.mulVec)^[t] x) v ≤ κ ^ t * hilbertDist hn x v) ∧
          hilbertMin hn (A.mulVec x) x ≤ lam ∧ lam ≤ hilbertMax hn (A.mulVec x) x))

theorem turing_instability_1952 (a b c d D1 D2 : ℝ) (hD1 : 0 < D1) (hD2 : 0 < D2)
    (htr : a + d < 0) (hdet : 0 < a * d - b * c) :
    let trA := a + d
    let detA := a * d - b * c
    let β := D2 * a + D1 * d
    let qStar := β / (2 * D1 * D2)
    (∀ q : ℝ, (turingMat a b c d D1 D2 q).trace = trA - q * (D1 + D2) ∧
      (turingMat a b c d D1 D2 q).det = D1 * D2 * q ^ 2 - β * q + detA) ∧
    ((∃ q : ℝ, 0 < q ∧ (turingMat a b c d D1 D2 q).det < 0) ↔
      0 < β ∧ 4 * D1 * D2 * detA < β ^ 2) ∧
    ((∃ q : ℝ, 0 < q ∧ (turingMat a b c d D1 D2 q).det < 0) ↔
      2 * Real.sqrt (D1 * D2 * detA) < β) ∧
    (0 < β ∧ 4 * D1 * D2 * detA < β ^ 2 →
      0 < qStar ∧
      (turingMat a b c d D1 D2 qStar).det = detA - β ^ 2 / (4 * D1 * D2) ∧
      (turingMat a b c d D1 D2 qStar).det < 0 ∧
      (∀ q : ℝ, (turingMat a b c d D1 D2 qStar).det ≤ (turingMat a b c d D1 D2 q).det) ∧
      a * d < 0 ∧ b * c < 0 ∧ D1 ≠ D2 ∧ (0 < a → D1 < D2) ∧
      (let rad := Real.sqrt (β ^ 2 - 4 * D1 * D2 * detA)
       let qm := (β - rad) / (2 * D1 * D2)
       let qp := (β + rad) / (2 * D1 * D2)
       0 < qm ∧ qm < qp ∧
       ∀ q : ℝ, (turingMat a b c d D1 D2 q).det < 0 ↔ qm < q ∧ q < qp)) ∧
    (∀ q : ℝ, 0 ≤ q → (turingMat a b c d D1 D2 q).det < 0 →
      let M := turingMat a b c d D1 D2 q
      let lam := (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
      0 < lam ∧ M.trace < 0 ∧
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M.mulVec v = lam • v ∧
        ∀ (t : ℝ) (i : Fin 2),
          HasDerivAt (fun s => Real.exp (lam * s) * v i)
            (M.mulVec (fun j => Real.exp (lam * t) * v j) i) t) ∧
    (D1 = D2 → ∀ q : ℝ, 0 ≤ q →
      (turingMat a b c d D1 D2 q).trace < 0 ∧ 0 < (turingMat a b c d D1 D2 q).det)

theorem symbolic_dynamics_and_zeta :
    (∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℕ),
      (∀ m n : ℕ, wordCount M (m + n) ≤ wordCount M m * wordCount M n) ∧
      ((∀ n : ℕ, 1 ≤ wordCount M n) →
        Tendsto (fun n : ℕ => Real.log (wordCount M n : ℝ) / (n : ℝ)) atTop
          (𝓝 (sInf {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = Real.log (wordCount M m : ℝ) / (m : ℝ)})))) ∧
    (∀ (k : ℕ) (hk : 0 < k) (M : Matrix (Fin k) (Fin k) ℕ) (lam : ℝ) (v : Fin k → ℝ),
      0 < lam → (∀ i, 0 < v i) →
      (M.map (Nat.cast : ℕ → ℝ)).mulVec v = lam • v →
      Tendsto (fun n : ℕ => Real.log (wordCount M n : ℝ) / (n : ℝ)) atTop (𝓝 (Real.log lam))) ∧
    (let φ := (1 + Real.sqrt 5) / 2
     let ψ := (1 - Real.sqrt 5) / 2
     (∀ n : ℕ, wordCount goldenMat n = Nat.fib (n + 3)) ∧
     (∀ n : ℕ, ((goldenMat ^ n).trace : ℝ) = φ ^ n + ψ ^ n) ∧
     Tendsto (fun n : ℕ => Real.log (wordCount goldenMat n : ℝ) / (n : ℝ)) atTop (𝓝 (Real.log φ)) ∧
     Real.log φ < Real.log 2) ∧
    (∀ (k : ℕ) (M P : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ) (z : ℝ),
      IsUnit P → M = P * Matrix.diagonal lam * P⁻¹ →
      (∀ i : Fin k, |lam i * z| < 1) →
      HasSum (fun n : ℕ => (M ^ (n + 1)).trace * z ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        (-∑ i : Fin k, Real.log (1 - lam i * z)) ∧
      Real.exp (∑' n : ℕ, (M ^ (n + 1)).trace * z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
        ((1 - z • M).det)⁻¹) ∧
    (let φ := (1 + Real.sqrt 5) / 2
     ∀ z : ℝ, |z| < φ⁻¹ →
      Real.exp (∑' n : ℕ, ((goldenMat ^ (n + 1)).trace : ℝ) * z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
        (1 - z - z ^ 2)⁻¹)

theorem sbc_nesterov_ode_and_heavy_ball :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
       (r t0 : ℝ) (f : E → ℝ) (g : E → E) (x v : ℝ → E) (xStar : E),
      3 ≤ r → 0 < t0 →
      (∀ y : E, f y + inner ℝ (g y) (xStar - y) ≤ f xStar) →
      (∀ y : E, f xStar ≤ f y) →
      (∀ t : ℝ, t0 ≤ t → HasDerivAt x (v t) t) →
      (∀ t : ℝ, t0 ≤ t → HasDerivAt v (-(r / t) • v t - g (x t)) t) →
      (∀ t : ℝ, t0 ≤ t → HasDerivAt (fun s => f (x s)) (inner ℝ (g (x t)) (v t)) t) →
      let α := r - 1
      let u := fun t : ℝ => x t - xStar + (t / α) • v t
      let Efun := fun t : ℝ => t ^ 2 * (f (x t) - f xStar) + (α ^ 2 / 2) * ‖u t‖ ^ 2
      (∀ t : ℝ, t0 ≤ t →
        ∃ d : ℝ, HasDerivAt Efun d t ∧ d ≤ -(r - 3) * t * (f (x t) - f xStar) ∧ d ≤ 0) ∧
      (∀ t : ℝ, t0 ≤ t → f (x t) - f xStar ≤ Efun t0 / t ^ 2)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
       (γ : ℝ) (f : E → ℝ) (g : E → E) (x v : ℝ → E),
      0 ≤ γ →
      (∀ t : ℝ, HasDerivAt v (-γ • v t - g (x t)) t) →
      (∀ t : ℝ, HasDerivAt (fun s => f (x s)) (inner ℝ (g (x t)) (v t)) t) →
      ∀ t : ℝ, HasDerivAt (fun s => f (x s) + (1 / 2 : ℝ) * ‖v s‖ ^ 2) (-γ * ‖v t‖ ^ 2) t ∧
        -γ * ‖v t‖ ^ 2 ≤ 0) ∧
    (∀ (μ γ c1 c2 : ℝ), 0 < μ → 0 < γ →
      (let xCrit := fun t : ℝ => (c1 + c2 * t) * Real.exp (-Real.sqrt μ * t)
       γ = 2 * Real.sqrt μ → ∀ t : ℝ,
         deriv (deriv xCrit) t + γ * deriv xCrit t + μ * xCrit t = 0) ∧
      (γ < 2 * Real.sqrt μ →
       let ω := Real.sqrt (4 * μ - γ ^ 2) / 2
       let xUnd := fun t : ℝ => Real.exp (-(γ / 2) * t) * (c1 * Real.cos (ω * t) + c2 * Real.sin (ω * t))
       0 < ω ∧ γ / 2 < Real.sqrt μ ∧
       ∀ t : ℝ, deriv (deriv xUnd) t + γ * deriv xUnd t + μ * xUnd t = 0) ∧
      (2 * Real.sqrt μ < γ →
       let rp := (-γ + Real.sqrt (γ ^ 2 - 4 * μ)) / 2
       let rm := (-γ - Real.sqrt (γ ^ 2 - 4 * μ)) / 2
       let xOvr := fun t : ℝ => c1 * Real.exp (rp * t) + c2 * Real.exp (rm * t)
       rm < -Real.sqrt μ ∧ -Real.sqrt μ < rp ∧ rp < 0 ∧
       ∀ t : ℝ, deriv (deriv xOvr) t + γ * deriv xOvr t + μ * xOvr t = 0))

theorem birkhoff_turing_symbolic_sbc_d55_witness :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
     birkhoffPsi (by norm_num) A = 4 ∧
     Real.tanh (birkhoffDiam (by norm_num) A / 4) = 1 / 3 ∧
     A.mulVec ![1 / 2, 1 / 2] = (3 : ℝ) • ![1 / 2, 1 / 2]) ∧
    ((turingMat 1 (-2) 2 (-2) 1 16 (7 / 16)).det = -17 / 16 ∧
     (turingMat 1 (-2) 2 (-2) 1 16 0).trace = -1 ∧
     (turingMat 1 (-2) 2 (-2) 1 16 0).det = 2) ∧
    (wordCount goldenMat 3 = 8 ∧
     (goldenMat ^ 4).trace = 7 ∧
     Real.exp (∑' n : ℕ, ((goldenMat ^ (n + 1)).trace : ℝ) * (1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) = 4) ∧
    ((1 / 2 : ℝ) < Real.sqrt 1 ∧ -Real.sqrt 1 < (-4 + Real.sqrt (4 ^ 2 - 4 * 1)) / 2)

```

### `D56` — D56 (`D-20`): Hyperbolic Conservation Laws & Harten TVD, Bendixson–Dulac / Van der Pol &
*File*: `TheoryLab/NNSubRiemannian/D56BurgersShadowingErgodicAndPeskun.lean` (2053 lines | 5 theorems, 0 lemmas, 13 defs)

```lean
theorem burgers_shock_rh_lax_and_harten_tvd :
    (∀ m : ℝ, m < 0 →
      let tStar := -1 / m
      0 < tStar ∧
      (∀ t ∈ Set.Ico (0 : ℝ) tStar,
        0 < 1 + t * m ∧
        HasDerivAt (fun s : ℝ => m / (1 + s * m)) (-(m ^ 2) / (1 + t * m) ^ 2) t ∧
        -(m ^ 2) / (1 + t * m) ^ 2 < 0) ∧
      Tendsto (fun t : ℝ => m / (1 + t * m)) (nhdsWithin tStar (Set.Iio tStar)) atBot) ∧
    (∀ m t : ℝ, 0 ≤ m → 0 ≤ t →
      1 ≤ 1 + t * m ∧ 0 ≤ m / (1 + t * m) ∧ m / (1 + t * m) ≤ m) ∧
    (∀ (f : ℝ → ℝ) (uL uR s a b t : ℝ), uL ≠ uR → a < s * t → s * t < b →
      (HasDerivAt (fun τ : ℝ => ∫ x in a..b, if x < s * τ then uL else uR) (f uL - f uR) t ↔
        s = rhSpeed f uL uR)) ∧
    (∀ (f f' : ℝ → ℝ) (uL uR : ℝ),
      StrictConvexOn ℝ Set.univ f → (∀ u : ℝ, HasDerivAt f (f' u) u) → uL ≠ uR →
      (f' uR < rhSpeed f uL uR ∧ rhSpeed f uL uR < f' uL ↔ uR < uL)) ∧
    (∀ (f f' η η' η'' q : ℝ → ℝ) (uL uR : ℝ),
      (∀ u : ℝ, HasDerivAt f (f' u) u) → Continuous f' →
      (∀ u : ℝ, HasDerivAt η (η' u) u) → (∀ u : ℝ, HasDerivAt η' (η'' u) u) → Continuous η'' →
      (∀ u : ℝ, HasDerivAt q (η' u * f' u) u) →
      let s := rhSpeed f uL uR
      s * (η uL - η uR) + (q uR - q uL) =
        ∫ u in uR..uL, η'' u * (f u - f uR - s * (u - uR))) ∧
    (∀ (f f' η η' η'' q : ℝ → ℝ) (uL uR : ℝ),
      StrictConvexOn ℝ Set.univ f → (∀ u : ℝ, HasDerivAt f (f' u) u) → Continuous f' →
      (∀ u : ℝ, HasDerivAt η (η' u) u) → (∀ u : ℝ, HasDerivAt η' (η'' u) u) →
      Continuous η'' → (∀ u : ℝ, 0 < η'' u) →
      (∀ u : ℝ, HasDerivAt q (η' u * f' u) u) →
      let s := rhSpeed f uL uR
      (uR < uL → s * (η uL - η uR) + (q uR - q uL) < 0) ∧
      (uL < uR → 0 < s * (η uL - η uR) + (q uR - q uL))) ∧
    (∀ x t : ℝ, 0 < t →
      (x < 0 → burgersRaref x t = 0) ∧
      (0 < x → x < t → burgersRaref x t = x / t ∧
        HasDerivAt (fun τ : ℝ => burgersRaref x τ) (-(x / t ^ 2)) t ∧
        HasDerivAt (fun ξ : ℝ => burgersRaref ξ t) (1 / t) x ∧
        (-(x / t ^ 2)) + burgersRaref x t * (1 / t) = 0) ∧
      (t < x → burgersRaref x t = 1)) ∧
    (∀ a b t : ℝ, a < 0 → 0 < t → t < b →
      HasDerivAt (fun τ : ℝ => ∫ x in a..b, (burgersRaref x τ) ^ 2 / 2) (-1 / 3) t) ∧
    (∀ {N : ℕ} (C D u : Fin (N + 1) → ℝ),
      (∀ i, 0 ≤ C i) → (∀ i, 0 ≤ D i) → (∀ i, C i + D i ≤ 1) →
      periodicTV (hartenStep C D u) ≤ periodicTV u) ∧
    (∀ {N : ℕ} (C D u : Fin (N + 1) → ℝ) (m M : ℝ),
      (∀ i, 0 ≤ C i) → (∀ i, 0 ≤ D i) → (∀ i, C i + D (i - 1) ≤ 1) →
      (∀ i, m ≤ u i ∧ u i ≤ M) →
      ∀ i, m ≤ hartenStep C D u i ∧ hartenStep C D u i ≤ M)

theorem bendixson_dulac_lienard_and_shadowing :
    (∀ (ρF1 ρF2 Px Qy : ℝ × ℝ → ℝ) (a b c d : ℝ), a < b → c < d →
      (∀ x y : ℝ, HasDerivAt (fun x' => ρF1 (x', y)) (Px (x, y)) x) →
      (∀ x y : ℝ, HasDerivAt (fun y' => ρF2 (x, y')) (Qy (x, y)) y) →
      Continuous Px → Continuous Qy →
      (∫ x in a..b, ∫ y in c..d, (Px (x, y) + Qy (x, y))) =
        (∫ y in c..d, (ρF1 (b, y) - ρF1 (a, y))) +
        (∫ x in a..b, (ρF2 (x, d) - ρF2 (x, c))) ∧
      ((∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, 0 < Px (x, y) + Qy (x, y)) →
        (∫ y in c..d, (ρF1 (b, y) - ρF1 (a, y))) +
        (∫ x in a..b, (ρF2 (x, d) - ρF2 (x, c))) ≠ 0) ∧
      ((∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, Px (x, y) + Qy (x, y) < 0) →
        (∫ y in c..d, (ρF1 (b, y) - ρF1 (a, y))) +
        (∫ x in a..b, (ρF2 (x, d) - ρF2 (x, c))) ≠ 0)) ∧
    (∀ (V V' : ℝ → ℝ) (T : ℝ), 0 < T →
      (∀ t : ℝ, HasDerivAt V (V' t) t) → Continuous V' →
      (∀ t ∈ Set.Icc (0 : ℝ) T, V' t ≤ 0) →
      (∃ t ∈ Set.Ioo (0 : ℝ) T, V' t < 0) →
      V T ≠ V 0) ∧
    (∀ (x y x' y' : ℝ → ℝ) (μ : ℝ),
      (∀ t : ℝ, HasDerivAt x (x' t) t ∧ HasDerivAt y (y' t) t ∧
        x' t = y t ∧ y' t = -x t + μ * (1 - x t ^ 2) * y t) →
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => (x s ^ 2 + y s ^ 2) / 2)
        (μ * (1 - x t ^ 2) * y t ^ 2) t) ∧
    (∀ (x y : ℝ → ℝ) (μ T : ℝ), 0 < T → μ ≠ 0 →
      (∀ t : ℝ, HasDerivAt x (y t) t ∧ HasDerivAt y (-x t + μ * (1 - x t ^ 2) * y t) t) →
      Continuous (fun t : ℝ => (1 - x t ^ 2) * y t ^ 2) →
      x T = x 0 → y T = y 0 →
      (∫ t in (0 : ℝ)..T, (1 - x t ^ 2) * y t ^ 2) = 0 ∧
      ((∀ t ∈ Set.Icc (0 : ℝ) T, |x t| < 1) → ∀ t ∈ Set.Icc (0 : ℝ) T, y t = 0) ∧
      ((∀ t ∈ Set.Icc (0 : ℝ) T, 1 < |x t|) → ∀ t ∈ Set.Icc (0 : ℝ) T, y t = 0)) ∧
    (∀ r : ℝ, vdpHarmonicIntegral r = Real.pi * (1 - r ^ 2 / 4) ∧
      (0 < r → r < 2 → 0 < vdpHarmonicIntegral r) ∧
      (r = 2 → vdpHarmonicIntegral r = 0) ∧
      (2 < r → vdpHarmonicIntegral r < 0)) ∧
    (∀ {X : Type*} [MetricSpace X] [CompleteSpace X]
      (f : X → X) (lam ε : ℝ), 1 < lam → 0 ≤ ε →
      Function.Surjective f →
      (∀ x y : X, lam * dist x y ≤ dist (f x) (f y)) →
      ∀ x : ℕ → X, (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ ε) →
      ∃! y0 : X, ∀ n : ℕ, dist (f^[n] y0) (x n) ≤ ε / (lam - 1)) ∧
    (∀ {Xs Xu : Type*} [MetricSpace Xs] [CompleteSpace Xs]
      [MetricSpace Xu] [CompleteSpace Xu]
      (fs : Xs → Xs) (fu : Xu → Xu) (μ ε : ℝ), 0 ≤ μ → μ < 1 → 0 ≤ ε →
      (∀ a b : Xs, dist (fs a) (fs b) ≤ μ * dist a b) →
      Function.Surjective fu →
      (∀ a b : Xu, dist a b ≤ μ * dist (fu a) (fu b)) →
      ∀ (xs : ℤ → Xs) (xu : ℤ → Xu),
      (∀ n : ℤ, dist (fs (xs n)) (xs (n + 1)) ≤ ε) →
      (∀ n : ℤ, dist (fu (xu n)) (xu (n + 1)) ≤ ε) →
      ∃! y : ℤ → Xs × Xu,
        (∀ n : ℤ, y (n + 1) = (fs (y n).1, fu (y n).2)) ∧
        (∀ n : ℤ, dist (y n).1 (xs n) ≤ ε / (1 - μ) ∧
          dist (y n).2 (xu n) ≤ μ * ε / (1 - μ))) ∧
    (∀ lam ε : ℝ, 1 < lam → 0 ≤ ε →
      let f : ℝ → ℝ := fun x => lam * x
      let x : ℕ → ℝ := fun n => ε * (lam ^ n - 1) / (lam - 1)
      let y0 : ℝ := ε / (lam - 1)
      (∀ n : ℕ, dist (f (x n)) (x (n + 1)) = ε) ∧
      (∀ n : ℕ, dist (f^[n] y0) (x n) = ε / (lam - 1)))

theorem poincare_recurrence_hopf_ergodic_and_rotation :
    (∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (T : α → α) (A : Set α), MeasurePreserving T μ μ → MeasurableSet A →
      μ (A ∩ {x : α | ∀ n : ℕ, 1 ≤ n → T^[n] x ∉ A}) = 0 ∧
      μ (A ∩ {x : α | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → T^[n] x ∉ A}) = 0) ∧
    (∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (T : α → α) (f : α → ℝ) (N : ℕ), MeasurePreserving T μ μ → Measurable f → Integrable f μ →
      (∀ x : α, 0 < ergMaxPos T f N x ↔ ∃ k ∈ Finset.Icc 1 N, 0 < ergSum T f k x) ∧
      0 ≤ ∫ x in {x : α | 0 < ergMaxPos T f N x}, f x ∂μ) ∧
    (∀ (f : ℝ → ℝ), Monotone f → (∀ x : ℝ, f (x + 1) = f x + 1) →
      Tendsto (fun n : ℕ => circleSupDisp f n / (n : ℝ)) atTop (nhds (rotationNumber f)) ∧
      (∀ (n : ℕ) (x : ℝ), 1 ≤ n → |(f^[n] x - x) / (n : ℝ) - rotationNumber f| ≤ 1 / (n : ℝ)) ∧
      (∀ x : ℝ, Tendsto (fun n : ℕ => (f^[n] x - x) / (n : ℝ)) atTop (nhds (rotationNumber f))) ∧
      (∀ k : ℕ, 1 ≤ k → rotationNumber (f^[k]) = (k : ℝ) * rotationNumber f) ∧
      (∀ (x : ℝ) (p : ℤ) (q : ℕ), 1 ≤ q → f^[q] x = x + p →
        rotationNumber f = (p : ℝ) / (q : ℝ)) ∧
      (Irrational (rotationNumber f) →
        ∀ (x : ℝ) (p : ℤ) (q : ℕ), 1 ≤ q → f^[q] x ≠ x + p)) ∧
    (∀ (f g h : ℝ → ℝ),
      Monotone f → (∀ x : ℝ, f (x + 1) = f x + 1) →
      Monotone g → (∀ x : ℝ, g (x + 1) = g x + 1) →
      Monotone h → (∀ x : ℝ, h (x + 1) = h x + 1) →
      (∀ x : ℝ, h (f x) = g (h x)) →
      rotationNumber f = rotationNumber g)

theorem fisher_ess_wright_fisher_and_peskun :
    (∀ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (p : ℝ → Fin n → ℝ) (t : ℝ),
      Wᵀ = W → ∑ i : Fin n, p t i = 1 →
      (∀ i : Fin n, HasDerivAt (fun s => p s i)
        (p t i * ((W.mulVec (p t)) i - p t ⬝ᵥ W.mulVec (p t))) t) →
      let wbar := fun s => p s ⬝ᵥ W.mulVec (p s)
      let varW := ∑ i : Fin n, p t i * ((W.mulVec (p t)) i - wbar t) ^ 2
      HasDerivAt wbar (2 * varW) t ∧
      ((∀ i, 0 ≤ p t i) → 0 ≤ 2 * varW)) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (pStar : Fin n → ℝ) (p : ℝ → Fin n → ℝ) (t : ℝ),
      (∀ i, 0 ≤ pStar i) → ∑ i, pStar i = 1 →
      (∀ i, 0 < pStar i → 0 < p t i) →
      (∀ i, HasDerivAt (fun s => p s i)
        (p t i * ((A.mulVec (p t)) i - p t ⬝ᵥ A.mulVec (p t))) t) →
      HasDerivAt (fun s => ∑ i : Fin n, if 0 < pStar i then -pStar i * Real.log (p s i) else 0)
        (p t ⬝ᵥ A.mulVec (p t) - pStar ⬝ᵥ A.mulVec (p t)) t) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (pStar : Fin n → ℝ),
      (∀ i, 0 ≤ pStar i) → ∑ i, pStar i = 1 →
      (∀ q : Fin n → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → q ≠ pStar →
        q ⬝ᵥ A.mulVec pStar ≤ pStar ⬝ᵥ A.mulVec pStar ∧
        (q ⬝ᵥ A.mulVec pStar = pStar ⬝ᵥ A.mulVec pStar →
          q ⬝ᵥ A.mulVec q < pStar ⬝ᵥ A.mulVec q)) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → p ≠ pStar →
        (∑ i : Fin n, |p i - pStar i|) < δ → p ⬝ᵥ A.mulVec p < pStar ⬝ᵥ A.mulVec p) ∧
    (∀ V C : ℝ, 0 < V → 0 < C →
      let A : Matrix (Fin 2) (Fin 2) ℝ := ![![(V - C) / 2, V], ![0, V / 2]]
      (V < C → ∀ q : Fin 2 → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → q ≠ ![V / C, 1 - V / C] →
        q ⬝ᵥ A.mulVec ![V / C, 1 - V / C] = (![V / C, 1 - V / C] : Fin 2 → ℝ) ⬝ᵥ A.mulVec ![V / C, 1 - V / C] ∧
        q ⬝ᵥ A.mulVec q < (![V / C, 1 - V / C] : Fin 2 → ℝ) ⬝ᵥ A.mulVec q) ∧
      (C ≤ V → ∀ q : Fin 2 → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → q ≠ ![1, 0] →
        q ⬝ᵥ A.mulVec ![1, 0] ≤ (![1, 0] : Fin 2 → ℝ) ⬝ᵥ A.mulVec ![1, 0] ∧
        (q ⬝ᵥ A.mulVec ![1, 0] = (![1, 0] : Fin 2 → ℝ) ⬝ᵥ A.mulVec ![1, 0] →
          q ⬝ᵥ A.mulVec q < (![1, 0] : Fin 2 → ℝ) ⬝ᵥ A.mulVec q))) ∧
    (∀ (M : ℕ) (p : ℝ), 1 ≤ M →
      ∑ k ∈ Finset.range (M + 1), binomPMF M p k = 1 ∧
      ∑ k ∈ Finset.range (M + 1), ((k : ℝ) / M) * binomPMF M p k = p ∧
      ∑ k ∈ Finset.range (M + 1),
        (2 * ((k : ℝ) / M) * (1 - (k : ℝ) / M)) * binomPMF M p k =
        (1 - 1 / (M : ℝ)) * (2 * p * (1 - p))) ∧
    (∀ s p : ℝ,
      kimuraFix s 0 = 0 ∧ kimuraFix s 1 = 1 ∧
      HasDerivAt (fun q => kimuraFix s q)
        (if s = 0 then 1 else 2 * s * Real.exp (-2 * s * p) / (1 - Real.exp (-2 * s))) p ∧
      HasDerivAt (fun q => if s = 0 then 1 else 2 * s * Real.exp (-2 * s * q) / (1 - Real.exp (-2 * s)))
        (if s = 0 then 0 else -4 * s ^ 2 * Real.exp (-2 * s * p) / (1 - Real.exp (-2 * s))) p ∧
      (1 / 2 : ℝ) * (if s = 0 then 0 else -4 * s ^ 2 * Real.exp (-2 * s * p) / (1 - Real.exp (-2 * s))) +
        s * (if s = 0 then 1 else 2 * s * Real.exp (-2 * s * p) / (1 - Real.exp (-2 * s))) = 0 ∧
      Tendsto (fun σ : ℝ => kimuraFix σ p) (nhds 0) (nhds p) ∧
      (0 < s → 0 < p → p < 1 → p < kimuraFix s p)) ∧
    (∀ {S : Type*} [Fintype S] (π : S → ℝ) (P1 P2 : S → S → ℝ),
      (∀ x, 0 < π x) →
      (∀ x y, 0 ≤ P1 x y) → (∀ x, ∑ y : S, P1 x y = 1) → (∀ x y, π x * P1 x y = π y * P1 y x) →
      (∀ x y, 0 ≤ P2 x y) → (∀ x, ∑ y : S, P2 x y = 1) → (∀ x y, π x * P2 x y = π y * P2 y x) →
      (∀ x y, x ≠ y → P2 x y ≤ P1 x y) →
      (∀ f : S → ℝ, TheoryLab.NNSubRiemannian.D45.dirichlet P2 π f ≤
        TheoryLab.NNSubRiemannian.D45.dirichlet P1 π f) ∧
      (∀ (f g1 g2 : S → ℝ),
        (∀ x, g1 x - TheoryLab.NNSubRiemannian.D45.markovApply P1 g1 x = f x) →
        (∀ x, g2 x - TheoryLab.NNSubRiemannian.D45.markovApply P2 g2 x = f x) →
        2 * TheoryLab.NNSubRiemannian.D45.piInner π f g1 - TheoryLab.NNSubRiemannian.D45.piInner π f f ≤
        2 * TheoryLab.NNSubRiemannian.D45.piInner π f g2 - TheoryLab.NNSubRiemannian.D45.piInner π f f)) ∧
    (∀ {S : Type*} [Fintype S] [DecidableEq S] (π : S → ℝ) (Q α : S → S → ℝ),
      (∀ x, 0 < π x) →
      (∀ x y, 0 ≤ Q x y) → (∀ x, ∑ y : S, Q x y = 1) →
      (∀ x y, 0 ≤ α x y ∧ α x y ≤ 1) →
      (∀ x y, π x * Q x y * α x y = π y * Q y x * α y x) →
      (∀ x, ∑ y : S, mhKernel π Q x y = 1) ∧
      (∀ x y, π x * mhKernel π Q x y = π y * mhKernel π Q y x) ∧
      (∀ x y, x ≠ y → Q x y * α x y ≤ mhKernel π Q x y) ∧
      (∀ r : ℝ, 0 < r → r / (1 + r) < min 1 r))

theorem burgers_shadowing_ergodic_peskun_d56_witness :
    ((let f : ℝ → ℝ := fun u => u ^ 2 / 2
      let η : ℝ → ℝ := fun u => u ^ 2 / 2
      let q : ℝ → ℝ := fun u => u ^ 3 / 3
      rhSpeed f 1 0 = 1 / 2 ∧
      rhSpeed f 1 0 * (η 1 - η 0) + (q 0 - q 1) = -1 / 12 ∧
      rhSpeed f 0 1 * (η 0 - η 1) + (q 1 - q 0) = 1 / 12) ∧
    (vdpHarmonicIntegral 1 = 3 * Real.pi / 4 ∧
     vdpHarmonicIntegral 2 = 0 ∧
     vdpHarmonicIntegral 3 = -5 * Real.pi / 4) ∧
    (1 / 2 < kimuraFix 1 (1 / 2)) ∧
    (let π : Fin 2 → ℝ := ![1 / 3, 2 / 3]
     let Q : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
     let barker : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else π j / (π i + π j)
     let f : Fin 2 → ℝ := ![2, -1]
     mhKernel π Q 1 0 = 1 / 2 ∧ barker 1 0 = 1 / 3 ∧
     TheoryLab.NNSubRiemannian.D45.dirichlet barker π f <
       TheoryLab.NNSubRiemannian.D45.dirichlet (mhKernel π Q) π f))

```

### `D57` — D57 (`D-21` | NEW Level-2 Frontier — Opening Tier-21 Pillar `D`, 253rd Lean File!)
*File*: `TheoryLab/NNSubRiemannian/D57LaSalleMehlerJacksonNoether.lean` (3142 lines | 4 theorems, 0 lemmas, 17 defs)

```lean
theorem barbalat_lasalle_chetaev_and_damped_pendulum :
    (∀ (f : ℝ → ℝ) (L : ℝ),
      UniformContinuousOn f (Ici 0) →
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T) →
      Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 L) →
      Tendsto f atTop (𝓝 0)) ∧
    (∀ (f f' : ℝ → ℝ) (M L : ℝ),
      0 ≤ M →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t) →
      (∀ t : ℝ, 0 ≤ t → |f' t| ≤ M) →
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T) →
      Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 L) →
      Tendsto f atTop (𝓝 0)) ∧
    (∀ {E : Type*} [MetricSpace E] (K : Set E) (φ : ℝ → E → E) (x₀ : E) (V Vdot : E → ℝ),
      IsCompact K →
      (∀ s : ℝ, 0 ≤ s → Continuous (φ s)) →
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → φ (s + t) x₀ = φ s (φ t x₀)) →
      (∀ y ∈ K, φ 0 y = y) →
      (∀ t : ℝ, 0 ≤ t → φ t x₀ ∈ K) →
      ContinuousOn V K →
      AntitoneOn (fun t => V (φ t x₀)) (Ici 0) →
      (∀ y ∈ K, HasDerivAt (fun s => V (φ s y)) (Vdot y) 0) →
      let x := fun t => φ t x₀
      (∃ L : ℝ,
        Tendsto (fun t => V (x t)) atTop (𝓝 L) ∧
        (omegaLimit x).Nonempty ∧
        omegaLimit x ⊆ K ∧
        (∀ y ∈ omegaLimit x, V y = L ∧ Vdot y = 0) ∧
        (∀ y ∈ omegaLimit x, ∀ s : ℝ, 0 ≤ s → φ s y ∈ omegaLimit x) ∧
        (∀ M : Set E,
          (∀ S : Set E, S ⊆ {y ∈ K | Vdot y = 0} →
            (∀ y ∈ S, ∀ s : ℝ, 0 ≤ s → φ s y ∈ S) → S ⊆ M) →
          omegaLimit x ⊆ M ∧ Tendsto (fun t => Metric.infDist (x t) M) atTop (𝓝 0)))) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (r : ℝ) (U : Set E) (V Vdot : E → ℝ) (x : ℝ → E),
      0 < r → IsCompact (Metric.closedBall (0 : E) r) → IsOpen U →
      ContinuousOn V (Metric.closedBall (0 : E) r) →
      ContinuousOn Vdot (Metric.closedBall (0 : E) r) →
      (∀ y ∈ frontier U ∩ Metric.closedBall (0 : E) r, V y ≤ 0) →
      (∀ y ∈ U ∩ Metric.closedBall (0 : E) r, 0 < V y → 0 < Vdot y) →
      x 0 ∈ U ∩ Metric.closedBall (0 : E) r → 0 < V (x 0) →
      ContinuousOn x (Ici 0) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => V (x s)) (Vdot (x t)) t) →
      ∃ T : ℝ, 0 < T ∧ r < ‖x T‖) ∧
    (∀ (c g : ℝ) (θ ω : ℝ → ℝ), 0 < c → 0 < g →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt θ (ω t) t ∧ HasDerivAt ω (-c * ω t - g * Real.sin (θ t)) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => pendulumEnergy g (θ s) (ω s)) (-c * (ω t) ^ 2) t) ∧
      Tendsto ω atTop (𝓝 0) ∧
      Tendsto (fun t => Real.sin (θ t)) atTop (𝓝 0) ∧
      ∃ k : ℤ, Tendsto θ atTop (𝓝 ((k : ℝ) * Real.pi)))

theorem ou_fokker_planck_hermite_and_mehler :
    (∀ n : ℕ, (hermiteProb (n + 1)).derivative = (n + 1 : ℝ) • hermiteProb n) ∧
    (∀ n : ℕ, ∀ x : ℝ,
      ouGen (fun y => (hermiteProb n).eval y) x = -(n : ℝ) * (hermiteProb n).eval x) ∧
    (∀ f : ℝ → ℝ, ∀ x : ℝ,
      (∀ y, DifferentiableAt ℝ f y) → DifferentiableAt ℝ (deriv f) x →
      fpGen (fun y => f y * stdGaussPdf y) x = ouGen f x * stdGaussPdf x) ∧
    (∀ n : ℕ, ∀ x : ℝ,
      fpGen (fun y => (hermiteProb n).eval y * stdGaussPdf y) x =
        -(n : ℝ) * ((hermiteProb n).eval x * stdGaussPdf x)) ∧
    (∀ m n : ℕ,
      ∫ x : ℝ, (hermiteProb m).eval x * (hermiteProb n).eval x * stdGaussPdf x =
        if m = n then (Nat.factorial n : ℝ) else 0) ∧
    (∀ t x : ℝ, 0 < t → ∫ y : ℝ, mehlerK t x y = 1) ∧
    (∀ t x y : ℝ, stdGaussPdf x * mehlerK t x y = stdGaussPdf y * mehlerK t y x) ∧
    (∀ s t x z : ℝ, 0 < s → 0 < t →
      ∫ y : ℝ, mehlerK s x y * mehlerK t y z = mehlerK (s + t) x z) ∧
    (∀ t x y : ℝ, 0 < t →
      HasDerivAt (fun s => mehlerK s x y) (ouGen (fun z => mehlerK t z y) x) t ∧
      HasDerivAt (fun s => mehlerK s x y) (fpGen (fun z => mehlerK t x z) y) t) ∧
    (∀ t : ℝ, 0 < t → ∀ n : ℕ, ∀ x : ℝ,
      ouSemigroup t (fun y => (hermiteProb n).eval y) x =
        Real.exp (-(n : ℝ) * t) * (hermiteProb n).eval x) ∧
    (∀ t : ℝ, 0 < t → ∀ N : ℕ, ∀ c : ℕ → ℝ, c 0 = 0 →
      let f := fun x : ℝ => ∑ k ∈ Finset.range (N + 1), c k * (hermiteProb k).eval x
      (∫ x : ℝ, (ouSemigroup t f x) ^ 2 * stdGaussPdf x) ≤
        Real.exp (-2 * t) * ∫ x : ℝ, (f x) ^ 2 * stdGaussPdf x) ∧
    (∀ t : ℝ, 0 < t → ∀ f : ℝ → ℝ, AEStronglyMeasurable f volume →
      Integrable (fun x : ℝ => (f x) ^ 2 * stdGaussPdf x) →
      (∫ x : ℝ, (ouSemigroup t f x) ^ 2 * stdGaussPdf x) ≤
        ∫ x : ℝ, (f x) ^ 2 * stdGaussPdf x)

theorem birth_death_jackson_and_ehrenfest :
    (∀ (N : ℕ) (lam mu : Fin N → ℝ), (∀ i, 0 < lam i) → (∀ i, 0 < mu i) →
      let w := bdWeight lam mu
      let Z := ∑ k : Fin (N + 1), w k
      let π := fun k : Fin (N + 1) => w k / Z
      (0 < Z ∧ ∑ k : Fin (N + 1), π k = 1) ∧
      (∀ i : Fin N, π i.castSucc * lam i = π i.succ * mu i) ∧
      (∀ π' : Fin (N + 1) → ℝ, (∑ k, π' k = 1) →
        (∀ i : Fin N, π' i.castSucc * lam i = π' i.succ * mu i) → π' = π)) ∧
    (∀ (lam mu : ℝ), 0 < lam → 0 < mu → lam < mu →
      let ρ := lam / mu
      (∀ n : ℕ, D51.mm1Pi ρ n * lam = D51.mm1Pi ρ (n + 1) * mu) ∧
      HasSum (D51.mm1Pi ρ) 1) ∧
    (∀ (N : ℕ) (p : ℝ), 1 ≤ N → 0 < p → p < 1 →
      gamblerProb N p 0 = 0 ∧ gamblerProb N p N = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k < N →
        gamblerProb N p k = p * gamblerProb N p (k + 1) + (1 - p) * gamblerProb N p (k - 1)) ∧
      (∀ h : ℕ → ℝ, h 0 = 0 → h N = 1 →
        (∀ k : ℕ, 1 ≤ k → k < N → h k = p * h (k + 1) + (1 - p) * h (k - 1)) →
        ∀ k ≤ N, h k = gamblerProb N p k) ∧
      gamblerTime N p 0 = 0 ∧ gamblerTime N p N = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k < N →
        gamblerTime N p k = 1 + p * gamblerTime N p (k + 1) + (1 - p) * gamblerTime N p (k - 1))) ∧
    (∀ {M : ℕ} (γ μ lam : Fin M → ℝ) (P : Fin M → Fin M → ℝ),
      (∀ i, 0 ≤ γ i) → (∀ i, 0 < μ i) →
      (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j : Fin M, P i j ≤ 1) →
      (∀ j, lam j = γ j + ∑ i : Fin M, lam i * P i j) →
      (∀ j, 0 ≤ lam j ∧ lam j < μ j) →
      let ρ := fun i => lam i / μ i
      let π := jacksonPi ρ
      HasSum π 1 ∧
      (∀ n : Fin M → ℕ,
        ((∑ i : Fin M, γ i) + ∑ i : Fin M, if 0 < n i then μ i else 0) * π n =
          (∑ i : Fin M, if 0 < n i then γ i * π (decState n i) else 0) +
          (∑ i : Fin M, μ i * (1 - ∑ j : Fin M, P i j) * π (incState n i)) +
          (∑ i : Fin M, ∑ j : Fin M, if 0 < n j then μ i * P i j * π (shiftState n i j) else 0)) ∧
      (∀ lam' : Fin M → ℝ, (∀ i, ∑ j : Fin M, P i j < 1) →
        (∀ j, lam' j = γ j + ∑ i : Fin M, lam' i * P i j) → lam' = lam) ∧
      (∑ i : Fin M, ρ i / (1 - ρ i) = ∑ i : Fin M, ∑' k : ℕ, (k : ℝ) * D51.mm1Pi (ρ i) k)) ∧
    (∀ (N : ℕ), 1 ≤ N →
      (∀ k j : Fin (N + 1), 0 ≤ ehrenfestP N k j) ∧
      (∀ k : Fin (N + 1), ∑ j : Fin (N + 1), ehrenfestP N k j = 1) ∧
      (∀ k j : Fin (N + 1), ehrenfestPi N k * ehrenfestP N k j = ehrenfestPi N j * ehrenfestP N j k) ∧
      (∀ f : Fin (N + 1) → ℝ,
        (2 / (N : ℝ)) * D45.piVar (ehrenfestPi N) f ≤
          D45.dirichlet (ehrenfestP N) (ehrenfestPi N) f) ∧
      (let g1 : Fin (N + 1) → ℝ := fun k => 2 * (k : ℝ) - (N : ℝ)
       (∀ k : Fin (N + 1),
         D45.markovApply (ehrenfestP N) g1 k = (1 - 2 / (N : ℝ)) * g1 k) ∧
       D45.dirichlet (ehrenfestP N) (ehrenfestPi N) g1 =
         (2 / (N : ℝ)) * D45.piVar (ehrenfestPi N) g1))

theorem euler_lagrange_noether_kepler_and_roughgarden_tardos :
    (∀ (a b : ℝ) (g : ℝ → ℝ), a < b → ContinuousOn g (Icc a b) →
      (∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η a = 0 → η b = 0 → ∫ t in a..b, g t * η t = 0) →
      ∀ t ∈ Icc a b, g t = 0) ∧
    (∀ (a b : ℝ) (F dF : ℝ → ℝ → ℝ), a < b →
      (∀ ε ∈ Icc (-1 : ℝ) 1, IntervalIntegrable (fun t => F ε t) volume a b) →
      (∀ t ∈ Icc a b, ∀ s ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun r => F r t) (dF s t) s) →
      ContinuousOn (Function.uncurry dF) (Icc (-1 : ℝ) 1 ×ˢ Icc a b) →
      HasDerivAt (fun ε => ∫ t in a..b, F ε t) (∫ t in a..b, dF 0 t) 0) ∧
    (∀ (a b : ℝ) (Lq Lv dLv : ℝ → ℝ),
      a < b →
      (∀ t ∈ Icc a b, HasDerivAt Lv (dLv t) t) →
      ContinuousOn Lq (Icc a b) → ContinuousOn Lv (Icc a b) → ContinuousOn dLv (Icc a b) →
      (∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η a = 0 → η b = 0 →
        ∫ t in a..b, (Lq t * η t + Lv t * deriv η t) = 0) →
      ∀ t ∈ Icc a b, Lq t = dLv t) ∧
    (∀ (L₀ : ℝ → ℝ → ℝ) (q q' Lq Lv dLv : ℝ → ℝ) (t : ℝ),
      HasDerivAt q (q' t) t → HasDerivAt q' (deriv q' t) t →
      HasDerivAt (fun s => L₀ (q s) (q' s)) (Lq t * q' t + Lv t * deriv q' t) t →
      HasDerivAt Lv (dLv t) t → Lq t = dLv t →
      HasDerivAt (fun s => q' s * Lv s - L₀ (q s) (q' s)) 0 t) ∧
    (∀ {n : ℕ} (Lq Lv dLv ξ dξ : Fin n → ℝ → ℝ) (K dK : ℝ → ℝ) (t : ℝ),
      (∀ i, HasDerivAt (Lv i) (dLv i t) t) →
      (∀ i, HasDerivAt (ξ i) (dξ i t) t) →
      HasDerivAt K (dK t) t →
      (∀ i, Lq i t = dLv i t) →
      (∑ i : Fin n, (Lq i t * ξ i t + Lv i t * dξ i t)) = dK t →
      HasDerivAt (fun s => (∑ i : Fin n, Lv i s * ξ i s) - K s) 0 t) ∧
    (∀ (x y vx vy f : ℝ → ℝ) (r θ dr dθ : ℝ → ℝ) (a b : ℝ),
      (∀ t : ℝ, HasDerivAt x (vx t) t ∧ HasDerivAt y (vy t) t ∧
        HasDerivAt vx (f t * x t) t ∧ HasDerivAt vy (f t * y t) t) →
      (∀ t : ℝ, HasDerivAt (fun s => x s * vy s - y s * vx s) 0 t) ∧
      (∀ t : ℝ, x t * vy t - y t * vx t = x a * vy a - y a * vx a) ∧
      ((∀ t : ℝ, x t = r t * Real.cos (θ t) ∧ y t = r t * Real.sin (θ t) ∧
          HasDerivAt r (dr t) t ∧ HasDerivAt θ (dθ t) t ∧
          vx t = dr t * Real.cos (θ t) - r t * Real.sin (θ t) * dθ t ∧
          vy t = dr t * Real.sin (θ t) + r t * Real.cos (θ t) * dθ t) →
        ∀ t : ℝ,
          (1 / 2 : ℝ) * (r t) ^ 2 * dθ t = (1 / 2 : ℝ) * (x a * vy a - y a * vx a) ∧
          ∫ s in a..b, (1 / 2 : ℝ) * (r s) ^ 2 * dθ s =
            ((x a * vy a - y a * vx a) / 2) * (b - a))) ∧
    (∀ {E : Type*} (S : Finset E) (a b u v : E → ℝ),
      (∀ e ∈ S, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ u e ∧ 0 ≤ v e) →
      (∑ e ∈ S, (a e * u e + b e) * (u e - v e) ≤ 0) →
      (∑ e ∈ S, (a e * u e + b e) * u e) ≤ (4 / 3 : ℝ) * ∑ e ∈ S, (a e * v e + b e) * v e) ∧
    (∀ (c x y z x' y' z' : ℝ), 0 ≤ c →
      D51.IsBraessWardrop c x y z → D51.IsBraessFlow x' y' z' →
      D51.braessTotalLatency c x y z ≤ (4 / 3 : ℝ) * D51.braessTotalLatency c x' y' z') ∧
    (pendulumEnergy 1 0 1 = 1 / 2 ∧
     (hermiteProb 0 = 1 ∧ hermiteProb 1 = Polynomial.X ∧
      hermiteProb 2 = Polynomial.X ^ 2 - 1 ∧
      ouGen (fun x => (hermiteProb 3).eval x) 2 = -3 * (hermiteProb 3).eval 2 ∧
      ∫ x : ℝ, (hermiteProb 2).eval x * (hermiteProb 2).eval x * stdGaussPdf x = 2) ∧
     (gamblerProb 4 (1 / 2) 1 = 1 / 4 ∧ gamblerProb 4 (2 / 3) 1 = 8 / 15 ∧
      (∑ i : Fin 2, (![1 / 2, 1 / 4] : Fin 2 → ℝ) i / (1 - ![1 / 2, 1 / 4] i)) = 4 / 3) ∧
     (D51.IsBraessWardrop 0 0 0 1 ∧ D51.braessTotalLatency 0 0 0 1 = 2 ∧
      D51.braessTotalLatency 0 (1 / 2) (1 / 2) 0 = 3 / 2 ∧
      (2 : ℝ) = (4 / 3 : ℝ) * (3 / 2 : ℝ)))

```
