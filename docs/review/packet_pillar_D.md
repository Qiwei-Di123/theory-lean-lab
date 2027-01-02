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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `3836599`, committed `2027-01-02 12:23:55 +0000`)
- **Generated**: `2027-01-02 12:30 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 378 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `378` Lean files (`412,812` lines), **`2829`** public `theorem` declarations, **`2093`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=61 (Architecture) | `O`=70 (Optimizers) | `D`=63 (Dynamics & Generalization) | `M`=58 (Macro Effective Theory) | Base=95

---
## All 63 Modules in Pillar `D` — Exact Lean Theorem Signatures (Proof Bodies Stripped)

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

### `D24` — D36 (`D-8` | Level-2 Frontier: Self-Supervised / Contrastive Learning & BYOL Anti-Collapse): — Hyperspherical InfoNCE Alignment-Uniformity, Simplex ETF Optimality, Dimensional-Coll
*File*: `TheoryLab/NNSubRiemannian/D24ContrastiveETFAndBYOL.lean` (718 lines | 5 theorems, 4 lemmas, 4 defs)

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

### `D25` — D37 (`D-9` | Level-2 Frontier: Multi-Agent, Self-Play & Game-Theoretic Training Dynamics): — Bilinear Min-Max Games — Simultaneous-GDA Blowup, Continuous Hamiltonian Conservation, 
*File*: `TheoryLab/NNSubRiemannian/D25BilinearMinMaxAndExtragradient.lean` (869 lines | 8 theorems, 11 lemmas, 8 defs)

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

### `D26` — D38 (`D-6` | Level-2 Frontier: True Multi-Step Nonlinear Feature Learning & Circuit Formation): — 2-Layer Quadratic XOR Phase-Transition ODE, `k`-Sparse Parity Orthonormality, — 4-
*File*: `TheoryLab/NNSubRiemannian/D26NonlinearCircuitsXORParityAndFourier.lean` (829 lines | 5 theorems, 0 lemmas, 14 defs)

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

### `D27` — D39 (`D-7` | Level-2 Frontier: Distribution Shift, OOD Generalization, Calibration & Spurious Shortcuts): — Spurious-Shortcut ERM vs. Group-DRO Minimax Optimality, Covariate/Label-
*File*: `TheoryLab/NNSubRiemannian/D27DistributionShiftDROAndCalibration.lean` (762 lines | 5 theorems, 0 lemmas, 7 defs)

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

### `D28` — D40 (`D-9` | Level-2 Deepening toward `SOLID`: Multi-Agent & Game-Theoretic Training Dynamics): — Exact Potential Games, Hedge/MWU Hoeffding Regret & Zero-Sum Minimax Convergence, 
*File*: `TheoryLab/NNSubRiemannian/D28PotentialHedgeReplicatorAndOMWU.lean` (1822 lines | 6 theorems, 13 lemmas, 23 defs)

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

### `D29` — D41 (`D-8` | Level-2 Deepening toward `SOLID`: Self-Supervised, Contrastive & Predictive — Representation Dynamics): — Barlow Twins / VICReg Whitening & Cubic Anti-Collapse ODE, — 
*File*: `TheoryLab/NNSubRiemannian/D29BarlowJEPAAndInfoNCESeparation.lean` (1657 lines | 4 theorems, 11 lemmas, 10 defs)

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

### `D30` — D42 (`D-6` | Level-2 Deepening): Exact Infinite-Width ReLU `TV¹` Representer Theorem, Homogeneous ReLU Noether Balance & Positive-Cone Coupled Flow, and Single-Frequency `ℤ_p` Grok
*File*: `TheoryLab/NNSubRiemannian/D30ReLUTV1NoetherAndGrokking.lean` (1165 lines | 4 theorems, 0 lemmas, 14 defs)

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

### `D31` — D43 (`D-7` | Level-2 Deepening toward `✅ SOLID`): Nonlinear Logistic Spurious-Shortcut — Equilibrium & Dynamics, Multi-Class Temperature-Scaling Calibration Optimality, and — Conti
*File*: `TheoryLab/NNSubRiemannian/D31SpuriousDynamicsTempScalingAndRadonNikodym.lean` (1244 lines | 4 theorems, 0 lemmas, 19 defs)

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

### `D32` — D44 (`D-10` | New Level-2 Frontier: Deep Signal Propagation, Edge of Chaos & Dynamical Isometry): — Edge-of-Chaos Variance & Two-Sided `Θ(1/ℓ²)` ReLU Correlation Collapse, — Dynami
*File*: `TheoryLab/NNSubRiemannian/D32EdgeOfChaosIsometryAndLyapunov.lean` (918 lines | 4 theorems, 0 lemmas, 5 defs)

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

### `D33` — D45 (`D-11` | New Level-2 Frontier: Reversible Markov Mixing, Cheeger's Inequality & Cutoff Phenomena): — Dirichlet-Form Spectral Gap, Full Co-Area Cheeger `Φ²/2 ≤ γ ≤ 2Φ`, Couplin
*File*: `TheoryLab/NNSubRiemannian/D33MarkovMixingCheegerAndCutoff.lean` (1751 lines | 4 theorems, 0 lemmas, 16 defs)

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

### `D34` — D46 (`D-12` | NEW Level-2 Frontier: Statistical-Physics Phase Transitions, Curie–Weiss Mean-Field Ising, Landau Critical Exponents & Glauber Critical Slowing Down)
*File*: `TheoryLab/NNSubRiemannian/D34CurieWeissIsingLandauAndCriticalSlowing.lean` (1359 lines | 4 theorems, 19 lemmas, 5 defs)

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

### `D35` — D35 (P1 Flagship #3, Stage 1): Initial Tangent-Space XOR Hardness & Gated-Tanh Signal Alignment
*File*: `TheoryLab/NNSubRiemannian/D35NonlinearXORSeparation.lean` (6775 lines | 19 theorems, 58 lemmas, 31 defs)

```lean
theorem bessel_walsh_pair_projection_bound {d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d → Bool))) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s => s.card = 2),
      ‖V.starProjection (toL2 (walsh S))‖ ^ 2 ≤ (Module.finrank ℝ V : ℝ)

theorem tangent_subspace_xor_expect_bound {d m : ℕ} {σ : ℝ → ℝ}
    {μ : MeasureTheory.Measure ((Fin m → ℝ) × (Fin m → Fin d → ℝ))}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hexch : ∀ π : Equiv.Perm (Fin d), MeasureTheory.MeasurePreserving (permInit π) μ μ)
    (hmeas : ∀ S : Finset (Fin d), S.card = 2 →
      MeasureTheory.AEStronglyMeasurable
        (fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2) μ)
    {p q : Fin d} (hpq : p ≠ q) :
    ∫ ω, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh {p, q}))‖ ^ 2 ∂μ ≤
      ((1 + m * (d + 1) : ℕ) : ℝ) / ((d.choose 2 : ℕ) : ℝ)

theorem tangent_class_xor_risk_markov_bound {d m : ℕ} {σ : ℝ → ℝ}
    {μ : MeasureTheory.Measure ((Fin m → ℝ) × (Fin m → Fin d → ℝ))}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hexch : ∀ π : Equiv.Perm (Fin d), MeasureTheory.MeasurePreserving (permInit π) μ μ)
    (hmeas : ∀ S : Finset (Fin d), S.card = 2 →
      MeasureTheory.AEStronglyMeasurable
        (fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2) μ)
    {p q : Fin d} (hpq : p ≠ q) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∃ g : (Fin d → Bool) → ℝ,
        toL2 g ∈ initTangentSubspace σ ω ∧
        bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - t} ≤
      (((1 + m * (d + 1) : ℕ) : ℝ) / ((d.choose 2 : ℕ) : ℝ)) / t

theorem tangent_class_xor_risk_asymptotic {d : ℕ} (hd : 1216 ^ 4 ≤ d) {σ : ℝ → ℝ}
    {μ : MeasureTheory.Measure ((Fin ⌈8 * Real.log (d : ℝ)⌉₊ → ℝ) ×
      (Fin ⌈8 * Real.log (d : ℝ)⌉₊ → Fin d → ℝ))}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hexch : ∀ π : Equiv.Perm (Fin d), MeasureTheory.MeasurePreserving (permInit π) μ μ)
    (hmeas : ∀ S : Finset (Fin d), S.card = 2 →
      MeasureTheory.AEStronglyMeasurable
        (fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2) μ)
    {p q : Fin d} (hpq : p ≠ q) :
    μ.real {ω | ∃ g : (Fin d → Bool) → ℝ,
        toL2 g ∈ initTangentSubspace σ ω ∧
        bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - (Real.log (d : ℝ))⁻¹} ≤
      (d : ℝ) ^ (-(1 / 4 : ℝ))

theorem gatedTanh_quad_approx_bound (z : ℝ) :
    0 ≤ z ^ 2 - gatedTanh z ∧ z ^ 2 - gatedTanh z ≤ z ^ 4 / 3

theorem gatedTanh_deriv_lin_approx_bound (z : ℝ) :
    |deriv gatedTanh z - 2 * z| ≤ (4 / 3 : ℝ) * |z| ^ 3

theorem xor_readout_alignment_bound {d : ℕ} (w : Fin d → ℝ) {p q : Fin d} (hpq : p ≠ q) :
    |bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q}) - 2 * w p * w q| ≤
      3 * (∑ k : Fin d, w k ^ 2) ^ 2

theorem xor_weight_alignment_bound {d : ℕ} (w : Fin d → ℝ) (q : Fin d) :
    |bInner (fun x => deriv gatedTanh (linPre w x)) (fun x => sgnB (x q)) - 2 * w q| ≤
      4 * (Real.sqrt (∑ k : Fin d, w k ^ 2)) ^ 3

theorem xor_two_coord_alignment_pos {d : ℕ} {w : Fin d → ℝ} {p q : Fin d}
    (hpq : p ≠ q) (hsupp : ∀ k : Fin d, k ≠ p → k ≠ q → w k = 0)
    (hpos : 0 < w p * w q) :
    bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q}) =
      (gatedTanh (w p + w q) - gatedTanh (w p - w q)) / 2 ∧
    0 < bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q})

theorem d35_stage1_witness :
    ((1 + 1 * (10 + 1) : ℕ) : ℝ) / ((Nat.choose 10 2 : ℕ) : ℝ) = 4 / 15 ∧
    gatedTanh 0 = 0 ∧
    deriv gatedTanh 0 = 0 ∧
    deriv (deriv gatedTanh) 0 = 2 ∧
    gatedTanh (Real.log 2) = (2 * Real.log 2) / (1 + Real.exp (-2 * Real.log 2)) - Real.log 2 ∧
    let w : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
    bInner (fun x => gatedTanh (linPre w x)) (walsh {(0 : Fin 4), 1}) = gatedTanh 1 / 2 ∧
    0 < bInner (fun x => gatedTanh (linPre w x)) (walsh {(0 : Fin 4), 1})

theorem deriv_gatedTanh_taylor2 (z δ : ℝ) :
    |deriv gatedTanh (z + δ) - deriv gatedTanh z - deriv (deriv gatedTanh) z * δ| ≤ 5 * δ ^ 2

theorem hasDerivAt_empLoss_A {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) (r : Fin m) :
    HasDerivAt (fun t : ℝ => empLoss S p q (Function.update a r t) W)
      (empGradA S p q a W r) (a r)

theorem hasDerivAt_empLoss_W {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) (r : Fin m) (j : Fin d) :
    HasDerivAt (fun t : ℝ => empLoss S p q a (Function.update W r (Function.update (W r) j t)))
      (empGradW S p q a W r j) (W r j)

theorem targetMat_symm_perturbation_spectrum {d : ℕ} {p q : Fin d} (hpq : p ≠ q)
    {M : Matrix (Fin d) (Fin d) ℝ} (hSymm : M.IsHermitian)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 4)
    (hpert : ∀ u : Fin d → ℝ, vecNormSq ((M - targetMat p q).mulVec u) ≤ ε ^ 2 * vecNormSq u) :
    ∃ (kpos kneg : Fin d) (spos sneg : ℝ),
      kpos ≠ kneg ∧ (spos = 1 ∨ spos = -1) ∧ (sneg = 1 ∨ sneg = -1) ∧
      |hSymm.eigenvalues kpos - 1| ≤ ε ∧
      |hSymm.eigenvalues kneg + 1| ≤ ε ∧
      vecNorm (fun j => spos * hSymm.eigenvectorBasis kpos j - sigVec p q 1 j) ≤ 3 * ε ∧
      vecNorm (fun j => sneg * hSymm.eigenvectorBasis kneg j - sigVec p q (-1) j) ≤ 3 * ε ∧
      (∀ k : Fin d, k ≠ kpos → k ≠ kneg → |hSymm.eigenvalues k| ≤ ε)

theorem init_good_neuron_counts_tail {d m : ℕ} (hd : 2 ≤ d)
    (hm : 8 * Real.log (d : ℝ) ≤ (m : ℝ)) {p q : Fin d} (hpq : p ≠ q) :
    let mPos := fun z : (Fin m → Bool) × (Fin m → Fin d → Bool) =>
      (Finset.univ.filter (fun r : Fin m => z.1 r = false)).card
    let nGoodP := fun z : (Fin m → Bool) × (Fin m → Fin d → Bool) =>
      (Finset.univ.filter (fun r : Fin m => z.1 r = false ∧ z.2 r p = z.2 r q)).card
    let nGoodM := fun z : (Fin m → Bool) × (Fin m → Fin d → Bool) =>
      (Finset.univ.filter (fun r : Fin m => z.1 r = true ∧ z.2 r p ≠ z.2 r q)).card
    (d35InitCodeMeas d m).real
      {z | (mPos z : ℝ) < (m : ℝ) / 4 ∨ (3 * (m : ℝ)) / 4 < (mPos z : ℝ) ∨
           (nGoodP z : ℝ) < (m : ℝ) / 16 ∨ (nGoodM z : ℝ) < (m : ℝ) / 16} ≤
      6 * (d : ℝ) ^ (-(3 / 4 : ℝ))

theorem d35_phase1_full_gd_tracking {d m n : ℕ}
    (hd_large : Real.exp 20000 ≤ (d : ℝ)) (hm : 1 ≤ m)
    (hn : (d : ℝ) * (Real.log (d : ℝ)) ^ 2 ≤ (n : ℝ))
    {p q : Fin d} (hpq : p ≠ q)
    (S : Fin n → Fin d → Bool)
    (z : (Fin m → Bool) × (Fin m → Fin d → Bool))
    (ε : ℝ) (hε_eq : ε = 256 / Real.log (d : ℝ))
    (hSig : ∀ u : Fin d → ℝ,
      vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u) ≤
        ε ^ 2 * vecNormSq u)
    {kpos kneg : Fin d} {spos sneg : ℝ}
    (hkne : kpos ≠ kneg) (hspos : spos = 1 ∨ spos = -1) (hsneg : sneg = 1 ∨ sneg = -1)
    (hM_herm : (TheoryLab.Support.empQuadMat (walsh {p, q}) S).IsHermitian)
    (hlam_p : |hM_herm.eigenvalues kpos - 1| ≤ ε)
    (hlam_m : |hM_herm.eigenvalues kneg + 1| ≤ ε)
    (hlam_bulk : ∀ k : Fin d, k ≠ kpos → k ≠ kneg → |hM_herm.eigenvalues k| ≤ ε)
    (hvp_ip : ∀ l : Fin n,
      |dotProduct (fun j => spos * hM_herm.eigenvectorBasis kpos j) (xVec (S l))| ≤ 2)
    (hvm_ip : ∀ l : Fin n,
      |dotProduct (fun j => sneg * hM_herm.eigenvectorBasis kneg j) (xVec (S l))| ≤ 2)
    (hinit_p : ∀ r : Fin m,
      |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => spos * hM_herm.eigenvectorBasis kpos j)| ≤ 2 * d35InitWeightScale d)
    (hinit_m : ∀ r : Fin m,
      |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => sneg * hM_herm.eigenvectorBasis kneg j)| ≤ 2 * d35InitWeightScale d)
    (hinit_good_p : ∀ r : Fin m, z.1 r = false → z.2 r p = z.2 r q →
      d35InitWeightScale d ≤ |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => spos * hM_herm.eigenvectorBasis kpos j)|)
    (hinit_good_m : ∀ r : Fin m, z.1 r = true → z.2 r p ≠ z.2 r q →
      d35InitWeightScale d ≤ |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => sneg * hM_herm.eigenvectorBasis kneg j)|) :
    let T₁ := ⌈10 * Real.log (d : ℝ)⌉₊
    let a₀ := (d35InitEmbed d m z).1
    let W₀ := (d35InitEmbed d m z).2
    let W₁ := phase1Traj S p q a₀ W₀ T₁
    let vp : Fin d → ℝ := fun j => spos * hM_herm.eigenvectorBasis kpos j
    let vm : Fin d → ℝ := fun j => sneg * hM_herm.eigenvectorBasis kneg j
    (∀ r : Fin m,
      let vs := if z.1 r = false then vp else vm
      let α := dotProduct (W₁ r) vs
      |α| ≤ 3 * Real.exp 1800 / Real.sqrt (d : ℝ) ∧
      vecNorm (fun j => W₁ r j - α * vs j) ≤
        8000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ))) ∧
    (∀ r : Fin m,
      (z.1 r = false ∧ z.2 r p = z.2 r q) ∨ (z.1 r = true ∧ z.2 r p ≠ z.2 r q) →
      let vs := if z.1 r = false then vp else vm
      (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤ |dotProduct (W₁ r) vs|)

theorem d35_phase2_readout_risk {d m n T₂ : ℕ}
    (hd_large : Real.exp (Real.exp (Real.exp 10000)) ≤ (d : ℝ))
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hT₂_lo : 2 * Real.log (d : ℝ) - 1 ≤ (T₂ : ℝ))
    (hT₂_hi : (T₂ : ℝ) ≤ 2 * Real.log (d : ℝ) + 1)
    {p q : Fin d} (hpq : p ≠ q)
    (S : Fin n → Fin d → Bool)
    (a₀ : Fin m → ℝ) (ha₀ : ∀ r, |a₀ r| = ((d : ℝ) ^ 2)⁻¹)
    (signR : Fin m → Bool)
    (W₁ : Fin m → Fin d → ℝ)
    (vp vm : Fin d → ℝ)
    (ε : ℝ) (hε_eq : ε = 256 / Real.log (d : ℝ))
    (hvp_dist : vecNorm (fun j => vp j - sigVec p q 1 j) ≤ 3 * ε)
    (hvm_dist : vecNorm (fun j => vm j - sigVec p q (-1) j) ≤ 3 * ε)
    (hvp_ip : ∀ l : Fin n, |dotProduct (fun j => vp j - sigVec p q 1 j) (xVec (S l))| ≤ 1)
    (hvm_ip : ∀ l : Fin n, |dotProduct (fun j => vm j - sigVec p q (-1) j) (xVec (S l))| ≤ 1)
    (hSig : ∀ u : Fin d → ℝ,
      vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u) ≤
        ε ^ 2 * vecNormSq u)
    (hy_bal : |(n : ℝ)⁻¹ * ∑ l : Fin n, walsh {p, q} (S l)| ≤ ε)
    (hW_upper : ∀ r : Fin m,
      let vs := if signR r = false then vp else vm
      |dotProduct (W₁ r) vs| ≤ 3 * Real.exp 1800 / Real.sqrt (d : ℝ) ∧
      vecNorm (fun j => W₁ r j - dotProduct (W₁ r) vs * vs j) ≤
        8000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ)))
    (hgood_p : (m : ℝ) / 16 ≤ ((Finset.univ.filter (fun r : Fin m =>
      signR r = false ∧ (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤
        |dotProduct (W₁ r) vp|)).card : ℝ))
    (hgood_m : (m : ℝ) / 16 ≤ ((Finset.univ.filter (fun r : Fin m =>
      signR r = true ∧ (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤
        |dotProduct (W₁ r) vm|)).card : ℝ)) :
    bExp (fun x => (netEval (phase2Traj S p q W₁ a₀ T₂) W₁ x - walsh {p, q} x) ^ 2) ≤
      (Real.log (d : ℝ))⁻¹

theorem d35_stage2_xor_separation :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ (p q : Fin d), p ≠ q →
      let m := ⌈8 * Real.log (d : ℝ)⌉₊
      let n := ⌈(d : ℝ) * (Real.log (d : ℝ)) ^ 2⌉₊
      let T := ⌈12 * Real.log (d : ℝ)⌉₊
      let T₁ := ⌈10 * Real.log (d : ℝ)⌉₊
      let T₂ := T - T₁
      let Ω_S := Fin n → Fin d → Bool
      let Ω_z := (Fin m → Bool) × (Fin m → Fin d → Bool)
      let bad : Set (Ω_S × Ω_z) := {sz |
        ¬(let θ₀ := d35InitEmbed d m sz.2
          let θT := d35FullTraj sz.1 p q T₁ T₂ θ₀.1 θ₀.2
          bExp (fun x => (netEval θT.1 θT.2 x - walsh {p, q} x) ^ 2) ≤ (Real.log (d : ℝ))⁻¹ ∧
          ∀ g : (Fin d → Bool) → ℝ,
            toL2 g ∈ initTangentSubspace gatedTanh θ₀ →
            1 - (Real.log (d : ℝ))⁻¹ ≤ bExp (fun x => (g x - walsh {p, q} x) ^ 2))}
      (((Finset.univ.filter (fun sz : Ω_S × Ω_z => sz ∈ bad)).card : ℝ) /
        (Fintype.card (Ω_S × Ω_z) : ℝ)) ≤ (d : ℝ) ^ (-(1 / 4 : ℝ))

theorem d35_stage2_witness :
    TheoryLab.Support.expQuadMat (d

```

### `D36` — D36 (`D-5`, `D-4` | `D01 × D30 × E04`): — End-to-End Two-Stage Dynamical Grokking Transition Under Full-Batch GD + Weight Decay
*File*: `TheoryLab/NNSubRiemannian/D36GrokkingDynamicalTransition.lean` (1855 lines | 12 theorems, 6 lemmas, 10 defs)

```lean
theorem hasDerivAt_grokLoss_ug {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (yTr : Fin n → ℝ) (lam : ℝ) (θ : GrokParams n) :
    HasDerivAt (fun t : ℝ => grokLoss φ xTr yTr lam ⟨t, θ.vg, θ.u, θ.v⟩)
      ((2 / (n : ℝ)) * (∑ i : Fin n, (grokNet φ xTr θ (xTr i) - yTr i) * φ (xTr i)) * θ.ug +
        lam * θ.ug) θ.ug

theorem hasDerivAt_grokLoss_vg {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (yTr : Fin n → ℝ) (lam : ℝ) (θ : GrokParams n) :
    HasDerivAt (fun t : ℝ => grokLoss φ xTr yTr lam ⟨θ.ug, t, θ.u, θ.v⟩)
      (-(2 / (n : ℝ)) * (∑ i : Fin n, (grokNet φ xTr θ (xTr i) - yTr i) * φ (xTr i)) * θ.vg +
        lam * θ.vg) θ.vg

theorem hasDerivAt_grokLoss_u {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (hinj : Function.Injective xTr)
    (yTr : Fin n → ℝ) (lam : ℝ) (θ : GrokParams n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => grokLoss φ xTr yTr lam ⟨θ.ug, θ.vg, Function.update θ.u i t, θ.v⟩)
      ((2 / (n : ℝ)) * (grokNet φ xTr θ (xTr i) - yTr i) * θ.u i + lam * θ.u i) (θ.u i)

theorem hasDerivAt_grokLoss_v {α : Type*} [DecidableEq α] {n : ℕ}
    (φ : α → ℝ) (xTr : Fin n → α) (hinj : Function.Injective xTr)
    (yTr : Fin n → ℝ) (lam : ℝ) (θ : GrokParams n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => grokLoss φ xTr yTr lam ⟨θ.ug, θ.vg, θ.u, Function.update θ.v i t⟩)
      (-(2 / (n : ℝ)) * (grokNet φ xTr θ (xTr i) - yTr i) * θ.v i + lam * θ.v i) (θ.v i)

theorem grokFullGD_sign_gauge_reduction {α : Type*} [DecidableEq α] {n : ℕ}
    (hn : 0 < n) (φ : α → ℝ) (hφ : ∀ x, φ x ^ 2 = 1)
    (xTr : Fin n → α) (hinj : Function.Injective xTr)
    (xTe : α) (hdisj : ∀ i : Fin n, xTe ≠ xTr i)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (η lam : ℝ) (st₀ : ℝ × ℝ × ℝ × ℝ) :
    let yTr : Fin n → ℝ := fun i => s * φ (xTr i)
    let yTe : ℝ := s * φ xTe
    let full := fun t : ℕ => (grokFullStep φ xTr yTr η lam)^[t] (signGauge φ xTr s st₀)
    let red := fun t : ℕ => (grokRedStep n η lam)^[t] st₀
    (∀ t : ℕ, full t = signGauge φ xTr s (red t)) ∧
    (∀ t : ℕ, grokTrainLoss φ xTr yTr (full t) =
      (1 / 2 : ℝ) * (1 - ((red t).1 ^ 2 - (red t).2.1 ^ 2) -
        ((red t).2.2.1 ^ 2 - (red t).2.2.2 ^ 2)) ^ 2) ∧
    (∀ t : ℕ, grokTestLoss φ xTr xTe yTe (full t) =
      (1 / 2 : ℝ) * (1 - ((red t).1 ^ 2 - (red t).2.1 ^ 2)) ^ 2)

theorem grok_no_wd_never_generalizes {n : ℕ} (hn : 1 ≤ n)
    {η r₀ m₀ : ℝ} (hη : 0 < η) (hr₀ : 0 < r₀) (hm₀ : 0 < m₀)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    (hsmall : r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n ≤ 1) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η 0)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    (∀ t : ℕ, 0 ≤ E t ∧ E t ≤ 1) ∧
    (∀ t : ℕ, E t ≤ (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ t) ∧
    (∀ t : ℕ, (traj t).1 ≤ r₀ * ((traj t).2.2.1 / m₀) ^ n) ∧
    (∀ t : ℕ, G t ≤ r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n) ∧
    (∀ t : ℕ, (1 / 2 : ℝ) * (1 - r₀ ^ 2 * (1 + 1 / m₀ ^ 2) ^ n) ^ 2 ≤
      (1 / 2 : ℝ) * (1 - G t) ^ 2)

theorem grok_wd_global_invariants {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hnlam : (n : ℝ) * lam ≤ 1 / 2)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η lam)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    ∀ t : ℕ,
      0 < (traj t).1 ∧ 0 ≤ (traj t).2.1 ∧ (traj t).2.1 ≤ (traj t).1 ∧
      (traj t).2.1 ≤ r₀ * (1 - η * lam) ^ t ∧
      0 < (traj t).2.2.1 ∧ 0 ≤ (traj t).2.2.2 ∧ (traj t).2.2.2 ≤ (traj t).2.2.1 ∧
      (traj t).2.2.2 ≤ m₀ * (1 - η * lam) ^ t ∧
      0 ≤ G t ∧ G t ≤ 1 ∧ 0 ≤ M t ∧ M t ≤ 1 ∧
      0 ≤ E t ∧ E t ≤ 1 ∧
      (traj t).1 ^ 2 ≤ 1 + r₀ ^ 2 ∧
      (traj t).2.2.1 ^ 2 ≤ 1 + m₀ ^ 2 ∧
      (traj t).2.2.1 * r₀ ≤ m₀ * (traj t).1

theorem grok_phase1_fast_memorization {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hnlam : (n : ℝ) * lam ≤ 1 / 2)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    {T_mem : ℕ} (hT_mem : (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ T_mem ≤ 2 * η * lam) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η lam)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    ∀ t : ℕ, T_mem ≤ t → E t ≤ (n : ℝ) * lam / 2 + 2 * η * lam

theorem grok_phase2_plateau {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ δ_te : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hnlam : (n : ℝ) * lam ≤ 1 / 2)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀) (hδ_le : δ_te ≤ 1)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    {T_mem T_plat : ℕ} (hT_mem : (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ T_mem ≤ 2 * η * lam)
    (hplat : r₀ ^ 2 * (1 + 2 * η) ^ (2 * T_mem) *
      (1 + η * ((n : ℝ) - 1) * lam + 4 * η ^ 2 * lam) ^ (2 * (T_plat - T_mem)) ≤ δ_te) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η lam)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    ∀ t : ℕ, T_mem ≤ t → t ≤ T_plat →
      (1 / 2 : ℝ) * E t ^ 2 ≤ (1 / 2 : ℝ) * ((n : ℝ) * lam / 2 + 2 * η * lam) ^ 2 ∧
      G t ≤ δ_te ∧
      (1 / 2 : ℝ) * (1 - δ_te) ^ 2 ≤ (1 / 2 : ℝ) * (1 - G t) ^ 2

theorem grok_phase3_delayed_generalization {n : ℕ} (hn : 2 ≤ n)
    {η lam r₀ m₀ ε ε_M : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hnlam : (n : ℝ) * lam ≤ 1 / 2)
    (hr₀ : 0 < r₀) (hm₀ : 0 < m₀) (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    (hεM0 : 0 < ε_M) (hεM_le : ε_M ≤ 1 / 4)
    (hstep : 2 * η * (3 + 4 * r₀ ^ 2 + (3 + 4 * m₀ ^ 2) / (n : ℝ)) ≤ 1)
    {T_mem T_dec T_r T_M T_fin : ℕ}
    (hT_mem : (1 - 4 * η * m₀ ^ 2 / (n : ℝ)) ^ T_mem ≤ 2 * η * lam)
    (hT_dec : 4 * (r₀ ^ 2 + m₀ ^ 2 / (n : ℝ)) * (1 - η * lam) ^ (2 * T_dec) ≤ ε)
    (hT_r : (1 - η) ^ T_r ≤ 2 * ε)
    (hT_rec_le : max T_mem T_dec + T_r ≤ T_M)
    (hT_M : (1 + r₀ ^ 2) * (m₀ / r₀) ^ 2 *
      (1 - η * ((n : ℝ) - 1) * lam / (4 * (n : ℝ))) ^ (2 * (T_M - (max T_mem T_dec + T_r))) ≤ ε_M)
    (hT_fin : (1 - η) ^ T_fin * ((n : ℝ) * lam / 2 + 2 * η * lam) ≤ lam * ε_M) :
    let traj : ℕ → ℝ × ℝ × ℝ × ℝ := fun t => (grokRedStep n η lam)^[t] (r₀, r₀, m₀, m₀)
    let G := fun t => (traj t).1 ^ 2 - (traj t).2.1 ^ 2
    let M := fun t => (traj t).2.2.1 ^ 2 - (traj t).2.2.2 ^ 2
    let E := fun t => 1 - G t - M t
    let T_grok := T_M + T_fin
    ∀ t : ℕ, T_grok ≤ t →
      M t ≤ ε_M ∧
      lam / 2 - 2 * lam * ε ≤ E t ∧
      E t ≤ lam / 2 + 3 * lam * ε_M ∧
      1 - lam / 2 - (1 + 3 * lam) * ε_M ≤ G t ∧
      (1 / 2 : ℝ) * E t ^ 2 ≤ (1 / 2 : ℝ) * (lam / 2 + 3 * lam * ε_M) ^ 2 ∧
      (1 / 2 : ℝ) * (1 - G t) ^ 2 ≤ (1 / 2 : ℝ) * (lam / 2 + (1 + 3 * lam) * ε_M) ^ 2

theorem d36_grokking_witness :
    let r0 : ℝ := 1 / 10 ^ 12
    let traj0 := fun t => (grokRedStep 10 (1 / 20) 0)^[t] (r0, r0, 4, 4)
    let trajW := fun t => (grokRedStep 10 (1 / 20) (1 / 50))^[t] (r0, r0, 4, 4)
    let G := fun (tr : ℕ → ℝ × ℝ × ℝ × ℝ) t => (tr t).1 ^ 2 - (tr t).2.1 ^ 2
    let M := fun (tr : ℕ → ℝ × ℝ × ℝ × ℝ) t => (tr t).2.2.1 ^ 2 - (tr t).2.2.2 ^ 2
    let E := fun (tr : ℕ → ℝ × ℝ × ℝ × ℝ) t => 1 - G tr t - M tr t
    ((1 / 2 : ℝ) * E traj0 18 ^ 2 < 1 / 1000 ∧
      ∀ t : ℕ, (49 / 100 : ℝ) < (1 / 2 : ℝ) * (1 - G traj0 t) ^ 2) ∧
    ((∀ t : ℕ, 18 ≤ t → (1 / 2 : ℝ) * E trajW t ^ 2 < 6 / 1000) ∧
      (∀ t : ℕ, 18 ≤ t → t ≤ 2000 → (49 / 100 : ℝ) < (1 / 2 : ℝ) * (1 - G trajW t) ^ 2) ∧
      (∃ T_grok : ℕ, ∀ t : ℕ, T_grok ≤ t →
        M trajW t ≤ 1 / 1000 ∧
        (1 / 2 : ℝ) * E trajW t ^ 2 < 1 / 1000 ∧
        (1 / 2 : ℝ) * (1 - G trajW t) ^ 2 < 1 / 1000))

theorem d36_zmod4_gauge_witness (t : ℕ) :
    let xTr : Fin 10 → ZMod 4 × ZMod 4 :=
      ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1)]
    let xTe : ZMod 4 × ZMod 4 := (3, 3)
    let r0 : ℝ := 1 / 10 ^ 12
    let yTr : Fin 10 → ℝ := fun i => -1 * modParityFeature 2 (xTr i)
    let init : GrokParams 10 := ⟨r0, r0, fun _ => 4, fun _ => 4⟩
    let full := (grokFullStep (modParityFeature 2) xTr yTr (1 / 20) (1 / 50))^[t] init
    let red := (grokRedStep 10 (1 / 20) (1 / 50))^[t] (r0, r0, 4, 4)
    grokTestLoss (modParityFeature 2) xTr xTe (-1 * modParityFeature 2 xTe) full =
      (1 / 2 : ℝ) * (1 - (red.1 ^ 2 - red.2.1 ^ 2)) ^ 2

```

### `D37` — D37 (`D-2` | `D03 × A06`): — Coupled Multi-Layer Attention + Residual MLP Token Rank Dynamics, Softmax Cubic Collapse & Trained Conservation
*File*: `TheoryLab/NNSubRiemannian/D37CoupledAttnMLPRankDynamics.lean` (1531 lines | 17 theorems, 16 lemmas, 9 defs)

```lean
theorem tokenStd_map_lip {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} {L_f : ℝ} (hL : 0 ≤ L_f)
    (hlip : ∀ u v : E, ‖f u - f v‖ ≤ L_f * ‖u - v‖)
    (x : Fin T → E) :
    tokenStd (fun i => f (x i)) ≤ L_f * tokenStd x

theorem tokenStd_map_antiLip {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} {μ_f : ℝ} (hμ : 0 ≤ μ_f)
    (hanti : ∀ u v : E, μ_f * ‖u - v‖ ≤ ‖f u - f v‖)
    (x : Fin T → E) :
    μ_f * tokenStd x ≤ tokenStd (fun i => f (x i))

theorem mlpSubStep_coexp_lower {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E → E} {β μ_M : ℝ} (hβ : 0 ≤ β) (hdisc : 0 ≤ 1 + 2 * β * μ_M)
    (hcoexp : ∀ u v : E, μ_M * ‖u - v‖ ^ 2 ≤ inner ℝ (u - v) (M u - M v))
    (y : Fin T → E) :
    Real.sqrt (1 + 2 * β * μ_M) * tokenStd y ≤ tokenStd (fun i => y i + β • M (y i))

theorem coupled_attn_mlp_collapse_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (V M : ℕ → E → E) (α β : ℕ → ℝ)
    {m L_V L_M r : ℝ}
    (hm : 0 ≤ m) (hLV : 0 ≤ L_V) (hLM : 0 ≤ L_M) (hr : 0 ≤ r)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcol : ∀ ℓ j, ∑ i, A ℓ i j = 1)
    (hfloor : ∀ ℓ i j, m ≤ A ℓ i j)
    (hVlip : ∀ ℓ u v, ‖V ℓ u - V ℓ v‖ ≤ L_V * ‖u - v‖)
    (hMlip : ∀ ℓ u v, ‖M ℓ u - M ℓ v‖ ≤ L_M * ‖u - v‖)
    (hα0 : ∀ ℓ, 0 ≤ α ℓ) (hα1 : ∀ ℓ, α ℓ ≤ 1)
    (hrate : ∀ ℓ, (1 + |β ℓ| * L_M) * ((1 - α ℓ) + α ℓ * (1 - (T : ℝ) * m) * L_V) ≤ r)
    (x₀ : Fin T → E) (L : ℕ) :
    tokenVar (transIter A V M α β x₀ L) ≤ r ^ (2 * L) * tokenVar x₀

theorem coupled_attn_mlp_coexp_lower_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (V M : ℕ → E → E) (α β : ℕ → ℝ)
    {C_col L_V μ_M ρ : ℝ}
    (hC : 0 ≤ C_col) (hLV : 0 ≤ L_V) (hρ : 0 ≤ ρ)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcol : ∀ ℓ j, ∑ i, A ℓ i j ≤ C_col)
    (hVlip : ∀ ℓ u v, ‖V ℓ u - V ℓ v‖ ≤ L_V * ‖u - v‖)
    (hMco : ∀ ℓ u v, μ_M * ‖u - v‖ ^ 2 ≤ inner ℝ (u - v) (M ℓ u - M ℓ v))
    (hα0 : ∀ ℓ, 0 ≤ α ℓ) (hα1 : ∀ ℓ, α ℓ ≤ 1)
    (hβ0 : ∀ ℓ, 0 ≤ β ℓ) (hdisc : ∀ ℓ, 0 ≤ 1 + 2 * β ℓ * μ_M)
    (hrate : ∀ ℓ, ρ ≤ Real.sqrt (1 + 2 * β ℓ * μ_M) * (1 - α ℓ - α ℓ * Real.sqrt C_col * L_V))
    (x₀ : Fin T → E) (L : ℕ) :
    ρ ^ (2 * L) * tokenVar x₀ ≤ tokenVar (transIter A V M α β x₀ L)

theorem mlpSubStep_lip_lower {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E → E} {β L_M : ℝ} (hβ : 0 ≤ β) (_hLM : 0 ≤ L_M) (hβLM : β * L_M ≤ 1)
    (hlip : ∀ u v : E, ‖M u - M v‖ ≤ L_M * ‖u - v‖)
    (y : Fin T → E) :
    (1 - β * L_M) * tokenStd y ≤ tokenStd (mlpSubStep M β y)

theorem coupled_attn_mlp_resnet_diversity_floor {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (V M : ℕ → E → E)
    {C_col L_V L_M : ℝ} (hC : 0 ≤ C_col) (hLV : 0 ≤ L_V) (hLM : 0 ≤ L_M)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcol : ∀ ℓ j, ∑ i, A ℓ i j ≤ C_col)
    (hVlip : ∀ ℓ u v, ‖V ℓ u - V ℓ v‖ ≤ L_V * ‖u - v‖)
    (hMlip : ∀ ℓ u v, ‖M ℓ u - M ℓ v‖ ≤ L_M * ‖u - v‖)
    {L : ℕ} (hL_big : 2 * (1 + Real.sqrt C_col * L_V + L_M) ≤ (L : ℝ))
    (x₀ : Fin T → E) :
    Real.exp (-4 * (1 + Real.sqrt C_col * L_V + L_M)) * tokenVar x₀ ≤
      tokenVar (transIter A V M (fun _ => (L : ℝ)⁻¹) (fun _ => (L : ℝ)⁻¹) x₀ L)

theorem selfAttnWeight_qkNorm_floor {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E) {B : ℝ} (hB : ∀ i j, |β * inner ℝ (x i) (x j)| ≤ B)
    (i j : Fin T) :
    ((T : ℝ) * Real.exp (2 * B))⁻¹ ≤ selfAttnWeight β x i j

theorem selfAttn_quadratic_collapse_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E) {R : ℝ} (hR : 0 ≤ R) (hnorm : ∀ i, ‖x i‖ ≤ R)
    (hsmall : 4 * |β| * R * tokenStd x ≤ 1) :
    tokenVar (selfAttnApply β x) ≤ 32 * β ^ 2 * R ^ 2 * tokenVar x ^ 2

theorem selfAttn_cubic_collapse_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (x : Fin T → E)
    (horth : ∀ i : Fin T, inner ℝ (tokenMean x) (x i - tokenMean x) = 0)
    (hsmall : 8 * |β| * tokenVar x ≤ 1) :
    tokenVar (selfAttnApply β x) ≤ (64 * β ^ 2 / (T : ℝ)) * tokenVar x ^ 3

theorem selfAttn_balanced_tokens_exact {K : ℕ} (hK : 0 < K)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β m r : ℝ) (μ δ : E) (s : Fin (2 * K) → ℝ)
    (hpm : ∀ i, s i = 1 ∨ s i = -1)
    (hbal : (Finset.univ.filter (fun i => s i = 1)).card = K)
    (hμδ : inner ℝ μ δ = 0)
    (hδ : ‖δ‖ ^ 2 = r ^ 2) :
    let x : Fin (2 * K) → E := fun i => μ + s i • δ
    (∀ i j, selfAttnWeight β x i j =
      ((2 * K : ℕ) : ℝ)⁻¹ * (1 + s i * s j * Real.tanh (β * r ^ 2))) ∧
    (∀ i, selfAttnApply β x i = μ + (Real.tanh (β * r ^ 2) * s i) • δ) ∧
    (tokenVar (selfAttnApply β x) = Real.tanh (β * r ^ 2) ^ 2 * tokenVar x) ∧
    (tokenVar (transBlockStep (selfAttnWeight β x) id id 1 m x) =
      (1 + m) ^ 2 * Real.tanh (β * r ^ 2) ^ 2 * tokenVar x)

theorem coupledDiscLoss_eq_and_grads {K : ℕ} (hK : 0 < K)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Fin (2 * K) → ℝ) (δ : E) (c r β m : ℝ)
    (hpm : ∀ i, s i = 1 ∨ s i = -1)
    (hbal : (Finset.univ.filter (fun i => s i = 1)).card = K)
    (hδ : ‖δ‖ ^ 2 = r ^ 2) :
    (coupledDiscLoss s δ c β m =
      (K : ℝ) * r ^ 2 * ((1 + m) * Real.tanh (β * r ^ 2) - c) ^ 2) ∧
    HasDerivAt (fun β' => coupledDiscLoss s δ c β' m)
      (-(2 * (K : ℝ) * r ^ 4 * (1 + m) * ((Real.cosh (β * r ^ 2)) ^ 2)⁻¹ *
        (c - (1 + m) * Real.tanh (β * r ^ 2)))) β ∧
    HasDerivAt (fun m' => coupledDiscLoss s δ c β m')
      (-(2 * (K : ℝ) * r ^ 2 * Real.tanh (β * r ^ 2) *
        (c - (1 + m) * Real.tanh (β * r ^ 2)))) m

theorem coupled_attn_mlp_hyperbolic_conservation
    {β m R : ℝ → ℝ} {r : ℝ}
    (hβ : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt β (R t * (1 + m t) * r ^ 2 * ((Real.cosh (β t * r ^ 2)) ^ 2)⁻¹) t)
    (hm : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt m (R t * Real.tanh (β t * r ^ 2)) t) :
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s => Real.sinh (β s * r ^ 2) ^ 2 - r ^ 4 * (1 + m s) ^ 2) 0 t) ∧
    (∀ t : ℝ, 0 ≤ t →
      Real.sinh (β t * r ^ 2) ^ 2 - r ^ 4 * (1 + m t) ^ 2 =
        Real.sinh (β 0 * r ^ 2) ^ 2 - r ^ 4 * (1 + m 0) ^ 2) ∧
    (r ≠ 0 → β 0 = 0 → m 0 = 0 → ∀ t : ℝ, 0 ≤ t → 1 ≤ (1 + m t) ^ 2)

theorem coupled_diversity_preservation_mlp_req {β m r V₀ : ℝ} (hV : 0 < V₀)
    (hkeep : V₀ ≤ (1 + m) ^ 2 * Real.tanh (β * r ^ 2) ^ 2 * V₀) :
    Real.tanh (β * r ^ 2) ≠ 0 ∧ 1 < |1 + m| ∧ (|Real.tanh (β * r ^ 2)|)⁻¹ ≤ |1 + m|

theorem causal_coupled_collapse_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (M : ℕ → E → E) (α β : ℕ → ℝ)
    {m L_M r : ℝ} (_hm : 0 ≤ m) (hLM : 0 ≤ L_M) (hr : 0 ≤ r)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcausal : ∀ ℓ (i j : Fin T), i.val < j.val → A ℓ i j = 0)
    (hbos : ∀ ℓ i, m ≤ A ℓ i ⟨0, hT⟩)
    (hMlip : ∀ ℓ u v, ‖M ℓ u - M ℓ v‖ ≤ L_M * ‖u - v‖)
    (hα0 : ∀ ℓ, 0 ≤ α ℓ) (hα1 : ∀ ℓ, α ℓ ≤ 1) (hβ0 : ∀ ℓ, 0 ≤ β ℓ)
    (hrate : ∀ ℓ, (1 + β ℓ * L_M) * (1 - α ℓ * m) ≤ r)
    (x₀ : Fin T → E) (L : ℕ) :
    bosMaxDist hT (transIter A (fun _ => id) M α β x₀ L) ≤ r ^ L * bosMaxDist hT x₀

theorem causal_coupled_resnet_floor {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) (M : ℕ → E → E)
    {L_M : ℝ} (hLM : 0 ≤ L_M)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcausal : ∀ ℓ (i j : Fin T), i.val < j.val → A ℓ i j = 0)
    (hMlip : ∀ ℓ u v, ‖M ℓ u - M ℓ v‖ ≤ L_M * ‖u - v‖)
    {L : ℕ} (hL4 : 4 ≤ L) (hLLM : 2 * L_M ≤ (L : ℝ))
    (x₀ : Fin T → E) :
    Real.exp (-4 - 2 * L_M) * bosMaxDist hT x₀ ≤
      bosMaxDist hT (transIter A (fun _ => id) M (fun _ => (L : ℝ)⁻¹) (fun _ => (L : ℝ)⁻¹) x₀ L)

theorem d37_coupled_attn_mlp_witness :
    (let A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3 / 4 else 1 / 4
     let x₀ : Fin 2 → ℝ := ![1, -1]
     (∀ L : ℕ, tokenVar (transIter (fun _ => A) (fun _ => id) (fun _ => id)
         (fun _ => 1) (fun _ => 1 / 2) x₀ L) ≤ (3 / 4 : ℝ) ^ (2 * L) * tokenVar x₀) ∧
     (∀ L : ℕ, (5 / 4 : ℝ) ^ (2 * L) * tokenVar x₀ ≤
       tokenVar (transIter (fun _ => A) (fun _ => id) (fun _ => id)
         (fun _ => 1) (fun _ => 3 / 2) x₀ L))) ∧
    (let x : Fin 2 → ℝ := ![1 / 4, -1 / 4]
     tokenVar x = 1 / 16 ∧
     tokenVar (selfAttnApply 1 x) ≤ 1 / 4096) ∧
    (let s : Fin 4 → ℝ := fun i => if i.val < 2 then 1 else -1
     HasDerivAt (fun β' => coupledDiscLoss (K

```

### `D38` — D38 (`D-1` | `D01 × D08 × M31`): — Coupled Hierarchical Staircase Learning on `Bool^d` vs. Pure Leap-`K` Parity Saddle Trap
*File*: `TheoryLab/NNSubRiemannian/D38CoupledStaircaseLearning.lean` (1274 lines | 12 theorems, 2 lemmas, 13 defs)

```lean
theorem unifCube_stairChi_mul {d k₁ k₂ : ℕ} (hk₁ : k₁ ≤ d) (hk₂ : k₂ ≤ d) :
    unifCube d (fun x => stairChi k₁ x * stairChi k₂ x) = if k₁ = k₂ then 1 else 0

theorem staircase_pop_loss_exact {K d : ℕ} (hKd : K ≤ d) (α w : Fin K → ℝ) :
    (1 / 2 : ℝ) * unifCube d (fun x => (stairNet w x - stairTarget α x) ^ 2) =
      staircaseLoss α w

theorem leap_pop_loss_exact {K d : ℕ} (hKd : K ≤ d) (a : ℝ) (w : Fin K → ℝ) :
    (1 / 2 : ℝ) * unifCube d (fun x => (prefixProdW w (K - 1) * stairChi K x - a * stairChi K x) ^ 2) =
      leapLoss a w

theorem hasDerivAt_staircaseLoss {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) :
    HasDerivAt (fun s => staircaseLoss α (Function.update w i s)) (-(stairNegGrad α w i)) (w i)

theorem hasDerivAt_leapLoss {K : ℕ} (hK : 1 ≤ K) (a : ℝ) (w : Fin K → ℝ) (i : Fin K) :
    HasDerivAt (fun s => leapLoss a (Function.update w i s))
      (-((a - prefixProdW w (K - 1)) * prodExcept w (K - 1) i)) (w i)

theorem staircase_exact_wavefront_separation {K : ℕ} {η : ℝ} {α : Fin K → ℝ}
    (hη : 0 < η) :
    (∀ t : ℕ, ∀ i : Fin K, t ≤ i.val → (stairGD η α)^[t] 0 i = 0) ∧
    ((∀ t : ℕ, t < K → ∀ m : Fin K, prefixProdW ((stairGD η α)^[t] 0) m.val < α m) →
      ∀ t : ℕ, t ≤ K → ∀ i : Fin K,
        0 ≤ (stairGD η α)^[t] 0 i ∧ (i.val < t → 0 < (stairGD η α)^[t] 0 i))

theorem leap_zero_trap {K : ℕ} (hK : 2 ≤ K) (η a : ℝ) :
    ∀ t : ℕ, (leapGD (K := K) η a)^[t] 0 = 0

theorem leap_gd_powerlaw_saddle_lower {K : ℕ} (hK : 3 ≤ K) {η ε : ℝ}
    (hη : 0 < η) (hη_le : η ≤ 1 / (K : ℝ)) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let m := K - 2
    let step := fun u : ℝ => u + η * (1 - u ^ K) * u ^ (K - 1)
    ∀ T : ℕ, (1 / 2 : ℝ) ≤ step^[T] ε →
      ((ε ^ m)⁻¹ - (2 : ℝ) ^ m) / ((m : ℝ) * η) ≤ (T : ℝ)

theorem staircase_pl_inequality {K : ℕ} (α : Fin K → ℝ) {δ M : ℝ}
    (hδ : 0 < δ) (hδM : δ ≤ M) {w : Fin K → ℝ}
    (hw_lo : ∀ i : Fin K, δ ≤ w i) (hw_hi : ∀ i : Fin K, w i ≤ M) :
    let B := (1 + M) ^ K
    let D := max 1 δ⁻¹
    let A := D ^ K * (1 + (K : ℝ) * B)
    let C := (1 / 2 : ℝ) * ∑ j : Fin K, A ^ (2 * (K - j.val))
    staircaseLoss α w ≤ C * ∑ i : Fin K, stairNegGrad α w i ^ 2

theorem staircase_active_exp_decay {K : ℕ} (α : Fin K → ℝ) {δ M : ℝ}
    (hδ : 0 < δ) (hδM : δ ≤ M) {w : ℝ → Fin K → ℝ}
    (hflow : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin K, HasDerivAt (fun s => w s i) (stairNegGrad α (w t) i) t)
    (hw_lo : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin K, δ ≤ w t i)
    (hw_hi : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin K, w t i ≤ M)
    (hK : 1 ≤ K) :
    let B := (1 + M) ^ K
    let D := max 1 δ⁻¹
    let A := D ^ K * (1 + (K : ℝ) * B)
    let C := (1 / 2 : ℝ) * ∑ j : Fin K, A ^ (2 * (K - j.val))
    ∀ t : ℝ, 0 ≤ t → staircaseLoss α (w t) ≤ Real.exp (-(1 / C) * t) * staircaseLoss α (w 0)

theorem staircase_k2_gd_from_zero {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 8) :
    let w : ℕ → Fin 2 → ℝ := fun t => (stairGD η ![1, 1])^[t] 0
    (∀ t : ℕ, InStairTrapezoid (w t)) ∧
    (∀ t : ℕ, staircaseLoss ![1, 1] (w t) ≤ (1 - η / 12) ^ t) ∧
    Tendsto (fun t : ℕ => staircaseLoss ![1, 1] (w t)) atTop (nhds 0) ∧
    Tendsto (fun t : ℕ => w t 0) atTop (nhds 1) ∧
    Tendsto (fun t : ℕ => w t 1) atTop (nhds 1)

theorem d38_coupled_staircase_witness :
    (∀ w : Fin 3 → ℝ,
      (1 / 2 : ℝ) * unifCube 3 (fun x => (stairNet w x - stairTarget ![1, 1, 1] x) ^ 2) =
        staircaseLoss ![1, 1, 1] w) ∧
    (let w := fun t => (stairGD (1 / 4) (![1, 1, 1] : Fin 3 → ℝ))^[t] 0
     w 1 0 = 1 / 4 ∧ w 1 1 = 0 ∧ w 1 2 = 0 ∧
     0 < w 2 1 ∧ w 2 2 = 0 ∧ 0 < w 3 2) ∧
    ((∀ t : ℕ, (leapGD (1 / 3) 1 : (Fin 3 → ℝ) → Fin 3 → ℝ)^[t] 0 = 0) ∧
     (∀ T : ℕ, (1 / 2 : ℝ) ≤ (fun u : ℝ => u + (1 / 3) * (1 - u ^ 3) * u ^ 2)^[T] (1 / 100) →
       (294 : ℝ) ≤ (T : ℝ))) ∧
    (∀ t : ℕ, staircaseLoss ![1, 1] ((stairGD (1 / 8) ![1, 1])^[t] 0) ≤ (95 / 96 : ℝ) ^ t)

```

### `D39` — D39 (`D-4` | `D05 × D09 × M16` | High-Dimensional Isotropic Ridge & Ridgeless Double Descent)
*File*: `TheoryLab/NNSubRiemannian/D39HighDimDoubleDescent.lean` (974 lines | 24 theorems, 3 lemmas, 9 defs)

```lean
theorem mpCompNeg_pos {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    0 < mpCompNeg γ lam

theorem mpCompNeg_quad {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    let v := mpCompNeg γ lam
    lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0

theorem mpCompNeg_inv_eq {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    let v := mpCompNeg γ lam
    1 / v - γ / (1 + v) = lam

theorem mpCompNeg_eq_unique {γ lam v : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam)
    (hv : 0 < v) (hq : lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0) :
    v = mpCompNeg γ lam

theorem mpCompNeg_bridge_mpZ {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    M36.mpZ γ (-(mpCompNeg γ lam)) = -lam

theorem mpDenom_pos {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    0 < mpDenom γ (mpCompNeg γ lam)

theorem mpStieltjesNeg_relation {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    γ * mpStieltjesNeg γ lam = mpCompNeg γ lam - (1 - γ) / lam

theorem mpStieltjesNeg_pos {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    0 < mpStieltjesNeg γ lam

theorem mpCompNeg_hasDerivAt {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    let v := mpCompNeg γ lam
    HasDerivAt (mpCompNeg γ) (-(v ^ 2 * (1 + v) ^ 2) / mpDenom γ v) lam

theorem mpStieltjesNeg_hasDerivAt {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    let v := mpCompNeg γ lam
    let m := mpStieltjesNeg γ lam
    let D := mpDenom γ v
    HasDerivAt (mpStieltjesNeg γ) (-(1 / (lam ^ 2 * D))) lam ∧
    lam ^ 2 * (1 / (lam ^ 2 * D)) = 1 / D ∧
    m + lam * (-(1 / (lam ^ 2 * D))) = v ^ 2 / D

theorem mpCompNeg_strictAnti_lam {γ lam₁ lam₂ : ℝ} (hγ : 0 ≤ γ)
    (h1 : 0 < lam₁) (h2 : 0 < lam₂) (hlt : lam₁ < lam₂) :
    mpCompNeg γ lam₂ < mpCompNeg γ lam₁

theorem mpCompNeg_strictAnti_gamma {γ₁ γ₂ lam : ℝ} (h1 : 0 ≤ γ₁) (h2 : 0 ≤ γ₂)
    (hlam : 0 < lam) (hlt : γ₁ < γ₂) :
    mpCompNeg γ₂ lam < mpCompNeg γ₁ lam

theorem finite_empirical_ridge_eq_stieltjes_deriv {p : ℕ} (hp : 0 < p)
    (s : Fin p → ℝ) (r σ γ lam : ℝ)
    (hs : ∀ k : Fin p, 0 ≤ s k) (hlam : 0 < lam) :
    let m' := -((p : ℝ)⁻¹ * ∑ k : Fin p, (s k + lam)⁻¹ ^ 2)
    HasDerivAt (empStieltjes s) m' lam ∧
    TheoryLab.NNSubRiemannian.ridgeRisk s (fun _ => r ^ 2 / (p : ℝ)) (σ ^ 2 * γ / (p : ℝ)) lam =
      r ^ 2 * lam ^ 2 * (-m') + σ ^ 2 * γ * (empStieltjes s lam + lam * m')

theorem hdRidgeRisk_eq_stieltjes_deriv {γ lam r σ : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    ∃ m' : ℝ, HasDerivAt (mpStieltjesNeg γ) m' lam ∧
      hdRidgeBias γ lam r = r ^ 2 * lam ^ 2 * (-m') ∧
      hdRidgeVar γ lam σ = σ ^ 2 * γ * (mpStieltjesNeg γ lam + lam * m') ∧
      hdRidgeRisk γ lam r σ =
        r ^ 2 * lam ^ 2 * (-m') + σ ^ 2 * γ * (mpStieltjesNeg γ lam + lam * m')

theorem hdRidgeRisk_opt_gap {γ lam r σ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hr : 0 < r) (hσ : 0 < σ) :
    let lamStar := γ * σ ^ 2 / r ^ 2
    let v := mpCompNeg γ lam
    let vStar := mpCompNeg γ lamStar
    hdRidgeRisk γ lam r σ - hdRidgeOptRisk γ r σ =
      r ^ 2 * (v - vStar) ^ 2 / (vStar * (1 + vStar) * mpDenom γ v)

theorem hdRidgeRisk_unique_opt {γ r σ : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hσ : 0 < σ) :
    let lamStar := γ * σ ^ 2 / r ^ 2
    hdRidgeRisk γ lamStar r σ = hdRidgeOptRisk γ r σ ∧
    ∀ lam : ℝ, 0 < lam →
      hdRidgeOptRisk γ r σ ≤ hdRidgeRisk γ lam r σ ∧
      (lam ≠ lamStar → hdRidgeOptRisk γ r σ < hdRidgeRisk γ lam r σ)

theorem hdRidgeOptRisk_strictMono_gamma {γ₁ γ₂ r σ : ℝ}
    (h1 : 0 < γ₁) (h2 : 0 < γ₂) (hlt : γ₁ < γ₂) (hr : 0 < r) (hσ : 0 < σ) :
    hdRidgeOptRisk γ₁ r σ < hdRidgeOptRisk γ₂ r σ ∧
    hdRidgeOptRisk γ₂ r σ < r ^ 2

theorem hdRidgeOptRisk_lt_null {γ r σ : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hσ : 0 < σ) :
    hdRidgeOptRisk γ r σ < r ^ 2

theorem hdRidgeRisk_tendsto_under {γ r σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (mpCompNeg γ) (𝓝[>] 0) atTop ∧
    Tendsto (fun lam => hdRidgeBias γ lam r) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun lam => hdRidgeVar γ lam σ) (𝓝[>] 0) (𝓝 (σ ^ 2 * γ / (1 - γ))) ∧
    Tendsto (fun lam => hdRidgeRisk γ lam r σ) (𝓝[>] 0) (𝓝 (ridgelessRisk γ r σ))

theorem hdRidgeRisk_tendsto_over {γ r σ : ℝ} (hγ1 : 1 < γ) :
    Tendsto (mpCompNeg γ) (𝓝[>] 0) (𝓝 (γ - 1)⁻¹) ∧
    Tendsto (fun lam => hdRidgeBias γ lam r) (𝓝[>] 0) (𝓝 (r ^ 2 * (1 - 1 / γ))) ∧
    Tendsto (fun lam => hdRidgeVar γ lam σ) (𝓝[>] 0) (𝓝 (σ ^ 2 / (γ - 1))) ∧
    Tendsto (fun lam => hdRidgeRisk γ lam r σ) (𝓝[>] 0) (𝓝 (ridgelessRisk γ r σ))

theorem hdRidgeVar_tendsto_atTop_one {r σ : ℝ} (hσ : 0 < σ) :
    Tendsto (mpCompNeg 1) (𝓝[>] 0) atTop ∧
    Tendsto (fun lam => hdRidgeBias 1 lam r) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun lam => hdRidgeVar 1 lam σ) (𝓝[>] 0) atTop

theorem ridgelessRisk_over_phase_transition {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    (σ < r →
      let γStar := r / (r - σ)
      1 < γStar ∧
      ridgelessRisk γStar r σ = 2 * r * σ - σ ^ 2 ∧
      2 * r * σ - σ ^ 2 < r ^ 2 ∧
      (∀ γ : ℝ, 1 < γ →
        ridgelessRisk γStar r σ ≤ ridgelessRisk γ r σ ∧
        (γ ≠ γStar → ridgelessRisk γStar r σ < ridgelessRisk γ r σ)) ∧
      (∀ γ : ℝ, 1 < γ →
        (ridgelessRisk γ r σ < r ^ 2 ↔ r ^ 2 / (r ^ 2 - σ ^ 2) < γ))) ∧
    (r ≤ σ → ∀ γ : ℝ, 1 < γ → r ^ 2 < ridgelessRisk γ r σ)

theorem hdRidgeOpt_beats_ridgeless {γ r σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1)
    (hr : 0 < r) (hσ : 0 < σ) :
    hdRidgeOptRisk γ r σ < ridgelessRisk γ r σ

theorem d39_double_descent_witness :
    ridgelessRisk (1 / 5) 2 1 = 1 / 4 ∧
    ridgelessRisk (9 / 10) 2 1 = 9 ∧
    ridgelessRisk (10 / 9) 2 1 = 47 / 5 ∧
    ridgelessRisk 2 2 1 = 3 ∧
    (3 : ℝ) < 2 ^ 2 ∧
    hdRidgeOptRisk 1 2 1 = (Real.sqrt 17 - 1) / 2 ∧
    hdRidgeOptRisk 1 2 1 < 2

```

### `D40` — D40 (`D-1` | `D38`): — General-`K` Coupled Hierarchical Staircase Geometry: — Unique Critical Point on `[0, ∞)^K`, Prefix Ceilings & Global Sublevel-Set GD Convergence
*File*: `TheoryLab/NNSubRiemannian/D40GeneralKStaircaseGD.lean` (1044 lines | 11 theorems, 2 lemmas, 4 defs)

```lean
theorem stairNegGrad_eq_prev_mul_rem {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) :
    D38Staircase.stairNegGrad α w i = stairPrevProd w i * stairNegRem α w i

theorem stairNegRem_last {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) (hlast : i.val + 1 = K) :
    stairNegRem α w i = α i - D38Staircase.prefixProdW w i.val

theorem stairNegRem_succ {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) (hnext : i.val + 1 < K) :
    let i1 : Fin K := ⟨i.val + 1, hnext⟩
    stairNegRem α w i = (α i - D38Staircase.prefixProdW w i.val) + w i1 * stairNegRem α w i1

theorem staircase_zero_coord_strict_repulsion {K : ℕ} (α w : Fin K → ℝ)
    (hα : ∀ j, 0 < α j) (hw : ∀ j, 0 ≤ w j) (m : Fin K)
    (hm0 : w m = 0) (hprev : ∀ j : Fin K, j.val < m.val → 0 < w j) :
    α m ≤ stairNegRem α w m ∧
    0 < stairPrevProd w m ∧
    stairPrevProd w m * α m ≤ D38Staircase.stairNegGrad α w m

theorem staircase_unique_crit_pt_nonneg {K : ℕ} (α w : Fin K → ℝ)
    (hα : ∀ j, 0 < α j) (hw : ∀ j, 0 ≤ w j) :
    (∀ i : Fin K, D38Staircase.stairNegGrad α w i = 0) ↔
      (∀ m : Fin K, D38Staircase.prefixProdW w m.val = α m)

theorem staircase_unique_crit_pt_ones {K : ℕ} (w : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∀ i : Fin K, D38Staircase.stairNegGrad (fun _ => 1) w i = 0) ↔
      (∀ i : Fin K, w i = 1)

theorem staircase_first_weight_ceiling {K : ℕ} (hK : 1 ≤ K) (w : Fin K → ℝ)
    (_hw : ∀ j, 0 ≤ w j) (hw0 : (1 + Real.sqrt (K : ℝ)) / 2 ≤ w ⟨0, hK⟩) :
    D38Staircase.stairNegGrad (fun _ => 1) w ⟨0, hK⟩ ≤ 0

theorem staircase_prefix_ceiling {K : ℕ} (w : Fin K → ℝ) (i : Fin K)
    (hwi : 0 < w i) (hpi : (1 + Real.sqrt ((K - i.val : ℕ) : ℝ)) / 2 ≤ D38Staircase.prefixProdW w i.val) :
    D38Staircase.stairNegGrad (fun _ => 1) w i ≤ 0

theorem staircase_sublevel_active_box {K : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hL : D38Staircase.staircaseLoss (fun _ => 1) w ≤ δ ^ 2 / 2) :
    (∀ k : Fin K, 1 - δ ≤ D38Staircase.prefixProdW w k.val ∧ D38Staircase.prefixProdW w k.val ≤ 1 + δ) ∧
    (∀ i : Fin K, (1 - δ) / (1 + δ) ≤ w i ∧ w i ≤ (1 + δ) / (1 - δ))

theorem staircase_sublevel_global_exp_conv {K : ℕ} (hK : 1 ≤ K) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let δBox := (1 - δ) / (1 + δ)
    let M := (1 + δ) / (1 - δ)
    let C_PL := (1 / 2 : ℝ) * ∑ j : Fin K,
      ((max 1 δBox⁻¹) ^ K * (1 + (K : ℝ) * (1 + M) ^ K)) ^ (2 * (K - j.val))
    let C_R := (K : ℝ) * (M + 1) ^ K
    let C_L := (K : ℝ) * M ^ (2 * K)
    let η₀ := min ((2 * (K : ℝ) * M ^ (K + 1))⁻¹)
      ((2 * (K : ℝ) * (C_R + C_L + (K : ℝ) * C_R ^ 2))⁻¹)
    0 < C_PL ∧ 0 < η₀ ∧
    ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
    ∀ w₀ : Fin K → ℝ, (∀ i, 0 ≤ w₀ i) →
      D38Staircase.staircaseLoss (fun _ => 1) w₀ ≤ δ ^ 2 / 2 →
    let traj : ℕ → Fin K → ℝ := fun t => (stairGDStep (fun _ => 1) η)^[t] w₀
    (∀ t i, δBox ≤ traj t i ∧ traj t i ≤ M) ∧
    (∀ t, D38Staircase.staircaseLoss (fun _ => 1) (traj t) ≤ δ ^ 2 / 2) ∧
    (∀ t, D38Staircase.staircaseLoss (fun _ => 1) (traj (t + 1)) ≤
      D38Staircase.staircaseLoss (fun _ => 1) (traj t) -
        (η / 2) * ∑ i : Fin K, D38Staircase.stairNegGrad (fun _ => 1) (traj t) i ^ 2) ∧
    (∀ t, D38Staircase.staircaseLoss (fun _ => 1) (traj t) ≤
      (1 - η / (2 * C_PL)) ^ t * D38Staircase.staircaseLoss (fun _ => 1) w₀)

theorem d40_general_k_staircase_witness :
    (D38Staircase.stairNegGrad (K

```

### `D41` — D41 (`D-1` | `D38 × D40`): — Exact General-`K` Staircase Balance Identity & End-to-End `K = 3` — Simultaneous Discrete GD Convergence From Exact Zero `(0, 0, 0)`
*File*: `TheoryLab/NNSubRiemannian/D41K3StaircaseFromZero.lean` (797 lines | 9 theorems, 0 lemmas, 2 defs)

```lean
theorem staircase_coord_energy_eq {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) :
    w i * D38Staircase.stairNegGrad α w i =
      ∑ m : Fin K, if i.val ≤ m.val then (α m - D38Staircase.prefixProdW w m.val) *
        D38Staircase.prefixProdW w m.val else 0

theorem staircase_adj_balance_diff {K : ℕ} (α w : Fin K → ℝ) (i : Fin K)
    (hnext : i.val + 1 < K) :
    let i1 : Fin K := ⟨i.val + 1, hnext⟩
    w i * D38Staircase.stairNegGrad α w i - w i1 * D38Staircase.stairNegGrad α w i1 =
      (α i - D38Staircase.prefixProdW w i.val) * D38Staircase.prefixProdW w i.val

theorem k3_grad_and_loss_exact (w : Fin 3 → ℝ) :
    let w0 := w 0; let w1 := w 1; let w2 := w 2
    let p1 := w0 * w1; let p2 := p1 * w2
    let r1 := (1 - p1) + w2 * (1 - p2)
    D38Staircase.staircaseLoss (fun _ => 1) w =
      (1 / 2 : ℝ) * ((1 - w0) ^ 2 + (1 - p1) ^ 2 + (1 - p2) ^ 2) ∧
    D38Staircase.stairNegGrad (fun _ => 1) w 0 = (1 - w0) + w1 * r1 ∧
    D38Staircase.stairNegGrad (fun _ => 1) w 1 = w0 * r1 ∧
    D38Staircase.stairNegGrad (fun _ => 1) w 2 = p1 * (1 - p2)

theorem k3_phase1_step {η : ℝ} (hη0 : 0 < η) (hη_hi : η ≤ 1 / 512)
    {w : Fin 3 → ℝ} (hw : InK3Phase1 η w) :
    let w' := D40Staircase.stairGDStep (fun _ => 1) η w
    let g0 := D38Staircase.stairNegGrad (fun _ => 1) w 0
    let g1 := D38Staircase.stairNegGrad (fun _ => 1) w 1
    let g2 := D38Staircase.stairNegGrad (fun _ => 1) w 2
    (4 / 25 : ℝ) ≤ g0 ∧ g0 ≤ 3 ∧ 0 ≤ g1 ∧ g1 ≤ 2 ∧ 0 ≤ g2 ∧ g2 ≤ 1 ∧
    w 0 ≤ w' 0 ∧ w 1 ≤ w' 1 ∧ w 2 ≤ w' 2 ∧
    0 ≤ w' 2 ∧ w' 2 ≤ w' 1 ∧ w' 1 ≤ w' 0 ∧
    w' 0 - w' 1 ≤ 51 / 100 ∧
    w' 1 ^ 2 / 2 - 3 * η * w' 1 ≤ w' 2

theorem k3_phase2_step {η : ℝ} (hη0 : 0 < η) (hη_hi : η ≤ 1 / 512)
    {w : Fin 3 → ℝ} (hw : InK3Phase2 η w) :
    let w' := D40Staircase.stairGDStep (fun _ => 1) η w
    let g0 := D38Staircase.stairNegGrad (fun _ => 1) w 0
    let g1 := D38Staircase.stairNegGrad (fun _ => 1) w 1
    let g2 := D38Staircase.stairNegGrad (fun _ => 1) w 2
    w 0 ≤ 121 / 100 ∧ g0 ≤ 3 ∧ (3 / 20 : ℝ) ≤ g1 ∧ g1 ≤ 3 ∧ 0 ≤ g2 ∧ g2 ≤ 1 ∧
    1 ≤ w' 0 ∧ w' 0 - w' 1 ≤ 51 / 100 ∧
    0 ≤ w' 2 ∧ w' 2 ≤ w' 1 ∧ w' 1 ≤ w' 0 ∧
    w' 1 ^ 2 / 2 - 3 * η * w' 1 ≤ w' 2

theorem k3_handoff_loss_le {η : ℝ} (hη0 : 0 < η) (hη_hi : η ≤ 1 / 512)
    {w : Fin 3 → ℝ} (hw0_lo : 1 ≤ w 0) (hw0_hi : w 0 ≤ 122 / 100)
    (hw1_lo : 7 / 10 ≤ w 1) (hw1_hi : w 1 ≤ 1 + 3 * η)
    (hw2_le1 : w 2 ≤ 1 + 3 * η) (hbar : w 1 ^ 2 / 2 - 3 * η * w 1 ≤ w 2) :
    D38Staircase.staircaseLoss (fun _ => 1) w ≤ (19 / 20 : ℝ) ^ 2 / 2

theorem k3_handoff_1b_loss_le {η : ℝ} (hη0 : 0 < η) (hη_hi : η ≤ 1 / 512)
    {w : Fin 3 → ℝ} (hw1_lo : 4 / 5 ≤ w 1) (hw10 : w 1 ≤ w 0)
    (hw0_hi : w 0 ≤ 1 + 3 * η) (hw21 : w 2 ≤ w 1)
    (hbar : w 1 ^ 2 / 2 - 3 * η * w 1 ≤ w 2) :
    D38Staircase.staircaseLoss (fun _ => 1) w ≤ (19 / 20 : ℝ) ^ 2 / 2

theorem staircase_k3_gd_from_zero :
    ∃ (C_PL η₀ : ℝ), 0 < C_PL ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let w : ℕ → Fin 3 → ℝ := fun t => (D40Staircase.stairGDStep (fun _ => 1) η)^[t] 0
        ∃ T : ℕ, (T : ℝ) ≤ 12 / η + 2 ∧
          (∀ t ≤ T, 0 ≤ w t 2 ∧ w t 2 ≤ w t 1 ∧ w t 1 ≤ w t 0) ∧
          D38Staircase.staircaseLoss (fun _ => 1) (w T) ≤ (19 / 20 : ℝ) ^ 2 / 2 ∧
          (∀ s : ℕ, D38Staircase.staircaseLoss (fun _ => 1) (w (T + s)) ≤
            (1 - η / (2 * C_PL)) ^ s * ((19 / 20 : ℝ) ^ 2 / 2)) ∧
          Tendsto (fun t => D38Staircase.staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
          Tendsto (fun t => w t 0) atTop (𝓝 1) ∧
          Tendsto (fun t => w t 1) atTop (𝓝 1) ∧
          Tendsto (fun t => w t 2) atTop (𝓝 1)

theorem d41_k3_staircase_from_zero_witness :
    (let w : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 4]
     w 0 * D38Staircase.stairNegGrad (fun _ => 1) w 0 -
       w 1 * D38Staircase.stairNegGrad (fun _ => 1) w 1 = 1 / 4 ∧
     w 1 * D38Staircase.stairNegGrad (fun _ => 1) w 1 -
       w 2 * D38Staircase.stairNegGrad (fun _ => 1) w 2 = 5 / 36) ∧
    (∃ (η C_PL : ℝ), 0 < η ∧ 0 < C_PL ∧
      let w : ℕ → Fin 3 → ℝ := fun t => (D40Staircase.stairGDStep (fun _ => 1) η)^[t] 0
      ∃ T : ℕ, (T : ℝ) ≤ 12 / η + 2 ∧
        D38Staircase.staircaseLoss (fun _ => 1) (w T) ≤ (19 / 20 : ℝ) ^ 2 / 2 ∧
        (∀ s : ℕ, D38Staircase.staircaseLoss (fun _ => 1) (w (T + s)) ≤
          (1 - η / (2 * C_PL)) ^ s * ((19 / 20 : ℝ) ^ 2 / 2)) ∧
        Tendsto (fun t => w t 0) atTop (𝓝 1) ∧
        Tendsto (fun t => w t 1) atTop (𝓝 1) ∧
        Tendsto (fun t => w t 2) atTop (𝓝 1)) ∧
    (∀ η : ℝ, ∀ t : ℕ,
      D38Staircase.leapLoss (K

```

### `D42` — D42 (`D-4` | `D39 × M16 × D09`): — Anisotropic `Σ ≠ I_p` High-Dimensional Ridge & Ridgeless Double Descent — via the Silverstein Fixed-Point Equation & Spiked-Tail Benign Overfitti
*File*: `TheoryLab/NNSubRiemannian/D42AnisotropicDoubleDescent.lean` (886 lines | 13 theorems, 4 lemmas, 6 defs)

```lean
theorem silvD_gt_mul_silvF {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    v * silvF s γ v < silvD s γ v

theorem silvF_eq_unique {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ lam v1 v2 : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hv1 : 0 < v1) (hv2 : 0 < v2)
    (h1 : silvF s γ v1 = lam) (h2 : silvF s γ v2 = lam) :
    v1 = v2

theorem silvF_exists_unique {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    ∃! v : ℝ, 0 < v ∧ silvF s γ v = lam

theorem silv_eq_d39_of_iso {p : ℕ} (hp : 0 < p) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    silvF (fun _ : Fin p => (1 : ℝ)) γ (D39DoubleDescent.mpCompNeg γ lam) = lam ∧
    silvD (fun _ : Fin p => (1 : ℝ)) γ (D39DoubleDescent.mpCompNeg γ lam) =
      D39DoubleDescent.mpDenom γ (D39DoubleDescent.mpCompNeg γ lam) /
        (1 + D39DoubleDescent.mpCompNeg γ lam) ^ 2

theorem silvV_strictAnti_lam {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ lam1 lam2 v1 v2 : ℝ} (hγ : 0 < γ) (hlam1 : 0 ≤ lam1) (hlt : lam1 < lam2)
    (hv1 : 0 < v1) (hv2 : 0 < v2)
    (h1 : silvF s γ v1 = lam1) (h2 : silvF s γ v2 = lam2) :
    v2 < v1

theorem aniso_eq_d39_of_iso {p : ℕ} (hp : 0 < p) (β : Fin p → ℝ) {γ σ r lam : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hr : ∑ k : Fin p, β k ^ 2 = r ^ 2) :
    let v := D39DoubleDescent.mpCompNeg γ lam
    anisoBias (fun _ : Fin p => (1 : ℝ)) β γ v = D39DoubleDescent.hdRidgeBias γ lam r ∧
    anisoVar (fun _ : Fin p => (1 : ℝ)) γ σ v = D39DoubleDescent.hdRidgeVar γ lam σ

theorem anisoRisk_exact_decomp {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ σ r lam v : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hv : 0 < v) (hFv : silvF s γ v = lam) :
    anisoRisk s (fun _ => r / Real.sqrt (p : ℝ)) γ σ v =
      r ^ 2 / (γ * v) - σ ^ 2 + (σ ^ 2 - r ^ 2 * lam / γ) * (silvD s γ v)⁻¹

theorem anisoRisk_unique_opt_sigma_indep {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ σ r lam v lamStar vStar : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hr : 0 < r)
    (hlam : 0 < lam) (hv : 0 < v) (hFv : silvF s γ v = lam)
    (hlamStar : lamStar = γ * σ ^ 2 / r ^ 2)
    (hvStar : 0 < vStar) (hFvStar : silvF s γ vStar = lamStar) :
    let R := fun _ w => anisoRisk s (fun _ => r / Real.sqrt (p : ℝ)) γ σ w
    R lamStar vStar = r ^ 2 / (γ * vStar) - σ ^ 2 ∧
    (lam ≠ lamStar → R lamStar vStar < R lam v)

theorem aniso_underparam_var_universal {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun v => silvD s γ v) atTop (𝓝 (1 - γ)) ∧
    Tendsto (fun v => anisoVar s γ σ v) atTop (𝓝 (σ ^ 2 * γ / (1 - γ)))

theorem aniso_pole_at_gamma_one {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun v => silvD s 1 v) atTop (𝓝[>] 0) ∧
    Tendsto (fun v => anisoVar s 1 σ v) atTop atTop

theorem aniso_overparam_root_exists_unique {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ : ℝ} (hγ : 1 < γ) :
    ∃! v₀ : ℝ, 0 < v₀ ∧ silvF s γ v₀ = 0 ∧ 0 < silvD s γ v₀

theorem bartlett_spiked_tail_benign_overfitting (n : ℕ) (hn : 5 ≤ n)
    {r σ : ℝ} (hr : 0 < r) (_hσ : 0 < σ) :
    let p : ℕ := 1 + n ^ 2
    let γ : ℝ := (p : ℝ) / (n : ℝ)
    let s : Fin p → ℝ := fun k => if k.val = 0 then 1 else ((n : ℝ) ^ 2)⁻¹
    let β : Fin p → ℝ := fun k => if k.val = 0 then r else 0
    ∃ v₀ : ℝ,
      0 < v₀ ∧ silvF s γ v₀ = 0 ∧ 0 < silvD s γ v₀ ∧
      anisoBias s β γ v₀ ≤ 2 * r ^ 2 / (n : ℝ) ^ 2 ∧
      anisoVar s γ σ v₀ ≤ 5 * σ ^ 2 / (n : ℝ) ∧
      anisoRisk s β γ σ v₀ ≤ 2 * r ^ 2 / (n : ℝ) ^ 2 + 5 * σ ^ 2 / (n : ℝ) ∧
      r ^ 2 * (1 - 1 / (n : ℝ)) ≤ r ^ 2 * (1 - 1 / γ)

theorem d42_anisotropic_double_descent_witness :
    (∀ lam v lamStar vStar : ℝ,
      let s : Fin 2 → ℝ := ![1, 4]
      0 < lam → 0 < v → silvF s 1 v = lam →
      lamStar = 1 → 0 < vStar → silvF s 1 vStar = lamStar →
      lam ≠ lamStar →
      anisoRisk s (fun _ => 1 / Real.sqrt 2) 1 1 vStar <
        anisoRisk s (fun _ => 1 / Real.sqrt 2) 1 1 v) ∧
    (∃ v₀ : ℝ,
      let p : ℕ := 1 + 16 ^ 2
      let γ : ℝ := (p : ℝ) / 16
      let s : Fin p → ℝ := fun k => if k.val = 0 then 1 else ((16 : ℝ) ^ 2)⁻¹
      let β : Fin p → ℝ := fun k => if k.val = 0 then 1 else 0
      0 < v₀ ∧ silvF s γ v₀ = 0 ∧
      anisoRisk s β γ 1 v₀ ≤ 41 / 128 ∧
      (15 / 16 : ℝ) ≤ D39DoubleDescent.ridgelessRisk γ 1 1)

```

### `D43` — D43 (`D-5` | `D36 × M34`): — Coupled Softmax-Attention vs. Lookup-Memorizer Grokking Transition & — Universal `λ > 0` Stationary-Point Generalization Theorem
*File*: `TheoryLab/NNSubRiemannian/D43AttentionGrokking.lean` (808 lines | 10 theorems, 6 lemmas, 6 defs)

```lean
theorem hasDerivAt_attnProb {T : ℕ} (hT : 2 ≤ T) (β : ℝ) :
    HasDerivAt (attnProb T) (attnProb T β * (1 - attnProb T β)) β

theorem hasDerivAt_attnGrokLoss_beta {N T : ℕ} (hN : 0 < N) (hT : 2 ≤ T)
    (lam β w : ℝ) (M : Fin N → ℝ) :
    HasDerivAt (fun b => attnGrokLoss N T lam b w M)
      (w * (attnProb T β * (1 - attnProb T β)) * attnGrokMeanRes N T β w M + lam * β) β

theorem hasDerivAt_attnGrokLoss_w {N T : ℕ} (hN : 0 < N)
    (lam β w : ℝ) (M : Fin N → ℝ) :
    HasDerivAt (fun u => attnGrokLoss N T lam β u M)
      (attnProb T β * attnGrokMeanRes N T β w M + lam * w) w

theorem hasDerivAt_attnGrokLoss_mem {N T : ℕ} (hN : 0 < N)
    (lam β w : ℝ) (M : Fin N → ℝ) (i₀ : Fin N) :
    HasDerivAt (fun z => attnGrokLoss N T lam β w (Function.update M i₀ z))
      ((1 / (N : ℝ)) * (w * attnProb T β + M i₀ - 1) + lam * M i₀) (M i₀)

theorem attnGrok_fullGD_symmetry_reduction {N T : ℕ} (hN : 0 < N)
    (η lam β₀ w₀ m₀ : ℝ) :
    ∀ t : ℕ,
      let full := (attnGrokFullStep N T η lam)^[t] (β₀, w₀, fun _ => m₀)
      let red := (attnGrokRedStep N T η lam)^[t] (β₀, w₀, m₀)
      full = (red.1, red.2.1, fun _ => red.2.2)

theorem attnGrok_pure_mem_opt {N T : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 < lam) :
    let mStar := 1 / (1 + lam * (N : ℝ))
    attnGrokLoss N T lam 0 0 (fun _ => mStar) = lam * (N : ℝ) / (2 * (1 + lam * (N : ℝ))) ∧
    attnGrokTestLoss T 0 0 = 1 / 2 ∧
    (∀ M : Fin N → ℝ,
      lam * (N : ℝ) / (2 * (1 + lam * (N : ℝ))) ≤ attnGrokLoss N T lam 0 0 M)

theorem attnGrok_global_min_generalizes {N T : ℕ} {lam δ : ℝ}
    (hN : 0 < N) (hT : 2 ≤ T) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcross :
      let B := Real.log ((1 - δ) * ((T : ℝ) - 1) / δ)
      (1 + lam * (N : ℝ)) * (B ^ 2 + (1 / (1 - δ)) ^ 2) < δ ^ 2 * (N : ℝ)) :
    let B := Real.log ((1 - δ) * ((T : ℝ) - 1) / δ)
    attnGrokLoss N T lam B (1 / (1 - δ)) 0 < lam * (N : ℝ) / (2 * (1 + lam * (N : ℝ))) ∧
    ∀ (β w : ℝ) (M : Fin N → ℝ),
      attnGrokLoss N T lam β w M ≤ attnGrokLoss N T lam B (1 / (1 - δ)) 0 →
      attnGrokTestLoss T β w < δ ^ 2 / 2

theorem attnGrok_no_wd_memorization_trap {N T : ℕ} {η : ℝ}
    (hN : 0 < N) (hTN : 4 * N ≤ T) (hη0 : 0 < η) (hηN : η ≤ (N : ℝ) / 2) :
    ∀ t : ℕ,
      let full := (attnGrokFullStep N T η 0)^[t] (0, 0, fun _ => 0)
      attnGrokLoss N T 0 full.1 full.2.1 full.2.2 ≤ (1 / 2) * (1 - η / (N : ℝ)) ^ (2 * t) ∧
      full.1 ≤ 4 * (N : ℝ) ^ 2 / (T : ℝ) ^ 2 ∧
      full.2.1 ≤ 2 * (N : ℝ) / (T : ℝ) ∧
      9 / 32 ≤ attnGrokTestLoss T full.1 full.2.1

theorem attnGrok_every_crit_pt_generalizes {N T : ℕ} {lam β w : ℝ} {M : Fin N → ℝ}
    (hN : 0 < N) (hT : 2 ≤ T) (hlam : 0 < lam)
    (hβ : w * (attnProb T β * (1 - attnProb T β)) * attnGrokMeanRes N T β w M + lam * β = 0)
    (hw : attnProb T β * attnGrokMeanRes N T β w M + lam * w = 0)
    (hM : ∀ i : Fin N, (1 / (N : ℝ)) * (w * attnProb T β + M i - 1) + lam * M i = 0) :
    ∃ m : ℝ,
      (∀ i, M i = m) ∧
      0 < β ∧ 0 < w ∧ 0 < m ∧
      w * attnProb T β = (N : ℝ) * (attnProb T β) ^ 2 * m ∧
      (N : ℝ) / ((T : ℝ) ^ 2 * (1 + lam * (N : ℝ)) + (N : ℝ)) < w * attnProb T β ∧
      m < (T : ℝ) ^ 2 / ((T : ℝ) ^ 2 * (1 + lam * (N : ℝ)) + (N : ℝ))

theorem d43_attention_grokking_witness :
    (∀ t : ℕ,
      let full := (attnGrokFullStep 1 4 (1 / 2) 0)^[t] (0, 0, fun _ => 0)
      attnGrokLoss 1 4 0 full.1 full.2.1 full.2.2 ≤ (1 / 2) * (1 / 2 : ℝ) ^ (2 * t) ∧
      9 / 32 ≤ attnGrokTestLoss 4 full.1 full.2.1) ∧
    (∀ (β w : ℝ) (M : Fin 160 → ℝ),
      w * (attnProb 4 β * (1 - attnProb 4 β)) * attnGrokMeanRes 160 4 β w M +
        (1 / 1600 : ℝ) * β = 0 →
      attnProb 4 β * attnGrokMeanRes 160 4 β w M + (1 / 1600 : ℝ) * w = 0 →
      (∀ i, (1 / (160 : ℝ)) * (w * attnProb 4 β + M i - 1) + (1 / 1600 : ℝ) * M i = 0) →
      9 / 10 < w * attnProb 4 β ∧ attnGrokTestLoss 4 β w < 1 / 200) ∧
    (let B := Real.log ((1 - (1 / 5 : ℝ)) * ((4 : ℝ) - 1) / (1 / 5 : ℝ))
     attnGrokLoss 1000 4 (1 / 1000) B (5 / 4) 0 < (1 / 1000 : ℝ) * 1000 / (2 * (1 + (1 / 1000 : ℝ) * 1000)) ∧
     ∀ (β w : ℝ) (M : Fin 1000 → ℝ),
       attnGrokLoss 1000 4 (1 / 1000) β w M ≤ attnGrokLoss 1000 4 (1 / 1000) B (5 / 4) 0 →
       attnGrokTestLoss 4 β w < 1 / 50)

```

### `D43` — D43 (`D43-R` | `O15 × O41 × O45 × O39` | Motivated by `P01`): — Sharp Two-Sided Operator-Norm Amplification Under Non-Commuting Moving Shaped Weight Decay
*File*: `TheoryLab/NNSubRiemannian/D43MovingShapedWDAmplification.lean` (1680 lines | 6 theorems, 0 lemmas, 2 defs)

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

### `D44` — D44 (`D × O` | `O15 × E07 × O41 × O45 × M31`): — Anisotropic Shaped Weight Decay as Implicit Spectral Filtering, — Exact `O41` Tail-Amplification Compensation & Early-vs.-Late SNR 
*File*: `TheoryLab/NNSubRiemannian/D44AnisotropicWDFiltering.lean` (687 lines | 7 theorems, 1 lemmas, 3 defs)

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

### `D45` — D45 Stage 1 (`D-5` | `D43`): — Finite-Step `λ > 0` Delayed-Plateau Memorization & Phase-3 Decay Tail — on the Coupled `(N + 2)`-Parameter Softmax-Attention vs. Lookup-Memorizer Sys
*File*: `TheoryLab/NNSubRiemannian/D45AttnGrokDelayedPlateauStage1.lean` (506 lines | 4 theorems, 3 lemmas, 2 defs)

```lean
theorem attnGrokRed_inv_all {N T : ℕ} (hN : 4 ≤ N) (hTN : 4 * N ≤ T)
    {η lam : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam) (hlamN : lam * (N : ℝ) ≤ 1 / 16) :
    ∀ t : ℕ, InPhase1Inv T ((attnGrokRedStep N T η lam)^[t] (0, 0, 0))
  | 0 => ⟨le_rfl, by norm_num, le_rfl, by norm_num, le_rfl, by norm_num, by norm_num⟩
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact attnGrokRed_inv_step hN hTN hη0 hη1 hlam0 hlamN
      (attnGrokRed_inv_all hN hTN hη0 hη1 hlam0 hlamN t)
/-- **Universal Bernoulli Delayed-Generalization Plateau Lower Bound**:
From ANY step `t₁` with `m_{t₁} ≥ 3/4` and `e_s ≥ 0` on `[t₁, t₁ + k)` (works for ANY `T ≥ 2`!),
for ALL `k` with `k η λ ≤ 1/4`, `m_{t₁ + k} ≥ 9/16` and `testLoss(t₁ + k) ≥ 81/512 > 1/8`. -/

theorem attnGrokRed_phase1_and_delayed_plateau {N T : ℕ} (hN : 4 ≤ N) (hTN : 4 * N ≤ T)
    {η lam : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam) (hlamN : lam * (N : ℝ) ≤ 1 / 16) :
    ∃ t₁ : ℕ, (t₁ : ℝ) ≤ 6 * (N : ℝ) / η + 1 ∧
      let s₁ := (attnGrokRedStep N T η lam)^[t₁] (0, 0, 0)
      (3 / 4 : ℝ) ≤ s₁.2.2 ∧
      s₁.2.1 * attnProb T s₁.1 ≤ 1 / 16 ∧
      redTrainLoss T s₁ ≤ 1 / 32 ∧
      (∀ k : ℕ, (k : ℝ) * η * lam ≤ 1 / 4 →
        let sk := (attnGrokRedStep N T η lam)^[t₁ + k] (0, 0, 0)
        let full := (attnGrokFullStep N T η lam)^[t₁ + k] (0, 0, fun _ => 0)
        full = (sk.1, sk.2.1, fun _ => sk.2.2) ∧
        (9 / 16 : ℝ) ≤ sk.2.2 ∧
        (1 / 8 : ℝ) < attnGrokTestLoss T full.1 full.2.1)

theorem attnGrokRed_phase3_exp_m_decay {N T : ℕ} (hN : 0 < N)
    {η lam : ℝ} (hη0 : 0 < η) (hlam0 : 0 < lam) (hηlam : η * lam ≤ 2)
    {s₀ : ℝ × ℝ × ℝ} (k : ℕ)
    (he_small : ∀ j < k,
      let s := (attnGrokRedStep N T η lam)^[j] s₀
      1 - s.2.1 * attnProb T s.1 - s.2.2 ≤ ((N : ℝ) * lam / 2) * s.2.2) :
    let sk := (attnGrokRedStep N T η lam)^[k] s₀
    sk.2.2 ≤ (1 - η * lam / 2) ^ k * s₀.2.2

theorem d45_delayed_plateau_stage1_witness :
    ∃ t₁ : ℕ, t₁ ≤ 97 ∧
      redTrainLoss 16 ((attnGrokRedStep 4 16 (1 / 4) (1 / 1000))^[t₁] (0, 0, 0)) ≤ 1 / 32 ∧
      ∀ k : ℕ, k ≤ 1000 →
        let full := (attnGrokFullStep 4 16 (1 / 4) (1 / 1000))^[t₁ + k] (0, 0, fun _ => 0)
        (1 / 8 : ℝ) < attnGrokTestLoss 16 full.1 full.2.1

```

### `D45` — D45 Stage 2 (`D-5` | `D43 × D45 Stage 1`): — Autonomous End-to-End 3-Phase Grokking Closure on the Full `(N + 2)`-Parameter — Softmax-Attention vs. Lookup-Memorizer System
*File*: `TheoryLab/NNSubRiemannian/D45AttnGrokFullGrokking.lean` (3492 lines | 3 theorems, 15 lemmas, 9 defs)

```lean
theorem phase1_exit {N : ℕ} (hN : 65536 ≤ N) {η lam : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam)
    (hlam : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤ 1 / 100) :
    ∃ t₁ : ℕ, (t₁ : ℝ) ≤ 6 * (N : ℝ) / η + 1 ∧
      let s₁ := (attnGrokRedStep N N η lam)^[t₁] (0, 0, 0)
      (3 / 4 : ℝ) ≤ s₁.2.2 ∧ s₁.2.2 ≤ 13 / 16 ∧
      (1 / 8 : ℝ) ≤ s₁.1 ∧ s₁.1 ≤ 5 / 8 ∧
      0 ≤ s₁.2.1 ∧ s₁.2.1 ≤ 1 ∧
      s₁.1 ≤ s₁.2.1 ^ 2 ∧ s₁.2.1 ^ 2 ≤ 3 * s₁.1 + 1 ∧
      (1 / 8 : ℝ) ≤ 1 - s₁.2.1 * attnProb N s₁.1 - s₁.2.2 ∧
      grokCe N * grokEst N lam s₁.1 (attnProb N s₁.1) s₁.2.1 ≤
        1 - s₁.2.1 * attnProb N s₁.1 - s₁.2.2 ∧
      redTrainLoss N s₁ ≤ 1 / 32

theorem attnGrokFull_autonomous_three_phase_grokking {N : ℕ} (hN : 65536 ≤ N) {η lam : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam)
    (hlam : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 ≤ 1 / 100000) :
    ∃ t₁ t₂ t₃ t₄ : ℕ,
      t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ t₃ ≤ t₄ ∧
      (t₁ : ℝ) ≤ 6 * (N : ℝ) / η + 1 ∧
      ((t₂ - t₁ : ℕ) : ℝ) ≤ 320 * (7 + Real.log (N : ℝ)) / (η * lam) + 2 ∧
      ((t₃ - t₂ : ℕ) : ℝ) ≤
        4 * Real.log (N : ℝ) / η *
          Real.log (1 / (lam * Real.log (N : ℝ) * (2 + Real.log (N : ℝ)))) + 1 ∧
      ((t₄ - t₃ : ℕ) : ℝ) ≤ 6 / (η * lam) + 1 ∧
      let f₁ := (attnGrokFullStep N N η lam)^[t₁] (0, 0, fun _ => 0)
      let f₄ := (attnGrokFullStep N N η lam)^[t₄] (0, 0, fun _ => 0)
      redTrainLoss N ((attnGrokRedStep N N η lam)^[t₁] (0, 0, 0)) ≤ 1 / 32 ∧
      (3 / 4 : ℝ) ≤ f₁.2.2 ⟨0, by omega⟩ ∧
      (∀ k : ℕ, (k : ℝ) * η * lam ≤ 1 / 4 →
        let fk := (attnGrokFullStep N N η lam)^[t₁ + k] (0, 0, fun _ => 0)
        (1 / 8 : ℝ) < attnGrokTestLoss N fk.1 fk.2.1) ∧
      attnGrokTestLoss N f₄.1 f₄.2.1 ≤ 1 / 50

theorem d45_full_grokking_witness :
    ∃ t₁ t₄ : ℕ, t₁ ≤ 1572865 ∧ t₁ ≤ t₄ ∧
      redTrainLoss 65536
        ((attnGrokRedStep 65536 65536 (1 / 4) (1 / 200000000000000))^[t₁] (0, 0, 0)) ≤ 1 / 32 ∧
      (∀ k : ℕ, k ≤ 200000000000000 →
        let fk := (attnGrokFullStep 65536 65536 (1 / 4) (1 / 200000000000000))^[t₁ + k] (0, 0, fun _ => 0)
        (1 / 8 : ℝ) < attnGrokTestLoss 65536 fk.1 fk.2.1) ∧
      let f₄ := (attnGrokFullStep 65536 65536 (1 / 4) (1 / 200000000000000))^[t₄] (0, 0, fun _ => 0)
      attnGrokTestLoss 65536 f₄.1 f₄.2.1 ≤ 1 / 50

```

### `D46` — D-ORDER-OBS (`D46`, Flagship Cross-Pillar Unification P0+): — Unprojected Epoch-Order Holonomy & Measurable Held-Out Prediction Gap
*File*: `TheoryLab/NNSubRiemannian/D46EpochOrderHolonomyObs.lean` (3319 lines | 3 theorems, 38 lemmas, 24 defs)

```lean
theorem unprojected_epoch_sgd_holonomy_tracking {p q N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {Pmap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {r M₁ M₂ M₃ P₁ P₂ κ : ℝ}
    (hspec : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    (hN : 1 ≤ N)
    {a : Fin N → EuclideanSpace ℝ (Fin q)} (hsum0 : ∑ i : Fin N, a i = 0)
    {ν : Equiv.Perm (Fin N) → ℝ} (hν0 : ∀ π, 0 ≤ ν π) (hν1 : ∑ π, ν π = 1)
    {z₀ : EuclideanSpace ℝ (Fin p)} (hz₀ : Φ z₀ = 0)
    {T : ℝ} (hT : 0 < T)
    {z : ℝ → EuclideanSpace ℝ (Fin p)} (hz_init : z 0 = z₀)
    (hz_ode : ∀ s ∈ Set.Icc (0 : ℝ) T, Φ (z s) = 0 ∧ HasDerivAt z (orderDrift Φ a ν (z s)) s) :
    ∃ (C_T η₀ : ℝ), 0 < C_T ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let K := Nat.floor (T / η ^ 2)
        (∀ (ω : Fin K → Equiv.Perm (Fin N)) (k : ℕ), epochTraj Φ a η z₀ ω k ∈ tube Φ r) ∧
        ∑ ω : Fin K → Equiv.Perm (Fin N),
          prodWeight ν ω *
            ((Finset.range (K + 1)).sup' (by simp) fun k =>
              ‖epochTraj Φ a η z₀ ω k - z ((k : ℝ) * η ^ 2)‖ ^ 2) ≤ C_T * η ^ 2

theorem unprojected_epoch_sgd_observable_tracking {p q m N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {Pmap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {r M₁ M₂ M₃ P₁ P₂ κ : ℝ}
    (hspec : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    (hN : 1 ≤ N)
    {a : Fin N → EuclideanSpace ℝ (Fin q)} (hsum0 : ∑ i : Fin N, a i = 0)
    {ν : Equiv.Perm (Fin N) → ℝ} (hν0 : ∀ π, 0 ≤ ν π) (hν1 : ∑ π, ν π = 1)
    {z₀ : EuclideanSpace ℝ (Fin p)} (hz₀ : Φ z₀ = 0)
    {T : ℝ} (hT : 0 < T)
    {z : ℝ → EuclideanSpace ℝ (Fin p)} (hz_init : z 0 = z₀)
    (hz_ode : ∀ s ∈ Set.Icc (0 : ℝ) T, Φ (z s) = 0 ∧ HasDerivAt z (orderDrift Φ a ν (z s)) s)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)} {L_Ψ : ℝ} (hLΨ : 0 ≤ L_Ψ)
    (hΨ_lip : ∀ x ∈ tube Φ r, ∀ y ∈ tube Φ r, ‖Ψ x - Ψ y‖ ≤ L_Ψ * ‖x - y‖) :
    ∃ (C_T η₀ : ℝ), 0 < C_T ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let K := Nat.floor (T / η ^ 2)
        ∑ ω : Fin K → Equiv.Perm (Fin N),
          prodWeight ν ω *
            ((Finset.range (K + 1)).sup' (by simp) fun k =>
              ‖Ψ (epochTraj Φ a η z₀ ω k) - Ψ (z ((k : ℝ) * η ^ 2))‖ ^ 2) ≤
            C_T * L_Ψ ^ 2 * η ^ 2

theorem rotation_epoch_order_obs_witness :
    let ν_fwd : Equiv.Perm (Fin 3) → ℝ := fun π => if π = 1 then 1 else 0
    let ν_rev : Equiv.Perm (Fin 3) → ℝ := fun π => if π = Equiv.swap 0 2 then 1 else 0
    (∀ z, rotPhi z = 0 → vertCouplingPlus rotPhi z rotE1 rotE2 = 0 ∧
        vertCouplingMinus rotPhi z rotE1 rotE2 = -rotEPhi) ∧
    (∀ s : ℝ, rotPhi (rotSlow 1 s) = 0 ∧ rotPhi (rotSlow (-1) s) = 0 ∧
        rotTestLoss (rotSlow 1 s) = 1 - Real.sin s ∧ rotTestLoss (rotSlow (-1) s) = 1 + Real.sin s) ∧
    (rotTestLoss (rotSlow 1 (Real.pi / 2)) = 0 ∧ rotTestLoss (rotSlow (-1) (Real.pi / 2)) = 2) ∧
    (∃ (C η₀ : ℝ), 0 < C ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let K := Nat.floor ((Real.pi / 2) / η ^ 2)
        ((Finset.range (K + 1)).sup' (by simp) fun k =>
            ‖epochTraj rotPhi rotTargets η rotInit (fun _ : Fin K => (1 : Equiv.Perm (Fin 3))) k -
              rotSlow 1 ((k : ℝ) * η ^ 2)‖ ^ 2) ≤ C * η ^ 2 ∧
        ((Finset.range (K + 1)).sup' (by simp) fun k =>
            ‖epochTraj rotPhi rotTargets η rotInit (fun _ : Fin K => Equiv.swap (0 : Fin 3) 2) k -
              rotSlow (-1) ((k : ℝ) * η ^ 2)‖ ^ 2) ≤ C * η ^ 2)

```

### `D47` — D47 (`D-4` | `D42 × D39`): — General Anisotropic Signal-Prior Double Descent, Exact Optimal-Ridge Phase Separation, — Non-Asymptotic Effective-Rank Benign Overfitting & PSD Resolve
*File*: `TheoryLab/NNSubRiemannian/D47AnisotropicSignalPriorAndEffRank.lean` (1101 lines | 14 theorems, 8 lemmas, 11 defs)

```lean
theorem hasDerivAt_anisoRisk_v {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    (β : Fin p → ℝ) {γ σ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hF : 0 ≤ D42AnisoDD.silvF s γ v) :
    HasDerivAt (fun w => D42AnisoDD.anisoRisk s β γ σ w)
      ((2 / D42AnisoDD.silvD s γ v) *
        ((γ / (p : ℝ)) * v * (D42AnisoDD.anisoRisk s β γ σ v + σ ^ 2) * silvS3 s v -
          silvB3 s β v)) v

theorem hasDerivAt_anisoRisk_v_weighted_sum {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ}
    (hs : ∀ k, 0 < s k) (β : Fin p → ℝ) {γ σ v : ℝ} (hγ : 0 < γ) (hv : 0 < v)
    (hF : 0 ≤ D42AnisoDD.silvF s γ v) :
    HasDerivAt (fun w => D42AnisoDD.anisoRisk s β γ σ w)
      ((2 / ((p : ℝ) * D42AnisoDD.silvD s γ v)) *
        ∑ k : Fin p, (s k ^ 2 / (1 + s k * v) ^ 3) *
          (γ * v * (D42AnisoDD.anisoRisk s β γ σ v + σ ^ 2) - (p : ℝ) * β k ^ 2)) v

theorem anisoRisk_deriv_v_iso_bridge {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    (β : Fin p → ℝ) {γ σ r lam v : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hv : 0 < v)
    (hFv : D42AnisoDD.silvF s γ v = lam) (hβ : ∀ k, β k ^ 2 = r ^ 2 / (p : ℝ)) :
    HasDerivAt (fun w => D42AnisoDD.anisoRisk s β γ σ w)
      ((2 * γ / ((p : ℝ) * D42AnisoDD.silvD s γ v ^ 2)) *
        (σ ^ 2 - r ^ 2 * lam / γ) * v * silvS3 s v) v

theorem blt_ridge_v_sandwich {p n k : ℕ} (hn : 0 < n) (hnp : n < p) (h2k : 2 * k ≤ n)
    {s : Fin p → ℝ} (hs : ∀ j, 0 < s j) {sTail lam v : ℝ}
    (hsTail_pos : 0 < sTail) (hsTail : ∀ j : Fin p, k ≤ j.val → s j ≤ sTail)
    (hlam : 0 ≤ lam) (hr1 : 2 * (n : ℝ) * sTail ≤ tailSum s k + (n : ℝ) * lam)
    (hv : 0 < v) (hFv : D42AnisoDD.silvF s ((p : ℝ) / (n : ℝ)) v = lam) :
    let effS := tailSum s k + (n : ℝ) * lam
    0 < effS ∧
    (n : ℝ) / (2 * effS) ≤ v ∧
    v ≤ 2 * (n : ℝ) / effS

theorem blt_ridge_effRank_risk_bound {p n k : ℕ} (hn : 0 < n) (hnp : n < p) (h4k : 4 * k ≤ n)
    {s : Fin p → ℝ} (hs : ∀ j, 0 < s j) (β : Fin p → ℝ) {σ sTail lam v : ℝ}
    (hsTail_pos : 0 < sTail) (hsTail : ∀ j : Fin p, k ≤ j.val → s j ≤ sTail)
    (hlam : 0 ≤ lam) (hr1 : 2 * (n : ℝ) * sTail ≤ tailSum s k + (n : ℝ) * lam)
    (hr2 : 16 * (n : ℝ) * tailSqSum s k ≤ (tailSum s k + (n : ℝ) * lam) ^ 2)
    (hv : 0 < v) (hFv : D42AnisoDD.silvF s ((p : ℝ) / (n : ℝ)) v = lam) :
    let γ := (p : ℝ) / (n : ℝ)
    let effS := tailSum s k + (n : ℝ) * lam
    let varRate := (k : ℝ) / (n : ℝ) + 4 * (n : ℝ) * tailSqSum s k / effS ^ 2
    let biasRate := (4 / (n : ℝ) ^ 2) * effS ^ 2 * headInvSignal s β k + tailSignal s β k
    (1 / 2 : ℝ) ≤ D42AnisoDD.silvD s γ v ∧
    D42AnisoDD.anisoVar s γ σ v ≤ 2 * σ ^ 2 * varRate ∧
    D42AnisoDD.anisoBias s β γ v ≤ 2 * biasRate ∧
    D42AnisoDD.anisoRisk s β γ σ v ≤ 2 * biasRate + 2 * σ ^ 2 * varRate

theorem blt_ridgeless_exists_and_risk_bound {p n k : ℕ} (hn : 0 < n) (hnp : n < p) (h4k : 4 * k ≤ n)
    {s : Fin p → ℝ} (hs : ∀ j, 0 < s j) (β : Fin p → ℝ) {σ sTail : ℝ}
    (hsTail_pos : 0 < sTail) (hsTail : ∀ j : Fin p, k ≤ j.val → s j ≤ sTail)
    (hr1 : 2 * (n : ℝ) * sTail ≤ tailSum s k)
    (hr2 : 16 * (n : ℝ) * tailSqSum s k ≤ tailSum s k ^ 2) :
    let γ := (p : ℝ) / (n : ℝ)
    let S := tailSum s k
    let varRate := (k : ℝ) / (n : ℝ) + 4 * (n : ℝ) * tailSqSum s k / S ^ 2
    let biasRate := (4 / (n : ℝ) ^ 2) * S ^ 2 * headInvSignal s β k + tailSignal s β k
    ∃! v₀ : ℝ, 0 < v₀ ∧ D42AnisoDD.silvF s γ v₀ = 0 ∧
      (1 / 2 : ℝ) ≤ D42AnisoDD.silvD s γ v₀ ∧
      D42AnisoDD.anisoVar s γ σ v₀ ≤ 2 * σ ^ 2 * varRate ∧
      D42AnisoDD.anisoBias s β γ v₀ ≤ 2 * biasRate ∧
      D42AnisoDD.anisoRisk s β γ σ v₀ ≤ 2 * biasRate + 2 * σ ^ 2 * varRate

theorem twoEig_ridgeless_exact {a : ℝ} (ha : 0 < a) (σ : ℝ) :
    let s : Fin 2 → ℝ := ![a ^ 2, 1]
    D42AnisoDD.silvF s 2 a⁻¹ = 0 ∧
    D42AnisoDD.silvD s 2 a⁻¹ = 2 * a / (1 + a) ^ 2 ∧
    D42AnisoDD.anisoRisk s ![1, 0] 2 σ a⁻¹ = a / 2 + σ ^ 2 * (a ^ 2 + 1) / (2 * a) ∧
    D42AnisoDD.anisoRisk s ![0, 1] 2 σ a⁻¹ = a / 2 + σ ^ 2 * (a ^ 2 + 1) / (2 * a)

theorem twoEig_aligned_ridgeless_strictly_optimal :
    let s : Fin 2 → ℝ := ![100, 1]
    let β : Fin 2 → ℝ := ![1, 0]
    D42AnisoDD.silvF s 2 (1 / 10) = 0 ∧
    D42AnisoDD.anisoRisk s β 2 (1 / 2) (1 / 10) = 501 / 80 ∧
    ∀ lam v : ℝ, 0 < lam → 0 < v → D42AnisoDD.silvF s 2 v = lam →
      D42AnisoDD.anisoRisk s β 2 (1 / 2) (1 / 10) < D42AnisoDD.anisoRisk s β 2 (1 / 2) v

theorem twoEig_zero_noise_ridge_beats_ridgeless {a : ℝ} (ha : 8 / 3 < a) :
    let s : Fin 2 → ℝ := ![a ^ 2, 1]
    let β : Fin 2 → ℝ := ![0, 1]
    let v : ℝ := (a ^ 2)⁻¹
    let lam : ℝ := a ^ 2 * (a ^ 2 - 1) / (2 * (a ^ 2 + 1))
    0 < lam ∧ 0 < v ∧
    D42AnisoDD.silvF s 2 v = lam ∧
    D42AnisoDD.anisoRisk s β 2 0 v = 4 * a ^ 4 / (3 * (a ^ 2 + 1) ^ 2 - 4) ∧
    D42AnisoDD.anisoRisk s β 2 0 v < 4 / 3 ∧
    4 / 3 < D42AnisoDD.anisoRisk s β 2 0 a⁻¹

theorem ridge_linear_system_exists_unique {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsMatrixPSD A) {lam : ℝ} (hlam : 0 < lam) (w : Fin p → ℝ) :
    ∃! β : Fin p → ℝ,
      (A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w ∧
      euclNorm β ≤ lam⁻¹ * euclNorm w

theorem ridge_estimator_and_risk_stability {p : ℕ}
    {A Ahat : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsMatrixPSD A) (hAhat : IsMatrixPSD Ahat)
    {ε L_A lam : ℝ} (hε : 0 ≤ ε) (hLA : 0 ≤ L_A) (hlam : 0 < lam)
    (hdiff : OpNormLe (A - Ahat) ε) (hboundA : OpNormLe A L_A) (w : Fin p → ℝ) :
    ∃ β βhat : Fin p → ℝ,
      (A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w ∧
      (Ahat + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βhat = w ∧
      euclNorm (βhat - β) ≤ (ε / lam ^ 2) * euclNorm w ∧
      0 ≤ dotProduct (βhat - β) (A.mulVec (βhat - β)) ∧
      dotProduct (βhat - β) (A.mulVec (βhat - β)) ≤
        L_A * (ε / lam ^ 2) ^ 2 * euclNorm w ^ 2

theorem d47_multispike_blt_witness :
    let p : ℕ := 2 + 256
    let γ : ℝ := (p : ℝ) / 16
    let s : Fin p → ℝ := fun j => if j.val = 0 then 4 else if j.val = 1 then 1 else (256 : ℝ)⁻¹
    let β : Fin p → ℝ := fun j => if j.val = 0 then 1 else 0
    ∃ v₀ : ℝ, 0 < v₀ ∧ D42AnisoDD.silvF s γ v₀ = 0 ∧
      D42AnisoDD.anisoRisk s β γ 1 v₀ ≤ 97 / 128 ∧
      (121 / 129 : ℝ) ≤ D39DoubleDescent.ridgelessRisk γ 1 1 ∧
      (97 / 128 : ℝ) < 121 / 129

theorem d47_ridge_rescue_witness :
    let p : ℕ := 1 + 16
    let γ : ℝ := (p : ℝ) / 16
    let s : Fin p → ℝ := fun j => if j.val = 0 then 1 else (16 : ℝ)⁻¹
    tailSum s 1 < 2 * (16 : ℝ) * (16 : ℝ)⁻¹ ∧
    ∃ v : ℝ, 0 < v ∧ D42AnisoDD.silvF s γ v = 1 ∧ D42AnisoDD.anisoVar s γ 1 v ≤ 1 / 6

theorem d47_phase_separation_and_resolvent_witness :
    (∃ v : ℝ, 0 < v ∧ D42AnisoDD.silvF ![100, 1] 2 v = 1 / 2 ∧
      D42AnisoDD.anisoRisk ![100, 1] ![1, 0] 2 (1 / 2) (1 / 10) <
        D42AnisoDD.anisoRisk ![100, 1] ![1, 0] 2 (1 / 2) v) ∧
    (D42AnisoDD.silvF ![16, 1] 2 (1 / 16) = 120 / 17 ∧
      D42AnisoDD.anisoRisk ![16, 1] ![0, 1] 2 0 (1 / 16) = 1024 / 863 ∧
      D42AnisoDD.anisoRisk ![16, 1] ![0, 1] 2 0 (1 / 4) = 2 ∧
      (1024 / 863 : ℝ) < 2) ∧
    (∃ β βhat : Fin 2 → ℝ,
      (Matrix.diagonal ![4, 1] + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec β = ![1, 0] ∧
      (Matrix.diagonal ![41 / 10, 9 / 10] + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βhat = ![1, 0] ∧
      euclNorm (βhat - β) ≤ 1 / 10)

```

### `D48` — D48 (`D-4` | `D47 × M37` | Reuses `M56`): — Finite-Sample Gaussian Wishart Operator-Norm Concentration & — End-to-End Sample-Covariance Ridge Excess-Risk Stability
*File*: `TheoryLab/NNSubRiemannian/D48WishartConcentrationAndRidgeStability.lean` (1400 lines | 11 theorems, 5 lemmas, 2 defs)

```lean
theorem lintegral_exp_chiSq_stdGaussMeasure (n : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (t * sqNormVec z)) ∂stdGaussMeasure n =
      ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * Real.log (1 - 2 * t)))

theorem stdGaussMeasure_chiSq_upper_tail (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    stdGaussMeasure n {z : Fin n → ℝ |
      2 * Real.sqrt ((n : ℝ) * x) + 2 * x ≤ sqNormVec z - (n : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-x))

theorem stdGaussMeasure_chiSq_lower_tail {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    stdGaussMeasure n {z : Fin n → ℝ |
      sqNormVec z - (n : ℝ) ≤ -2 * Real.sqrt ((n : ℝ) * x)} ≤
      ENNReal.ofReal (Real.exp (-x))

theorem wishart_unit_quad_tail {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {u : Fin p → ℝ} (hu : sqNormVec u = 1) {x : ℝ} (hx : 0 ≤ x) :
    let t : ℝ := 2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ)
    stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
      t < |dotProduct u ((sampleCov n p (matOfVec n p z) - 1).mulVec u)|} ≤
      ENNReal.ofReal (2 * Real.exp (-x))

theorem exists_sphere_quarter_net (p : ℕ) :
    ∃ N : Finset (Fin p → ℝ),
      (∀ u ∈ N, euclNorm u = 1) ∧
      (∀ v : Fin p → ℝ, euclNorm v = 1 → ∃ u ∈ N, euclNorm (v - u) ≤ 1 / 4) ∧
      (N.card : ℝ) ≤ 9 ^ p

theorem opNormLe_of_quarter_net {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) {N : Finset (Fin p → ℝ)}
    (hNu : ∀ u ∈ N, euclNorm u = 1)
    (hcov : ∀ v : Fin p → ℝ, euclNorm v = 1 → ∃ u ∈ N, euclNorm (v - u) ≤ 1 / 4)
    {η : ℝ} (hη : 0 ≤ η) (hnet : ∀ u ∈ N, |dotProduct u (M.mulVec u)| ≤ η) :
    OpNormLe M (2 * η)

theorem wishart_isotropic_opNorm_concentration {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {s : ℝ} (hs : 0 ≤ s) :
    let x : ℝ := (p : ℝ) * Real.log 9 + s
    let ε : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
    stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
      ¬ OpNormLe (sampleCov n p (matOfVec n p z) - 1) ε} ≤
      ENNReal.ofReal (2 * Real.exp (-s))

theorem wishart_anisotropic_opNorm_concentration {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) {s : ℝ} (hs : 0 ≤ s) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (p : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
      stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
        ¬ OpNormLe (sampleCov n p (matOfVec n p z * B) - Sig) (L * ε)} ≤
        ENNReal.ofReal (2 * Real.exp (-s))

theorem wishart_end_to_end_ridge_risk_stability {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lam s : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hlam : 0 < lam) (hs : 0 ≤ s)
    (w : Fin p → ℝ) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (p : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
      ENNReal.ofReal (1 - 2 * Real.exp (-s)) ≤
        stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
          ∃ β βhat : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w ∧
            (sampleCov n p (matOfVec n p z * B) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βhat = w ∧
            euclNorm (βhat - β) ≤ ((L * ε) / lam ^ 2) * euclNorm w ∧
            0 ≤ dotProduct (βhat - β) (Sig.mulVec (βhat - β)) ∧
            dotProduct (βhat - β) (Sig.mulVec (βhat - β)) ≤
              L ^ 3 * (ε / lam ^ 2) ^ 2 * euclNorm w ^ 2}

theorem chiSq_sample_var_exact_p1 {n : ℕ} (hn : 1 ≤ n) :
    ∫ z : Fin n → ℝ, (sqNormVec z / (n : ℝ) - 1) ^ 2 ∂stdGaussMeasure n = 2 / (n : ℝ)

theorem d48_wishart_ridge_witness :
    let x : ℝ := (2 : ℝ) * Real.log 9 + 2
    let ε : ℝ := 2 * (2 * Real.sqrt (x / 1000) + 2 * x / 1000)
    ε < 1 / 2 ∧
    (∫ z : Fin 1000 → ℝ, (sqNormVec z / 1000 - 1) ^ 2 ∂stdGaussMeasure 1000 = 1 / 500) ∧
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsSymm ∧ B * B = Matrix.diagonal ![4, 1] ∧
      ENNReal.ofReal (1 - 2 * Real.exp (-2)) ≤
        stdGaussMeasure (1000 * 2) {z : Fin (1000 * 2) → ℝ |
          ∃ β βhat : Fin 2 → ℝ,
            (Matrix.diagonal ![4, 1] + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec β = ![1, 0] ∧
            (sampleCov 1000 2 (matOfVec 1000 2 z * B) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βhat = ![1, 0] ∧
            euclNorm (βhat - β) ≤ 2}

```

### `D49` — D49 (`D-4` | `D47 × D48`): — Random-Design Gaussian Label-Noise Cross-Term Concentration, — End-to-End Noisy Ridge Regression Excess Risk & Exact Minimax `p / n` Variance
*File*: `TheoryLab/NNSubRiemannian/D49RandomDesignRidgeNoise.lean` (1051 lines | 6 theorems, 1 lemmas, 0 defs)

```lean
theorem stdGaussMeasure_chiSq_subset_upper_tail {n p : ℕ} (S : Finset (Fin n))
    (hcard : S.card ≤ p) {s : ℝ} (hs : 0 ≤ s) :
    stdGaussMeasure n {z : Fin n → ℝ |
      (p : ℝ) + 2 * Real.sqrt ((p : ℝ) * s) + 2 * s ≤ ∑ i ∈ S, z i ^ 2} ≤
      ENNReal.ofReal (Real.exp (-s))

theorem fixed_design_noise_tail {n p : ℕ} (hn : 1 ≤ n) (_hp : 1 ≤ p)
    (X : Matrix (Fin n) (Fin p) ℝ) {M s : ℝ} (hM : 0 ≤ M)
    (hOp : OpNormLe (sampleCov n p X) M) (hs : 0 ≤ s) :
    stdGaussMeasure n {ε : Fin n → ℝ |
      Real.sqrt (M * ((p : ℝ) + 2 * Real.sqrt ((p : ℝ) * s) + 2 * s) / (n : ℝ)) <
        euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)} ≤ ENNReal.ofReal (Real.exp (-s))

theorem ridge_random_noise_decomp {n p : ℕ}
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hPSD : IsMatrixPSD Sig)
    (X : Matrix (Fin n) (Fin p) ℝ)
    {L L_Δ lam σ : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hLΔ : 0 ≤ L_Δ)
    (hDiff : OpNormLe (sampleCov n p X - Sig) L_Δ) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (βStar βPop βHat : Fin p → ℝ) (ε : Fin n → ℝ)
    (hPop : (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar)
    (hHat : (sampleCov n p X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
      (n : ℝ)⁻¹ • Xᵀ.mulVec (X.mulVec βStar + σ • ε)) :
    euclNorm (βStar - βPop) ≤ euclNorm βStar ∧
    euclNorm (βHat - βPop) ≤
      lam⁻¹ * (L_Δ * euclNorm (βStar - βPop) + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)) ∧
    0 ≤ dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ∧
    dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ≤
      L * (lam⁻¹ * (L_Δ * euclNorm βStar + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε))) ^ 2

theorem random_design_ridge_full_hp {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lam σ sX sε : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hsX : 0 ≤ sX) (hsε : 0 ≤ sε) (βStar : Fin p → ℝ) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (p : ℝ) * Real.log 9 + sX
      let εX : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
      let ηX : ℝ := L * εX
      let δEps : ℝ := Real.sqrt (L * (1 + εX) * ((p : ℝ) + 2 * Real.sqrt ((p : ℝ) * sε) + 2 * sε) / (n : ℝ))
      let Xof : (Fin (n * p) → ℝ) → Matrix (Fin n) (Fin p) ℝ := fun z => matOfVec n p z * B
      let μ := (stdGaussMeasure (n * p)).prod (stdGaussMeasure n)
      ENNReal.ofReal (1 - 2 * Real.exp (-sX) - Real.exp (-sε)) ≤
        μ {pair : (Fin (n * p) → ℝ) × (Fin n → ℝ) |
          OpNormLe (sampleCov n p (Xof pair.1) - Sig) ηX ∧
          euclNorm ((n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2) ≤ δEps ∧
          (∃! βPop : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar) ∧
          (∃! βHat : Fin p → ℝ,
            (sampleCov n p (Xof pair.1) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
              (n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec βStar + σ • pair.2)) ∧
          (∀ βPop βHat : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar →
            (sampleCov n p (Xof pair.1) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
              (n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec βStar + σ • pair.2) →
            euclNorm (βHat - βPop) ≤ lam⁻¹ * (ηX * euclNorm βStar + σ * δEps) ∧
            0 ≤ dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ∧
            dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ≤
              L * (lam⁻¹ * (ηX * euclNorm βStar + σ * δEps)) ^ 2)}

theorem isotropic_cross_term_variance_exact {n p : ℕ} (hn : 1 ≤ n) (_hp : 1 ≤ p) :
    ∫ pair : (Fin (n * p) → ℝ) × (Fin n → ℝ),
      euclNormSq ((n : ℝ)⁻¹ • (matOfVec n p pair.1)ᵀ.mulVec pair.2)
      ∂((stdGaussMeasure (n * p)).prod (stdGaussMeasure n)) = (p : ℝ) / (n : ℝ)

theorem d49_random_design_ridge_witness :
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    (∫ pair : (Fin (1000 * 2) → ℝ) × (Fin 1000 → ℝ),
      euclNormSq ((1000 : ℝ)⁻¹ • (matOfVec 1000 2 pair.1)ᵀ.mulVec pair.2)
      ∂((stdGaussMeasure (1000 * 2)).prod (stdGaussMeasure 1000)) = 1 / 500) ∧
    (∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm ∧ B * B = Sig ∧
      let Xof : (Fin (1000 * 2) → ℝ) → Matrix (Fin 1000) (Fin 2) ℝ := fun z => matOfVec 1000 2 z * B
      ENNReal.ofReal (1 - 3 * Real.exp (-2)) ≤
        ((stdGaussMeasure (1000 * 2)).prod (stdGaussMeasure 1000)) {pair |
          euclNorm ((1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2) ≤ 1 / 4 ∧
          (∃! βPop : Fin 2 → ℝ,
            (Sig + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βPop = Sig.mulVec ![1, 0]) ∧
          (∃! βHat : Fin 2 → ℝ,
            (sampleCov 1000 2 (Xof pair.1) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βHat =
              (1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec ![1, 0] + (1 : ℝ) • pair.2)) ∧
          (∀ βPop βHat : Fin 2 → ℝ,
            (Sig + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βPop = Sig.mulVec ![1, 0] →
            (sampleCov 1000 2 (Xof pair.1) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βHat =
              (1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec ![1, 0] + (1 : ℝ) • pair.2) →
            euclNorm (βHat - βPop) ≤ 9 / 4)})

```

### `D50` — D50 (`D-1` | `D38 × D40 × D41`): — Universal `K`-Independent Staircase Balance-PL Inequality, — All-`K` Front-Advancement & `O(K)`-Time Global Exponential Gradient-Flow Convergence
*File*: `TheoryLab/NNSubRiemannian/D50AllKStaircaseBalancePLAndEscape.lean` (598 lines | 8 theorems, 3 lemmas, 0 defs)

```lean
theorem staircase_balance_pl_all_K {K : ℕ} (α w : Fin K → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i : Fin K, |w i| ≤ B) :
    ∑ m : Fin K, (α m - prefixProdW w m.val) ^ 2 * prefixProdW w m.val ^ 2 ≤
      4 * B ^ 2 * ∑ i : Fin K, stairNegGrad α w i ^ 2

theorem staircase_K_indep_pl_of_floor {K : ℕ} (α w : Fin K → ℝ) {B c : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c)
    (hw : ∀ i : Fin K, |w i| ≤ B)
    (hp : ∀ m : Fin K, c ≤ |prefixProdW w m.val|) :
    c ^ 2 / (2 * B ^ 2) * staircaseLoss α w ≤ ∑ i : Fin K, stairNegGrad α w i ^ 2 ∨ B = 0

theorem staircase_K_indep_pl_pos {K : ℕ} (α w : Fin K → ℝ) {B c : ℝ}
    (hB : 0 < B) (hc : 0 < c)
    (hw : ∀ i : Fin K, |w i| ≤ B)
    (hp : ∀ m : Fin K, c ≤ |prefixProdW w m.val|) :
    c ^ 2 / (2 * B ^ 2) * staircaseLoss α w ≤ ∑ i : Fin K, stairNegGrad α w i ^ 2

theorem staircase_prefix_front_lower {K : ℕ} {w : Fin K → ℝ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hw : ∀ i : Fin K, 0 ≤ w i)
    (r : Fin K)
    (hprev : ∀ m : Fin K, m.val < r.val → c ≤ prefixProdW w m.val)
    (htail : ∀ m : Fin K, r.val ≤ m.val → prefixProdW w m.val ≤ 1)
    (hr_lt : prefixProdW w r.val < c) :
    c * (1 - c) ≤ stairNegGrad (fun _ => 1) w r ∧
    c ^ 2 * (1 - c) ^ 2 ≤ ∑ i : Fin K, stairNegGrad (fun _ => 1) w i ^ 2

theorem staircase_all_K_global_gf_exp_conv {K : ℕ} (hK : 0 < K) {B : ℝ} (hB : 1 ≤ B)
    {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hbound : ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ B)
    (htail : ∀ t ≥ 0, ∀ r : Fin K, prefixProdW (w t) r.val < 1 / 2 →
      ∀ m : Fin K, r.val ≤ m.val → prefixProdW (w t) m.val ≤ 1) :
    let L : ℝ → ℝ := fun t => staircaseLoss (fun _ => 1) (w t)
    AntitoneOn L (Set.Ici 0) ∧
    (∃ T : ℝ, 0 ≤ T ∧ T ≤ 64 * B ^ 2 * L 0 ∧
      L T ≤ 1 / 8 ∧
      (∀ t ≥ T, L t ≤ (1 / 8 : ℝ) * Real.exp (-((t - T) / (8 * B ^ 2)))) ∧
      Tendsto L atTop (nhds 0) ∧
      (∀ i : Fin K, Tendsto (fun t => w t i) atTop (nhds 1)))

theorem staircase_all_K_gf_balance_ordering {K : ℕ} {w : ℝ → Fin K → ℝ}
    (h0 : w 0 = 0)
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) :
    (∀ t ≥ 0, staircaseLoss (fun _ => 1) (w t) ≤ (K : ℝ) / 2 ∧
      ∀ m : Fin K, |prefixProdW (w t) m.val| ≤ 1 + Real.sqrt K) ∧
    (∀ (T : ℝ) (i : Fin K) (hnext : i.val + 1 < K),
      (∀ τ ∈ Set.Icc 0 T, 0 ≤ prefixProdW (w τ) i.val ∧ prefixProdW (w τ) i.val ≤ 1) →
      ∀ t ∈ Set.Icc 0 T, w t ⟨i.val + 1, hnext⟩ ^ 2 ≤ w t i ^ 2)

theorem staircase_all_K_sublevel_box {K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (w : Fin K → ℝ)
    (hL : staircaseLoss (fun _ => 1) w ≤ δ ^ 2 / 2) (m : Fin K) :
    1 - δ ≤ prefixProdW w m.val ∧ prefixProdW w m.val ≤ 1 + δ

theorem d50_all_k_staircase_witness :
    (∀ (w4 : Fin 4 → ℝ), (∀ i, |w4 i| ≤ 6 / 5) → (∀ m : Fin 4, 1 / 2 ≤ |prefixProdW w4 m.val|) →
      (25 / 288 : ℝ) * staircaseLoss (fun _ => 1) w4 ≤ ∑ i : Fin 4, stairNegGrad (fun _ => 1) w4 i ^ 2) ∧
    (∀ (w8 : Fin 8 → ℝ), (∀ i, |w8 i| ≤ 6 / 5) → (∀ m : Fin 8, 1 / 2 ≤ |prefixProdW w8 m.val|) →
      (25 / 288 : ℝ) * staircaseLoss (fun _ => 1) w8 ≤ ∑ i : Fin 8, stairNegGrad (fun _ => 1) w8 i ^ 2) ∧
    (∀ (w20 : Fin 20 → ℝ), (∀ i, |w20 i| ≤ 6 / 5) → (∀ m : Fin 20, 1 / 2 ≤ |prefixProdW w20 m.val|) →
      (25 / 288 : ℝ) * staircaseLoss (fun _ => 1) w20 ≤ ∑ i : Fin 20, stairNegGrad (fun _ => 1) w20 i ^ 2) ∧
    ((1 / 4 : ℝ) ≤ stairNegGrad (fun _ => 1) (![1, 1, 0, 0] : Fin 4 → ℝ) 2 ∧
     (1 / 16 : ℝ) ≤ ∑ i : Fin 4, stairNegGrad (fun _ => 1) (![1, 1, 0, 0] : Fin 4 → ℝ) i ^ 2) ∧
    (∀ (w4 : Fin 4 → ℝ), staircaseLoss (fun _ => 1) w4 ≤ 1 / 8 →
      ∀ m : Fin 4, 1 / 2 ≤ prefixProdW w4 m.val ∧ prefixProdW w4 m.val ≤ 3 / 2)

```

### `D51` — D51 (`D-4` | `D47 × D48 × D49`): — Finite-Sample Bartlett–Long–Lugosi–Tsigler (2020) `λ = 0` Benign Overfitting — on Genuine Product Gaussian Laws
*File*: `TheoryLab/NNSubRiemannian/D51FiniteSampleBenignOverfitting.lean` (2079 lines | 11 theorems, 0 lemmas, 0 defs)

```lean
theorem lintegral_exp_weighted_chiSq {q : ℕ} (w : Fin q → ℝ) {t : ℝ}
    (ht : ∀ j : Fin q, t * w j < 1 / 2) :
    ∫⁻ z : Fin q → ℝ, ENNReal.ofReal (Real.exp (t * ∑ j : Fin q, w j * z j ^ 2)) ∂stdGaussMeasure q =
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * t * w j)))

theorem stdGaussMeasure_weighted_chiSq_upper_tail {q : ℕ} (w : Fin q → ℝ) {L x : ℝ}
    (hL : 0 ≤ L) (hw0 : ∀ j, 0 ≤ w j) (hwL : ∀ j, w j ≤ L) (hx : 0 ≤ x) :
    let S := ∑ j : Fin q, w j
    let Q := ∑ j : Fin q, w j ^ 2
    stdGaussMeasure q {z : Fin q → ℝ |
      2 * Real.sqrt (Q * x) + 2 * L * x < (∑ j : Fin q, w j * z j ^ 2) - S} ≤
      ENNReal.ofReal (Real.exp (-x))

theorem stdGaussMeasure_weighted_chiSq_lower_tail {q : ℕ} (w : Fin q → ℝ) {x : ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hx : 0 ≤ x) :
    let S := ∑ j : Fin q, w j
    let Q := ∑ j : Fin q, w j ^ 2
    stdGaussMeasure q {z : Fin q → ℝ |
      (∑ j : Fin q, w j * z j ^ 2) - S < -2 * Real.sqrt (Q * x)} ≤
      ENNReal.ofReal (Real.exp (-x))

theorem psd_quadForm_upper_tail {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_symm : B.IsSymm) (hB_psd : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (B.mulVec v))
    {s : ℝ} (hs : 0 ≤ s) :
    stdGaussMeasure n {ε : Fin n → ℝ |
      (1 + 2 * Real.sqrt s + 2 * s) * Matrix.trace B < dotProduct ε (B.mulVec ε)} ≤
      ENNReal.ofReal (Real.exp (-s))

theorem weighted_wishart_row_gram_conc {n q : ℕ} (hn : 1 ≤ n)
    (s₂ : Fin q → ℝ) {L₂ s : ℝ} (hL₂ : 0 ≤ L₂) (hs0 : ∀ j, 0 ≤ s₂ j) (hsL : ∀ j, s₂ j ≤ L₂)
    (hs : 0 ≤ s) :
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let x := (n : ℝ) * Real.log 9 + s
    let ε := 2 * (2 * Real.sqrt (Q_k * x) + 2 * L₂ * x)
    stdGaussMeasure (n * q) {z : Fin (n * q) → ℝ |
      let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
      ¬ OpNormLe (X₂ * X₂ᵀ - S_k • (1 : Matrix (Fin n) (Fin n) ℝ)) ε} ≤
      ENNReal.ofReal (2 * Real.exp (-s))

theorem weighted_wishart_row_gram_sandwich {n q : ℕ} (hn : 1 ≤ n)
    (s₂ : Fin q → ℝ) {L₂ s : ℝ} (hL₂ : 0 ≤ L₂) (hs0 : ∀ j, 0 ≤ s₂ j) (hsL : ∀ j, s₂ j ≤ L₂)
    (hs : 0 ≤ s) (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s) ≤ ∑ j : Fin q, s₂ j) :
    let S_k := ∑ j : Fin q, s₂ j
    stdGaussMeasure (n * q) {z : Fin (n * q) → ℝ |
      let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
      ¬ (∀ v : Fin n → ℝ,
          (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
          dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)} ≤
      ENNReal.ofReal (2 * Real.exp (-s))

theorem min_norm_interpolator_exists_unique {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {c : ℝ} (hc : 0 < c)
    (hpd : ∀ v : Fin n → ℝ, c * euclNormSq v ≤ dotProduct v ((X * Xᵀ).mulVec v)) :
    let βhat := Xᵀ.mulVec ((X * Xᵀ)⁻¹.mulVec y)
    X.mulVec βhat = y ∧
    ∀ β' : Fin p → ℝ, X.mulVec β' = y →
      euclNormSq βhat ≤ euclNormSq β' ∧ (euclNormSq β' = euclNormSq βhat → β' = βhat)

theorem woodbury_energy_bound {k : ℕ} (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    {G : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hc : 0 < c)
    (hG : ∀ v : Fin k → ℝ, c * euclNormSq v ≤ dotProduct v (G.mulVec v))
    (y w : Fin k → ℝ)
    (heq : let D := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
           (1 + D * G * D).mulVec y = w) :
    ∑ j : Fin k, s₁ j * y j ^ 2 ≤ c⁻¹ ^ 2 * ∑ j : Fin k, (s₁ j)⁻¹ * w j ^ 2

theorem blt_deterministic_excess_risk {n k q : ℕ}
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (Z₁ : Matrix (Fin n) (Fin k) ℝ) (Z₂ : Matrix (Fin n) (Fin q) ℝ)
    (β₁ : Fin k → ℝ) (ε : Fin n → ℝ) {σ s₂t sε : ℝ}
    (hσ : 0 ≤ σ) (hs₂t : 0 ≤ s₂t) (hsε : 0 ≤ sε)
    (hn : 1 ≤ n)
    (hZ₁_lo : ∀ v : Fin k → ℝ, ((n : ℝ) / 2) * euclNormSq v ≤ dotProduct v ((Z₁ᵀ * Z₁).mulVec v))
    (hZ₁_hi : ∀ v : Fin k → ℝ, dotProduct v ((Z₁ᵀ * Z₁).mulVec v) ≤ (3 * (n : ℝ) / 2) * euclNormSq v)
    (hX₂_sw : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
              let S_k := ∑ j : Fin q, s₂ j
              ∀ v : Fin n → ℝ,
                (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
                dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j)
    (hspike_noise : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
                    let A₂ := X₂ * X₂ᵀ
                    euclNormSq (Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) ≤
                      (6 * (n : ℝ) / (∑ j : Fin q, s₂ j) ^ 2) *
                        ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε))
    (htail_tr : ∑ i : Fin n, ∑ j : Fin q, s₂ j ^ 2 * (Z₂ i j) ^ 2 ≤
                  2 * (n : ℝ) * (∑ j : Fin q, s₂ j ^ 2) + 3 * L₂ ^ 2 * s₂t)
    (htail_noise : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
                   let A := X₂ * X₂ᵀ + (Z₁ * Matrix.diagonal (fun j => Real.sqrt (s₁ j))) *
                              (Z₁ * Matrix.diagonal (fun j => Real.sqrt (s₁ j)))ᵀ
                   let B := A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹
                   dotProduct ε (B.mulVec ε) ≤ (1 + 2 * Real.sqrt sε + 2 * sε) * Matrix.trace B) :
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    let X₁ := Z₁ * D₁
    let X₂ := Z₂ * D₂
    let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    let y := X₁.mulVec β₁ + σ • ε
    let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁
    let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
    X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
    (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤
      20 * (S_k ^ 2 / (n : ℝ) ^ 2) * (∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
      σ ^ 2 * (108 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) +
        8 * (1 + 2 * Real.sqrt sε + 2 * sε) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2)

theorem blt_finite_sample_benign_overfitting {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (β₁ : Fin k → ℝ) {σ s₁t s₂t sε : ℝ}
    (hσ : 0 ≤ σ) (hs₁t : 0 ≤ s₁t) (hs₂t : 0 ≤ s₂t) (hsε : 0 ≤ sε)
    (hn_spikes : 256 * ((k : ℝ) * Real.log 9 + s₁t) ≤ (n : ℝ))
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j) :
    let μ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    μ {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
      let Z₁ := matOfVec n k ω.1
      let Z₂ := matOfVec n q ω.2.1
      let ε := ω.2.2
      let X₁ := Z₁ * D₁
      let X₂ := Z₂ * D₂
      let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + σ • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁
      let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤
        20 * (S_k ^ 2 / (n : ℝ) ^ 2) * (∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
        σ ^ 2 * (108 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) +
          8 * (1 + 2 * Real.sqrt sε + 2 * sε) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2)} ≥
      1 - ENNReal.ofReal (2 * Real.exp (-s₁t) + 3 * Real.exp (-s₂t) + 2 * Real.exp (-sε))

theorem d51_benign_overfitting_witness :
    let n : ℕ := 2000
    let k : ℕ := 1
    let q : ℕ := 2000000
    let s₁ : Fin k → ℝ := fun _ => 1
    let s₂ : Fin q → ℝ := fun _ => (1 : ℝ) / 2000000
    let β₁ : Fin k → ℝ := fun _ => 1
    let μ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    (0 : ℝ) < 1 - 7 * Real.exp (-2) ∧
    μ {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
      let Z₁ := matOfVec n k ω.1; let Z₂ := matOfVec n q ω.2.1; let ε := ω.2.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + (1 : ℝ) • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁; let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤ 1} ≥
      ENNReal.ofReal (1 - 7 * Real.exp (-2))

```

### `D52` — D52 (`D-1` | `D38 × D40 × D41 × D50`): — All-`K` Exact Sequential-Unlocking Discrete GD, Sharp `w₀ ≤ (1 + √K)/2` Ceiling, — and Complete Zero-Hypothesis `K = 2` Discharge of `D50` 
*File*: `TheoryLab/NNSubRiemannian/D52AllKStaircaseDiscreteAndOvershoot.lean` (543 lines | 4 theorems, 5 lemmas, 0 defs)

```lean
theorem staircase_all_K_discrete_sequential_unlock {K : ℕ} (hK : 1 ≤ K) {η : ℝ}
    (hη0 : 0 < η) (hηK : η < 1 / ((K : ℝ) ^ 2)) :
    let w : ℕ → Fin K → ℝ := fun t => (stairGDStep (fun _ => 1) η)^[t] (fun _ => 0)
    ∀ t : ℕ, t ≤ K →
      (∀ k : Fin K, t ≤ k.val → w t k = 0) ∧
      (∀ k : Fin K, k.val < t → 0 < w t k ∧ w t k ≤ (t : ℝ) * (η * (K : ℝ)) ∧ w t k < 1)

theorem staircase_all_K_gf_w0_ceiling {K : ℕ} (hK : 0 < K)
    {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) (t : ℝ) (ht : 0 ≤ t) :
    w t ⟨0, hK⟩ ≤ (1 + Real.sqrt (K : ℝ)) / 2

theorem staircase_k2_gf_discharges_d50 {w : ℝ → Fin 2 → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin 2, w 0 i = 0)
    (hnn : ∀ t ≥ 0, ∀ i : Fin 2, 0 ≤ w t i) :
    let L : ℝ → ℝ := fun t => staircaseLoss (fun _ => 1) (w t)
    (∀ t ≥ 0, w t 0 ≤ 5 / 4 ∧ w t 1 ≤ 5 / 4 ∧ prefixProdW (w t) 1 ≤ 1) ∧
    (∃ T : ℝ, 0 ≤ T ∧ T ≤ 100 ∧ L T ≤ 1 / 8 ∧
      (∀ t ≥ T, L t ≤ (1 / 8 : ℝ) * Real.exp (-((2 * (t - T)) / 25))) ∧
      Tendsto L atTop (𝓝 0) ∧
      (∀ i : Fin 2, Tendsto (fun t => w t i) atTop (𝓝 1)))

theorem d52_staircase_witness :
    (let w : ℕ → Fin 4 → ℝ := fun t => (stairGDStep (fun _ => 1) (1 / 32))^[t] (fun _ => 0)
     w 1 1 = 0 ∧ w 1 2 = 0 ∧ w 1 3 = 0 ∧ 0 < w 1 0 ∧ w 1 0 < 1 ∧
     w 2 2 = 0 ∧ w 2 3 = 0 ∧ 0 < w 2 1 ∧ w 2 1 < 1 ∧
     w 3 3 = 0 ∧ 0 < w 3 2 ∧ w 3 2 < 1 ∧
     0 < w 4 3 ∧ w 4 3 < 1) ∧
    (1 + Real.sqrt (4 : ℝ)) / 2 = 3 / 2 ∧
    (∀ w : ℝ → Fin 2 → ℝ,
      (∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 2, w 0 i = 0) →
      (∀ t ≥ 0, ∀ i : Fin 2, 0 ≤ w t i) →
      ∃ T : ℝ, 0 ≤ T ∧ T ≤ 100 ∧ staircaseLoss (fun _ => 1) (w T) ≤ 1 / 8 ∧
        ∀ t ≥ T, staircaseLoss (fun _ => 1) (w t) ≤ (1 / 8 : ℝ) * Real.exp (-((2 * (t - T)) / 25)))

```

### `D53` — D53 (`D-1` | `D40 × D50 × D52`): — Truly Zero-Hypothesis All-`K` Nonnegativity, `K`-Independent Sublevel Exponential Convergence, — Unconditional `K = 2` & `K = 3` Global GF Conver
*File*: `TheoryLab/NNSubRiemannian/D53AllKStaircaseUnconditional.lean` (1277 lines | 6 theorems, 0 lemmas, 0 defs)

```lean
theorem staircase_all_K_gf_nonneg {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, 0 ≤ w 0 i) :
    ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i

theorem staircase_all_K_gf_phase1_ordering {K : ℕ} {w : ℝ → Fin K → ℝ} {T : ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) (hT : 0 ≤ T)
    (hw0_le1 : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ hK : 0 < K, w s ⟨0, hK⟩ ≤ 1) :
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∀ i : Fin K, 0 ≤ w s i ∧ w s i ≤ 1) ∧
      (∀ i j : Fin K, i.val ≤ j.val → w s j ≤ w s i) ∧
      (∀ m : ℕ, 0 ≤ prefixProdW (w s) m ∧ prefixProdW (w s) m ≤ 1)

theorem staircase_all_K_sublevel_global_exp_conv {K : ℕ} {w : ℝ → Fin K → ℝ} {δ T₀ : ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hL_init : staircaseLoss (fun _ => 1) (w T₀) ≤ δ ^ 2 / 2)
    (hw_nn0 : ∀ i : Fin K, 0 ≤ w T₀ i) :
    let μ : ℝ := (1 - δ) ^ 4 / (4 * (1 + δ) ^ 2)
    0 < μ ∧
    (∀ t ≥ T₀, ∀ m : Fin K, 1 - δ ≤ prefixProdW (w t) m.val ∧ prefixProdW (w t) m.val ≤ 1 + δ) ∧
    (∀ t ≥ T₀, ∀ i : Fin K, 0 < w t i ∧ w t i ≤ (1 + δ) / (1 - δ)) ∧
    (∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
      staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-(2 * μ * (t - T₀)))) ∧
    Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
    (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1))

theorem staircase_k2_gf_unconditional_d50 {w : ℝ → Fin 2 → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin 2, w 0 i = 0) :
    (∀ t ≥ 0, 0 ≤ w t 0 ∧ w t 0 ≤ 5 / 4 ∧ 0 ≤ w t 1 ∧ w t 1 ≤ 5 / 4 ∧
      prefixProdW (w t) 1 ≤ 1) ∧
    (∃ T : ℝ, 0 ≤ T ∧ T ≤ 100 ∧
      staircaseLoss (fun _ => 1) (w T) ≤ 1 / 8 ∧
      (∀ t ≥ T, staircaseLoss (fun _ => 1) (w t) ≤ (1 / 8 : ℝ) * Real.exp (-((2 * (t - T)) / 25))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin 2, Tendsto (fun t => w t i) atTop (𝓝 1)))

theorem staircase_k3_gf_unconditional {w : ℝ → Fin 3 → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin 3, w 0 i = 0) :
    let δ : ℝ := 19 / 20
    let μ : ℝ := (1 - δ) ^ 4 / (4 * (1 + δ) ^ 2)
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ 120 ∧
      staircaseLoss (fun _ => 1) (w T) ≤ δ ^ 2 / 2 ∧
      (∀ t ≥ T, staircaseLoss (fun _ => 1) (w t) ≤
        staircaseLoss (fun _ => 1) (w T) * Real.exp (-(2 * μ * (t - T)))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin 3, Tendsto (fun t => w t i) atTop (𝓝 1))

theorem d53_staircase_unconditional_witness :
    (∀ w : ℝ → Fin 2 → ℝ,
      (∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 2, w 0 i = 0) →
      ∃ T : ℝ, 0 ≤ T ∧ T ≤ 100 ∧ staircaseLoss (fun _ => 1) (w T) ≤ 1 / 8 ∧
        ∀ t ≥ T, staircaseLoss (fun _ => 1) (w t) ≤ (1 / 8 : ℝ) * Real.exp (-((2 * (t - T)) / 25))) ∧
    (∀ w : ℝ → Fin 3 → ℝ,
      (∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 3, w 0 i = 0) →
      ∃ T : ℝ, 0 ≤ T ∧ T ≤ 120 ∧ staircaseLoss (fun _ => 1) (w T) ≤ 361 / 800 ∧
        Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
        (∀ i : Fin 3, Tendsto (fun t => w t i) atTop (𝓝 1))) ∧
    ((1 - (1 / 2 : ℝ)) ^ 4 / (4 * (1 + (1 / 2 : ℝ)) ^ 2) = 1 / 144)

```

### `D54` — D54 (`D-4` | `D47 × D48 × D49 × D51`): — Full-Signal (`β₂ ≠ 0`) Finite-Sample BLT Benign Overfitting & — Matching Two-Sided Expected Variance Lower Bound on Product Gaussian Laws
*File*: `TheoryLab/NNSubRiemannian/D54FullSignalAndTwoSidedBLT.lean` (2214 lines | 9 theorems, 0 lemmas, 0 defs)

```lean
theorem spike_leakage_energy_bound {k : ℕ} (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    {G : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hc : 0 < c)
    (hG : ∀ v : Fin k → ℝ, c * euclNormSq v ≤ dotProduct v (G.mulVec v))
    (p w : Fin k → ℝ)
    (heq : (G + Matrix.diagonal (fun j => (s₁ j)⁻¹)).mulVec p = w) :
    euclNormSq p ≤ c⁻¹ ^ 2 * euclNormSq w

theorem blt_tail_signal_deterministic_bound {n k q : ℕ} (hn : 1 ≤ n)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (Z₁ : Matrix (Fin n) (Fin k) ℝ) (Z₂ : Matrix (Fin n) (Fin q) ℝ)
    (β₂ : Fin q → ℝ) {s₂t sε : ℝ} (hs₂t : 0 ≤ s₂t) (hsε : 0 ≤ sε)
    (hZ₁_lo : ∀ v : Fin k → ℝ, ((n : ℝ) / 2) * euclNormSq v ≤ dotProduct v ((Z₁ᵀ * Z₁).mulVec v))
    (hX₂_sw : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
              let S_k := ∑ j : Fin q, s₂ j
              ∀ v : Fin n → ℝ,
                (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
                dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j)
    (hr_norm : let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
               let M := 1 + 2 * Real.sqrt sε + 2 * sε
               euclNormSq (Z₂.mulVec (D₂.mulVec β₂)) ≤ M * (n : ℝ) * ∑ j : Fin q, s₂ j * β₂ j ^ 2)
    (hsp_r : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
             let r := X₂.mulVec β₂
             let A₂ := X₂ * X₂ᵀ
             let M := 1 + 2 * Real.sqrt sε + 2 * sε
             euclNormSq (Z₁ᵀ.mulVec (A₂⁻¹.mulVec r)) ≤ M * (k : ℝ) * euclNormSq (A₂⁻¹.mulVec r)) :
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    let X₁ := Z₁ * D₁
    let X₂ := Z₂ * D₂
    let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    let r := X₂.mulVec β₂
    let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec r)
    let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec r) - β₂
    let M := 1 + 2 * Real.sqrt sε + 2 * sε
    ∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2 ≤
      (2 + M / 128 + 36 * M ^ 2 * ((k : ℝ) / (n : ℝ))) * ∑ j : Fin q, s₂ j * β₂ j ^ 2

theorem blt_full_signal_benign_overfitting {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (β₁ : Fin k → ℝ) (β₂ : Fin q → ℝ) {σ s₁t s₂t sε : ℝ}
    (hσ : 0 ≤ σ) (hs₁t : 0 ≤ s₁t) (hs₂t : 0 ≤ s₂t) (hsε : 0 ≤ sε)
    (hn_spikes : 256 * ((k : ℝ) * Real.log 9 + s₁t) ≤ (n : ℝ))
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j) :
    let μ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    let M := 1 + 2 * Real.sqrt sε + 2 * sε
    μ {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
      let Z₁ := matOfVec n k ω.1
      let Z₂ := matOfVec n q ω.2.1
      let ε := ω.2.2
      let X₁ := Z₁ * D₁
      let X₂ := Z₂ * D₂
      let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + X₂.mulVec β₂ + σ • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁
      let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y) - β₂
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤
        2 * (20 * (S_k ^ 2 / (n : ℝ) ^ 2) * (∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
          σ ^ 2 * (108 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) +
            8 * M * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2)) +
        (4 + M / 64 + 72 * M ^ 2 * ((k : ℝ) / (n : ℝ))) * ∑ j : Fin q, s₂ j * β₂ j ^ 2} ≥
      1 - ENNReal.ofReal (4 * Real.exp (-s₁t) + 5 * Real.exp (-s₂t) + 4 * Real.exp (-sε))

theorem integral_stdGauss_quadForm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ε : Fin n → ℝ, dotProduct ε (B.mulVec ε) ∂stdGaussMeasure n = Matrix.trace B

theorem blt_spike_trace_lower_bound {n k q : ℕ} (hn : 1 ≤ n)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (Z₁ : Matrix (Fin n) (Fin k) ℝ) (Z₂ : Matrix (Fin n) (Fin q) ℝ)
    (hZ₁_lo : ∀ v : Fin k → ℝ, ((n : ℝ) / 2) * euclNormSq v ≤ dotProduct v ((Z₁ᵀ * Z₁).mulVec v))
    (hZ₁_hi : ∀ v : Fin k → ℝ, dotProduct v ((Z₁ᵀ * Z₁).mulVec v) ≤ (3 * (n : ℝ) / 2) * euclNormSq v)
    (hX₂_sw : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
              let S_k := ∑ j : Fin q, s₂ j
              ∀ v : Fin n → ℝ,
                (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
                dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j) :
    let S_k := ∑ j : Fin q, s₂ j
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    let X₁ := Z₁ * D₁
    let X₂ := Z₂ * D₂
    let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    (2 / (9 * (n : ℝ))) * ∑ j : Fin k, (s₁ j / (3 * s₁ j + S_k / (n : ℝ))) ^ 2 ≤
      Matrix.trace (A⁻¹ * (X₁ * Matrix.diagonal s₁ * X₁ᵀ) * A⁻¹)

theorem blt_tail_trace_lower_bound {n k q : ℕ} (hn : 1 ≤ n)
    (s₁ : Fin k → ℝ) (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j)
    (Z₁ : Matrix (Fin n) (Fin k) ℝ) (Z₂ : Matrix (Fin n) (Fin q) ℝ)
    (hZ₁_lo : ∀ v : Fin k → ℝ, ((n : ℝ) / 2) * euclNormSq v ≤ dotProduct v ((Z₁ᵀ * Z₁).mulVec v))
    (hX₂_sw : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
              let S_k := ∑ j : Fin q, s₂ j
              ∀ v : Fin n → ℝ,
                (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
                dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j) :
    let S_k := ∑ j : Fin q, s₂ j
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    let X₁ := Z₁ * D₁
    let X₂ := Z₂ * D₂
    let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    let P_W := (1 : Matrix (Fin n) (Fin n) ℝ) - Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ
    (4 / (9 * S_k ^ 2)) * Matrix.trace (P_W * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * P_W) ≤
      Matrix.trace (A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹)

theorem blt_finite_sample_variance_lower_bound {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    {σ s₁t s₂t s_L : ℝ} (hs₁t : 0 ≤ s₁t) (hs₂t : 0 ≤ s₂t) (hsL : 0 ≤ s_L)
    (hn_spikes : 256 * ((k : ℝ) * Real.log 9 + s₁t) ≤ (n : ℝ))
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j)
    (hQ_lb : 16 * L₂ ^ 2 * s_L ≤ ((n - k : ℕ) : ℝ) * ∑ j : Fin q, s₂ j ^ 2) :
    let μ := (stdGaussMeasure (n * k)).prod (stdGaussMeasure (n * q))
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    μ {p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) |
      let Z₁ := matOfVec n k p.1
      let Z₂ := matOfVec n q p.2
      let X₁ := Z₁ * D₁
      let X₂ := Z₂ * D₂
      let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      IsUnit A ∧
      σ ^ 2 * ((2 / (9 * (n : ℝ))) * ∑ j : Fin k, (s₁ j / (3 * s₁ j + S_k / (n : ℝ))) ^ 2 +
        2 * ((n - k : ℕ) : ℝ) * Q_k / (9 * S_k ^ 2)) ≤
        ∫ ε : Fin n → ℝ,
          (let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec (σ • ε))
           let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec (σ • ε))
           ∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ∂stdGaussMeasure n} ≥
      1 - ENNReal.ofReal (2 * Real.exp (-s₁t) + 2 * Real.exp (-s₂t) + Real.exp (-s_L))

theorem blt_high_spike_variance_lower_bound {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (hspike : ∀ j : Fin k, (∑ i : Fin q, s₂ i) / (n : ℝ) ≤ s₁ j)
    {σ s₁t s₂t s_L : ℝ} (hs₁t : 0 ≤ s₁t) (hs₂t : 0 ≤ s₂t) (hsL : 0 ≤ s_L)
    (hn_spikes : 256 * ((k : ℝ) * Real.log 9 + s₁t) ≤ (n : ℝ))
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j)
    (hQ_lb : 16 * L₂ ^ 2 * s_L ≤ ((n - k : ℕ) : ℝ) * ∑ j : Fin q, s₂ j ^ 2) :
    let μ := (stdGaussMeasure (n * k)).prod (stdGaussMeasure (n * q))
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    μ {p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) |
      let Z₁ := matOfVec n k p.1; let Z₂ := matOfVec n q p.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      IsUnit A ∧
      σ ^ 2 * ((k : ℝ) / (72 * (n : ℝ)) + 2 * ((n - k : ℕ) : ℝ) * Q_k / (9 * S_k ^ 2)) ≤
        ∫ ε : Fin n → ℝ,
          (let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec (σ • ε))
           let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec (σ • ε))
           ∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ∂stdGaussMeasure n} ≥
      1 - ENNReal.ofReal (2 * Real.exp (-s₁t) + 2 * Real.exp (-s₂t) + Real.exp (-s_L))

theorem d54_full_signal_and_two_sided_blt_witness :
    let n : ℕ := 2000
    let k : ℕ := 1
    let q : ℕ := 2000000
    let s₁ : Fin k → ℝ := fun _ => 1
    let s₂ : Fin q → ℝ := fun _ => (1 : ℝ) / 2000000
    let β₁ : Fin k → ℝ := fun _ => 1
    let β₂ : Fin q → ℝ := fun _ => 1
    let μ₃ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let μ₂ := (stdGaussMeasure (n * k)).prod (stdGaussMeasure (n * q))
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    (0 : ℝ) < 1 - 13 * Real.exp (-4) ∧
    μ₃ {ω | let Z₁ := matOfVec n k ω.1; let Z₂ := matOfVec n q ω.2.1; let ε := ω.2.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + X₂.mulVec β₂ + (1 : ℝ) • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁; let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y) - β₂
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤ 13} ≥
      ENNReal.ofReal (1 - 13 * Real.exp (-4)) ∧
    (0 : ℝ) < 1 - 5 * Real.exp (-2) ∧
    μ₂ {p | let Z₁ := matOfVec n k p.1; let Z₂ := matOfVec n q p.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      IsUnit A ∧
      (1 : ℝ) / 144000 + 1999 / 9000000 ≤
        ∫ ε : Fin n → ℝ,
          (let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec ((1 : ℝ) • ε))
           let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec ((1 : ℝ) • ε))
           ∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ∂stdGaussMeasure n} ≥
      ENNReal.ofReal (1 - 5 * Real.exp (-2))

```

### `D55` — D55 (`D-1` | `D40 × D41 × D50 × D52 × D53`): — All-`K` Zero-Hypothesis Global Staircase Gradient-Flow Convergence, — Uniform Two-Sided Bounds, `K`-Independent Quadratic Lower Barri
*File*: `TheoryLab/NNSubRiemannian/D55AllKStaircaseGlobalGF.lean` (1035 lines | 6 theorems, 0 lemmas, 1 defs)

```lean
theorem staircase_all_K_gf_uniform_upper {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    ∀ t ≥ 0, ∀ i : Fin K,
      0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))

theorem staircase_all_K_gf_uniform_lower {K : ℕ} (hK : 0 < K) {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    let B : ℝ := Real.sqrt (K : ℝ) * (1 + Real.sqrt (K : ℝ))
    let ε : ℝ := 1 / (2 * B ^ K)
    0 < ε ∧ 1 ≤ B ∧
    (∀ i : Fin K, ∀ t ≥ stairLowerTime ε i.val, ε ≤ w t i ∧ w t i ≤ B) ∧
    (∀ t ≥ stairLowerTime ε (K - 1), ∀ i : Fin K, ε ≤ w t i ∧ w t i ≤ B)

theorem staircase_all_K_gf_zero_hyp_global_conv {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    (∀ t ≥ 0, ∀ i : Fin K,
      0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))) ∧
    (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
      (∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
        staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72)))) ∧
    Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
    (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1))

theorem staircase_all_K_gf_quad_lower_barrier {K : ℕ} {w : ℝ → Fin K → ℝ} {T : ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) (hT : 0 ≤ T)
    (hw0_le1 : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ hK : 0 < K, w s ⟨0, hK⟩ ≤ 1) :
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∀ (i : Fin K) (hs : i.val + 1 < K), w s i ^ 2 / 3 ≤ w s ⟨i.val + 1, hs⟩) ∧
      (∀ (i : Fin K) (hK : 0 < K), 3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ i.val) ≤ w s i)

theorem staircase_all_K_gf_double_exp_upper {K : ℕ} (hK : 0 < K) {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / (K : ℝ)),
      w t ⟨0, hK⟩ ≤ 1 ∧
      (∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ ((K : ℝ) * t) ^ (2 ^ i.val) / (2 : ℝ) ^ i.val)

theorem d55_all_k_staircase_witness :
    (∀ {w : ℝ → Fin 4 → ℝ},
      (∀ t : ℝ, ∀ i : Fin 4, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 4, w 0 i = 0) →
      (∀ t ≥ 0, ∀ i : Fin 4, 0 ≤ w t i ∧ w t i ≤ 6) ∧
      (∀ t ≥ stairLowerTime (1 / 2592) 3, ∀ i : Fin 4, (1 / 2592 : ℝ) ≤ w t i ∧ w t i ≤ 6) ∧
      (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
        (∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
          staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72)))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin 4, Tendsto (fun t => w t i) atTop (𝓝 1)) ∧
      (∀ T ≥ 0, (∀ s ∈ Set.Icc (0 : ℝ) T, w s 0 ≤ 1) →
        ∀ s ∈ Set.Icc (0 : ℝ) T, 3 * (w s 0 / 3) ^ 8 ≤ w s 3)) ∧
    (∀ {w : ℝ → Fin 5 → ℝ},
      (∀ t : ℝ, ∀ i : Fin 5, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 5, w 0 i = 0) →
      w (1 / 10) 4 ≤ 1 / 1048576)

```

### `D56` — D56 (`D-1` | `D40 × D41 × D50 × D53 × D55`): — Unconditional All-`K` Staircase Global Forward-Time Picard–Lindelöf Well-Posedness, — `FULL_TARGET` Global Convergence from Zero, and
*File*: `TheoryLab/NNSubRiemannian/D56AllKStaircaseGlobalWellPosed.lean` (2182 lines | 7 theorems, 0 lemmas, 3 defs)

```lean
theorem stairField_norm_le_closedBall {K : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {w : Fin K → ℝ} (hw : w ∈ closedBall (0 : Fin K → ℝ) R) :
    ‖stairField K w‖ ≤ stairFieldBound K R

theorem stairField_lipschitzOnWith_closedBall {K : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    LipschitzOnWith ⟨stairFieldLip K R, by unfold stairFieldLip; positivity⟩
      (stairField K) (closedBall (0 : Fin K → ℝ) R)

theorem staircase_k1_global_twosided_exists :
    ∃ w : ℝ → Fin 1 → ℝ,
      (∀ i : Fin 1, w 0 i = 0) ∧
      (∀ t : ℝ, ∀ i : Fin 1, HasDerivAt (fun τ => w τ i) (stairField 1 (w t) i) t)

theorem staircase_all_K_ge2_no_global_twosided_ode_from_zero {K : ℕ} (hK : 2 ≤ K) :
    ¬ ∃ w : ℝ → Fin K → ℝ,
      (∀ i : Fin K, w 0 i = 0) ∧
      (∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairField K (w t) i) t)

theorem staircase_all_K_gf_exists_unique_forward (K : ℕ) :
    ∃ w : ℝ → Fin K → ℝ,
      (∀ i : Fin K, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField K (w t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt w (stairField K (w t)) t) ∧
      (∀ t ≥ 0, ∀ i : Fin K,
        0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))) ∧
      (∀ u : ℝ → Fin K → ℝ, (∀ i : Fin K, u 0 i = 0) →
        (∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => u τ i) (stairField K (u t) i) (Ici 0) t) →
        ∀ t ≥ 0, u t = w t)

theorem staircase_all_K_gf_full_target (K : ℕ) :
    let B : ℝ := Real.sqrt (K : ℝ) * (1 + Real.sqrt (K : ℝ))
    let ε : ℝ := 1 / (2 * B ^ K)
    ∃ w : ℝ → Fin K → ℝ,
      (∀ i : Fin K, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField K (w t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt w (stairField K (w t)) t) ∧
      (∀ u : ℝ → Fin K → ℝ, (∀ i : Fin K, u 0 i = 0) →
        (∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => u τ i) (stairField K (u t) i) (Ici 0) t) →
        ∀ t ≥ 0, u t = w t) ∧
      (∀ t ≥ 0, ∀ i : Fin K,
        0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))) ∧
      (∀ (_ : 0 < K), 0 < ε ∧ 1 ≤ B ∧
        ∀ t ≥ stairLowerTime ε (K - 1), ∀ i : Fin K, ε ≤ w t i ∧ w t i ≤ B) ∧
      (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
        ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
          staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1)) ∧
      (∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, ∀ hK : 0 < K, w s ⟨0, hK⟩ ≤ 1) →
        ∀ s ∈ Icc (0 : ℝ) T,
          (∀ (i : Fin K) (hs : i.val + 1 < K), w s i ^ 2 / 3 ≤ w s ⟨i.val + 1, hs⟩) ∧
          (∀ (i : Fin K) (hK : 0 < K), 3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ i.val) ≤ w s i)) ∧
      (∀ hK : 0 < K, ∀ t ∈ Icc (0 : ℝ) (1 / (K : ℝ)),
        w t ⟨0, hK⟩ ≤ 1 ∧
        ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ ((K : ℝ) * t) ^ (2 ^ i.val) / (2 : ℝ) ^ i.val)

theorem d56_all_k_staircase_full_target_witness :
    (∃ w : ℝ → Fin 1 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 1 (w t) i) t) ∧
    (¬ ∃ w : ℝ → Fin 2 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 2 (w t) i) t) ∧
    (¬ ∃ w : ℝ → Fin 3 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 3 (w t) i) t) ∧
    (¬ ∃ w : ℝ → Fin 4 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 4 (w t) i) t) ∧
    (∃ w : ℝ → Fin 4 → ℝ,
      (∀ i, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField 4 (w t)) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ i : Fin 4, 0 ≤ w t i ∧ w t i ≤ 6) ∧
      (∀ t ≥ stairLowerTime (1 / 2592) 3, ∀ i : Fin 4, (1 / 2592 : ℝ) ≤ w t i ∧ w t i ≤ 6) ∧
      (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
        ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
          staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin 4, Tendsto (fun t => w t i) atTop (𝓝 1)) ∧
      (∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, w s 0 ≤ 1) →
        ∀ s ∈ Icc (0 : ℝ) T, 3 * (w s 0 / 3) ^ 8 ≤ w s 3)) ∧
    (∃ w : ℝ → Fin 5 → ℝ,
      (∀ i, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField 5 (w t)) (Ici 0) t) ∧
      w (1 / 10) 4 ≤ 1 / 1048576)

```

### `D57` — D57 (`D-1` | `D38 × D40 × D41 × D50 × D53 × D55 × D56`): — Exact Hessian/Mirror-Descent Bregman Entropy Lyapunov for Arbitrary-Target `K`-Staircase Networks, — Unconditional Global
*File*: `TheoryLab/NNSubRiemannian/D57StaircaseBregmanLyapunovGlobal.lean` (2027 lines | 14 theorems, 17 lemmas, 7 defs)

```lean
theorem prefixProdW_targetW {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i) (i : Fin K) :
    prefixProdW (targetW α) i.val = α i

theorem hasDerivAt_stairBregmanPhi {u : ℝ} (hu : 0 < u) (x : ℝ) :
    HasDerivAt (stairBregmanPhi u) (x * Real.log (x / u)) x

theorem stairBregman_coercive {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i)
    (w : Fin K → ℝ) :
    ∑ i : Fin K, w i ^ 2 ≤
      4 * stairBregman α w + Real.exp 2 * ∑ i : Fin K, targetW α i ^ 2

theorem stairBregman_eq_mirror_bregman_log {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ i : Fin K, 0 < α i) (hw : ∀ i : Fin K, 0 < w i) :
    let ψ : (Fin K → ℝ) → ℝ := fun v => (1 / 4 : ℝ) * ∑ i : Fin K, Real.exp (2 * v i)
    let gradψ : (Fin K → ℝ) → Fin K → ℝ := fun v i => (1 / 2 : ℝ) * Real.exp (2 * v i)
    let vStar : Fin K → ℝ := fun i => Real.log (targetW α i)
    let v : Fin K → ℝ := fun i => Real.log (w i)
    stairBregman α w = ψ vStar - ψ v - ∑ i : Fin K, gradψ v i * (vStar i - v i)

theorem stairBregmanDiss_ge_loss_of_ge_half {K : ℕ} {w : Fin K → ℝ}
    (hhalf : ∀ m : Fin K, 1 / 2 ≤ prefixProdW w m.val) :
    staircaseLoss (fun _ => 1) w ≤ stairBregmanDiss (fun _ => 1) w

theorem hasDerivAt_stairBregman_comp {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i)
    {w : ℝ → Fin K → ℝ} {t : ℝ}
    (hw : ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad α (w t) i) t) :
    HasDerivAt (fun τ => stairBregman α (w τ)) (-stairBregmanDiss α (w t)) t

theorem stairFieldA_norm_le_closedBall {K : ℕ} (α : Fin K → ℝ) {R : ℝ} (hR : 1 ≤ R)
    {w : Fin K → ℝ} (hw : w ∈ closedBall (0 : Fin K → ℝ) R) :
    ‖stairNegGrad α w‖ ≤ stairFieldABound α R

theorem stairFieldA_lipschitzOnWith_closedBall {K : ℕ} (α : Fin K → ℝ) {R : ℝ} (hR : 1 ≤ R) :
    LipschitzOnWith ⟨stairFieldALip α R, by
      have

theorem staircase_arb_alpha_unique_nonneg_crit {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ m : Fin K, 0 < α m) (hw_nn : ∀ j : Fin K, 0 ≤ w j)
    (hcrit : ∀ i : Fin K, stairNegGrad α w i = 0) :
    w = targetW α

theorem staircase_all_K_arb_alpha_well_posed_and_global_conv {K : ℕ}
    {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i)
    {w₀ : Fin K → ℝ} (hw₀ : ∀ i : Fin K, 0 ≤ w₀ i) :
    let Bsq : ℝ := 4 * stairBregman α w₀ + Real.exp 2 * ∑ i : Fin K, targetW α i ^ 2
    let B : ℝ := Real.sqrt Bsq
    ∃ w : ℝ → Fin K → ℝ,
      w 0 = w₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairNegGrad α (w t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt w (stairNegGrad α (w t)) t) ∧
      (∀ u : ℝ → Fin K → ℝ, u 0 = w₀ →
        (∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => u τ i) (stairNegGrad α (u t) i) (Ici 0) t) →
        ∀ t ≥ 0, u t = w t) ∧
      (∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ B) ∧
      (∀ t > 0, ∀ i : Fin K, 0 < w t i ∧ 0 < prefixProdW (w t) i.val) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → stairBregman α (w t) ≤ stairBregman α (w s)) ∧
      (∀ t ≥ 0, ∑ i : Fin K, w t i ^ 2 ≤ Bsq) ∧
      (∀ t ≥ 0, ∫ τ in (0 : ℝ)..t, stairBregmanDiss α (w τ) =
        stairBregman α w₀ - stairBregman α (w t)) ∧
      Tendsto (fun t => stairBregman α (w t)) atTop (𝓝 0) ∧
      Tendsto (fun t => staircaseLoss α (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 (targetW α i))) ∧
      ((∀ i : Fin K, α i = 1) → ∃ T₀ ≥ 0, staircaseLoss α (w T₀) ≤ 1 / 8 ∧
        ∀ t ≥ T₀, staircaseLoss α (w t) ≤ staircaseLoss α (w T₀) * Real.exp (-((t - T₀) / 72)))

theorem staircase_all_K_gf_quad_upper_barrier {K : ℕ} {w : ℝ → Fin K → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hode : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin K,
      HasDerivWithinAt (fun τ => w τ j) (stairNegGrad (fun _ => 1) (w t) j) (Icc 0 T) t)
    (hw0 : ∀ j : Fin K, w 0 j = 0)
    (hnn : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin K, 0 ≤ w t j)
    (i : Fin K) (hnext : i.val + 1 < K)
    (hpi_half : ∀ s ∈ Icc (0 : ℝ) T, prefixProdW (w s) i.val ≤ 1 / 2)
    (hpm_le1 : ∀ s ∈ Icc (0 : ℝ) T, ∀ m : Fin K, i.val < m.val → prefixProdW (w s) m.val ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, w t ⟨i.val + 1, hnext⟩ ≤ w t i ^ 2

theorem staircase_all_K_gf_doubly_exp_w0_upper {K : ℕ} (hK : 0 < K)
    {w : ℝ → Fin K → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hode : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin K,
      HasDerivWithinAt (fun τ => w τ j) (stairNegGrad (fun _ => 1) (w t) j) (Icc 0 T) t)
    (hw0 : ∀ j : Fin K, w 0 j = 0)
    (hnn : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin K, 0 ≤ w t j)
    (hw0_half : ∀ s ∈ Icc (0 : ℝ) T, w s ⟨0, hK⟩ ≤ 1 / 2) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin K, w t i ≤ w t ⟨0, hK⟩ ^ (2 ^ i.val)

theorem staircase_neg_boundary_saddle_counterexample :
    let α : Fin 2 → ℝ := ![1, 1]
    let w₀ : Fin 2 → ℝ := ![0, -1]
    (∀ i : Fin 2, stairNegGrad α w₀ i = 0) ∧
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => w₀) (stairNegGrad α w₀) t) ∧
    staircaseLoss α w₀ = 1

theorem d57_bregman_global_witness :
    (let α : Fin 4 → ℝ := ![2, 1, 3, 3 / 2]
     let w₀ : Fin 4 → ℝ := ![0, 5, 0, 3]
     ∃ w : ℝ → Fin 4 → ℝ,
       w 0 = w₀ ∧
       (∀ t > 0, HasDerivAt w (stairNegGrad α (w t)) t) ∧
       (∀ t > 0, ∀ i : Fin 4, 0 < w t i ∧ 0 < prefixProdW (w t) i.val) ∧
       (∀ t ≥ 0, ∫ τ in (0 : ℝ)..t, stairBregmanDiss α (w τ) =
         stairBregman α w₀ - stairBregman α (w t)) ∧
       Tendsto (fun t => staircaseLoss α (w t)) atTop (𝓝 0) ∧
       Tendsto (fun t => w t 0) atTop (𝓝 2) ∧
       Tendsto (fun t => w t 1) atTop (𝓝 (1 / 2)) ∧
       Tendsto (fun t => w t 2) atTop (𝓝 3) ∧
       Tendsto (fun t => w t 3) atTop (𝓝 (1 / 2))) ∧
    (∃ w : ℝ → Fin 5 → ℝ,
       w 0 = 0 ∧
       (∀ t > 0, HasDerivAt w (stairNegGrad (fun _ => 1) (w t)) t) ∧
       (∀ t ≥ 0, ∑ i : Fin 5, w t i ^ 2 ≤ 5 * (1 + Real.exp 2)) ∧
       (∀ t ≥ 0, ∫ τ in (0 : ℝ)..t, stairBregmanDiss (fun _ => 1) (w τ) ≤ 5 / 4) ∧
       (∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, w s 0 ≤ 1 / 2) →
         ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 5, w t i ≤ w t 0 ^ (2 ^ i.val)) ∧
       (∃ T₀ ≥ 0, staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
         ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
           staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72)))) ∧
    (∃ w₀ : Fin 2 → ℝ, (∀ i : Fin 2, stairNegGrad (fun _ => 1) w₀ i = 0) ∧
      staircaseLoss (fun _ => 1) w₀ = 1)

```

### `D58` — D58 (`D-1` | `D38 × D40 × D41 × D50 × D52 × D56 × D57`): — Unconditional All-`K`, All-`α > 0`, All-`w₀ ≥ 0` Discrete Fixed-Step Gradient Descent: — Euler–Grönwall Shadowing, `D41` 
*File*: `TheoryLab/NNSubRiemannian/D58StaircaseAllKDiscreteGlobal.lean` (1311 lines | 11 theorems, 9 lemmas, 3 defs)

```lean
theorem hasDerivAt_staircaseLoss_line {K : ℕ} (α w d : Fin K → ℝ) (s : ℝ) :
    HasDerivAt (fun τ => staircaseLoss α (w + τ • d))
      (-(∑ i : Fin K, stairNegGrad α (w + s • d) i * d i)) s

theorem staircaseLoss_gd_descent {K : ℕ} {α w : Fin K → ℝ} {R η : ℝ}
    (hR : 1 ≤ R) (hη : 0 ≤ η)
    (hw : w ∈ closedBall (0 : Fin K → ℝ) R)
    (hstep : stairGDStep α η w ∈ closedBall (0 : Fin K → ℝ) R)
    (hηL : η * (K : ℝ) * stairFieldALip α R ≤ 1) :
    staircaseLoss α (stairGDStep α η w) ≤
      staircaseLoss α w - (η / 2) * ∑ i : Fin K, stairNegGrad α w i ^ 2

theorem staircase_sublevel_bounds {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ i : Fin K, 0 < α i)
    (hL : staircaseLoss α w ≤ minAlpha α ^ 2 / 8) :
    (∀ i : Fin K, α i / 2 ≤ prefixProdW w i.val ∧ prefixProdW w i.val ≤ (3 / 2) * α i) ∧
    (∀ i : Fin K, targetW α i / 3 ≤ w i ∧ w i ≤ 3 * targetW α i)

theorem staircase_arb_alpha_balance_pl {K : ℕ} {α w : Fin K → ℝ} {c B : ℝ}
    (hc : 0 < c) (hB : 0 < B)
    (hp : ∀ i : Fin K, c ≤ prefixProdW w i.val)
    (hw : ∀ i : Fin K, |w i| ≤ B) :
    (c ^ 2 / (2 * B ^ 2)) * staircaseLoss α w ≤ ∑ i : Fin K, stairNegGrad α w i ^ 2

theorem staircase_sublevel_gd_geometric {K : ℕ} {α w₀ : Fin K → ℝ} {η : ℝ}
    (hα : ∀ i : Fin K, 0 < α i)
    (hL₀ : staircaseLoss α w₀ ≤ minAlpha α ^ 2 / 8)
    (hη0 : 0 < η) :
    let c := minAlpha α / 2
    let B := max 1 (3 * maxTargetW α)
    let R := B + max 1 (maxTargetW α)
    let μ := c ^ 2 / (2 * B ^ 2)
    η * stairFieldABound α R ≤ max 1 (maxTargetW α) →
    η * (K : ℝ) * stairFieldALip α R ≤ 1 →
    η * μ < 2 →
    let wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
    (∀ n : ℕ, ∀ i : Fin K, targetW α i / 3 ≤ wn n i ∧ wn n i ≤ 3 * targetW α i) ∧
    (∀ n : ℕ, staircaseLoss α (wn n) ≤ (1 - η * μ / 2) ^ n * staircaseLoss α w₀) ∧
    Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) ∧
    (∀ i : Fin K, Tendsto (fun n => wn n i) atTop (𝓝 (targetW α i)))

theorem staircase_euler_shadowing {K : ℕ} {α : Fin K → ℝ} {wGF : ℝ → Fin K → ℝ}
    {B T η : ℝ} (hB : 1 ≤ B) (hT : 0 ≤ T) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hfd : ∀ t ≥ 0, HasDerivWithinAt wGF (stairNegGrad α (wGF t)) (Ici 0) t)
    (hbd : ∀ t ≥ 0, wGF t ∈ closedBall (0 : Fin K → ℝ) B) :
    let R := B + 1
    let M := stairFieldABound α R
    let L := stairFieldALip α R
    (Real.exp (L * (T + 1)) - 1) * M * η ≤ 1 →
    let N := Nat.ceil (T / η)
    ∀ n ≤ N,
      (stairGDStep α η)^[n] (wGF 0) ∈ closedBall (0 : Fin K → ℝ) R ∧
      ‖(stairGDStep α η)^[n] (wGF 0) - wGF ((n : ℝ) * η)‖ ≤
        (Real.exp (L * ((n : ℝ) * η)) - 1) * M * η

theorem staircase_all_K_arb_alpha_gd_global_conv {K : ℕ}
    {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i)
    {w₀ : Fin K → ℝ} (hw₀ : ∀ i : Fin K, 0 ≤ w₀ i) :
    let c := minAlpha α / 2
    let Bsub := max 1 (3 * maxTargetW α)
    let μ := c ^ 2 / (2 * Bsub ^ 2)
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
      (∀ n : ℕ, ∀ i : Fin K, 0 ≤ wn n i) ∧
      (∃ N₁ : ℕ,
        (∀ n ≥ N₁, ∀ i : Fin K, targetW α i / 3 ≤ wn n i ∧ wn n i ≤ 3 * targetW α i) ∧
        (∀ n ≥ N₁, staircaseLoss α (wn n) ≤
          (1 - η * μ / 2) ^ (n - N₁) * staircaseLoss α (wn N₁))) ∧
      Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun n => wn n i) atTop (𝓝 (targetW α i)))

theorem staircase_unit_gd_K_indep_rate {K : ℕ}
    {w₀ : Fin K → ℝ} (hw₀ : ∀ i : Fin K, 0 ≤ w₀ i) :
    let α : Fin K → ℝ := fun _ => 1
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
      (∀ n : ℕ, ∀ i : Fin K, 0 ≤ wn n i) ∧
      (∃ N₁ : ℕ, ∀ n ≥ N₁, staircaseLoss α (wn n) ≤
        (1 - η / 144) ^ (n - N₁) * staircaseLoss α (wn N₁)) ∧
      Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun n => wn n i) atTop (𝓝 1))

theorem staircase_k1_gd_period2_and_blowup_counterexample :
    let α : Fin 1 → ℝ := fun _ => 1
    let w₀ : Fin 1 → ℝ := fun _ => 0
    (∀ n : ℕ, (stairGDStep α 2)^[n] w₀ 0 = (if Even n then 0 else 2) ∧
      staircaseLoss α ((stairGDStep α 2)^[n] w₀) = 1 / 2) ∧
    (∀ n : ℕ, (stairGDStep α 3)^[n] w₀ 0 = 1 - (-2 : ℝ) ^ n) ∧
    Tendsto (fun n : ℕ => staircaseLoss α ((stairGDStep α 3)^[n] w₀)) atTop atTop

theorem staircase_k2_neg_saddle_gd_counterexample (η : ℝ) :
    let α : Fin 2 → ℝ := fun _ => 1
    let w₀ : Fin 2 → ℝ := ![0, -1]
    (∀ n : ℕ, (stairGDStep α η)^[n] w₀ = w₀) ∧
    (∀ n : ℕ, staircaseLoss α ((stairGDStep α η)^[n] w₀) = 1)

theorem d58_all_k_discrete_gd_witness :
    (∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let wn := fun n : ℕ => (stairGDStep (fun _ : Fin 4 => (1 : ℝ)) η)^[n] 0
      (∀ n : ℕ, ∀ i : Fin 4, 0 ≤ wn n i) ∧
      (∃ N₁ : ℕ, ∀ n ≥ N₁, staircaseLoss (fun _ : Fin 4 => (1 : ℝ)) (wn n) ≤
        (1 - η / 144) ^ (n - N₁) * staircaseLoss (fun _ : Fin 4 => (1 : ℝ)) (wn N₁)) ∧
      Tendsto (fun n => staircaseLoss (fun _ : Fin 4 => (1 : ℝ)) (wn n)) atTop (𝓝 0) ∧
      (∀ i : Fin 4, Tendsto (fun n => wn n i) atTop (𝓝 1))) ∧
    (∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let α : Fin 5 → ℝ := ![2, 1, 3, 3 / 2, 1]
      let w₀ : Fin 5 → ℝ := ![0, 4, 0, 2, 0]
      let wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
      (∀ n : ℕ, ∀ i : Fin 5, 0 ≤ wn n i) ∧
      Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) ∧
      (∀ i : Fin 5, Tendsto (fun n => wn n i) atTop (𝓝 ((![2, 1 / 2, 3, 1 / 2, 2 / 3] : Fin 5 → ℝ) i)))) ∧
    (∀ n : ℕ, staircaseLoss (fun _ : Fin 1 => (1 : ℝ))
      ((stairGDStep (fun _ : Fin 1 => (1 : ℝ)) 2)^[n] 0) = 1 / 2) ∧
    Tendsto (fun n : ℕ => staircaseLoss (fun _ : Fin 1 => (1 : ℝ))
      ((stairGDStep (fun _ : Fin 1 => (1 : ℝ)) 3)^[n] 0)) atTop atTop ∧
    (∀ η : ℝ, ∀ n : ℕ, staircaseLoss (fun _ : Fin 2 => (1 : ℝ))
      ((stairGDStep (fun _ : Fin 2 => (1 : ℝ)) η)^[n] ![0, -1]) = 1)

```

### `D59` — D59 (`D-1` | `D38 × D41 × D50 × D58`): — Exact All-`K` Closed-Form `K`-Staircase Hessian Eigensystem (`H(1) = Jᵀ J`), — `κ = Θ(K²)` Spectral Law, Sharp Refutation of `K`-Independen
*File*: `TheoryLab/NNSubRiemannian/D59StaircaseHessianSpectrumAndStepBound.lean` (1767 lines | 18 theorems, 11 lemmas, 8 defs)

```lean
theorem stairJ_mul_stairJInv (K : ℕ) : stairJ K * stairJInv K = 1

theorem stairJInv_mul_stairJ (K : ℕ) : stairJInv K * stairJ K = 1

theorem stairHess1_mul_stairLap1 (K : ℕ) : stairHess1 K * stairLap1 K = 1

theorem stairLap1_mul_stairHess1 (K : ℕ) : stairLap1 K * stairHess1 K = 1

theorem stairHess1_apply (K : ℕ) (i j : Fin K) :
    stairHess1 K i j = ((K - max i.val j.val : ℕ) : ℝ)

theorem hasDerivAt_prefixProdW_at_one {K : ℕ} (δ : Fin K → ℝ) (m : Fin K) :
    HasDerivAt (fun t : ℝ => prefixProdW (fun i => 1 + t * δ i) m.val)
      ((stairJ K).mulVec δ m) 0

theorem hasDerivAt_stairNegGrad_at_one {K : ℕ} (δ : Fin K → ℝ) (i : Fin K) :
    HasDerivAt (fun t : ℝ => stairNegGrad (fun _ => 1) (fun j => 1 + t * δ j) i)
      (- (stairHess1 K).mulVec δ i) 0

theorem stairLap1_mulVec_eigVec {K : ℕ} (j : Fin K) :
    (stairLap1 K).mulVec (stairEigVec K j) =
      (4 * Real.sin (stairTheta K j / 2) ^ 2) • stairEigVec K j

theorem stairHess1_mulVec_eigVec {K : ℕ} (j : Fin K) :
    (stairHess1 K).mulVec (stairEigVec K j) = stairEigVal K j • stairEigVec K j

theorem stairEigVec_orth {K : ℕ} (j j' : Fin K) :
    ∑ i : Fin K, stairEigVec K j i * stairEigVec K j' i =
      if j = j' then (2 * (K : ℝ) + 1) / 4 else 0

theorem stairHess1_rayleigh_bounds {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) :
    stairEigVal K ⟨K - 1, by omega⟩ * ∑ i : Fin K, v i ^ 2 ≤
      dotProduct v ((stairHess1 K).mulVec v) ∧
    dotProduct v ((stairHess1 K).mulVec v) ≤
      stairEigVal K ⟨0, hK⟩ * ∑ i : Fin K, v i ^ 2

theorem stairHess1_spectral_sandwich {K : ℕ} (hK : 0 < K) :
    let lamMin := stairEigVal K ⟨K - 1, by omega⟩
    let lamMax := stairEigVal K ⟨0, hK⟩
    lamMin = (4 * Real.cos (Real.pi / (2 * (K : ℝ) + 1)) ^ 2)⁻¹ ∧
    lamMax = (4 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2)⁻¹ ∧
    1 / 4 < lamMin ∧ lamMin ≤ 1 ∧
    (2 * (K : ℝ) + 1) ^ 2 / Real.pi ^ 2 ≤ lamMax ∧
    ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 ≤ lamMax ∧
    lamMax ≤ (K : ℝ) * ((K : ℝ) + 1) / 2 ∧
    ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 ≤ lamMax / lamMin

theorem staircase_gd_step_increase_of_gt_crit {K : ℕ} (hK : 0 < K) {η : ℝ}
    (hη : 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 < η) :
    let u0 := stairEigVec K ⟨0, hK⟩
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let w₀ : Fin K → ℝ := fun i => 1 + ε * u0 i
      let w₁ : Fin K → ℝ := stairGDStep (fun _ => 1) η w₀
      (∀ i : Fin K, 0 < w₀ i) ∧
      staircaseLoss (fun _ => 1) w₀ < staircaseLoss (fun _ => 1) w₁ ∧
      ∑ i : Fin K, (w₀ i - 1) ^ 2 < ∑ i : Fin K, (w₁ i - 1) ^ 2

theorem staircase_d58_rate_is_O_inv_K_sq {K : ℕ} (hK : 0 < K) {η₀ : ℝ}
    (hdec : ∃ r : ℝ, 0 < r ∧ ∀ w : Fin K → ℝ,
      (∀ i : Fin K, |w i - 1| ≤ r) →
      staircaseLoss (fun _ => 1) (stairGDStep (fun _ => 1) η₀ w) ≤ staircaseLoss (fun _ => 1) w) :
    η₀ ≤ 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 ∧
    8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 ≤ 2 * Real.pi ^ 2 / (2 * (K : ℝ) + 1) ^ 2 ∧
    1 - Real.pi ^ 2 / (72 * (2 * (K : ℝ) + 1) ^ 2) ≤ 1 - η₀ / 144

theorem staircase_no_K_indep_eta_uniform {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 < η ∧
      ¬ (∃ r : ℝ, 0 < r ∧ ∀ w : Fin K → ℝ, (∀ i : Fin K, |w i - 1| ≤ r) →
        staircaseLoss (fun _ => 1) (stairGDStep (fun _ => 1) η w) ≤
          staircaseLoss (fun _ => 1) w)

theorem staircase_unit_explicit_local_gd_conv {K : ℕ} (hK : 0 < K)
    {w₀ : Fin K → ℝ} (hw₀ : staircaseLoss (fun _ => 1) w₀ ≤ 1 / (128 * (K : ℝ) ^ 2))
    {η : ℝ} (hη0 : 0 < η) (hη_hi : η ≤ 1 / (5 * (K : ℝ) ^ 2)) :
    let wn := fun n : ℕ => (stairGDStep (fun _ => 1) η)^[n] w₀
    (∀ n : ℕ, staircaseLoss (fun _ => 1) (wn n) ≤ 1 / (128 * (K : ℝ) ^ 2)) ∧
    (∀ n : ℕ, staircaseLoss (fun _ => 1) (wn n) ≤ (1 - η / 10) ^ n * staircaseLoss (fun _ => 1) w₀) ∧
    (∀ n : ℕ, ∑ i : Fin K, (wn n i - 1) ^ 2 ≤ 12 * (1 - η / 10) ^ n * staircaseLoss (fun _ => 1) w₀)

theorem stairGNStep_linear_exact (K : ℕ) (η : ℝ) (δ : Fin K → ℝ) :
    (∀ i : Fin K,
      HasDerivAt (fun ε : ℝ => stairGNStep K η (fun j => 1 + ε * δ j) i) ((1 - η) * δ i) 0) ∧
    (∀ δ : Fin K → ℝ, δ - η • (stairLap1 K).mulVec ((stairHess1 K).mulVec δ) = (1 - η) • δ)

theorem d59_staircase_spectral_witness :
    (stairEigVal 1 ⟨0, by omega⟩ = 1) ∧
    (stairHess1 2 = ![![(2 : ℝ), 1], ![1, 1]]) ∧
    (8 * Real.sin (Real.pi / 10) ^ 2 < (4 / 5 : ℝ) ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        staircaseLoss (fun _ => 1) (fun i => 1 + ε * stairEigVec 2 ⟨0, by omega⟩ i) <
          staircaseLoss (fun _ => 1)
            (stairGDStep (fun _ => 1) (4 / 5) (fun i => 1 + ε * stairEigVec 2 ⟨0, by omega⟩ i))) ∧
    (28 < stairEigVal 4 ⟨0, by omega⟩ / stairEigVal 4 ⟨3, by omega⟩ ∧
      8 * Real.sin (Real.pi / 18) ^ 2 < (1 / 4 : ℝ)) ∧
    (44 < stairEigVal 10 ⟨0, by omega⟩ ∧
      170 < stairEigVal 10 ⟨0, by omega⟩ / stairEigVal 10 ⟨9, by omega⟩ ∧
      8 * Real.sin (Real.pi / 42) ^ 2 < 1 / 19)

```

### `D60` — D60 (`D-2` | `D03 × D37 × C01`): — Multi-Layer Full-Matrix `(W_Q, W_K, W_V, W_M)` Coupled Softmax-Attention + Residual MLP: — Exact Backprop Gradients, All-Depth `C01` Matrix Conse
*File*: `TheoryLab/NNSubRiemannian/D60MultiLayerMatrixAttnMLPGD.lean` (1256 lines | 10 theorems, 2 lemmas, 15 defs)

```lean
theorem qkAttnWeight_balanced_exact {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (WQ WK : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (i j : Fin (2 * K)) :
    let β := dotProduct (WQ.mulVec v) (WK.mulVec v)
    qkAttnWeight WQ WK (fun l => s l • v) i j =
      (1 / (2 * (K : ℝ))) * (1 + s i * s j * Real.tanh β)

theorem matBlock_balanced_exact {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (i : Fin (2 * K)) :
    let β := dotProduct (WQ.mulVec v) (WK.mulVec v)
    matBlock WQ WK WV WM (fun l => s l • v) i =
      s i • (Real.tanh β • (1 + WM).mulVec (WV.mulVec v))

theorem matNet_balanced_exact {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) :
    ∀ (L : ℕ) (WQ WK WV WM : Fin L → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
      (i : Fin (2 * K)),
      matNet L WQ WK WV WM (fun l => s l • v) i =
        s i • matRepVec L WQ WK WV WM v

theorem matNetLoss_balanced_eq {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (L : ℕ)
    (WQ WK WV WM : Fin L → Matrix (Fin d) (Fin d) ℝ) (v ystar : Fin d → ℝ) :
    matNetLoss L s WQ WK WV WM v ystar =
      (1 / 2 : ℝ) * dotProduct
        (matRepVec L WQ WK WV WM v - ystar) (matRepVec L WQ WK WV WM v - ystar)

theorem balanced_token_var_eq {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (u : Fin d → ℝ) :
    (1 / (2 * (K : ℝ))) * ∑ i : Fin (2 * K),
      dotProduct (s i • u - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), s j • u)
        (s i • u - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), s j • u) =
      dotProduct u u

theorem hasDerivAt_matNetLoss1_all_grads {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ) (v ystar : Fin d → ℝ) (a b : Fin d) :
    HasDerivAt (fun t => matNetLoss 1 s (fun _ => matPerturb WQ a b t) (fun _ => WK)
        (fun _ => WV) (fun _ => WM) v ystar) (gradWQ1 WQ WK WV WM v ystar a b) 0 ∧
    HasDerivAt (fun t => matNetLoss 1 s (fun _ => WQ) (fun _ => matPerturb WK a b t)
        (fun _ => WV) (fun _ => WM) v ystar) (gradWK1 WQ WK WV WM v ystar a b) 0 ∧
    HasDerivAt (fun t => matNetLoss 1 s (fun _ => WQ) (fun _ => WK)
        (fun _ => WV) (fun _ => matPerturb WM a b t) v ystar) (gradWM1 WQ WK WV WM v ystar a b) 0 ∧
    HasDerivAt (fun t => matNetLoss 1 s (fun _ => WQ) (fun _ => WK)
        (fun _ => matPerturb WV a b t) (fun _ => WM) v ystar) (gradWV1 WQ WK WV WM v ystar a b) 0

theorem matLayer_both_imbalances_const_Icc {d : ℕ}
    {WQ WK WV WM : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {c τ : ℝ → ℝ} {u g : ℝ → Fin d → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hWQ : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WQ s a b)
      (-(c t * ((WK t).mulVec (u t)) a * u t b)) t)
    (hWK : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WK s a b)
      (-(c t * ((WQ t).mulVec (u t)) a * u t b)) t)
    (hWM : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WM s a b)
      (-(τ t * g t a * ((WV t).mulVec (u t)) b)) t)
    (hWV : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WV s a b)
      (-(τ t * ((1 + WM t)ᵀ.mulVec (g t)) a * u t b)) t) :
    ∀ t ∈ Set.Icc 0 T,
      WQ t * (WQ t)ᵀ - WK t * (WK t)ᵀ = WQ 0 * (WQ 0)ᵀ - WK 0 * (WK 0)ᵀ ∧
      (1 + WM t)ᵀ * (1 + WM t) - WV t * (WV t)ᵀ =
        (1 + WM 0)ᵀ * (1 + WM 0) - WV 0 * (WV 0)ᵀ

theorem matGD1_zero_init_global_linear_conv {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (WQ₀ WK₀ : Matrix (Fin d) (Fin d) ℝ) (v ystar : Fin d → ℝ)
    (hv : v ≠ 0) (hy : ystar ≠ 0)
    (hβ₀ : 0 < dotProduct (WQ₀.mulVec v) (WK₀.mulVec v)) :
    let nv := dotProduct v v
    let ny := dotProduct ystar ystar
    let t₀ := Real.tanh (dotProduct (WQ₀.mulVec v) (WK₀.mulVec v))
    let q₀ := WQ₀.mulVec v
    let k₀ := WK₀.mulVec v
    let D₀ := dotProduct (q₀ - k₀) (q₀ - k₀)
    let S := 1 / t₀
    let M := 1 + ny / (t₀ ^ 2 * nv)
    let Cβ := S * ny * nv * (1 + D₀) + (S * ny * nv) ^ 2
    let Cα := Cβ * (S + 1) * (M + 1) + M * nv * (M + 1) + S ^ 2 * ny
    let η₀ := min 1 (min (1 / (M * nv + 1)) (min (1 / (S * ny + 1)) (1 / (Cα + Cβ + 1))))
    0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let st := fun t : ℕ => (matGDStep1 η v ystar)^[t] ⟨WQ₀, WK₀, 0, 0⟩
      let h := fun t : ℕ => matNet 1 (fun _ => (st t).WQ) (fun _ => (st t).WK)
        (fun _ => (st t).WV) (fun _ => (st t).WM) (fun i => s i • v)
      let loss := fun t : ℕ => matNetLoss 1 s (fun _ => (st t).WQ) (fun _ => (st t).WK)
        (fun _ => (st t).WV) (fun _ => (st t).WM) v ystar
      (∀ t : ℕ,
        dotProduct ((st t).WQ.mulVec v) ((st t).WK.mulVec v) ≥
          dotProduct (WQ₀.mulVec v) (WK₀.mulVec v) ∧
        loss t ≤ (1 - η * t₀ ^ 2 * nv) ^ (2 * t) * ((1 / 2 : ℝ) * ny)) ∧
      Tendsto loss atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ => (1 / (2 * (K : ℝ))) * ∑ i : Fin (2 * K),
        dotProduct (h t i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h t j)
          (h t i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h t j))
        atTop (𝓝 ny)

theorem matGD1_dead_attention_trap {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (WQ₀ WK₀ WM₀ : Matrix (Fin d) (Fin d) ℝ) (v ystar : Fin d → ℝ)
    (hβ₀ : dotProduct (WQ₀.mulVec v) (WK₀.mulVec v) = 0) (η : ℝ) :
    let st₀ : MatState d := ⟨WQ₀, WK₀, 0, WM₀⟩
    ∀ t : ℕ,
      (matGDStep1 η v ystar)^[t] st₀ = st₀ ∧
      matNetLoss 1 s (fun _ => st₀.WQ) (fun _ => st₀.WK)
        (fun _ => st₀.WV) (fun _ => st₀.WM) v ystar = (1 / 2 : ℝ) * dotProduct ystar ystar ∧
      (∀ i : Fin (2 * K),
        matNet 1 (fun _ => st₀.WQ) (fun _ => st₀.WK)
          (fun _ => st₀.WV) (fun _ => st₀.WM) (fun l => s l • v) i = 0)

theorem d60_matrix_attn_mlp_witness :
    let s : Fin (2 * 2) → ℝ := ![1, -1, 1, -1]
    let v : Fin 2 → ℝ := ![1, 0]
    let ystar : Fin 2 → ℝ := ![0, 1]
    (∃ η₀ > 0, ∀ η : ℝ, 0 < η → η ≤ η₀ →
      Tendsto (fun t : ℕ =>
        let st := (matGDStep1 η v ystar)^[t] ⟨1, 1, 0, 0⟩
        matNetLoss 1 s (fun _ => st.WQ) (fun _ => st.WK) (fun _ => st.WV) (fun _ => st.WM) v ystar)
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ =>
        let st := (matGDStep1 η v ystar)^[t] ⟨1, 1, 0, 0⟩
        let h := matNet 1 (fun _ => st.WQ) (fun _ => st.WK) (fun _ => st.WV) (fun _ => st.WM)
          (fun i => s i • v)
        (1 / (2 * (2 : ℝ))) * ∑ i : Fin (2 * 2),
          dotProduct (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j)
            (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j))
        atTop (𝓝 1)) ∧
    (let WQ_dead : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
     let WK_dead : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![1, 0]]
     ∀ (η : ℝ) (t : ℕ),
       (matGDStep1 η v ystar)^[t] ⟨WQ_dead, WK_dead, 0, 0⟩ = ⟨WQ_dead, WK_dead, 0, 0⟩ ∧
       matNetLoss 1 s (fun _ => WQ_dead) (fun _ => WK_dead) (fun _ => 0) (fun _ => 0) v ystar =
         1 / 2)

```

### `D61` — D61 (`D-2` | Multi-Layer Upgrade of `D60`): — Arbitrary-Depth `L ≥ 1` Full-Matrix `(W_Q, W_K, W_V, W_M)` Residual Attention + MLP: — Exact `4 L d²` Backprop, `2 L` `C01` Conservati
*File*: `TheoryLab/NNSubRiemannian/D61MultiLayerResidualAttnMLPGD.lean` (3642 lines | 12 theorems, 51 lemmas, 36 defs)

```lean
theorem resMatBlock_balanced_exact {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ)
    (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (i : Fin (2 * K)) :
    resMatBlock γ WQ WK WV WM (fun l => s l • v) i =
      s i • resStepVec γ WQ WK WV WM v

theorem resMatNet_balanced_exact {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ) :
    ∀ (L : ℕ) (st : ResMatState L d) (v : Fin d → ℝ) (i : Fin (2 * K)),
      resMatNet γ L st (fun l => s l • v) i = s i • resMatRepVec γ L st v

theorem resMatNetLoss_balanced_eq {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ) (L : ℕ)
    (st : ResMatState L d) (v ystar : Fin d → ℝ) :
    resMatNetLoss γ L s st v ystar =
      (1 / 2 : ℝ) * vecNormSq (resMatRepVec γ L st v - ystar)

theorem hasDerivAt_resMatNetLoss_dir {K L d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ)
    (st dst : ResMatState L d) (v ystar : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • dst) v ystar)
      (resStateInner (resMatGrad γ st v ystar) dst) 0

theorem hasDerivAt_resMatNetLoss_all_grads {K L d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ)
    (st : ResMatState L d) (v ystar : Fin d → ℝ) (ℓ0 : Fin L) (a b : Fin d) :
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • singleStateEntry ℓ0 0 a b) v ystar)
      ((resMatGrad γ st v ystar).WQ ℓ0 a b) 0 ∧
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • singleStateEntry ℓ0 1 a b) v ystar)
      ((resMatGrad γ st v ystar).WK ℓ0 a b) 0 ∧
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • singleStateEntry ℓ0 2 a b) v ystar)
      ((resMatGrad γ st v ystar).WV ℓ0 a b) 0 ∧
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • singleStateEntry ℓ0 3 a b) v ystar)
      ((resMatGrad γ st v ystar).WM ℓ0 a b) 0

theorem resMatLayer_both_imbalances_const_Icc {d : ℕ} (γ : ℝ)
    {WQ WK WV WM : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {c τ : ℝ → ℝ} {u g : ℝ → Fin d → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hWQ : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WQ s a b)
      (-(γ * c t * ((WK t).mulVec (u t)) a * u t b)) t)
    (hWK : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WK s a b)
      (-(γ * c t * ((WQ t).mulVec (u t)) a * u t b)) t)
    (hWM : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WM s a b)
      (-(γ * τ t * g t a * ((WV t).mulVec (u t)) b)) t)
    (hWV : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WV s a b)
      (-(γ * τ t * ((1 + WM t)ᵀ.mulVec (g t)) a * u t b)) t) :
    ∀ t ∈ Set.Icc 0 T,
      WQ t * (WQ t)ᵀ - WK t * (WK t)ᵀ = WQ 0 * (WQ 0)ᵀ - WK 0 * (WK 0)ᵀ ∧
      (1 + WM t)ᵀ * (1 + WM t) - WV t * (WV t)ᵀ =
        (1 + WM 0)ᵀ * (1 + WM 0) - WV 0 * (WV 0)ᵀ

theorem d60_matNet_multi_zero_WV_trap {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) :
    ∀ (L : ℕ) (WQ WK WV WM : Fin L → Matrix (Fin d) (Fin d) ℝ)
      (v ystar : Fin d → ℝ) {ℓ₁ ℓ₂ : Fin L}
      (hne : ℓ₁ ≠ ℓ₂) (h1 : WV ℓ₁ = 0) (h2 : WV ℓ₂ = 0),
      matRepVec L WQ WK WV WM v = 0 ∧
      matNetLoss L s WQ WK WV WM v ystar = (1 / 2 : ℝ) * vecNormSq ystar ∧
      (∀ (ℓ0 : Fin L) (slot : Fin 4) (a b : Fin d),
        let p := singleStateEntry ℓ0 slot a b
        ∀ t : ℝ,
          matNetLoss L s (fun ℓ => WQ ℓ + t • p.WQ ℓ) (fun ℓ => WK ℓ + t • p.WK ℓ)
            (fun ℓ => WV ℓ + t • p.WV ℓ) (fun ℓ => WM ℓ + t • p.WM ℓ) v ystar =
          (1 / 2 : ℝ) * vecNormSq ystar)

theorem resMatGD_dead_attention_trap {K L d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ η : ℝ)
    (st₀ : ResMatState L d) (v ystar : Fin d → ℝ)
    (hV0 : ∀ ℓ : Fin L, st₀.WV ℓ = 0)
    (hβ0 : ∀ ℓ : Fin L, dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v) = 0) :
    ∀ t : ℕ,
      (resMatGDStep γ η v ystar)^[t] st₀ = st₀ ∧
      resMatNetLoss γ L s st₀ v ystar = (1 / 2 : ℝ) * vecNormSq (v - ystar)

theorem resMatNetLoss_pl_on_ball {K L d : ℕ} (hK : 0 < K) (hL : 0 < L)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    {st₀ st : ResMatState L d} {v ystar : Fin d → ℝ} {β_min M₀ : ℝ}
    (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hv : v ≠ 0)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hβ0 : ∀ ℓ : Fin L, β_min ≤ dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v))
    (hball : InResBall st₀ (d61R β_min M₀ (vecNorm v)) st) :
    let γ := 1 / Real.sqrt (L : ℝ)
    2 * d61Mu β_min (vecNorm v) * resMatNetLoss γ L s st v ystar ≤
      resStateNormSq (resMatGrad γ st v ystar)

theorem resMatGrad_lipschitz_on_ball {L d : ℕ} (hL : 0 < L)
    {st₀ st₁ st₂ : ResMatState L d} {v ystar : Fin d → ℝ} {β_min M₀ : ℝ}
    (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hv : v ≠ 0)
    (hy : vecNorm ystar ≤ 2 * vecNorm v)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hβ0 : ∀ ℓ : Fin L, β_min ≤ dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v))
    (h1 : InResBall st₀ (d61R β_min M₀ (vecNorm v)) st₁)
    (h2 : InResBall st₀ (d61R β_min M₀ (vecNorm v)) st₂) :
    let γ := 1 / Real.sqrt (L : ℝ)
    resStateNorm (resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar) ≤
      d61Lsm M₀ (vecNorm v) * resStateNorm (st₁ - st₂)

theorem resMatGD_zero_init_global_linear_conv {K L d : ℕ} (hK : 0 < K) (hL : 0 < L)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (st₀ : ResMatState L d) (v ystar : Fin d → ℝ) (β_min M₀ : ℝ)
    (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hv : v ≠ 0)
    (hV0 : ∀ ℓ : Fin L, st₀.WV ℓ = 0) (hM0 : ∀ ℓ : Fin L, st₀.WM ℓ = 0)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hβ0 : ∀ ℓ : Fin L, β_min ≤ dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v))
    (hystar : vecNorm (v - ystar) ≤ d61Delta0 β_min M₀ (vecNorm v)) :
    let γ := 1 / Real.sqrt (L : ℝ)
    let μ := d61Mu β_min (vecNorm v)
    let Lsm := d61Lsm M₀ (vecNorm v)
    let r := d61R β_min M₀ (vecNorm v)
    ∀ η : ℝ, 0 < η → η ≤ min (1 / Lsm) (1 / μ) →
      (∀ t : ℕ,
        let st := (resMatGDStep γ η v ystar)^[t] st₀
        InResBall st₀ r st ∧
        resMatNetLoss γ L s st v ystar ≤ (1 - η * μ) ^ t * resMatNetLoss γ L s st₀ v ystar) ∧
      Tendsto (fun t : ℕ =>
        resMatNetLoss γ L s ((resMatGDStep γ η v ystar)^[t] st₀) v ystar) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ =>
        let h := resMatNet γ L ((resMatGDStep γ η v ystar)^[t] st₀) (fun i => s i • v)
        (1 / (2 * (K : ℝ))) * ∑ i : Fin (2 * K),
          dotProduct (h i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h j)
            (h i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h j))
        atTop (𝓝 (vecNormSq ystar))

theorem d61_multilayer_res_attn_mlp_witness :
    let s : Fin (2 * 2) → ℝ := ![1, -1, 1, -1]
    let v : Fin 2 → ℝ := ![1, 0]
    let δ₀ : ℝ := d61Delta0 1 (Real.sqrt 2) 1
    let ystar : Fin 2 → ℝ := ![1, δ₀ / 2]
    let μ : ℝ := d61Mu 1 1
    let Lsm : ℝ := d61Lsm (Real.sqrt 2) 1
    (0 < δ₀ ∧ dotProduct (v - ystar) v = 0 ∧ 1 < vecNormSq ystar) ∧
    (∀ η : ℝ, 0 < η → η ≤ min (1 / Lsm) (1 / μ) →
      Tendsto (fun t : ℕ =>
        resMatNetLoss (1 / Real.sqrt (2 : ℝ)) 2 s
          ((resMatGDStep (1 / Real.sqrt (2 : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) v ystar) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ =>
        let h := resMatNet (1 / Real.sqrt (2 : ℝ)) 2
          ((resMatGDStep (1 / Real.sqrt (2 : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) (fun i => s i • v)
        (1 / (2 * (2 : ℝ))) * ∑ i : Fin (2 * 2),
          dotProduct (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j)
            (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j))
        atTop (𝓝 (vecNormSq ystar))) ∧
    (∀ η : ℝ, 0 < η → η ≤ min (1 / Lsm) (1 / μ) →
      Tendsto (fun t : ℕ =>
        resMatNetLoss (1 / Real.sqrt (3 : ℝ)) 3 s
          ((resMatGDStep (1 / Real.sqrt (3 : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) v ystar) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ =>
        let h := resMatNet (1 / Real.sqrt (3 : ℝ)) 3
          ((resMatGDStep (1 / Real.sqrt (3 : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) (fun i => s i • v)
        (1 / (2 * (2 : ℝ))) * ∑ i : Fin (2 * 2),
          dotProduct (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j)
            (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j))
        atTop (𝓝 (vecNormSq ystar))) ∧
    (matNetLoss 2 s (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ => 1)
        (fun _ => 0) (fun _ => 0) v ![0, 1] = 1 / 2 ∧
      (∀ (ℓ0 : Fin 2) (slot : Fin 4) (a b : Fin 2) (t : ℝ),
        let p := singleStateEntry ℓ0 slot a b
        matNetLoss 2 s
          (fun ℓ => (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • p.WQ ℓ)
          (fun ℓ => 1 + t • p.WK ℓ) (fun ℓ => 0 + t • p.WV ℓ)
          (fun ℓ => 0 + t • p.WM ℓ) v ![0, 1] = 1 / 2)) ∧
    (let WQ_dead : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
     let WK_dead : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![1, 0]]
     ∀ (η : ℝ) (t : ℕ),
       (resMatGDStep (1 / Real.sqrt (2 : ℝ)) η v ![0, 1])^[t]
         (⟨fun _ => WQ_dead, fun _ => WK_dead, fun _ => 0, fun _ => 0⟩ : ResMatState 2 2) =
       ⟨fun _ => WQ_dead, fun _ => WK_dead, fun _ => 0, fun _ => 0⟩)

```
