# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: Recent-6 Statement-Level Anti-Cheat, Novelty & Assumption Audit
> **Primary Audit Criteria**:
> - Audit each of the 6 newest modules' exact Lean `theorem` statements (hypotheses & conclusions) for vacuousness, over-strong restrictions, or degenerate regimes;
> - Explicitly detect template loops (e.g., swapping one activation or wrapping an old Lipschitz bound into `exp/log` certificates);
> - Classify each of the 6 modules into [Genuine Novelty / Solid Incremental / Low-Value Boilerplate] and give concrete stop/pivot orders.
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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `946d6bb`, committed `2026-12-30 12:30:58 +0000`)
- **Generated**: `2026-12-30 12:36 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 278 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `278` Lean files (`267,624` lines), **`1858`** public `theorem` declarations, **`1158`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=40 (Architecture) | `O`=42 (Optimizers) | `D`=39 (Dynamics & Generalization) | `M`=33 (Macro Effective Theory) | Base=93

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O42` — O42 (`O-3` | `O01 × O05 × E08 × O38`): — Coupled Stateful `(x_t, m_t, v_t)` Adam Global Linear Convergence, — Bias-Corrected Kingma–Ba Lyapunov, Warmup Boost & Cold-Start Instabili
*File*: `TheoryLab/NNSubRiemannian/O42NonCommutingAdamGlobal.lean` (1580 lines | 12 theorems, 8 lemmas, 9 defs)

**Definitions**: `quadLoss`, `adamPrecond`, `adamMomEnergy`, `adamLyapunov`, `adamRawStep`, `adamRawTraj`, `adamBCStep`, `adamBCTraj`, `adamBCLyapunov`

```lean
theorem symm_grad_sq_le_and_pl {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x) :
    (∀ x : Fin d → ℝ, dotProduct (H.mulVec x) (H.mulVec x) ≤ L * dotProduct x (H.mulVec x)) ∧
    (∀ x : Fin d → ℝ, μ * dotProduct x (H.mulVec x) ≤ dotProduct (H.mulVec x) (H.mulVec x))

theorem adam_single_step_lyapunov {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H) {L β₁ ε ηPrev ηCur α pCap : ℝ}
    (hL : 0 < L) (hHhi : ∀ y : Fin d → ℝ, dotProduct y (H.mulVec y) ≤ L * dotProduct y y)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hε : 0 < ε)
    (hηP : 0 < ηPrev) (hηC : 0 < ηCur)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hpCap : 0 < pCap)
    (x m v v' : Fin d → ℝ)
    (hv_nn : ∀ i, 0 ≤ v i)
    (hvv' : ∀ i, α * v i ≤ v' i)
    (hp_le : ∀ i, adamPrecond ε v' i ≤ pCap) :
    let g := H.mulVec x
    let m' : Fin d → ℝ := fun i => β₁ * m i + (1 - β₁) * g i
    let x' : Fin d → ℝ := fun i => x i - ηCur * adamPrecond ε v' i * m' i
    adamLyapunov H β₁ ε ηCur x' m' v' - adamLyapunov H β₁ ε ηPrev x m v ≤
      -(ηCur * (1 - β₁) / 2) * (1 - ηCur * L * pCap) *
          (∑ i : Fin d, adamPrecond ε v' i * g i ^ 2) -
        (ηPrev / (2 * (1 - β₁))) *
          (1 - (ηCur / ηPrev) * (Real.sqrt α)⁻¹ *
            (β₁ ^ 2 + ηCur * (1 - β₁) * β₁ * L * pCap)) *
          adamMomEnergy ε m v

theorem adamRawStep_zero_beta1_eq_rmsprop {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η β₂ ε : ℝ) (x m v : Fin d → ℝ) :
    let st' := adamRawStep H η 0 β₂ ε (x, m, v)
    (st'.1, st'.2.2) = O38.rmspropStep H η β₂ ε (x, v)

theorem adam_noncommuting_schedule_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L β₁ β₂ ε r VMax ηMin : ℝ} (ηSched : ℕ → ℝ)
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hr1 : 1 ≤ r) (hγr : r * β₁ ^ 2 < Real.sqrt β₂)
    (hη_pos : ∀ t : ℕ, 0 < ηSched t)
    (hη_ramp : ∀ t : ℕ, ηSched (t + 1) ≤ r * ηSched t)
    (hη_cap : ∀ t : ℕ, ηSched (t + 1) ≤ ε * (Real.sqrt β₂ - r * β₁ ^ 2) / (2 * r * L))
    (hη_min : ∀ t : ℕ, ηMin ≤ ηSched t) (hηMin_pos : 0 < ηMin)
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ m₀ v₀ : Fin d → ℝ) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hVMax_v : ∀ i, v₀ i ≤ VMax)
    (hVMax_E : 2 * L * adamLyapunov H β₁ ε (ηSched 0) x₀ m₀ v₀ ≤ VMax) :
    let traj := adamRawTraj H ηSched β₁ β₂ ε (x₀, m₀, v₀)
    let E : ℕ → ℝ := fun t => adamLyapunov H β₁ ε (ηSched t) (traj t).1 (traj t).2.1 (traj t).2.2
    let ρ : ℝ := min (ηMin * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε)))
      ((Real.sqrt β₂ - r * β₁ ^ 2) / (2 * Real.sqrt β₂))
    0 < ρ ∧ ρ ≤ 1 / 2 ∧
    (∀ t i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ VMax) ∧
    (∀ t, E (t + 1) ≤ E t) ∧
    (∀ t, E t ≤ (1 - ρ) ^ t * E 0) ∧
    (∀ t, quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * E 0) ∧
    (∀ t, dotProduct (traj t).1 (traj t).1 ≤ (2 / μ) * (1 - ρ) ^ t * E 0) ∧
    (∀ t, dotProduct (traj t).2.1 (traj t).2.1 ≤
      (2 * (1 - β₁) * (Real.sqrt VMax + ε) / ηMin) * (1 - ρ) ^ t * E 0)

theorem adam_noncommuting_global_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L η β₁ β₂ ε VMax : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hγ : β₁ ^ 2 < Real.sqrt β₂)
    (hη : η ≤ ε * (Real.sqrt β₂ - β₁ ^ 2) / (2 * L))
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ m₀ v₀ : Fin d → ℝ) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hVMax_v : ∀ i, v₀ i ≤ VMax)
    (hVMax_E : 2 * L * adamLyapunov H β₁ ε η x₀ m₀ v₀ ≤ VMax) :
    let traj := adamRawTraj H (fun _ => η) β₁ β₂ ε (x₀, m₀, v₀)
    let E : ℕ → ℝ := fun t => adamLyapunov H β₁ ε η (traj t).1 (traj t).2.1 (traj t).2.2
    let ρ : ℝ := min (η * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε)))
      ((Real.sqrt β₂ - β₁ ^ 2) / (2 * Real.sqrt β₂))
    0 < ρ ∧ ρ ≤ 1 / 2 ∧
    (∀ t i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ VMax) ∧
    (∀ t, E (t + 1) ≤ E t) ∧
    (∀ t, E t ≤ (1 - ρ) ^ t * E 0) ∧
    (∀ t, quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * E 0)

theorem adamBC_ema_bridge {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η β₁ β₂ ε : ℝ) (x₀ : Fin d → ℝ) :
    ∀ t i,
      let traj := adamBCTraj H η β₁ β₂ ε x₀
      (traj t).2.1 i = O38.adamEma β₁ (fun s => (H.mulVec (traj s).1) i) t ∧
      (traj t).2.2 i = O38.adamEma β₂ (fun s => (H.mulVec (traj s).1) i ^ 2) t

theorem adam_bias_corrected_noncommuting_global_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L η β₁ β₂ ε : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hγ : β₁ ^ 2 < β₂) (hε : 0 < ε)
    (hη : η ≤ ε * (1 - β₁) * (Real.sqrt β₂ - β₁) / (2 * L))
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ : Fin d → ℝ) :
    let traj := adamBCTraj H η β₁ β₂ ε x₀
    let EBC := adamBCLyapunov H η β₁ β₂ ε x₀
    let VMax := 2 * L * quadLoss H x₀
    let ρ := min (η * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε)))
      ((Real.sqrt β₂ - β₁) / (2 * Real.sqrt β₂))
    0 < ρ ∧ ρ ≤ 1 / 2 ∧
    (∀ t i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ (1 - β₂ ^ t) * VMax) ∧
    (∀ t, EBC (t + 1) ≤ EBC t) ∧
    (∀ t, EBC t ≤ (1 - ρ) ^ t * quadLoss H x₀) ∧
    (∀ t, quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * quadLoss H x₀) ∧
    (∀ t, dotProduct (traj t).1 (traj t).1 ≤ (2 / μ) * (1 - ρ) ^ t * quadLoss H x₀) ∧
    (∀ t i, |(traj (t + 1)).1 i - (traj t).1 i| ≤
      η * ((1 - β₁) / (1 - β₁ ^ (t + 1))) *
        Real.sqrt ((1 - β₂ ^ (t + 1)) / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))))

theorem adam_warmed_large_eta_descent {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {L η β₁ β₂ ε vLo : ℝ}
    (hL : 0 < L) (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (hη0 : 0 < η) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (_hvLo : 0 ≤ vLo) (hγ : β₁ ^ 2 < Real.sqrt β₂)
    (hη : η ≤ (Real.sqrt vLo + ε) * (Real.sqrt β₂ - β₁ ^ 2) / (2 * L))
    (x m v : Fin d → ℝ) (hv_nn : ∀ i, 0 ≤ v i)
    (hv_warm : ∀ i, vLo ≤ β₂ * v i + (1 - β₂) * (H.mulVec x i) ^ 2) :
    let st' := adamRawStep H η β₁ β₂ ε (x, m, v)
    let g := H.mulVec x
    adamLyapunov H β₁ ε η st'.1 st'.2.1 st'.2.2 ≤
      adamLyapunov H β₁ ε η x m v -
        (η * (1 - β₁) / 4) * (∑ i : Fin d, adamPrecond ε st'.2.2 i * g i ^ 2) -
        ((Real.sqrt β₂ - β₁ ^ 2) / (2 * Real.sqrt β₂)) *
          ((η / (2 * (1 - β₁))) * adamMomEnergy ε m v)

theorem adam_linear_warmup_ratio_bound {ηMax r : ℝ} {Tw t₀ : ℕ}
    (hηMax : 0 < ηMax) (hTw : 0 < Tw) (hr : 1 < r)
    (ht₀ : 1 ≤ (r - 1) * ((t₀ : ℝ) + 1)) :
    let ηLin : ℕ → ℝ := fun t => min ηMax (ηMax * ((t : ℝ) + 1) / (Tw : ℝ))
    ∀ t : ℕ, t₀ ≤ t → ηLin (t + 1) ≤ r * ηLin t

theorem adam_bias_corrected_step1_exact_and_overshoot_iff {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {η β₁ β₂ ε : ℝ} (hη : 0 < η) (hβ₁ : β₁ ≠ 1) (hβ₂ : β₂ ≠ 1)
    (x₀ : Fin d → ℝ) :
    let g0 := H.mulVec x₀
    let d0 : Fin d → ℝ := fun i => g0 i / (|g0 i| + ε)
    let x1 := (adamBCStep H η β₁ β₂ ε 0 (x₀, 0, 0)).1
    (∀ i, x1 i = x₀ i - η * d0 i) ∧
    (quadLoss H x₀ < quadLoss H x1 ↔
      2 * dotProduct g0 d0 < η * dotProduct d0 (H.mulVec d0))

theorem adam_cold_start_heavyball_jury {β₁ α : ℝ} (_hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) :
    let b := 1 + β₁ - α * (1 - β₁)
    let P : ℝ → ℝ := fun z => z ^ 2 - b * z + β₁
    (2 * (1 + β₁) / (1 - β₁) < α → ∃ z : ℝ, z < -1 ∧ P z = 0) ∧
    (0 < α → α < 2 * (1 + β₁) / (1 - β₁) →
      (∀ z : ℝ, P z = 0 → |z| < 1) ∧ (b ^ 2 - 4 * β₁ < 0 → β₁ < 1))

theorem o42_noncommuting_adam_global_witness :
    let H5 := O38.rot2Hess (Real.pi / 4) 5
    let x0 : Fin 2 → ℝ := ![1, 0]
    (H5 = ![![3, 2], ![2, 3]]) ∧
    (let traj := adamRawTraj H5 (fun _ => 1 / 200) (1 / 2) (3 / 4) (1 / 10) (x0, ![1, -1], ![0, 0])
     let E0 := adamLyapunov H5 (1 / 2) (1 / 10) (1 / 200) x0 ![1, -1] ![0, 0]
     let ρ := min ((1 / 200 : ℝ) * (1 - 1 / 2) * 1 / (2 * (Real.sqrt 16 + 1 / 10)))
       ((Real.sqrt (3 / 4) - (1 / 2) ^ 2) / (2 * Real.sqrt (3 / 4)))
     0 < ρ ∧ ∀ t : ℕ, quadLoss H5 (traj t).1 ≤ (1 - ρ) ^ t * E0) ∧
    (let traj := adamBCTraj H5 (1 / 800) (1 / 2) (3 / 4) (1 / 10) x0
     let ρ := min ((1 / 800 : ℝ) * (1 - 1 / 2) * 1 / (2 * (Real.sqrt 15 + 1 / 10)))
       ((Real.sqrt (3 / 4) - 1 / 2) / (2 * Real.sqrt (3 / 4)))
     0 < ρ ∧ ∀ t : ℕ, quadLoss H5 (traj t).1 ≤ (1 - ρ) ^ t * (3 / 2)) ∧
    (let st' := adamRawStep H5 (1 / 20) (1 / 2) (3 / 4) (1 / 100) (x0, ![0, 0], ![4 / 3, 4 / 3])
     adamLyapunov H5 (1 / 2) (1 / 100) (1 / 20) st'.1 st'.2.1 st'.2.2 <
       adamLyapunov H5 (1 / 2) (1 / 100) (1 / 20) x0 ![0, 0] ![4 / 3, 4 / 3]) ∧
    (quadLoss H5 ![1 / 10, 0] <
      quadLoss H5 (adamBCStep H5 1 (1 / 2) (3 / 4) (1 / 100) 0 (![1 / 10, 0], 0, 0)).1) ∧
    (∃ z : ℝ, z < -1 ∧ z ^ 2 - (1 + (1 / 2 : ℝ) - 125 * (1 - 1 / 2)) * z + 1 / 2 = 0)

```

### `A40` — A40 (`A-5` | `A07 × A37`): — Coupled Task + Load-Balancing MoE Joint Training Trajectories, — Exact `λ_crit` Phase Transition, KL Lyapunov & Starved-Expert Extinction
*File*: `TheoryLab/NNSubRiemannian/A40CoupledMoEJointTraining.lean` (2288 lines | 12 theorems, 3 lemmas, 4 defs)

**Definitions**: `klDiv`, `moeJointPotential`, `moeJointLoss`, `moeJointStep`

```lean
theorem hasDerivAt_moeJointPotential {E : ℕ} (hE : 0 < E) (lam : ℝ)
    (r s : Fin E → ℝ) (e : Fin E) :
    let p := moeRouter s
    let rBar := ∑ k : Fin E, p k * r k
    let pBar := ∑ k : Fin E, p k * p k
    HasDerivAt
      (fun t : ℝ => moeJointPotential lam r (moeRouter (Function.update s e (s e + t))))
      (-(p e * (r e - rBar)) + lam * (E : ℝ) * p e * (p e - pBar)) 0

theorem moeJointPotential_strong_convex_diff {E : ℕ} (lam : ℝ) (r p q : Fin E → ℝ) :
    moeJointPotential lam r p - moeJointPotential lam r q =
      (∑ e : Fin E, (p e - q e) * (lam * (E : ℝ) * q e - r e)) +
        (lam * (E : ℝ) / 2) * ∑ e : Fin E, (p e - q e) ^ 2

theorem moeJointPotential_interior_minimizer {E : ℕ} (hE : 0 < E) {lam : ℝ}
    (r : Fin E → ℝ)
    (hlam : ∀ e : Fin E, (E : ℝ)⁻¹ * (∑ k : Fin E, r k) - r e < lam) :
    let rMean := (E : ℝ)⁻¹ * ∑ k : Fin E, r k
    let rVar := (E : ℝ)⁻¹ * ∑ k : Fin E, (r k - rMean) ^ 2
    let pStar : Fin E → ℝ := fun e => (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))
    (∀ e, 0 < pStar e) ∧
    (∑ e : Fin E, pStar e = 1) ∧
    (∀ p : Fin E → ℝ, (∑ e : Fin E, p e = 1) →
      moeJointPotential lam r p - moeJointPotential lam r pStar =
        (lam * (E : ℝ) / 2) * ∑ e : Fin E, (p e - pStar e) ^ 2) ∧
    (moeAuxLoss pStar pStar = 1 + rVar / lam ^ 2) ∧
    (moeTaskLoss r pStar = -rMean - rVar / lam)

theorem moeJointPotential_collapse_minimizer {E : ℕ} {lam Δ : ℝ}
    (hlam : 0 ≤ lam) (r : Fin E → ℝ) (e₀ : Fin E)
    (hΔ : ∀ e : Fin E, e ≠ e₀ → Δ ≤ r e₀ - r e)
    (p : Fin E → ℝ) (hp_nn : ∀ e, 0 ≤ p e) (hp_sum : ∑ e : Fin E, p e = 1) :
    (Δ - lam * (E : ℝ)) * (1 - p e₀) ≤
      moeJointPotential lam r p - moeJointPotential lam r (Pi.single (M := fun _ => ℝ) e₀ 1)

theorem moeRouterStep_kl_descent {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη0 : 0 < η) (hlam : 0 < lam)
    (r s : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hlam_int : ∀ e : Fin E, (E : ℝ)⁻¹ * (∑ k : Fin E, r k) - r e < lam)
    (hη_lam : η * lam * (E : ℝ) ≤ 1 / 4)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 2) :
    let rMean := (E : ℝ)⁻¹ * ∑ k : Fin E, r k
    let pStar : Fin E → ℝ := fun e => (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))
    let p := moeRouter s
    let s' := moeRouterStep η lam r s
    let u : Fin E → ℝ := fun k => p k - pStar k
    let uBar := ∑ k : Fin E, p k * u k
    klDiv pStar (moeRouter s') - klDiv pStar p ≤
      -(η * lam * (E : ℝ) / 2) * ∑ k : Fin E, p k * (u k - uBar) ^ 2

theorem moe_coupled_aux_noncollapse_and_convergence {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη0 : 0 < η) (hlam : 0 < lam)
    (r s₀ : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hlam_int : ∀ e : Fin E, (E : ℝ)⁻¹ * (∑ k : Fin E, r k) - r e < lam)
    (hη_lam : η * lam * (E : ℝ) ≤ 1 / 4)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 2) :
    let traj : ℕ → Fin E → ℝ := fun t => (moeRouterStep η lam r)^[t] s₀
    let rMean := (E : ℝ)⁻¹ * ∑ k : Fin E, r k
    let pStar : Fin E → ℝ := fun e => (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))
    ∃ c₀ : ℝ, 0 < c₀ ∧ 0 < η * lam * (E : ℝ) * c₀ ^ 2 / 2 ∧ η * lam * (E : ℝ) * c₀ ^ 2 / 2 < 1 ∧
      (∀ t e, c₀ ≤ moeRouter (traj t) e) ∧
      (∀ t, klDiv pStar (moeRouter (traj t)) ≤
        (1 - η * lam * (E : ℝ) * c₀ ^ 2 / 2) ^ t * klDiv pStar (moeRouter s₀)) ∧
      (∀ t, ∑ e : Fin E, (moeRouter (traj t) e - pStar e) ^ 2 ≤
        2 * (1 - η * lam * (E : ℝ) * c₀ ^ 2 / 2) ^ t * klDiv pStar (moeRouter s₀))

theorem moe_coupled_subcritical_collapse {E : ℕ} (hE : 2 ≤ E) {η lam R Δ : ℝ}
    (hη0 : 0 < η) (hlam : 0 ≤ lam)
    (r s₀ : Fin E → ℝ) (e₀ : Fin E)
    (hr : ∀ i j, r i - r j ≤ R)
    (hΔ : ∀ e : Fin E, e ≠ e₀ → Δ ≤ r e₀ - r e)
    (hsub : lam * (E : ℝ) < Δ)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 4)
    (hbasin : (lam * (E : ℝ) + R) * (1 - moeRouter s₀ e₀) ≤ Δ - lam * (E : ℝ)) :
    let traj : ℕ → Fin E → ℝ := fun t => (moeRouterStep η lam r)^[t] s₀
    let a : ℕ → ℝ := fun t => -Real.log (moeRouter (traj t) e₀)
    let c := (η / 2) * (Δ - lam * (E : ℝ)) * (moeRouter s₀ e₀) ^ 3
    0 < c ∧
    (∀ t, moeRouter s₀ e₀ ≤ moeRouter (traj t) e₀) ∧
    (∀ t, a t ≤ a 0 / (1 + c * a 0 * (t : ℝ))) ∧
    Tendsto (fun t => moeRouter (traj t) e₀) atTop (nhds 1) ∧
    Tendsto (fun t => moeAuxLoss (moeRouter (traj t)) (moeRouter (traj t))) atTop (nhds (E : ℝ))

theorem hasDerivAt_moeJointLoss_w_and_s {E d : ℕ} (hE : 0 < E) (lam lamW : ℝ)
    (y : Fin E → Fin d → ℝ) (s : Fin E → ℝ) (w : Fin E → Fin d → ℝ)
    (e : Fin E) (i : Fin d) :
    let p := moeRouter s
    let r : Fin E → ℝ := fun k => -(1 / 2 : ℝ) * ∑ j : Fin d, (w k j - y k j) ^ 2
    let rBar := ∑ k : Fin E, p k * r k
    let pBar := ∑ k : Fin E, p k * p k
    HasDerivAt
      (fun t : ℝ => moeJointLoss lam lamW y s
        (Function.update w e (Function.update (w e) i (w e i + t))))
      (p e * (w e i - y e i) + lamW * w e i) 0 ∧
    HasDerivAt
      (fun t : ℝ => moeJointLoss lam lamW y (Function.update s e (s e + t)) w)
      (-(p e * (r e - rBar)) + lam * (E : ℝ) * p e * (p e - pBar)) 0

theorem moe_joint_no_aux_collapse_and_extinction {E d : ℕ} (hE : 2 ≤ E)
    {ηs ηw lamW M : ℝ}
    (hηs : 0 < ηs) (hηw : 0 < ηw) (hlamW0 : 0 < lamW) (hlamW1 : lamW ≤ 1 / 6) (hM : 0 < M)
    (y : Fin E → Fin d → ℝ) (hy : ∀ e, ∑ i : Fin d, y e i ^ 2 = M)
    (s₀ : Fin E → ℝ) (e₀ : Fin E)
    (hsym : ∀ e₁ e₂, e₁ ≠ e₀ → e₂ ≠ e₀ → s₀ e₁ = s₀ e₂)
    (hp₀ : 1 - lamW / 2 ≤ moeRouter s₀ e₀)
    (hηw_step : ηw * (1 + lamW) ≤ 1)
    (hηs_step : ηs * (M / 2) ≤ 1 / 4) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw 0 lamW y)^[t] (s₀, fun _ _ => 0)
    let p : ℕ → Fin E → ℝ := fun t => moeRouter (traj t).1
    (∀ t, p t e₀ ≤ p (t + 1) e₀) ∧
    (∃ T₀ : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ k : ℕ, -Real.log (p (T₀ + k) e₀) ≤
        (-Real.log (p T₀ e₀)) / (1 + c * (-Real.log (p T₀ e₀)) * (k : ℝ))) ∧
    Tendsto (fun t => p t e₀) atTop (nhds 1) ∧
    Tendsto (fun t => moeAuxLoss (p t) (p t)) atTop (nhds (E : ℝ)) ∧
    Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e₀ i - (1 + lamW)⁻¹ * y e₀ i) ^ 2) atTop (nhds 0) ∧
    (∀ e ≠ e₀, Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e i) ^ 2) atTop (nhds 0))

theorem moe_joint_aux_noncollapse {E d : ℕ} (hE : 0 < E)
    {ηs ηw lam lamW B : ℝ}
    (hηs : 0 < ηs) (hηw : 0 < ηw) (hlam : 0 < lam) (hlamW : 0 ≤ lamW) (hB : 0 < B)
    (y : Fin E → Fin d → ℝ) (hy : ∀ e, ∑ i : Fin d, y e i ^ 2 ≤ B ^ 2)
    (s₀ : Fin E → ℝ)
    (hkl₀ : klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (moeRouter s₀) ≤ 1 / (2 * (E : ℝ)))
    (hlam_bd : 200 * (E : ℝ) * (B ^ 2 / 2) ^ 2 ≤ lam ^ 2)
    (hηw_step : ηw * (1 + lamW) ≤ 1)
    (hηs_lam : ηs * lam * (E : ℝ) ≤ 1 / 16)
    (hηs_G : ηs * (lam * (E : ℝ) + B ^ 2 / 2) ≤ 1 / 2) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw lam lamW y)^[t] (s₀, fun _ _ => 0)
    let p : ℕ → Fin E → ℝ := fun t => moeRouter (traj t).1
    let c₀ := 1 / (5 * (E : ℝ))
    let α : ℕ → Fin E → ℝ :=
      Nat.rec (fun _ => 0) (fun t prev e => (1 - ηw * (p t e + lamW)) * prev e + ηw * p t e)
    (∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤ B ^ 2) ∧
    (∀ t, klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (p t) ≤ 1 / (2 * (E : ℝ))) ∧
    (∀ t e, c₀ ≤ p t e) ∧
    (∀ t e, (c₀ / (c₀ + lamW)) * (1 - (1 - ηw * (c₀ + lamW)) ^ t) ≤ α t e)

theorem moe_joint_aux_zero_wd_convergence {E d : ℕ} (hE : 0 < E)
    {ηs ηw lam B : ℝ}
    (hηs : 0 < ηs) (hηw : 0 < ηw) (hlam : 0 < lam) (hB : 0 < B)
    (y : Fin E → Fin d → ℝ) (s₀ : Fin E → ℝ) (w₀ : Fin E → Fin d → ℝ)
    (hw₀ : ∀ e, ∑ i : Fin d, (w₀ e i - y e i) ^ 2 ≤ B ^ 2)
    (hkl₀ : klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (moeRouter s₀) ≤ 1 / (2 * (E : ℝ)))
    (hlam_bd : 200 * (E : ℝ) * (B ^ 2 / 2) ^ 2 ≤ lam ^ 2)
    (hηw_step : ηw ≤ 1)
    (hηs_lam : ηs * lam * (E : ℝ) ≤ 1 / 16)
    (hηs_G : ηs * (lam * (E : ℝ) + B ^ 2 / 2) ≤ 1 / 2) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw lam 0 y)^[t] (s₀, w₀)
    let p : ℕ → Fin E → ℝ := fun t => moeRouter (traj t).1
    let c₀ := 1 / (5 * (E : ℝ))
    (∀ t e, c₀ ≤ p t e) ∧
    (∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤
      (1 - ηw * c₀) ^ (2 * t) * ∑ i : Fin d, (w₀ e i - y e i) ^ 2) ∧
    (∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧
      ∀ t, klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (p t) ≤ C * γ ^ t) ∧
    (∀ e, Tendsto (fun t => p t e) atTop (nhds (E : ℝ)⁻¹)) ∧
    Tendsto (fun t => moeAuxLoss (p t) (p t)) atTop (nhds 1)

theorem a40_coupled_moe_witness :
    let r : Fin 2 → ℝ := ![1, 0]
    let sSub : Fin 2 → ℝ := ![Real.log 4, 0]
    let yExt : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
    let sExt : Fin 2 → ℝ := ![Real.log 11, 0]
    let yAux : Fin 2 → Fin 1 → ℝ := fun _ _ => 1 / 4
    let sAux : Fin 2 → ℝ := ![Real.log 2, 0]
    (Tendsto (fun t => moeAuxLoss (moeRouter ((moeRouterStep (1 / 10) (1 / 4) r)^[t] sSub))
        (moeRouter ((moeRouterStep (1 / 10) (1 / 4) r)^[t] sSub))) atTop (nhds 2)) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t e, c₁ ≤ moeRouter ((moeRouterStep (1 / 12) 1 r)^[t] 0) e) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ t e, c₂ ≤ moeRouter ((moeRouterStep (1 / 20) 2 r)^[t] 0) e) ∧
    (Tendsto (fun t => ∑ i : Fin 1, (((moeJointStep (1 / 2) (1 / 2) 0 (1 / 6) yExt)^[t]
        (sExt, fun _ _ => 0)).2 1 i) ^ 2) atTop (nhds 0)) ∧
    (∀ t e, (1 / 10 : ℝ) ≤ moeRouter ((moeJointStep (1 / 32) (1 / 2) 1 (1 / 6) yAux)^[t]
        (sAux, fun _ _ => 0)).1 e) ∧
    (Tendsto (fun t => moeAuxLoss
        (moeRouter ((moeJointStep (1 / 32) (1 / 2) 1 0 yAux)^[t] (sAux, fun _ _ => 0)).1)
        (moeRouter ((moeJointStep (1 / 32) (1 / 2) 1 0 yAux)^[t] (sAux, fun _ _ => 0)).1))
      atTop (nhds 1))

```

### `M33` — M33 (`M-1` | `M01 × M30` | Unconditional Nonlinear `NTK` Convergence & `μP` Coupling Limit)
*File*: `TheoryLab/NNSubRiemannian/M33NonlinearNTKAndMuPLimit.lean` (1522 lines | 10 theorems, 13 lemmas, 10 defs)

**Definitions**: `vecNormSq`, `vecNorm`, `ntkPred`, `ntkRes`, `ntkGram`, `ntkStep`, `mupNLPred`, `mupNLFeatGram`, `mupNLStep`, `couplingDist`

```lean
theorem mvt_taylor1_remainder {σ σ' : ℝ → ℝ} {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hlip : ∀ a b, |σ' a - σ' b| ≤ L₂ * |a - b|) (z₁ z₂ : ℝ) :
    |σ z₂ - σ z₁ - σ' z₁ * (z₂ - z₁)| ≤ L₂ * (z₂ - z₁) ^ 2

theorem symm_contraction_norm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hSym : Aᵀ = A) {lamLo lamHi η : ℝ} (_hlo0 : 0 ≤ lamLo) (hη : 0 < η) (hηHi : η * lamHi ≤ 1)
    (hlo : ∀ v : Fin n → ℝ, lamLo * dotProduct v v ≤ dotProduct v (A.mulVec v))
    (hhi : ∀ v : Fin n → ℝ, dotProduct v (A.mulVec v) ≤ lamHi * dotProduct v v)
    (r : Fin n → ℝ) :
    vecNorm ((1 - η • A).mulVec r) ≤ (1 - η * lamLo) * vecNorm r

theorem hasDerivAt_ntkLoss_entry {N n d : ℕ} (a : Fin N → ℝ) {σ σ' : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt σ (σ' z) z) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W : Fin N → Fin d → ℝ) (j₀ : Fin N) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => (2 : ℝ)⁻¹ * vecNormSq (ntkRes a σ x y (Function.update W j₀ (Function.update (W j₀) k₀ t))))
      (∑ i : Fin n, ntkRes a σ x y W i *
        ((Real.sqrt N)⁻¹ * a j₀ * σ' (dotProduct (W j₀) (x i)) * x i k₀))
      (W j₀ k₀)

theorem ntkGram_psd_and_upper {N n d : ℕ} (hN : 0 < N) {σ' : ℝ → ℝ} {L₁ R : ℝ}
    (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R) (hσ' : ∀ z, |σ' z| ≤ L₁)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (W : Fin N → Fin d → ℝ) (v : Fin n → ℝ) :
    0 ≤ dotProduct v ((ntkGram σ' x W).mulVec v) ∧
    dotProduct v ((ntkGram σ' x W).mulVec v) ≤ (n : ℝ) * L₁ ^ 2 * R ^ 2 * dotProduct v v

theorem ntkGram_perturbation_bound {N n d : ℕ} (hN : 0 < N) {σ' : ℝ → ℝ} {L₁ L₂ R D : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ a b, |σ' a - σ' b| ≤ L₂ * |a - b|)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (W W₀ : Fin N → Fin d → ℝ) (hW : ∀ j, vecNorm (W j - W₀ j) ≤ D)
    (v : Fin n → ℝ) :
    |dotProduct v ((ntkGram σ' x W - ntkGram σ' x W₀).mulVec v)| ≤
      (2 * (n : ℝ) * L₁ * L₂ * R ^ 3 * D) * dotProduct v v

theorem ntkStep_weight_drift {N n d : ℕ} {η L₁ R : ℝ}
    (hη : 0 ≤ η) (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R)
    (a : Fin N → ℝ) (ha : ∀ j, (a j) ^ 2 = 1)
    {σ σ' : ℝ → ℝ} (hσ' : ∀ z, |σ' z| ≤ L₁)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (W : Fin N → Fin d → ℝ) (j : Fin N) :
    vecNorm (ntkStep η a σ σ' x y W j - W j) ≤
      (η * L₁ * R * Real.sqrt n / Real.sqrt N) * vecNorm (ntkRes a σ x y W)

theorem ntk_nonlinear_unconditional_global_exp_conv {N n d : ℕ} (hN : 0 < N) (hn : 0 < n)
    (a : Fin N → ℝ) (ha : ∀ j, (a j) ^ 2 = 1)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R lam₀ η : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hR : 0 ≤ R) (hlam₀ : 0 < lam₀) (hη : 0 < η)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (W₀ : Fin N → Fin d → ℝ)
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hK₀ : ∀ v : Fin n → ℝ, lam₀ * dotProduct v v ≤ dotProduct v ((ntkGram σ' x W₀).mulVec v))
    (hW1 : 2 * (n : ℝ) * L₁ * L₂ * R ^ 3 *
        (4 * L₁ * R * Real.sqrt n * vecNorm (ntkRes a σ x y W₀) / (lam₀ * Real.sqrt N)) ≤ lam₀ / 2)
    (hW2 : (η * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) *
        vecNorm (ntkRes a σ x y W₀) ≤ lam₀ / 4) :
    let W : ℕ → Fin N → Fin d → ℝ := fun t => (ntkStep η a σ σ' x y)^[t] W₀
    let r₀ := vecNorm (ntkRes a σ x y W₀)
    let ρ := 1 - η * lam₀ / 4
    let Dmax := 4 * L₁ * R * Real.sqrt n * r₀ / (lam₀ * Real.sqrt N)
    ∀ t : ℕ,
      vecNorm (ntkRes a σ x y (W t)) ≤ ρ ^ t * r₀ ∧
      (∀ j : Fin N, vecNorm (W t j - W₀ j) ≤ Dmax) ∧
      (∀ v : Fin n → ℝ, |dotProduct v ((ntkGram σ' x (W t) - ntkGram σ' x W₀).mulVec v)| ≤
        (lam₀ / 2) * dotProduct v v) ∧
      (∀ v : Fin n → ℝ, (lam₀ / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (W t)).mulVec v))

theorem mup_nonlinear_replication_invariance {N k n d : ℕ} (hN : 0 < N) (hk : 0 < k)
    (η : ℝ) (σ σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (st₀ : (Fin N → ℝ) × (Fin N → Fin d → ℝ)) :
    let replIdx : Fin (N * k) → Fin N := fun j => ⟨j.val / k, Nat.div_lt_of_lt_mul (by linarith [j.isLt])⟩
    let repl : (Fin N → ℝ) × (Fin N → Fin d → ℝ) →
        (Fin (N * k) → ℝ) × (Fin (N * k) → Fin d → ℝ)

theorem mup_nonlinear_w1_coupling_gronwall {N₁ N₂ n d T : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (π : Fin N₁ → Fin N₂ → ℝ)
    (hπ_nn : ∀ j l, 0 ≤ π j l)
    (hπ_l : ∀ j : Fin N₁, ∑ l : Fin N₂, π j l = (N₁ : ℝ)⁻¹)
    (hπ_r : ∀ l : Fin N₂, ∑ j : Fin N₁, π j l = (N₂ : ℝ)⁻¹)
    {η B_σ L₁ L₂ R Y A : ℝ}
    (hη : 0 ≤ η) (hB : 0 ≤ B_σ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hR : 0 ≤ R) (hY : 0 ≤ Y) (hA : 0 ≤ A)
    {σ σ' : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ_b : ∀ z, |σ z| ≤ B_σ) (hσ' : ∀ z, |σ' z| ≤ L₁)
    (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ Y)
    (st₁₀ : (Fin N₁ → ℝ) × (Fin N₁ → Fin d → ℝ))
    (st₂₀ : (Fin N₂ → ℝ) × (Fin N₂ → Fin d → ℝ))
    (hbd₁ : ∀ t < T, ∀ j : Fin N₁, |((mupNLStep η σ σ' x y)^[t] st₁₀).1 j| ≤ A)
    (hbd₂ : ∀ t < T, ∀ l : Fin N₂, |((mupNLStep η σ σ' x y)^[t] st₂₀).1 l| ≤ A) :
    let st₁ := fun t => (mupNLStep η σ σ' x y)^[t] st₁₀
    let st₂ := fun t => (mupNLStep η σ σ' x y)^[t] st₂₀
    let Kr := A * B_σ + Y
    let Mf := max B_σ (A * L₁ * R)
    let C := (n : ℝ) * ((B_σ + R * A * L₁) * Mf + max (R * Kr * L₁) (Kr * L₁ * R + R ^ 2 * Kr * A * L₂))
    ∀ t ≤ T,
      couplingDist π (st₁ t) (st₂ t) ≤ Real.exp (η * C * t) * couplingDist π st₁₀ st₂₀ ∧
      (t < T → ∀ i : Fin n,
        |mupNLPred σ (st₁ t) (x i) - mupNLPred σ (st₂ t) (x i)| ≤
          Mf * Real.exp (η * C * t) * couplingDist π st₁₀ st₂₀)

theorem m33_ntk_vs_mup_tanh_witness :
    (∀ (N : ℕ), 1024 ≤ N →
      let W₀ : Fin N → Fin 1 → ℝ := fun _ _ => 0
      let a : Fin N → ℝ := fun _ => 1
      let x : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
      let y : Fin 1 → ℝ := fun _ => 1
      let W : ℕ → Fin N → Fin 1 → ℝ :=
        fun t => (ntkStep (1 / 2) a Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2) x y)^[t] W₀
      ∀ t : ℕ,
        vecNorm (ntkRes a Real.tanh x y (W t)) ≤ (7 / 8 : ℝ) ^ t ∧
        (∀ j : Fin N, vecNorm (W t j - W₀ j) ≤ 4 / Real.sqrt N)) ∧
    (∀ (N : ℕ), 0 < N →
      let st₀ : (Fin N → ℝ) × (Fin N → Fin 1 → ℝ) := (fun _ => 1, fun _ _ => 0)
      let x : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
      let y : Fin 1 → ℝ := fun _ => 1
      let st₁ := mupNLStep (1 / 2) Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2) x y st₀
      (∀ j : Fin N, st₁.2 j 0 = 1 / 2) ∧
      mupNLFeatGram Real.tanh x st₀.2 0 0 = 0 ∧
      1 / 9 < mupNLFeatGram Real.tanh x st₁.2 0 0)

```

### `D39` — D39 (`D-4` | `D05 × D09 × M16` | High-Dimensional Isotropic Ridge & Ridgeless Double Descent)
*File*: `TheoryLab/NNSubRiemannian/D39HighDimDoubleDescent.lean` (974 lines | 24 theorems, 3 lemmas, 9 defs)

**Definitions**: `mpCompNeg`, `mpStieltjesNeg`, `mpDenom`, `empStieltjes`, `hdRidgeBias`, `hdRidgeVar`, `hdRidgeRisk`, `hdRidgeOptRisk`, `ridgelessRisk`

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

### `O41` — O41 (`O-1` | `O02 × O07 × E08`): — Coupled Multi-Step `Muon` Trajectories: Spectral Stationarity, `O(m) × O(n)` Equivariance, — `κ`-Free Rates, Period-2 Limit Cycles & `√r` Speedup
*File*: `TheoryLab/NNSubRiemannian/O41MuonMultiStepTrajectories.lean` (655 lines | 11 theorems, 1 lemmas, 1 defs)

**Definitions**: `realSign`

```lean
theorem spec_smooth_muon_descent_step {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {W G P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {η L_spec : ℝ} (hη : 0 ≤ η) (hpol : IsRectPolar G P S)
    (hsmooth : f (W - η • P) ≤ f W - η * frobInner G P + (L_spec / 2) * η ^ 2) :
    f (W - η • P) ≤ f W - η * Matrix.trace S + (L_spec / 2) * η ^ 2 ∧
    (∀ V : Matrix (Fin m) (Fin n) ℝ, SpecLe V 1 → frobInner G V ≤ Matrix.trace S) ∧
    (0 ≤ Matrix.trace S) ∧
    (0 ≤ η * Matrix.trace S)

theorem muon_nonconvex_stationarity_rate {T : ℕ} (hT : 0 < T)
    (fVal gNuc : ℕ → ℝ) {fStar η L_spec : ℝ}
    (hη : 0 < η) (hL : 0 < L_spec)
    (hf_lo : fStar ≤ fVal T)
    (hstep : ∀ t < T, fVal (t + 1) ≤ fVal t - η * gNuc t + (L_spec / 2) * η ^ 2) :
    (∑ t ∈ Finset.range T, gNuc t ≤ (fVal 0 - fStar) / η + (L_spec / 2) * η * (T : ℝ)) ∧
    (∃ t < T, gNuc t ≤ (fVal 0 - fStar) / (η * (T : ℝ)) + (L_spec / 2) * η) ∧
    (∀ Δ : ℝ, fVal 0 - fStar ≤ Δ → 0 < Δ →
      η = Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) →
      ∃ t < T, gNuc t ≤ Real.sqrt (2 * L_spec * Δ / (T : ℝ)))

theorem isRectPolar_orth_conj {m n : ℕ}
    {G P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (_hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hV1 : V * Vᵀ = 1) (hV2 : Vᵀ * V = 1)
    (hpol : IsRectPolar G P S) :
    IsRectPolar (U * G * Vᵀ) (U * P * Vᵀ) (V * S * Vᵀ) ∧
    Matrix.trace (V * S * Vᵀ) = Matrix.trace S

theorem muonIter_orth_equivariant {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hV1 : V * Vᵀ = 1) (hV2 : Vᵀ * V = 1)
    (η : ℕ → ℝ) (W P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hg_eq : ∀ X, g (U * X * Vᵀ) = U * g X * Vᵀ)
    (hstep : ∀ t, W (t + 1) = W t - η t • P t ∧ IsRectPolar (g (W t)) (P t) (S t)) :
    let Wt : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => U * W t * Vᵀ
    let Pt : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => U * P t * Vᵀ
    let St : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => V * S t * Vᵀ
    ∀ t : ℕ, Wt (t + 1) = Wt t - η t • Pt t ∧ IsRectPolar (g (Wt t)) (Pt t) (St t) ∧
      Matrix.trace (St t) = Matrix.trace (S t)

theorem muon_aniso_const_hit_and_exp_decay {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (a r₀ : Fin n → ℝ) (ha : ∀ i, 0 < a i) {B : ℝ} (hB : 0 ≤ B)
    (hr₀ : ∀ i, |r₀ i| ≤ B) :
    let A : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal a * Uᵀ
    let traj (η : ℕ → ℝ) (t : ℕ) (i : Fin n) : ℝ :=
      Nat.rec (r₀ i) (fun k x => x - η k * realSign x) t
    let R (η : ℕ → ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
      U * Matrix.diagonal (traj η t) * Uᵀ
    let P (η : ℕ → ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
      U * Matrix.diagonal (fun i => realSign (traj η t i)) * Uᵀ
    let S (η : ℕ → ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
      U * Matrix.diagonal (fun i => a i * |traj η t i|) * Uᵀ
    (∀ η t, R η (t + 1) = R η t - η t • P η t ∧ IsRectPolar (A * R η t) (P η t) (S η t)) ∧
    (∀ η : ℝ, 0 < η → ∀ T : ℕ, B ≤ (T : ℝ) * η → SpecLe (R (fun _ => η) T) η) ∧
    (∀ t : ℕ, SpecLe (R (fun k => B * ((1 / 2 : ℝ) ^ (k + 1))) t) (B * (1 / 2 : ℝ) ^ t))

theorem gd_aniso_stability_lower {κ η rMin : ℝ} (hκ : 2 ≤ κ) (_hη0 : 0 ≤ η)
    (hstab : |1 - η * κ| ≤ 1) (T : ℕ) :
    (1 - 2 / κ) ^ T * |rMin| ≤ |(1 - η) ^ T * rMin|

theorem muon_const_step_period2_cycle {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℝ} (hPP : Pᵀ * P = 1) {c η : ℝ}
    (hc0 : 0 < c) (hcη : c < η) :
    let R : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t =>
      if Even t then c • P else (-(η - c)) • P
    let dir : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t =>
      if Even t then P else -P
    let S : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t =>
      (if Even t then c else (η - c)) • (1 : Matrix (Fin n) (Fin n) ℝ)
    (∀ t : ℕ, R (t + 1) = R t - η • dir t ∧ IsRectPolar (R t) (dir t) (S t)) ∧
    (∀ t : ℕ, η / 2 ≤ max c (η - c) ∧
      (R (t + 2) = R t))

theorem muonW_finite_time_spec_envelope {m n : ℕ} {η lam R₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1) (_hR₀ : 0 ≤ R₀)
    (W P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hW₀ : SpecLe (W 0) R₀)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t - η • P t)
    (hP : ∀ t, SpecLe (P t) 1) :
    ∀ t : ℕ, SpecLe (W t) ((1 - η * lam) ^ t * R₀ + (1 - (1 - η * lam) ^ t) / lam)

theorem muon_vs_normFrob_rank_speedup {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℝ} {r : ℕ} (hr : 0 < r)
    (hP_frob : frobInner P P = (r : ℝ))
    (hP_norm1 : ∃ v : Fin n → ℝ, dotProduct v v = 1 ∧ dotProduct (P.mulVec v) (P.mulVec v) = 1)
    {B η ε : ℝ} (_hB : 0 < B) (hη : 0 < η) (hε0 : 0 ≤ ε) :
    let W_nf (t : ℕ) : Matrix (Fin m) (Fin n) ℝ := ((t : ℝ) * (η / frobNorm P)) • P
    frobNorm P = Real.sqrt (r : ℝ) ∧
    (∀ T : ℕ, SpecLe (W_nf T - B • P) ε → Real.sqrt (r : ℝ) * (B - ε) / η ≤ (T : ℝ))

theorem muon_spiked_tail_amplification {n : ℕ} (hn : 2 ≤ n) {ε η : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) :
    let g : Fin n → ℝ := fun i => if i.val = 0 then 1 else ε
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal g
    IsRectPolar G 1 G ∧
    (∀ i : Fin n, i.val ≠ 0 →
      (η • (1 : Matrix (Fin n) (Fin n) ℝ)) i i = η ∧
      (η • ((frobNorm G)⁻¹ • G)) i i ≤ η * ε ∧
      1 / ε ≤ (η • (1 : Matrix (Fin n) (Fin n) ℝ)) i i / (η • ((frobNorm G)⁻¹ • G)) i i)

theorem o41_muon_multistep_witness :
    let q : ℝ := (Real.sqrt 2)⁻¹
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![q, -q], ![q, q]]
    let a : Fin 2 → ℝ := ![100, 1]
    let r₀ : Fin 2 → ℝ := ![1, 1]
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i : Fin 2 => if i.val = 0 then 1 else 1 / 100)
    (∀ η : ℝ, 0 ≤ η → |1 - η * 100| ≤ 1 → (4 / 5 : ℝ) ≤ |(1 - η) ^ 10 * 1|) ∧
    (SpecLe (U * Matrix.diagonal
      (fun i => Nat.rec (r₀ i) (fun k x => x - (1 / 2 : ℝ) ^ (k + 1) * realSign x) 10) * Uᵀ)
      (1 / 1024 : ℝ)) ∧
    (∀ t : ℕ, max (1 / 3 : ℝ) (1 - 1 / 3) = 2 / 3 ∧
      (if Even (t + 2) then (1 / 3 : ℝ) else -(1 - 1 / 3)) =
      (if Even t then (1 / 3 : ℝ) else -(1 - 1 / 3))) ∧
    (∀ T : ℕ, SpecLe (((T : ℝ) * ((1 / 4 : ℝ) / frobNorm (1 : Matrix (Fin 4) (Fin 4) ℝ))) •
        (1 : Matrix (Fin 4) (Fin 4) ℝ) - (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) (1 / 4) →
      (6 : ℝ) ≤ (T : ℝ)) ∧
    ((100 : ℝ) ≤ ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 /
      ((1 : ℝ) • ((frobNorm G)⁻¹ • G)) 1 1)

```

### `A39` — A39 (`A-3` | `A06 × A36 × O40`): — Real `RMSNorm_ε` Pre-Norm vs. Post-Norm Gradient-Vanishing Dichotomy & Curse of Depth
*File*: `TheoryLab/NNSubRiemannian/A39PrePostRMSNormEpsDichotomy.lean` (1433 lines | 17 theorems, 6 lemmas, 10 defs)

**Definitions**: `rmsNormEpsDerivCLM`, `postNormEpsState`, `preNormEpsState`, `postNormEpsJac`, `postNormEpsFlow`, `preNormEpsFlow`, `preNormEpsJac`, `skew2`, `tanhVec2`, `tanhVec2Deriv`

```lean
theorem rmsNormEps_norm_sq_eq {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖rmsNormEps ε v‖ ^ 2 = ((d : ℝ) * ‖v‖ ^ 2) / (‖v‖ ^ 2 + (d : ℝ) * ε) ∧
    ‖rmsNormEps ε v‖ ^ 2 < (d : ℝ)

theorem hasFDerivAt_rmsNormEps {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (rmsNormEps (d := d) ε) (rmsNormEpsDerivCLM ε v) v

theorem rmsNormEpsDeriv_norm_le {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v h : EuclideanSpace ℝ (Fin d)) :
    ‖rmsNormEpsDeriv ε v h‖ ≤ (Real.sqrt (d : ℝ) / Real.sqrt (‖v‖ ^ 2 + (d : ℝ) * ε)) * ‖h‖

theorem rmsNormEpsDerivCLM_opNorm_le {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖rmsNormEpsDerivCLM ε v‖ ≤ Real.sqrt (d : ℝ) / Real.sqrt (‖v‖ ^ 2 + (d : ℝ) * ε)

theorem rmsNormEpsDeriv_radial_and_perp {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    let s := ‖v‖ ^ 2 + (d : ℝ) * ε
    let μPerp := Real.sqrt (d : ℝ) / Real.sqrt s
    let μRad := rmsNormEpsLeakage ε v * μPerp
    (rmsNormEpsDeriv ε v v = μRad • v) ∧
    (∀ h : EuclideanSpace ℝ (Fin d), inner ℝ v h = 0 → rmsNormEpsDeriv ε v h = μPerp • h) ∧
    (v ≠ 0 → 0 < μRad ∧ μRad < μPerp)

theorem postNormEps_forward_invariant {d : ℕ} {ε α b : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hx₀ : (1 - ε) * (d : ℝ) ≤ ‖x₀‖ ^ 2)
    (halign : ∀ ℓ, 0 ≤ inner ℝ (postNormEpsState ε α F x₀ ℓ)
      (F ℓ (postNormEpsState ε α F x₀ ℓ)))
    (hα : 0 ≤ α)
    (hnorm : ∀ ℓ, b ^ 2 * (d : ℝ) ≤ ‖F ℓ (postNormEpsState ε α F x₀ ℓ)‖ ^ 2) :
    ∀ ℓ : ℕ,
      (1 - ε) * (d : ℝ) ≤ ‖postNormEpsState ε α F x₀ ℓ‖ ^ 2 ∧
      (1 ≤ ℓ → ‖postNormEpsState ε α F x₀ ℓ‖ ^ 2 < (d : ℝ)) ∧
      (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
        ‖postNormEpsState ε α F x₀ ℓ + α • F ℓ (postNormEpsState ε α F x₀ ℓ)‖ ^ 2 +
          (d : ℝ) * ε

theorem postNormEps_zero_branch_exact {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : ‖x₀‖ ^ 2 = (d : ℝ)) :
    let F0 : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ => 0
    let u : ℕ → ℝ := fun ℓ => ‖postNormEpsState ε 1 F0 x₀ ℓ‖ ^ 2 / (d : ℝ)
    (∀ L : ℕ, 0 < u L ∧ (u L)⁻¹ = ∑ k ∈ Finset.range (L + 1), ε ^ k) ∧
    (ε < 1 → ∀ L : ℕ,
      u L = (1 - ε) / (1 - ε ^ (L + 1)) ∧
      ∏ k ∈ Finset.range L,
        (rmsNormEpsLeakage ε (postNormEpsState ε 1 F0 x₀ k) *
          (Real.sqrt (d : ℝ) / Real.sqrt (‖postNormEpsState ε 1 F0 x₀ k‖ ^ 2 + (d : ℝ) * ε))) ≤
        ε ^ L) ∧
    (ε = 1 → ∀ L : ℕ, u L = 1 / ((L : ℝ) + 1)) ∧
    (1 < ε → ∀ L : ℕ, u L ≤ (ε⁻¹) ^ L)

theorem hasFDerivAt_postNormEpsState {d : ℕ} {ε α : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hDF : ∀ k x, HasFDerivAt (F k) (DF k x) x) :
    ∀ (n ℓ : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (postNormEpsFlow ε α F ℓ n) (postNormEpsJac ε α F DF ℓ n x) x

theorem postNormEps_jacobian_exp_vanishing {d : ℕ} {ε α b L_F : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hα : 0 ≤ α) (hLF : 0 ≤ L_F)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    ∀ (n ℓ : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      (∀ k < n,
        (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
          ‖postNormEpsFlow ε α F ℓ k x + α • F (ℓ + k) (postNormEpsFlow ε α F ℓ k x)‖ ^ 2 +
            (d : ℝ) * ε) →
      (∀ k < n, ‖DF (ℓ + k) (postNormEpsFlow ε α F ℓ k x)‖ ≤ L_F) →
      let q := (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)
      ‖postNormEpsJac ε α F DF ℓ n x‖ ≤ q ^ n ∧
      ‖ContinuousLinearMap.adjoint (postNormEpsJac ε α F DF ℓ n x)‖ ≤ q ^ n

theorem postNormEps_param_grad_vanishing {d : ℕ} {ε α b L_F : ℝ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hLF : 0 ≤ L_F)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hDF : ∀ k x, HasFDerivAt (F k) (DF k x) x)
    (x₀ gL : EuclideanSpace ℝ (Fin d)) (ℓ L : ℕ) (hℓL : ℓ < L)
    (Bℓ : P → EuclideanSpace ℝ (Fin d)) (DBℓ : P →L[ℝ] EuclideanSpace ℝ (Fin d)) (θ₀ : P)
    (hB : HasFDerivAt Bℓ DBℓ θ₀)
    (hB_eq : Bℓ θ₀ = F ℓ (postNormEpsState ε α F x₀ ℓ))
    (hden : ∀ k, ℓ ≤ k → k < L →
      (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
        ‖postNormEpsState ε α F x₀ k + α • F k (postNormEpsState ε α F x₀ k)‖ ^ 2 + (d : ℝ) * ε)
    (hlip : ∀ k, ℓ < k → k < L → ‖DF k (postNormEpsState ε α F x₀ k)‖ ≤ L_F) :
    let xℓ := postNormEpsState ε α F x₀ ℓ
    let obj : P → ℝ := fun θ =>
      inner ℝ gL (postNormEpsFlow ε α F (ℓ + 1) (L - 1 - ℓ) (rmsNormEps ε (xℓ + α • Bℓ θ)))
    let gradCLM := (innerSL ℝ gL).comp
      ((postNormEpsJac ε α F DF (ℓ + 1) (L - 1 - ℓ) (postNormEpsState ε α F x₀ (ℓ + 1))).comp
        ((rmsNormEpsDerivCLM ε (xℓ + α • F ℓ xℓ)).comp (α • DBℓ)))
    let q := (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)
    HasFDerivAt obj gradCLM θ₀ ∧
    ‖gradCLM‖ ≤ q ^ (L - 1 - ℓ) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) * ‖DBℓ‖ * ‖gL‖

theorem preNormEps_forward_growth_and_damping {d : ℕ} {ε α b B : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hb : 0 ≤ b) (_hB : 0 ≤ B)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ((∀ k, ‖F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))‖ ≤ B * Real.sqrt (d : ℝ)) →
      ∀ ℓ : ℕ, ‖preNormEpsState ε α F x₀ ℓ‖ ≤ ‖x₀‖ + (ℓ : ℝ) * α * B * Real.sqrt (d : ℝ)) ∧
    ((∀ k, inner ℝ (preNormEpsState ε α F x₀ k)
        (F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))) = 0) →
      (∀ k, b * Real.sqrt (d : ℝ) ≤ ‖F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))‖ ∧
        ‖F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))‖ ≤ B * Real.sqrt (d : ℝ)) →
      ∀ ℓ : ℕ,
        ‖x₀‖ ^ 2 + (ℓ : ℝ) * α ^ 2 * b ^ 2 * (d : ℝ) ≤ ‖preNormEpsState ε α F x₀ ℓ‖ ^ 2 ∧
        ‖preNormEpsState ε α F x₀ ℓ‖ ^ 2 ≤ ‖x₀‖ ^ 2 + (ℓ : ℝ) * α ^ 2 * B ^ 2 * (d : ℝ) ∧
        ‖rmsNormEpsDerivCLM ε (preNormEpsState ε α F x₀ ℓ)‖ ≤
          1 / Real.sqrt (‖x₀‖ ^ 2 / (d : ℝ) + (ℓ : ℝ) * α ^ 2 * b ^ 2 + ε))

theorem hasFDerivAt_preNormEpsState {d : ℕ} {ε α : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hDF : ∀ k z, HasFDerivAt (F k) (DF k z) z) :
    ∀ (n ℓ : ℕ) (h : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (preNormEpsFlow ε α F ℓ n) (preNormEpsJac ε α F DF ℓ n h) h

theorem preNormEps_jacobian_two_sided_bounds {d : ℕ} {ε α : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hα : 0 ≤ α)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (γ : ℕ → ℝ) :
    ∀ (n ℓ : ℕ) (h : EuclideanSpace ℝ (Fin d)),
      (∀ k < n, 0 ≤ γ (ℓ + k) ∧ γ (ℓ + k) ≤ 1) →
      (∀ k < n,
        α * ‖DF (ℓ + k) (rmsNormEps ε (preNormEpsFlow ε α F ℓ k h))‖ *
          (Real.sqrt (d : ℝ) /
            Real.sqrt (‖preNormEpsFlow ε α F ℓ k h‖ ^ 2 + (d : ℝ) * ε)) ≤ γ (ℓ + k)) →
      let J := preNormEpsJac ε α F DF ℓ n h
      (∀ v : EuclideanSpace ℝ (Fin d),
        (∏ k ∈ Finset.range n, (1 - γ (ℓ + k))) * ‖v‖ ≤ ‖J v‖ ∧
        ‖J v‖ ≤ (∏ k ∈ Finset.range n, (1 + γ (ℓ + k))) * ‖v‖) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        (∏ k ∈ Finset.range n, (1 - γ (ℓ + k))) * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint J v‖ ∧
        ‖ContinuousLinearMap.adjoint J v‖ ≤ (∏ k ∈ Finset.range n, (1 + γ (ℓ + k))) * ‖v‖)

theorem preNormEps_inv_depth_uniform_conditioning {d L : ℕ} {ε c₀ L_F : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hc₀ : 0 < c₀) (hLF : 0 ≤ L_F)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hγ_lt : L_F / Real.sqrt (c₀ + ε) < 1)
    (hnorm_lo : ∀ k < L, c₀ * (d : ℝ) ≤ ‖preNormEpsState ε (1 / (L : ℝ)) F x₀ k‖ ^ 2)
    (hlip : ∀ k < L, ‖DF k (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ k))‖ ≤ L_F) :
    let γ := L_F / Real.sqrt (c₀ + ε)
    ∀ ℓ ≤ L,
      let J := preNormEpsJac ε (1 / (L : ℝ)) F DF ℓ (L - ℓ) (preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ)
      (∀ v : EuclideanSpace ℝ (Fin d), (1 - γ) * ‖v‖ ≤ ‖J v‖ ∧ ‖J v‖ ≤ Real.exp γ * ‖v‖) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        (1 - γ) * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint J v‖ ∧
        ‖ContinuousLinearMap.adjoint J v‖ ≤ Real.exp γ * ‖v‖)

theorem preNormEps_unscaled_skew_damping {ε : ℝ} (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (hx₀ : ‖x₀‖ ^ 2 = 2) :
    ∀ ℓ : ℕ,
      1 + (ℓ : ℝ) / (1 + ε) ≤ ‖preNormEpsState ε 1 (fun _ => skew2) x₀ ℓ‖ ^ 2 / 2 ∧
      ‖rmsNormEpsDerivCLM ε (preNormEpsState ε 1 (fun _ => skew2) x₀ ℓ)‖ ≤
        1 / Real.sqrt (1 + (ℓ : ℝ) / (1 + ε) + ε)

theorem tanhShift_post_vs_pre_dichotomy :
    let F : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ z => WithLp.toLp 2 ![1, 1] + (1 / 8 : ℝ) • tanhVec2 z
    let DF : ℕ → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))

theorem a39_pre_post_rmsnorm_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let F0 : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ => 0
    let Ftanh : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ z => WithLp.toLp 2 ![1, 1] + (1 / 8 : ℝ) • tanhVec2 z
    let DFtanh : ℕ → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))

```
