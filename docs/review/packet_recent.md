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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `07ed368`, committed `2027-01-02 08:04:11 +0000`)
- **Generated**: `2027-01-02 08:11 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 371 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `371` Lean files (`401,308` lines), **`2744`** public `theorem` declarations, **`2003`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=60 (Architecture) | `O`=68 (Optimizers) | `D`=61 (Dynamics & Generalization) | `M`=56 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `A60` — A60 (`A-5` | General `E`-Expert Upgrade of `A50`): — Optimal-Transport Dual Potential for Arbitrary Top-1 MoE Load Balancing, — Global All-`E` DeepSeek-V3 Proportional Bias-Balance
*File*: `TheoryLab/NNSubRiemannian/A60MultiExpertBiasBalMoE.lean` (1132 lines | 12 theorems, 7 lemmas, 14 defs)

**Definitions**: `vNormSq`, `IsTop1Route`, `empLoad`, `loadErr`, `otPotential`, `propBiasStep`, `signBiasStep`, `clusterAff`, `altTarget`, `misCount`, `misFrac`, `clusterTaskLoss`, `clusterExpertStep`, `clusterCanonRoute`

```lean
theorem otPotential_subgradient {N E : ℕ} [NeZero E]
    {s : Fin N → Fin E → ℝ} {b b' : Fin E → ℝ} {r : Fin N → Fin E}
    (hr : IsTop1Route s b r) :
    otPotential s b + ∑ e : Fin E, loadErr r e * (b' e - b e) ≤ otPotential s b'

theorem propBiasStep_sum_conserved {N E : ℕ} (hN : 0 < N) (hE : 0 < E)
    (γ : ℝ) (r : Fin N → Fin E) (b : Fin E → ℝ) :
    ∑ e : Fin E, propBiasStep γ r b e = ∑ e : Fin E, b e

theorem signBiasStep_collapse_drift {N E : ℕ} (hN : 0 < N) (hE : 2 ≤ E)
    (γ : ℝ) (e0 : Fin E) (b : Fin E → ℝ) :
    ∑ e : Fin E, signBiasStep γ (fun _ : Fin N => e0) b e =
      ∑ e : Fin E, b e + γ * ((E : ℝ) - 2)

theorem otPotential_prop_subgrad_rate {N E : ℕ} [NeZero E]
    (hN : 0 < N) {γ : ℝ} (hγ : 0 < γ)
    (s : Fin N → Fin E → ℝ) (b : ℕ → Fin E → ℝ) (r : ℕ → Fin N → Fin E)
    (hr : ∀ t, IsTop1Route s (b t) (r t))
    (hstep : ∀ t, b (t + 1) = propBiasStep γ (r t) (b t))
    (bStar : Fin E → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (otPotential s (b t) - otPotential s bStar) ≤
      (vNormSq (fun e => b 0 e - bStar e) + (T : ℝ) * γ ^ 2 * (1 - 1 / (E : ℝ))) / (2 * γ)

theorem cluster_loadErr_inner_ge {E : ℕ} (hE : 0 < E) {β : ℝ}
    {b : Fin E → ℝ} {r : Fin E → Fin E} (hr : IsTop1Route (clusterAff β) b r) :
    β * misFrac r ≤ ∑ e : Fin E, loadErr r e * b e

theorem cluster_balanced_iff_specialized {E : ℕ} (hE : 0 < E) {β : ℝ} (hβ : 0 < β)
    {b : Fin E → ℝ} {r : Fin E → Fin E} (hr : IsTop1Route (clusterAff β) b r) :
    (∀ e : Fin E, loadErr r e = 0) ↔ (∀ c : Fin E, r c = c)

theorem cluster_loadErr_normSq_le_misFrac {E : ℕ} (hE : 0 < E) (r : Fin E → Fin E) :
    vNormSq (loadErr r) ≤ misFrac r

theorem cluster_prop_moe_global_conv {E : ℕ} (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ0 : 0 < γ) (hγ_hi : γ < 2 * β)
    (hη0 : 0 < η) (hη_hi : η < 2 * (E : ℝ))
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (b₀ w₀ : Fin E → ℝ) :
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    let c₀ : ℝ := (1 / (E : ℝ)) * ∑ e : Fin E, b₀ e
    let Tmax : ℕ := Nat.floor ((E : ℝ) * vNormSq (fun e => b₀ e - c₀) / (γ * (2 * β - γ)))
    ∃ Tesc : ℕ, Tesc ≤ Tmax ∧
      (∀ t ≥ Tesc,
        (step^[t] (b₀, w₀)).1 = (step^[Tesc] (b₀, w₀)).1 ∧
        (∀ e : Fin E, loadErr (route (step^[t] (b₀, w₀)).1) e = 0) ∧
        (∀ c : Fin E, route (step^[t] (b₀, w₀)).1 c = c) ∧
        clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2 =
          (1 - η / (E : ℝ)) ^ (2 * (t - Tesc)) *
            clusterTaskLoss (route (step^[Tesc] (b₀, w₀)).1) (step^[Tesc] (b₀, w₀)).2) ∧
      Tendsto (fun t => clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2)
        atTop (𝓝 0) ∧
      (∀ e : Fin E, Tendsto (fun t => (step^[t] (b₀, w₀)).2 e) atTop (𝓝 (altTarget e)))

theorem cluster_single_expert_loss_floor {E : ℕ} (hE : 2 ≤ E)
    (eStar : Fin E) (w : Fin E → ℝ) :
    (4 / 9 : ℝ) ≤ clusterTaskLoss (fun _ => eStar) w ∧
    (Even E → (1 / 2 : ℝ) ≤ clusterTaskLoss (fun _ => eStar) w)

theorem cluster_prop_moe_cyclic_collapse {E : ℕ} (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ : (E : ℝ) * β < γ)
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (w₀ : Fin E → ℝ) :
    let b₀ : Fin E → ℝ := fun e => (γ / (E : ℝ)) * ((E : ℝ) - 1 - (e.val : ℝ))
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    (∀ t : ℕ,
      let et : Fin E := ⟨t % E, Nat.mod_lt t (by omega)⟩
      (∀ e : Fin E, (step^[t] (b₀, w₀)).1 e = b₀ ⟨(e.val + E - t % E) % E, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ c : Fin E, route (step^[t] (b₀, w₀)).1 c = et) ∧
      (4 / 9 : ℝ) ≤ clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2 ∧
      (Even E → (1 / 2 : ℝ) ≤ clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2)) ∧
    (step^[E] (b₀, w₀)).1 = b₀

theorem deepseek_sign_e3_two_cycle_counterexample (η : ℝ) (w₀ : Fin 3 → ℝ) :
    let bA : Fin 3 → ℝ := ![0, 3 / 2, 3 / 2]
    let bB : Fin 3 → ℝ := ![3 / 2, 0, 3 / 2]
    let r := clusterCanonRoute (E := 3) 1
    let step : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (3 / 2) (r b) b, clusterExpertStep η (r b) w)
    ∀ k : ℕ,
      (step^[2 * k] (bA, w₀)).1 = bA ∧
      (step^[2 * k + 1] (bA, w₀)).1 = bB ∧
      (1 / 3 : ℝ) ≤ clusterTaskLoss (r (step^[2 * k] (bA, w₀)).1) (step^[2 * k] (bA, w₀)).2 ∧
      (1 / 3 : ℝ) ≤ clusterTaskLoss (r (step^[2 * k + 1] (bA, w₀)).1) (step^[2 * k + 1] (bA, w₀)).2

theorem a60_multi_expert_bias_bal_witness :
    let r3 := clusterCanonRoute (E := 3) 1
    let r4 := clusterCanonRoute (E := 4) 1
    let bA : Fin 3 → ℝ := ![0, 3 / 2, 3 / 2]
    let stepProp3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep (3 / 2) (r3 b) b, clusterExpertStep (3 / 2) (r3 b) w)
    let stepSign3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (3 / 2) (r3 b) b, clusterExpertStep (3 / 2) (r3 b) w)
    let stepCol3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep 4 (r3 b) b, clusterExpertStep 1 (r3 b) w)
    let stepCol4 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep 5 (r4 b) b, clusterExpertStep 1 (r4 b) w)
    Tendsto (fun t => clusterTaskLoss (r3 (stepProp3^[t] (bA, 0)).1) (stepProp3^[t] (bA, 0)).2)
      atTop (𝓝 0) ∧
    (∀ k : ℕ, (1 / 3 : ℝ) ≤ clusterTaskLoss (r3 (stepSign3^[2 * k] (bA, 0)).1)
      (stepSign3^[2 * k] (bA, 0)).2) ∧
    (∀ t : ℕ, (4 / 9 : ℝ) ≤ clusterTaskLoss
      (r3 (stepCol3^[t] (fun e : Fin 3 => (4 / 3 : ℝ) * (2 - (e.val : ℝ)), 0)).1)
      (stepCol3^[t] (fun e : Fin 3 => (4 / 3 : ℝ) * (2 - (e.val : ℝ)), 0)).2) ∧
    (∀ t : ℕ, (1 / 2 : ℝ) ≤ clusterTaskLoss
      (r4 (stepCol4^[t] (fun e : Fin 4 => (5 / 4 : ℝ) * (3 - (e.val : ℝ)), 0)).1)
      (stepCol4^[t] (fun e : Fin 4 => (5 / 4 : ℝ) * (3 - (e.val : ℝ)), 0)).2) ∧
    (∀ (γ : ℝ) (b : Fin 4 → ℝ),
      ∑ e : Fin 4, signBiasStep γ (fun _ : Fin 4 => (0 : Fin 4)) b e =
        ∑ e : Fin 4, b e + 2 * γ)

```

### `O64` — O64 (`O-5` × `O-3` | `O61 × O62 × O63`): — Stochastic Kingma–Ba Bias-Corrected `AdamW`: Unconditional `β₁ = β₂` Box Invariance, — `expProd` Last-Iterate Variance–Bias Decomposition
*File*: `TheoryLab/NNSubRiemannian/O64StochasticBiasCorrectedAdamW.lean` (1476 lines | 6 theorems, 4 lemmas, 1 defs)

**Definitions**: `bcAdamWStochTraj`

```lean
theorem one_sub_bcGamma_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    1 - bcGamma β t ≤ (1 - β) + 1 / ((t : ℝ) + 1)

theorem bcAdamWStoch_equal_beta_box_invariant {d : ℕ} {Ω : Type*} {T : ℕ}
    {β η lam εa Gs R : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hεa : 0 < εa) (hGs : 0 ≤ Gs)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    {gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ} {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| ≤ R) (hR_gs : Gs / (lam * (Gs + εa)) ≤ R)
    (hg_bd : ∀ t w j, (∀ i, |w i| ≤ R) → ∀ i, |gSt t w j i| ≤ Gs)
    (ω : Fin T → Ω) :
    let tr := bcAdamWStochTraj β β η lam εa gSt w₀ ω
    ∀ t ≤ T, ∀ i,
      |(tr t).w i| ≤ R ∧
      |bcMHat β tr t i| ≤ Gs ∧
      0 ≤ bcVHat β tr t i ∧ bcVHat β tr t i ≤ Gs ^ 2

theorem bcAdamWStoch_last_iterate_rate {d T : ℕ} {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1)
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {ξ : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ}
    {β lam εa G Gs Lg μ ΦStar σ R η : ℝ} {w₀ : Fin d → ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hεa : 0 < εa)
    (hG : 0 ≤ G) (hGs : 0 ≤ Gs) (hLg : 0 ≤ Lg) (hμ : 0 < μ) (hσ : 0 ≤ σ)
    (hR_nn : 0 ≤ R) (hR_lt : R < 1 / lam)
    (hw₀ : ∀ i, |w₀ i| ≤ R) (hR_gs : Gs / (lam * (Gs + εa)) ≤ R)
    (hη_pos : 0 < η) (hη_lam : η * lam ≤ 1)
    (hΦ_ge : ∀ w, (∀ i, |w i| ≤ R) → ΦStar ≤ adamwObj L lam εa w)
    (hL_smooth : ∀ w w', (∀ i, |w i| ≤ R) → (∀ i, |w' i| ≤ R) →
      L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w))
    (hg_bound : ∀ w, (∀ i, |w i| ≤ R) → ∀ i, |g w i| ≤ G)
    (hg_lip : ∀ w w', (∀ i, |w i| ≤ R) → (∀ i, |w' i| ≤ R) →
      vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w))
    (hgs_bound : ∀ t w j, (∀ i, |w i| ≤ R) → ∀ i, |g w i + ξ t w j i| ≤ Gs)
    (hξ_mean : ∀ t w i, ∑ j : Ω, p j * ξ t w j i = 0)
    (hξ_var : ∀ t w, ∑ j : Ω, p j * vecNormSq (ξ t w j) ≤ σ ^ 2)
    (hPL : ∀ w, (∀ i, |w i| ≤ R) →
      2 * μ * (adamwObj L lam εa w - ΦStar) ≤ vecNormSq (adamwObjGrad g lam εa w)) :
    let LPhi := Lg + εa * lam / (1 - lam * R) ^ 2
    let Bpsi := εa * lam * R / (1 - lam * R)
    let Gmax := max G Bpsi
    let cpsi := εa / (Gmax + εa) ^ 2
    let cs := εa ^ 3 / (Gmax + εa) ^ 2
    let Kδ := 1 / cpsi + 1
    let rm := 4 * η * Kδ / εa ^ 2
    let rv := 4 * η * Kδ / εa ^ 4
    let Am := 2 * rm / (1 - β)
    let Av := 2 * rv / (1 - β)
    let Cq := (12 * Kδ / (εa ^ 2 * (1 - β) ^ 2) +
               96 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β) ^ 2)) * Lg ^ 2
    let ρ := max (1 - η * μ * cpsi / 2) (1 - (1 - β) / 2)
    let gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ := fun t w j => g w + ξ t w j
    let tr : (Fin T → Ω) → ℕ → AdamWState d := bcAdamWStochTraj β β η lam εa gSt w₀
    let errM : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcMHat β (tr ω) (n + 1) - g (tr ω n).w
    let errV : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcVHat β (tr ω) (n + 1) - vecSq (g (tr ω n).w)
    let qPrev : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 =>
        if h : n < T then bcAdamWExecDirAt β β lam εa n (tr ω n) (gSt n (tr ω n).w (ω ⟨n, h⟩))
        else 0
    let F : (Fin T → Ω) → ℕ → ℝ := fun ω t =>
      (adamwObj L lam εa (tr ω t).w - ΦStar) +
      Am * vecNormSq (errM ω t) + Av * vecNormSq (errV ω t) + 2 * Cq * η ^ 3 * vecNormSq (qPrev ω t)
    let Bnoise : ℕ → ℝ := fun s =>
      (Am + rm) * (1 - bcGamma β s) ^ 2 * σ ^ 2 +
      (Av + rv) * (2 * (1 - bcGamma β s) * σ ^ 4 +
        (1 - bcGamma β s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2)
    η * LPhi ≤ min 1 (cs / 4) →
    4 * Cq * η ^ 2 ≤ min (cs / 4) Kδ →
    η * μ * cpsi ≤ 2 →
    0 < ρ ∧ ρ < 1 ∧
    (∀ ω, ∀ t ≤ T, ∀ i, |(tr ω t).w i| ≤ R) ∧
    (∀ s < T, expProd p (fun ω => F ω (s + 1)) ≤ ρ * expProd p (fun ω => F ω s) + Bnoise s) ∧
    (∀ s ≤ T, expProd p (fun ω => F ω s) ≤
      ρ ^ s * (adamwObj L lam εa w₀ - ΦStar) +
      ∑ k ∈ Finset.range s, ρ ^ (s - 1 - k) * Bnoise k) ∧
    (∀ t₀ ≤ T, β ^ (t₀ + 1) ≤ 1 / 2 → η * μ * cpsi ≤ 1 - β →
      expProd p (fun ω => adamwObj L lam εa (tr ω T).w - ΦStar) ≤
        ρ ^ (T - t₀) * expProd p (fun ω => F ω t₀) +
        (96 * Kδ / (μ * cpsi * εa ^ 2)) * (1 - β) * σ ^ 2 +
        (96 * Kδ / (μ * cpsi * εa ^ 4)) * ((1 - β) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4))

theorem bcAdamWStoch_zero_beta_persistent_bias {η : ℝ} {T : ℕ}
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 1000) (hT : 5 / η ≤ (T : ℝ)) :
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let ξ : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ _ j _ => ![1, -3] j
    let gSt : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ w j i => w i + ξ 0 w j i
    let tr := bcAdamWStochTraj (T := T) 0 0 η 1 1 gSt 0
    expProd p (fun ω => (tr ω T).w 0) ≤ -(1 / 13 : ℝ) ∧
    (1 / 338 : ℝ) ≤ expProd p (fun ω => (1 / 2 : ℝ) * (tr ω T).w 0 ^ 2)

theorem bcAdamWStoch_symmetric_noise_fixed_point_shift :
    let Fdet : ℝ → ℝ := fun w => w + (w - 1) / (|w - 1| + 1)
    let Fsig : ℝ → ℝ := fun w => w + (w - 1) / (Real.sqrt ((w - 1) ^ 2 + 9) + 1)
    (∃ w0 ∈ Ioo (1 / 3 : ℝ) (1 / 2), Fdet w0 = 0) ∧
    (∃ ws ∈ Ioo (0 : ℝ) (1 / 4), Fsig ws = 0) ∧
    (∀ w0 ws : ℝ, w0 ∈ Ioo (1 / 3 : ℝ) (1 / 2) → ws ∈ Ioo (0 : ℝ) (1 / 4) →
      1 / 12 < w0 - ws)

theorem o64_stoch_bc_adamw_witness :
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let L : (Fin 1 → ℝ) → ℝ := fun w => (1 / 2 : ℝ) * w 0 ^ 2
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w i => w i
    let ξ : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ _ j _ => ![1, -3] j
    let gSt : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun t w j => g w + ξ t w j
    let trHalf := bcAdamWStochTraj (T := 100) (1 / 2) (1 / 2) (1 / 10000) 1 1 gSt 0
    let trZero := bcAdamWStochTraj (T := 5000) 0 0 (1 / 1000) 1 1 gSt 0
    (∀ ω, ∀ t ≤ 100, |(trHalf ω t).w 0| ≤ 4 / 5) ∧
    (expProd p (fun ω => (trZero ω 5000).w 0) ≤ -(1 / 13 : ℝ) ∧
      (1 / 338 : ℝ) ≤ expProd p (fun ω => L ((trZero ω 5000).w))) ∧
    (∃ w0 ∈ Ioo (1 / 3 : ℝ) (1 / 2), ∃ ws ∈ Ioo (0 : ℝ) (1 / 4),
      w0 + (w0 - 1) / (|w0 - 1| + 1) = 0 ∧
      ws + (ws - 1) / (Real.sqrt ((ws - 1) ^ 2 + 9) + 1) = 0 ∧
      1 / 12 < w0 - ws)

```

### `D59` — D59 (`D-1` | `D38 × D41 × D50 × D58`): — Exact All-`K` Closed-Form `K`-Staircase Hessian Eigensystem (`H(1) = Jᵀ J`), — `κ = Θ(K²)` Spectral Law, Sharp Refutation of `K`-Independen
*File*: `TheoryLab/NNSubRiemannian/D59StaircaseHessianSpectrumAndStepBound.lean` (1767 lines | 18 theorems, 11 lemmas, 8 defs)

**Definitions**: `stairJ`, `stairJInv`, `stairHess1`, `stairLap1`, `stairTheta`, `stairEigVec`, `stairEigVal`, `stairGNStep`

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

### `M52` — M52 (`M-5` | `M46 × M49 × M50 × M51 × O-2`): — Complete Global Convergence & Exact `p / r = √2` Off-Manifold Collapse Dichotomy — for Factored Induction Heads Across ALL `0 < η ≤ √
*File*: `TheoryLab/NNSubRiemannian/M52FactoredGlobalSqrt2DivPi.lean` (1466 lines | 7 theorems, 0 lemmas, 0 defs)

```lean
theorem factoredDup_sqrt2_div_pi_bounded {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) :
    let uv := fun t : ℕ => (factoredUVStep p r η)^[t] (toUV st₀)
    let ds := Real.log (p / r)
    let c0 := |st₀.1 ^ 2 - st₀.2 ^ 2|
    let M1 := max (Real.sqrt (4 * ds + c0) + 1) (2 * Real.sqrt (c0 + 1))
    let B := max (max |(toUV st₀).1| |(toUV st₀).2|) ((1 + Real.sqrt 2) * M1)
    ∀ t : ℕ, max |(uv t).1| |(uv t).2| ≤ B

theorem factoredDup_balanced_mono_lt {p r η d v : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (hd0 : 0 ≤ d) (hd_lt : d < Real.log (p / r)) (hv2 : v ^ 2 ≤ 1 / 25) :
    let g := selSigmoid d - p / (p + r)
    let d' := (1 - η * g) ^ 2 * d - η * g * v ^ 2
    d ≤ d' ∧ (0 < d ∨ v ≠ 0 → d < d') ∧ d' < Real.log (p / r)

theorem factoredDup_sqrt2_div_pi_pos_c_conv {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ)
    (hc_pos : 0 < ⨅ t : ℕ, |((factoredDupGDStep p r η)^[t] st₀).1 ^ 2 -
        ((factoredDupGDStep p r η)^[t] st₀).2 ^ 2|) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let π := p / (p + r)
    let cInf := ⨅ t : ℕ, |(st t).1 ^ 2 - (st t).2 ^ 2|
    ∃ stInf : ℝ × ℝ,
      stInf.1 * stInf.2 = Real.log (p / r) ∧
      |stInf.1 ^ 2 - stInf.2 ^ 2| = cInf ∧
      Tendsto st atTop (𝓝 stInf) ∧
      Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop (𝓝 (Real.log (p / r))) ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π))

theorem factoredDup_sqrt2_div_pi_global_dichotomy {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let π := p / (p + r)
    (∃ t₀ : ℕ, (toUV (st t₀)).1 = 0) ∧
      Tendsto st atTop (𝓝 (0, 0)) ∧
      binEntropy π < dupLogitCE p r 0 ∨
    (∀ t : ℕ, (toUV (st t)).1 ≠ 0) ∧
      ∃ stInf : ℝ × ℝ,
        stInf.1 * stInf.2 = Real.log (p / r) ∧
        Tendsto st atTop (𝓝 stInf) ∧
        Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop (𝓝 (Real.log (p / r))) ∧
        Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π))

theorem factoredDup_sqrt2_div_pi_p_ge_sqrt2_global_conv {p r η : ℝ}
    (hr : 0 < r) (hrp : Real.sqrt 2 * r ≤ p)
    (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) (hu₀ : st₀.1 + st₀.2 ≠ 0) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let π := p / (p + r)
    ∃ stInf : ℝ × ℝ,
      stInf.1 * stInf.2 = Real.log (p / r) ∧
      Tendsto st atTop (𝓝 stInf) ∧
      Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop (𝓝 (Real.log (p / r))) ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π))

theorem factoredDup_sqrt2_div_pi_off_manifold_collapse_counterexample {p r : ℝ}
    (hr : 0 < r) (hrp : r < p) (hplt : p < Real.sqrt 2 * r) :
    let π := p / (p + r)
    let η := Real.sqrt 2 / π
    ∃ st₀ : ℝ × ℝ,
      st₀.1 + st₀.2 ≠ 0 ∧
      st₀.1 - st₀.2 ≠ 0 ∧
      let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
      (toUV (st 1)).1 = 0 ∧
      Tendsto st atTop (𝓝 (0, 0)) ∧
      (∀ t : ℕ, 1 ≤ t → dupLogitCE p r 0 ≤ dupLogitCE p r ((st t).1 * (st t).2)) ∧
      binEntropy π < dupLogitCE p r 0

theorem m52_sqrt2_div_pi_global_and_collapse_witness :
    (∀ st₀ : ℝ × ℝ, st₀.1 + st₀.2 ≠ 0 →
      Tendsto (fun t : ℕ => ((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).1 *
        ((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).2) atTop (𝓝 (Real.log 3)) ∧
      Tendsto (fun t : ℕ => dupLogitCE 3 1
        (((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).1 *
          ((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).2)) atTop (𝓝 (binEntropy (3 / 4)))) ∧
    (∃ st₀ : ℝ × ℝ,
      st₀.1 + st₀.2 ≠ 0 ∧ st₀.1 - st₀.2 ≠ 0 ∧
      (toUV ((factoredDupGDStep 6 5 (11 * Real.sqrt 2 / 6))^[1] st₀)).1 = 0 ∧
      Tendsto (fun t : ℕ => (factoredDupGDStep 6 5 (11 * Real.sqrt 2 / 6))^[t] st₀) atTop (𝓝 (0, 0)) ∧
      binEntropy (6 / 11) < dupLogitCE 6 5 0)

```

### `A59` — A59 (`A-4` | `A48 × A53 × A56 × A58`): — True 2D `SwiGLU` `Θ(1 / s³)` Sub-`1` EoS Ceiling & Strictly Attracting — Both-Sub-`1` Period-2 Limit Cycle (`η = 3/10`)
*File*: `TheoryLab/NNSubRiemannian/A59SwiGLUSub1EoSCycleAndCeiling.lean` (1353 lines | 3 theorems, 4 lemmas, 4 defs)

**Definitions**: `expPoly9Lo`, `expPoly9Hi`, `toU`, `fromU`

```lean
theorem condSel_hessian_eos_two_sided_bound {s : ℝ} (hs : 2 ≤ s) :
    let cStar := Real.sqrt (condSelOptU s)
    let a := condSelHessCC cStar s
    let b := condSelHessCS cStar s
    let d := condSelHessSS cStar s
    let lmax := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
    0 < d ∧
    1 - 1 / s ^ 3 < (2 / lmax) * silu s ∧
    (2 / lmax) * silu s < 1 - 1 / (5 * s ^ 3)

theorem condSel_sub1_period2_eos_attractor :
    let T := condSelGDStep (3 / 10)
    let pc : ℝ × ℝ := (524222572 / 1000000000, 3435343679 / 1000000000)
    let Bu : Set (ℝ × ℝ) := Metric.closedBall (toU pc) (1 / 200000)
    let B₀ : Set (ℝ × ℝ) := fromU '' Bu
    ∃ pStar : ℝ × ℝ,
      pStar ∈ B₀ ∧
      T^[2] pStar = pStar ∧
      (∀ q ∈ B₀, T^[2] q = q → q = pStar) ∧
      let p₁ := T pStar
      pStar.1 < 11 / 20 ∧ 11 / 20 < p₁.1 ∧ pStar.2 < p₁.2 ∧
      (3 / 10 : ℝ) * silu pStar.2 < 1 ∧ (3 / 10 : ℝ) * silu p₁.2 < 1 ∧
      1 / 1000 < condSelLoss pStar.1 pStar.2 ∧ 1 / 1000 < condSelLoss p₁.1 p₁.2 ∧
      (∀ p ∈ B₀,
        (∀ k : ℕ, dist (toU (T^[2 * k] p)) (toU pStar) ≤ (99 / 100 : ℝ) ^ k * dist (toU p) (toU pStar)) ∧
        Tendsto (fun k => T^[2 * k] p) atTop (nhds pStar) ∧
        Tendsto (fun k => T^[2 * k + 1] p) atTop (nhds p₁))

theorem a59_swiglu_sub1_vs_super1_dichotomy_witness :
    (let c2 := Real.sqrt (condSelOptU 2)
     let lm2 := (condSelHessCC c2 2 + condSelHessSS c2 2 +
       Real.sqrt ((condSelHessCC c2 2 - condSelHessSS c2 2) ^ 2 + 4 * condSelHessCS c2 2 ^ 2)) / 2
     7 / 8 < (2 / lm2) * silu 2 ∧ (2 / lm2) * silu 2 < 39 / 40) ∧
    (let c4 := Real.sqrt (condSelOptU 4)
     let lm4 := (condSelHessCC c4 4 + condSelHessSS c4 4 +
       Real.sqrt ((condSelHessCC c4 4 - condSelHessSS c4 4) ^ 2 + 4 * condSelHessCS c4 4 ^ 2)) / 2
     63 / 64 < (2 / lm4) * silu 4 ∧ (2 / lm4) * silu 4 < 319 / 320) ∧
    (∃ pStar : ℝ × ℝ,
      (condSelGDStep (3 / 10))^[2] pStar = pStar ∧
      (3 / 10 : ℝ) * silu pStar.2 < 1 ∧
      (3 / 10 : ℝ) * silu (condSelGDStep (3 / 10) pStar).2 < 1 ∧
      1 / 1000 < condSelLoss pStar.1 pStar.2) ∧
    (∃ qStar : ℝ × ℝ,
      (condSelGDStep (3 / 5))^[2] qStar = qStar ∧
      1 < (3 / 5 : ℝ) * silu qStar.2 ∧
      1 < (3 / 5 : ℝ) * silu (condSelGDStep (3 / 5) qStar).2 ∧
      1 / 100 < condSelLoss qStar.1 qStar.2)

```

### `O63` — O63 (`O-5` × `O-3` | `O46 × O62`): — Last-Iterate Linear Convergence of Kingma–Ba Bias-Corrected Stateful `AdamW`: — `(ε_a λ)`-Strong Convexity of `Ψ_{λ,ε_a}`, Box-Local `μ`-PL & S
*File*: `TheoryLab/NNSubRiemannian/O63BiasCorrectedAdamWLastIterate.lean` (1281 lines | 6 theorems, 1 lemmas, 0 defs)

```lean
theorem adamwPsiDeriv_sub_linear_mono {lam εa x y : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) (hy : |y| < 1 / lam) (hxy : x ≤ y) :
    εa * lam * (y - x) ≤ adamwPsiDeriv lam εa y - adamwPsiDeriv lam εa x

theorem adamwPsi_strongly_convex_lower {lam εa x y : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) (hy : |y| < 1 / lam) :
    adamwPsi lam εa x + adamwPsiDeriv lam εa x * (y - x) + (εa * lam / 2) * (y - x) ^ 2 ≤
      adamwPsi lam εa y

theorem adamwObj_pl_and_qg_of_strongly_convex {d : ℕ}
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {lam εa μ : ℝ} {wStar : Fin d → ℝ}
    (hμ : 0 < μ)
    (hsc : ∀ w w', (∀ i, |w i| < 1 / lam) → (∀ i, |w' i| < 1 / lam) →
      adamwObj L lam εa w + vecDot (adamwObjGrad g lam εa w) (w' - w) +
        (μ / 2) * vecNormSq (w' - w) ≤ adamwObj L lam εa w')
    (hwStar : ∀ i, |wStar i| < 1 / lam)
    (hstat : adamwObjGrad g lam εa wStar = 0) :
    (∀ w, (∀ i, |w i| < 1 / lam) → adamwObj L lam εa wStar ≤ adamwObj L lam εa w) ∧
    (∀ w, (∀ i, |w i| < 1 / lam) →
      (μ / 2) * vecNormSq (w - wStar) ≤ adamwObj L lam εa w - adamwObj L lam εa wStar) ∧
    (∀ w, (∀ i, |w i| < 1 / lam) →
      2 * μ * (adamwObj L lam εa w - adamwObj L lam εa wStar) ≤
        vecNormSq (adamwObjGrad g lam εa w))

theorem bcAdamW_last_iterate_linear_conv {d : ℕ}
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {β₁ β₂ lam εa G Lg μ ΦStar η : ℝ} {w₀ : Fin d → ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hlam : 0 < lam) (hεa : 0 < εa) (hG : 0 ≤ G) (hLg : 0 ≤ Lg) (hμ : 0 < μ)
    (hL_nn : ∀ w, (∀ i, |w i| < 1 / lam) → 0 ≤ L w)
    (hΦ_ge : ∀ w, (∀ i, |w i| < 1 / lam) → ΦStar ≤ adamwObj L lam εa w)
    (hw₀ : ∀ i, |w₀ i| < 1 / lam)
    (hη_pos : 0 < η) :
    let Ecap := adamwObj L lam εa w₀ + 1
    let R := adamwBarrierRadius lam εa Ecap
    let R' := (R + 1 / lam) / 2
    let LPhi := Lg + εa * lam / (1 - lam * R') ^ 2
    let Bpsi := εa * lam * R / (1 - lam * R)
    let Gmax := max G Bpsi
    let cpsi := εa / (Gmax + εa) ^ 2
    let cs := εa ^ 3 / (Gmax + εa) ^ 2
    let Kδ := 1 / cpsi + 1
    let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
               48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
    let α := min ((1 - β₁) / 3) (min ((1 - β₂) / 3) 1)
    let ρ := max (1 - η * μ * cpsi / 2) (1 / (1 + α))
    (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
      L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w)) →
    (∀ w, (∀ i, |w i| ≤ R') → ∀ i, |g w i| ≤ G) →
    (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
      vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w)) →
    (∀ w, (∀ i, |w i| < R) →
      2 * μ * (adamwObj L lam εa w - ΦStar) ≤ vecNormSq (adamwObjGrad g lam εa w)) →
    η * (1 + G / εa) ≤ R' - R →
    η * LPhi ≤ min 1 (cs / 4) →
    4 * Cq * η ^ 2 ≤ min (cs / 4) Kδ →
    η * μ * cpsi ≤ 2 →
    let tr := bcAdamWTraj β₁ β₂ η lam εa g w₀
    let Am := 6 * η * Kδ / (εa ^ 2 * (1 - β₁))
    let Av := 6 * η * Kδ / (εa ^ 4 * (1 - β₂))
    0 < ρ ∧ ρ < 1 ∧
    (∀ t i, |(tr t).w i| < R) ∧
    (∀ t, adamwObj L lam εa (tr t).w - ΦStar ≤ ρ ^ t * (adamwObj L lam εa w₀ - ΦStar)) ∧
    (∀ t, vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w) ≤
      (1 / ((1 + α) * Am)) * ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar)) ∧
    (∀ t, vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w)) ≤
      (1 / ((1 + α) * Av)) * ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar)) ∧
    Tendsto (fun t => adamwObj L lam εa (tr t).w) atTop (𝓝 ΦStar)

theorem bcAdamW_non_pl_saddle_counterexample {β₁ β₂ η : ℝ} :
    let L : (Fin 1 → ℝ) → ℝ := fun w => 1 + Real.cos (w 0)
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => -Real.sin (w 0)
    let tr := bcAdamWTraj β₁ β₂ η (1 / 10) 1 g 0
    (∀ w, 0 ≤ L w) ∧
    (∀ t, (tr t).w = 0 ∧ adamwObj L (1 / 10) 1 (tr t).w = 2) ∧
    adamwObj L (1 / 10) 1 (fun _ => (2 : ℝ)) < 3 / 2

theorem o63_last_iterate_linear_witness :
    (let L : (Fin 2 → ℝ) → ℝ := fun w =>
        (1 / 2 : ℝ) * ((2 * w 0 + w 1 - 3) ^ 2 + (w 0 + w 1 - 1) ^ 2)
      let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w =>
        ![5 * w 0 + 3 * w 1 - 7, 3 * w 0 + 2 * w 1 - 4]
      ∃ (wStar : Fin 2 → ℝ) (η ρ : ℝ),
        (∀ i, |wStar i| < 2) ∧ adamwObjGrad g (1 / 2) 1 wStar = 0 ∧
        0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
        let tr := bcAdamWTraj (1 / 2) (3 / 4) η (1 / 2) 1 g 0
        (∀ t i, |(tr t).w i| < 2) ∧
        (∀ t, vecNormSq ((tr t).w - wStar) ≤
          4 * ρ ^ t * (adamwObj L (1 / 2) 1 0 - adamwObj L (1 / 2) 1 wStar)) ∧
        Tendsto (fun t => (tr t).w) atTop (𝓝 wStar)) ∧
    (let L : (Fin 1 → ℝ) → ℝ := fun w => 1 + (1 / 2 : ℝ) * w 0 ^ 2 + (1 / 2 : ℝ) * Real.sin (2 * w 0)
      let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => w 0 + Real.cos (2 * w 0)
      (deriv (fun z => z + Real.cos (2 * z)) (Real.pi / 4) = -1) ∧
      ∃ (wStar : Fin 1 → ℝ) (η ρ : ℝ),
        (∀ i, |wStar i| < 1) ∧ adamwObjGrad g 1 2 wStar = 0 ∧
        0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
        let tr := bcAdamWTraj (1 / 2) (3 / 4) η 1 2 g 0
        (∀ t, vecNormSq ((tr t).w - wStar) ≤
          2 * ρ ^ t * (adamwObj L 1 2 0 - adamwObj L 1 2 wStar)) ∧
        Tendsto (fun t => (tr t).w) atTop (𝓝 wStar)) ∧
    (∀ t, (bcAdamWTraj (1 / 2) (3 / 4) (1 / 10) (1 / 10) 1
        (fun w (_ : Fin 1) => -Real.sin (w 0)) 0 t).w = 0 ∧
      adamwObj (fun w : Fin 1 → ℝ => 1 + Real.cos (w 0)) (1 / 10) 1 (fun _ => (2 : ℝ)) < 3 / 2)

```
