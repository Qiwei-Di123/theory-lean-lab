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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `88d7797`, committed `2027-01-02 10:29:35 +0000`)
- **Generated**: `2027-01-02 10:35 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 375 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `375` Lean files (`406,875` lines), **`2792`** public `theorem` declarations, **`2030`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=61 (Architecture) | `O`=69 (Optimizers) | `D`=62 (Dynamics & Generalization) | `M`=57 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `A61` — A61 (`A-5` | General Top-`k` & Sign-Update Upgrade of `A60`): — Sharp `0 < γ < β` Global Convergence of Sign-Update Top-1 MoE, — General Top-`k` (`1 ≤ k < E`) Optimal-Transport Dua
*File*: `TheoryLab/NNSubRiemannian/A61TopKOTAndSignMoEPhaseTransition.lean` (1706 lines | 12 theorems, 10 lemmas, 10 defs)

**Definitions**: `maxVec`, `minVec`, `reachVals`, `signRank`, `IsTopKRoute`, `topKEmpLoad`, `topKLoadErr`, `topKPotential`, `topKPropBiasStep`, `topKSignBiasStep`

```lean
theorem cluster_sign_moe_global_conv {E : ℕ} [NeZero E] (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ0 : 0 < γ) (hγ_lt : γ < β)
    (hη0 : 0 < η) (hη_hi : η < 2 * (E : ℝ))
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (b₀ w₀ : Fin E → ℝ) :
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    let Tmax : ℕ := E * E * (Nat.floor ((maxVec b₀ - minVec b₀) / γ) + 1)
    ∃ Tesc : ℕ, Tesc ≤ Tmax ∧
      (∀ t : ℕ, ∀ e : Fin E, minVec b₀ ≤ (step^[t] (b₀, w₀)).1 e ∧
        (step^[t] (b₀, w₀)).1 e ≤ maxVec b₀) ∧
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

theorem cluster_sign_moe_two_cycle_all_E {E : ℕ} (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ : β < γ)
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (w₀ : Fin E → ℝ) :
    let bA : Fin E → ℝ := fun e => if e.val = 0 then 0 else if e.val = 1 then γ else γ - β / 2
    let bB : Fin E → ℝ := fun e => if e.val = 1 then 0 else if e.val = 0 then γ else γ - β / 2
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    ∀ k : ℕ,
      (step^[2 * k] (bA, w₀)).1 = bA ∧
      (step^[2 * k + 1] (bA, w₀)).1 = bB ∧
      (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k] (bA, w₀)).1) (step^[2 * k] (bA, w₀)).2 ∧
      (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k + 1] (bA, w₀)).1) (step^[2 * k + 1] (bA, w₀)).2

theorem cluster_sign_moe_boundary_tie_two_cycle {E : ℕ} [NeZero E] (hE : 2 ≤ E)
    {β η : ℝ} (hβ : 0 < β) (w₀ : Fin E → ℝ) :
    let bA : Fin E → ℝ := fun e => if e.val = 0 then 0 else if e.val = 1 then β else β / 2
    let bB : Fin E → ℝ := fun e => if e.val = 1 then 0 else if e.val = 0 then β else β / 2
    ∃ route : (Fin E → ℝ) → Fin E → Fin E,
      (∀ b, IsTop1Route (clusterAff β) b (route b)) ∧
      let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
        fun ⟨b, w⟩ => (signBiasStep β (route b) b, clusterExpertStep η (route b) w)
      ∀ k : ℕ,
        (step^[2 * k] (bA, w₀)).1 = bA ∧
        (step^[2 * k + 1] (bA, w₀)).1 = bB ∧
        (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k] (bA, w₀)).1) (step^[2 * k] (bA, w₀)).2 ∧
        (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k + 1] (bA, w₀)).1) (step^[2 * k + 1] (bA, w₀)).2

theorem topKLoadErr_normSq_le {N E k : ℕ} (hN : 0 < N) (hE : 0 < E)
    {r : Fin N → Finset (Fin E)} (hcard : ∀ i : Fin N, (r i).card = k) :
    vNormSq (topKLoadErr k r) ≤ (k : ℝ) * (1 - (k : ℝ) / (E : ℝ))

theorem topKPotential_subgradient {N E k : ℕ} (hk : k ≤ E)
    {s : Fin N → Fin E → ℝ} {b b' : Fin E → ℝ} {r : Fin N → Finset (Fin E)}
    (hr : IsTopKRoute k s b r) :
    topKPotential k hk s b + ∑ e : Fin E, topKLoadErr k r e * (b' e - b e) ≤
      topKPotential k hk s b'

theorem topKPotential_prop_subgrad_rate {N E k : ℕ} (hN : 0 < N) (hE : 0 < E) (hk : k ≤ E)
    {γ : ℝ} (hγ : 0 < γ)
    (s : Fin N → Fin E → ℝ) (b : ℕ → Fin E → ℝ) (r : ℕ → Fin N → Finset (Fin E))
    (hr : ∀ t, IsTopKRoute k s (b t) (r t))
    (hstep : ∀ t, b (t + 1) = topKPropBiasStep k γ (r t) (b t))
    (bStar : Fin E → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (topKPotential k hk s (b t) - topKPotential k hk s bStar) ≤
      (vNormSq (fun e => b 0 e - bStar e) +
        (T : ℝ) * γ ^ 2 * ((k : ℝ) * (1 - (k : ℝ) / (E : ℝ)))) / (2 * γ)

theorem topK_complement_duality {N E k : ℕ} (hN : 0 < N) (hE : 0 < E) (hk : k ≤ E)
    (s : Fin N → Fin E → ℝ) (b : Fin E → ℝ) (r : Fin N → Finset (Fin E)) :
    (IsTopKRoute k s b r ↔
      IsTopKRoute (E - k) (fun i e => -s i e) (fun e => -b e) (fun i => (r i)ᶜ)) ∧
    (∀ e : Fin E, topKLoadErr (E - k) (fun i => (r i)ᶜ) e = -topKLoadErr k r e) ∧
    (topKPotential (E - k) (Nat.sub_le E k) (fun i e => -s i e) (fun e => -b e) =
      topKPotential k hk s b - (1 / (N : ℝ)) * ∑ i : Fin N, ∑ e : Fin E, s i e)

theorem cluster_topk_k1_unique_balanced {E : ℕ} {β : ℝ}
    {b : Fin E → ℝ} (hspan : ∀ e₁ e₂ : Fin E, b e₁ - b e₂ < β)
    {r : Fin E → Finset (Fin E)} (hr : IsTopKRoute 1 (clusterAff β) b r) :
    (∀ c : Fin E, r c = {c}) ∧ (∀ e : Fin E, topKLoadErr 1 r e = 0)

theorem cluster_topk_injective_imbalance_exact {E k : ℕ}
    (hk2 : 2 ≤ k) (hkE : k < E) {β : ℝ}
    {b : Fin E → ℝ} (hinj : Function.Injective b)
    (hspan : ∀ e₁ e₂ : Fin E, b e₁ - b e₂ < β)
    {r : Fin E → Finset (Fin E)} (hr : IsTopKRoute k (clusterAff β) b r) :
    vNormSq (topKLoadErr k r) =
      (((k - 1 : ℕ) : ℝ) * ((E - k : ℕ) : ℝ) * ((E - 1 : ℕ) : ℝ)) / (E : ℝ) ^ 2 ∧
    0 < vNormSq (topKLoadErr k r)

theorem cluster_topk_injective_no_fixed_point {E k : ℕ}
    (hk2 : 2 ≤ k) (hkE : k < E) {β γ : ℝ} (hγ : γ ≠ 0)
    {b : Fin E → ℝ} (hinj : Function.Injective b)
    (hspan : ∀ e₁ e₂ : Fin E, b e₁ - b e₂ < β)
    {r : Fin E → Finset (Fin E)} (hr : IsTopKRoute k (clusterAff β) b r) :
    topKPropBiasStep k γ r b ≠ b ∧ topKSignBiasStep k γ r b ≠ b

theorem cluster_topk_equal_bias_cyclic_balanced {E k : ℕ} (hE : 0 < E) (hk1 : 1 ≤ k) (hkE : k ≤ E)
    {β : ℝ} (hβ : 0 ≤ β) (c₀ : ℝ) :
    let r : Fin E → Finset (Fin E) := fun c =>
      (Finset.range k).image fun j : ℕ => ⟨(c.val + j) % E, Nat.mod_lt _ hE⟩
    IsTopKRoute k (clusterAff β) (fun _ => c₀) r ∧
    (∀ e : Fin E, topKLoadErr k r e = 0)

theorem a61_topk_ot_and_sign_phase_transition_witness :
    let r3 := clusterCanonRoute (E := 3) 1
    let r4 := clusterCanonRoute (E := 4) 1
    let bA3 : Fin 3 → ℝ := ![0, 3 / 2, 3 / 2]
    let stepConv3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (1 / 2) (r3 b) b, clusterExpertStep (3 / 2) (r3 b) w)
    let bA4 : Fin 4 → ℝ := fun e => if e.val = 0 then 0 else if e.val = 1 then 5 / 4 else 3 / 4
    let stepCyc4 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (5 / 4) (r4 b) b, clusterExpertStep 1 (r4 b) w)
    Tendsto (fun t => clusterTaskLoss (r3 (stepConv3^[t] (bA3, 0)).1) (stepConv3^[t] (bA3, 0)).2)
      atTop (𝓝 0) ∧
    (∃ route : (Fin 3 → ℝ) → Fin 3 → Fin 3,
      (∀ b, IsTop1Route (clusterAff 1) b (route b)) ∧
      let stepB : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
        fun ⟨b, w⟩ => (signBiasStep 1 (route b) b, clusterExpertStep 1 (route b) w)
      ∀ k : ℕ, (1 / 3 : ℝ) ≤ clusterTaskLoss
        (route (stepB^[2 * k] (fun e => if e.val = 0 then 0 else if e.val = 1 then 1 else 1 / 2, 0)).1)
        (stepB^[2 * k] (fun e => if e.val = 0 then 0 else if e.val = 1 then 1 else 1 / 2, 0)).2) ∧
    (∀ k : ℕ, (1 / 4 : ℝ) ≤ clusterTaskLoss (r4 (stepCyc4^[2 * k] (bA4, 0)).1)
      (stepCyc4^[2 * k] (bA4, 0)).2) ∧
    (∀ r : Fin 4 → Finset (Fin 4),
      IsTopKRoute 2 (clusterAff 1) ![3 / 10, 2 / 10, 1 / 10, 0] r →
      vNormSq (topKLoadErr 2 r) = 3 / 8) ∧
    (∃ rEq : Fin 4 → Finset (Fin 4),
      IsTopKRoute 2 (clusterAff 1) (fun _ => (0 : ℝ)) rEq ∧
      ∀ e : Fin 4, topKLoadErr 2 rEq e = 0)

```

### `O65` — O65 (`O-5` × `O-3` | `O62 × O63 × O64`): — Unequal-`(β₁, β₂)` Stochastic Kingma–Ba Bias-Corrected `AdamW`: — Exact `β₁² ⋚ β₂` Step-Ratio Trichotomy, Sharp `M(κ, Gs, εa)` Box Invari
*File*: `TheoryLab/NNSubRiemannian/O65UnequalBetaStochBCAdamW.lean` (1538 lines | 8 theorems, 13 lemmas, 4 defs)

**Definitions**: `geomSum`, `bcRatioSup`, `emaM`, `emaV`

```lean
theorem ema_ratio_exact_cs {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (g : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (emaM β₁ g k / (1 - β₁ ^ k)) ^ 2 ≤
      (geomSum (β₁ ^ 2 / β₂) k / geomSum β₁ k) *
        (geomSum β₂ k / geomSum β₁ k) *
        (emaV β₂ g k / (1 - β₂ ^ k))

theorem bcAdamWStoch_beta_sq_lt_ratio_bound {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1)
    (hsq : β₁ ^ 2 < β₂)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (ω : Fin T → Ω) (t : ℕ) (ht : t ≤ T) (i : Fin d) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    0 ≤ bcVHat β₂ tr t i ∧ bcMHat β₁ tr t i ^ 2 ≤ bcRatioSup β₁ β₂ * bcVHat β₂ tr t i

theorem bcAdamW_ratio_eq_linear_div {β₁ β₂ : ℝ} (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1)
    (heq : β₂ = β₁ ^ 2) (t : ℕ) :
    let g : ℕ → ℝ := fun j => β₁ ^ j
    let mHat := emaM β₁ g (t + 1) / (1 - β₁ ^ (t + 1))
    let vHat := emaV β₂ g (t + 1) / (1 - β₂ ^ (t + 1))
    (∀ j, 0 < g j ∧ g j ≤ 1) ∧ 0 < vHat ∧
      ((1 - β₁) / (1 + β₁)) * ((t : ℝ) + 1) ≤ mHat ^ 2 / vHat

theorem bcAdamW_ratio_gt_exp_div {β₁ β₂ : ℝ} (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hgt : β₂ < β₁ ^ 2) (t : ℕ) :
    let g : ℕ → ℝ := fun j => if j = 0 then 1 else 0
    let mHat := emaM β₁ g (t + 1) / (1 - β₁ ^ (t + 1))
    let vHat := emaV β₂ g (t + 1) / (1 - β₂ ^ (t + 1))
    (∀ j, 0 ≤ g j ∧ g j ≤ 1) ∧ 0 < vHat ∧
      ((1 - β₁) ^ 2 / (1 - β₂)) * (β₁ ^ 2 / β₂) ^ t ≤ mHat ^ 2 / vHat

theorem bcAdamW_ratio_sub_sharp_impulse {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) :
    let r : ℕ → ℝ := fun t =>
      let g : ℕ → ℝ := fun j => if j = t then 1 else 0
      (emaM β₁ g (t + 1) / (1 - β₁ ^ (t + 1))) ^ 2 /
        (emaV β₂ g (t + 1) / (1 - β₂ ^ (t + 1)))
    (∀ t, r t = ((1 - β₁) ^ 2 / (1 - β₂)) * ((1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) ^ 2)) ∧
      Tendsto r atTop (𝓝 ((1 - β₁) ^ 2 / (1 - β₂)))

theorem bcAdamWStoch_unequal_beta_box_invariant {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa Gs R : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1) (hsq : β₁ ^ 2 < β₂)
    (hlam : 0 < lam) (hεa : 0 < εa) (hGs : 0 ≤ Gs)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    {gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ} {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| ≤ R)
    (hR_gs : Real.sqrt (bcRatioSup β₁ β₂) * Gs /
      (lam * (Gs + Real.sqrt (bcRatioSup β₁ β₂) * εa)) ≤ R)
    (hg_bd : ∀ t w j, (∀ i, |w i| ≤ R) → ∀ i, |gSt t w j i| ≤ Gs)
    (ω : Fin T → Ω) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    ∀ t ≤ T, ∀ i,
      |(tr t).w i| ≤ R ∧
      |bcMHat β₁ tr t i| ≤ Gs ∧
      0 ≤ bcVHat β₂ tr t i ∧ bcVHat β₂ tr t i ≤ Gs ^ 2

theorem bcAdamWStoch_unequal_beta_last_iterate_rate {d T : ℕ} {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1)
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {ξ : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ}
    {β₁ β₂ lam εa G Gs Lg μ ΦStar σ R η : ℝ} {w₀ : Fin d → ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1) (hsq : β₁ ^ 2 < β₂)
    (hlam : 0 < lam) (hεa : 0 < εa)
    (hG : 0 ≤ G) (hGs : 0 ≤ Gs) (hLg : 0 ≤ Lg) (hμ : 0 < μ)
    (hR_nn : 0 ≤ R) (hR_lt : R < 1 / lam)
    (hw₀ : ∀ i, |w₀ i| ≤ R)
    (hR_gs : Real.sqrt (bcRatioSup β₁ β₂) * Gs /
      (lam * (Gs + Real.sqrt (bcRatioSup β₁ β₂) * εa)) ≤ R)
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
    let Am := 2 * rm / (1 - β₁)
    let Av := 2 * rv / (1 - β₂)
    let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
               96 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
    let ρ := max (1 - η * μ * cpsi / 2) (max (1 - (1 - β₁) / 2) (1 - (1 - β₂) / 2))
    let gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ := fun t w j => g w + ξ t w j
    let tr : (Fin T → Ω) → ℕ → AdamWState d := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀
    let errM : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcMHat β₁ (tr ω) (n + 1) - g (tr ω n).w
    let errV : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcVHat β₂ (tr ω) (n + 1) - vecSq (g (tr ω n).w)
    let qPrev : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 =>
        if h : n < T then bcAdamWExecDirAt β₁ β₂ lam εa n (tr ω n) (gSt n (tr ω n).w (ω ⟨n, h⟩))
        else 0
    let F : (Fin T → Ω) → ℕ → ℝ := fun ω t =>
      (adamwObj L lam εa (tr ω t).w - ΦStar) +
      Am * vecNormSq (errM ω t) + Av * vecNormSq (errV ω t) + 2 * Cq * η ^ 3 * vecNormSq (qPrev ω t)
    let Bnoise : ℕ → ℝ := fun s =>
      (Am + rm) * (1 - bcGamma β₁ s) ^ 2 * σ ^ 2 +
      (Av + rv) * (2 * (1 - bcGamma β₂ s) * σ ^ 4 +
        (1 - bcGamma β₂ s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2)
    η * LPhi ≤ min 1 (cs / 4) →
    4 * Cq * η ^ 2 ≤ min (cs / 4) Kδ →
    η * μ * cpsi ≤ 2 →
    0 < ρ ∧ ρ < 1 ∧
    (∀ ω, ∀ t ≤ T, ∀ i, |(tr ω t).w i| ≤ R) ∧
    (∀ s < T, expProd p (fun ω => F ω (s + 1)) ≤ ρ * expProd p (fun ω => F ω s) + Bnoise s) ∧
    (∀ s ≤ T, expProd p (fun ω => F ω s) ≤
      ρ ^ s * (adamwObj L lam εa w₀ - ΦStar) +
      ∑ k ∈ Finset.range s, ρ ^ (s - 1 - k) * Bnoise k) ∧
    (∀ t₀ ≤ T, β₁ ^ (t₀ + 1) ≤ 1 / 2 → β₂ ^ (t₀ + 1) ≤ 1 / 2 →
      η * μ * cpsi ≤ min (1 - β₁) (1 - β₂) →
      expProd p (fun ω => adamwObj L lam εa (tr ω T).w - ΦStar) ≤
        ρ ^ (T - t₀) * expProd p (fun ω => F ω t₀) +
        (96 * Kδ / (μ * cpsi * εa ^ 2)) * (1 - β₁) * σ ^ 2 +
        (96 * Kδ / (μ * cpsi * εa ^ 4)) * ((1 - β₂) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4))

theorem o65_unequal_beta_stoch_bc_adamw_witness :
    let L : (Fin 1 → ℝ) → ℝ := fun w => (1 / 4 : ℝ) * (w 0) ^ 2
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => (1 / 2 : ℝ) * w 0
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let ξ : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ _ j _ => (![1 / 8, -3 / 8] : Fin 2 → ℝ) j
    let gSt : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun t w j => g w + ξ t w j
    let gDet : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ w _ => g w
    let β₁ : ℝ := 9 / 10
    let β₂ : ℝ := 999 / 1000
    let η : ℝ := 1 / 10 ^ 10
    (∀ ω : Fin 1000 → Fin 2, ∀ t ≤ 1000,
      |(bcAdamWStochTraj β₁ β₂ η 1 1 gSt 0 ω t).w 0| ≤ 11 / 12) ∧
    (expProd p (fun ω : Fin 1000 → Fin 2 =>
        adamwObj L 1 1 (bcAdamWStochTraj β₁ β₂ η 1 1 gDet (fun _ => 1 / 2) ω 1000).w) ≤
      (1 - η / 288) ^ 1000 * adamwObj L 1 1 (fun _ => 1 / 2)) ∧
    (∀ t : ℕ, ((1 : ℝ) / 19) * ((t : ℝ) + 1) ≤
      (emaM (9 / 10) (fun j => (9 / 10 : ℝ) ^ j) (t + 1) / (1 - (9 / 10 : ℝ) ^ (t + 1))) ^ 2 /
      (emaV (81 / 100) (fun j => (9 / 10 : ℝ) ^ j) (t + 1) / (1 - (81 / 100 : ℝ) ^ (t + 1)))) ∧
    (∀ t : ℕ, ((1 : ℝ) / 50) * ((81 : ℝ) / 50) ^ t ≤
      (emaM (9 / 10) (fun j => if j = 0 then (1 : ℝ) else 0) (t + 1) / (1 - (9 / 10 : ℝ) ^ (t + 1))) ^ 2 /
      (emaV (1 / 2) (fun j => if j = 0 then (1 : ℝ) else 0) (t + 1) / (1 - (1 / 2 : ℝ) ^ (t + 1)))) ∧
    Tendsto (fun t : ℕ =>
      let gs : ℕ → ℝ := fun j => if j = t then 1 else 0
      (emaM β₁ gs (t + 1) / (1 - β₁ ^ (t + 1))) ^ 2 /
        (emaV β₂ gs (t + 1) / (1 - β₂ ^ (t + 1)))) atTop (𝓝 10)

```

### `D60` — D60 (`D-2` | `D03 × D37 × C01`): — Multi-Layer Full-Matrix `(W_Q, W_K, W_V, W_M)` Coupled Softmax-Attention + Residual MLP: — Exact Backprop Gradients, All-Depth `C01` Matrix Conse
*File*: `TheoryLab/NNSubRiemannian/D60MultiLayerMatrixAttnMLPGD.lean` (1256 lines | 10 theorems, 2 lemmas, 15 defs)

**Definitions**: `qkAttnWeight`, `matBlock`, `matNet`, `IsBalancedSigns`, `matRepVec`, `matNetLoss`, `matPerturb`, `matLoss1`, `matRes1`, `gradWQ1`, `gradWK1`, `gradWM1`, `gradWV1`, `MatState`, `matGDStep1`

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

### `M53` — M53 (`M-2` | `M05 × M31 × M36 × D48`): — Exact AGOP Dispersion Decomposition, Degree-`p` `1 : p` Neuron Balance Conservation, — Width-`m` Quadratic-Net `M₁³ = 2 AGOP` Law, Dynamic 
*File*: `TheoryLab/NNSubRiemannian/M53DegreePNFAAndDispersion.lean` (1067 lines | 18 theorems, 2 lemmas, 8 defs)

**Definitions**: `nlMeanGrad`, `nlGradCov`, `powAct`, `degImb`, `oddDoubleFact`, `rank1Mat`, `powActPopAGOP`, `whitenedX2`

```lean
theorem nlAGOP_eq_mean_outer_add_cov {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    nlAGOP σ a W X =
      Matrix.of (fun k₁ k₂ => nlMeanGrad σ a W X k₁ * nlMeanGrad σ a W X k₂) +
      nlGradCov σ a W X

theorem nlGradCov_posSemidef {m d N : ℕ} (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (v : Fin d → ℝ) :
    0 ≤ ∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * nlGradCov σ a W X k₁ k₂ * v k₂

theorem nlGradCov_eq_zero_iff {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    nlGradCov σ a W X = 0 ↔
      ∀ (α : Fin N) (k : Fin d), nlInputGrad σ a W X α k = nlMeanGrad σ a W X k

theorem nlM1_sq_sub_agop_mean_cov_decomp {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    featGram W * featGram W - nlAGOP σ a W X =
      Wᵀ * nlImbalance a W * W +
      (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂) * W -
        Matrix.of (fun k₁ k₂ => nlMeanGrad σ a W X k₁ * nlMeanGrad σ a W X k₂)) -
      nlGradCov σ a W X

theorem powAct_hasDerivAt {p : ℕ} (hp : 1 ≤ p) (z : ℝ) :
    HasDerivAt (powAct p) (powAct (p - 1) z) z

theorem powAct_euler {p : ℕ} (hp : 1 ≤ p) (z : ℝ) :
    z * powAct (p - 1) z = (p : ℝ) * powAct p z

theorem powAct_neuron_balance_wd_hasDerivAt {m d N p : ℕ} (hp : 1 ≤ p)
    (lam : ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : Fin N → ℝ} {t : ℝ}
    (j : Fin m)
    (ha : HasDerivAt (fun s => a s j)
      ((∑ α : Fin N, u α * powAct p (nlPreAct (W t) X j α)) - lam * a t j) t)
    (hW : ∀ k : Fin d, HasDerivAt (fun s => W s j k)
      (nlHorizW (powAct p) (a t) (W t) X u j k - lam * W t j k) t) :
    HasDerivAt (fun s => degImb p (a s) (W s) j) (-2 * lam * degImb p (a t) (W t) j) t

theorem powAct_neuron_balance_exp_decay {m d N p : ℕ} (hp : 1 ≤ p)
    (lam : ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (j : Fin m)
    (ha : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => a s j)
      ((∑ α : Fin N, u t α * powAct p (nlPreAct (W t) X j α)) - lam * a t j) t)
    (hW : ∀ t ∈ Set.Icc 0 T, ∀ k : Fin d, HasDerivAt (fun s => W s j k)
      (nlHorizW (powAct p) (a t) (W t) X (u t) j k - lam * W t j k) t) :
    ∀ t ∈ Set.Icc 0 T,
      degImb p (a t) (W t) j = Real.exp (-2 * lam * t) * degImb p (a 0) (W 0) j

theorem quad_agop_exact_factorization {m d N : ℕ}
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    let sigX : Matrix (Fin d) (Fin d) ℝ := (N : ℝ)⁻¹ • (X * Xᵀ)
    nlAGOP (powAct 2) a W X =
      Wᵀ * (Matrix.diagonal a * (W * sigX * Wᵀ) * Matrix.diagonal a) * W

theorem quad_pos_unit_agop_eq_m1_sq {m d N : ℕ}
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1) :
    nlAGOP (powAct 2) (fun _ => 1) W X = featGram W * featGram W

theorem quad_signed_unit_agop_eq_ms_sq {m d N : ℕ}
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1) :
    let MS : Matrix (Fin d) (Fin d) ℝ := Wᵀ * Matrix.diagonal a * W
    nlAGOP (powAct 2) a W X = MS * MS

theorem quad_balanced_orth_agop_eq_half_m1_cube {m d N : ℕ}
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    (horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (W * Wᵀ) j₁ j₂ = 0)
    (hbal : ∀ j : Fin m, degImb 2 a W j = 0) :
    nlAGOP (powAct 2) a W X = (1 / 2 : ℝ) • (featGram W * featGram W * featGram W)

theorem quad_orth_dynamic_nfa_decay {m d N : ℕ}
    (lam : ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (ha : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin m, HasDerivAt (fun s => a s j)
      ((∑ α : Fin N, u t α * powAct 2 (nlPreAct (W t) X j α)) - lam * a t j) t)
    (hW : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin m, ∀ k : Fin d, HasDerivAt (fun s => W s j k)
      (nlHorizW (powAct 2) (a t) (W t) X (u t) j k - lam * W t j k) t)
    (horth : ∀ t ∈ Set.Icc 0 T, ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (W t * (W t)ᵀ) j₁ j₂ = 0)
    {C0 : ℝ} (hC0 : ∀ j : Fin m, |degImb 2 (a 0) (W 0) j| ≤ C0) :
    ∀ t ∈ Set.Icc 0 T,
      (2 : ℝ) • nlAGOP (powAct 2) (a t) (W t) X -
        featGram (W t) * featGram (W t) * featGram (W t) =
      (-Real.exp (-2 * lam * t)) •
        ((W t)ᵀ * Matrix.diagonal (fun j : Fin m =>
          degImb 2 (a 0) (W 0) j * ∑ k : Fin d, W t j k ^ 2) * W t) ∧
      frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (a t) (W t) X -
        featGram (W t) * featGram (W t) * featGram (W t)) ≤
      Real.exp (-2 * lam * t) * frobNorm (W t) ^ 4 * C0

theorem quad_orth_coercive_nfa_decay {m d N : ℕ}
    {lam E₀ : ℝ} (hlam : 0 < lam) (X : Matrix (Fin d) (Fin N) ℝ)
    (y : Fin N → ℝ) (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (hE : ∀ t ∈ Set.Icc 0 T, regMSE (powAct 2) lam X y (a t) (W t) ≤ E₀)
    (ha : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin m, HasDerivAt (fun s => a s j)
      ((∑ α : Fin N, (y α - nlEval (powAct 2) (a t) (W t) X α) *
          powAct 2 (nlPreAct (W t) X j α)) - lam * a t j) t)
    (hW : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin m, ∀ k : Fin d, HasDerivAt (fun s => W s j k)
      (nlHorizW (powAct 2) (a t) (W t) X
        (fun α => y α - nlEval (powAct 2) (a t) (W t) X α) j k - lam * W t j k) t)
    (horth : ∀ t ∈ Set.Icc 0 T, ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (W t * (W t)ᵀ) j₁ j₂ = 0)
    {C0 : ℝ} (hC0_nn : 0 ≤ C0) (hC0 : ∀ j : Fin m, |degImb 2 (a 0) (W 0) j| ≤ C0) :
    ∀ t ∈ Set.Icc 0 T,
      frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (a t) (W t) X -
        featGram (W t) * featGram (W t) * featGram (W t)) ≤
      Real.exp (-2 * lam * t) * (2 * E₀ / lam) ^ 2 * C0

theorem integral_stdGaussPdf1_mul_pow_even (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) * stdGaussPdf1 x = (oddDoubleFact k : ℝ)

theorem integral_stdGauss_dot_pow_even {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (w : Fin d → ℝ) :
    ∫ x : Fin d → ℝ, (dotVec w x) ^ (2 * k) ∂stdGaussMeasure d =
      (sqNormVec w) ^ k * (oddDoubleFact k : ℝ)

theorem powAct_popAGOP_eq_m1_pow_succ {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    (a : ℝ) (w : Fin d → ℝ) (hbal : sqNormVec w = (p : ℝ) * a ^ 2) :
    powActPopAGOP p a w =
      ((oddDoubleFact (p - 1) : ℝ) / ((p : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2))) •
        ((rank1Mat w) ^ (p + 1))

theorem m53_degree_p_nfa_witness :
    (let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
     let a : Fin 2 → ℝ := ![1, -1]
     nlAGOP (powAct 2) a W whitenedX2 = ![![1, 1], ![1, 2]] ∧
     featGram W * featGram W = ![![5, 3], ![3, 2]] ∧
     nlAGOP (powAct 2) a W whitenedX2 ≠ featGram W * featGram W) ∧
    (let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![2, -2]]
     let a : Fin 2 → ℝ := ![1, 2]
     nlAGOP (powAct 2) a W whitenedX2 = (1 / 2 : ℝ) • (featGram W * featGram W * featGram W) ∧
     nlAGOP (powAct 2) a W whitenedX2 0 0 = 130 ∧
     (featGram W * featGram W) 0 0 = 34) ∧
    (let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![2, 2]]
     let a : Fin 2 → ℝ := ![1, 2]
     (∀ j : Fin 2, degImb 2 a W j = 0) ∧
     nlAGOP (powAct 2) a W whitenedX2 0 0 = 162 ∧
     ((1 / 2 : ℝ) • (featGram W * featGram W * featGram W)) 0 0 = 250 ∧
     (featGram W * featGram W) 0 0 = 50) ∧
    (let W : Matrix (Fin 2) (Fin 2) ℝ := 1
     let a : Fin 2 → ℝ := ![1, 1]
     0 < nlGradCov relu a W whitenedX2 0 0) ∧
    (let w : Fin 2 → ℝ := ![Real.sqrt 3, 0]
     powActPopAGOP 3 1 w = (1 / 4 : ℝ) • ((rank1Mat w) ^ 4) ∧
     powActPopAGOP 3 1 w 0 0 = 81 / 4 ∧
     ((rank1Mat w) ^ 2) 0 0 = 9)

```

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
