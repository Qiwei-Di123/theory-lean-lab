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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `5c129bd`, committed `2026-12-30 17:02:47 +0000`)
- **Generated**: `2026-12-30 17:07 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 285 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `285` Lean files (`278,740` lines), **`1955`** public `theorem` declarations, **`1219`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=42 (Architecture) | `O`=43 (Optimizers) | `D`=41 (Dynamics & Generalization) | `M`=35 (Macro Effective Theory) | Base=93

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `A42` — A42 (`A-5` | `A07 × A40`): Multi-Token Input-Dependent Soft-Mixture MoE — & Data-Dependent Selective-SSM (Mamba) Copy-With-Distractors Training Trajectories
*File*: `TheoryLab/NNSubRiemannian/A42MultiTokenMoEAndSelectiveSSM.lean` (1374 lines | 16 theorems, 7 lemmas, 15 defs)

**Definitions**: `mtMoeProb`, `mtMoePred`, `mtMoeAvgLoad`, `mtMoeTaskLoss`, `mtMoeBatchAuxLoss`, `switchX`, `switchY`, `moe2Step`, `ltiState`, `ltiCopyLoss`, `selSigmoid`, `selState`, `selCopyLoss`, `selCopyGrad`, `selStep`

```lean
theorem mtMoeBatchAuxLoss_bounds {N E d : ℕ} (hN : 0 < N) (hE : 0 < E)
    (R : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) :
    1 ≤ mtMoeBatchAuxLoss R x ∧ mtMoeBatchAuxLoss R x ≤ (E : ℝ)

theorem hasDerivAt_mtMoeTaskLoss_expert {N E d : ℕ}
    (R W : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => mtMoeTaskLoss R (Function.update W e₀ (Function.update (W e₀) k₀ t)) x y)
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ * x i k₀)
      (W e₀ k₀)

theorem hasDerivAt_mtMoeTaskLoss_router {N E d : ℕ} (hE : 0 < E)
    (R W : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => mtMoeTaskLoss (Function.update R e₀ (Function.update (R e₀) k₀ t)) W x y)
      ((N : ℝ)⁻¹ * ∑ i : Fin N,
        (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ *
          (dotProduct (W e₀) (x i) - mtMoePred R W x i) * x i k₀)
      (R e₀ k₀)

theorem hasDerivAt_mtMoeBatchAuxLoss_router {N E d : ℕ} (hE : 0 < E)
    (R : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => (2 : ℝ)⁻¹ *
        mtMoeBatchAuxLoss (Function.update R e₀ (Function.update (R e₀) k₀ t)) x)
      (((E : ℝ) / (N : ℝ)) * ∑ i : Fin N,
        mtMoeProb R x i e₀ *
          (mtMoeAvgLoad R x e₀ - ∑ a : Fin E, mtMoeAvgLoad R x a * mtMoeProb R x i a) * x i k₀)
      (R e₀ k₀)

theorem dense_linear_task_switch_lower (ws wc b : ℝ) :
    (2 * (4 : ℝ))⁻¹ * ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2 =
      (2 : ℝ)⁻¹ * (ws ^ 2 + wc ^ 2 + b ^ 2 + 1) ∧
    (2 : ℝ)⁻¹ ≤ (2 * (4 : ℝ))⁻¹ *
      ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2

theorem moe2_task_switch_exact (β w : ℝ) :
    let R : Fin 2 → Fin 2 → ℝ := ![![0, β], ![0, -β]]
    let W : Fin 2 → Fin 2 → ℝ := ![![w, 0], ![-w, 0]]
    (∀ e : Fin 2, mtMoeAvgLoad R switchX e = (1 / 2 : ℝ)) ∧
    mtMoeBatchAuxLoss R switchX = 1 ∧
    mtMoeTaskLoss R W switchX switchY = (2 : ℝ)⁻¹ * (Real.tanh β * w - 1) ^ 2

theorem moe2_zero_wd_global_exp_conv {η β₀ w₀ : ℝ}
    (hβ₀ : 0 < β₀) (hw₀ : 0 ≤ w₀) (hr₀ : Real.tanh β₀ * w₀ ≤ 1)
    (hη_pos : 0 < η) (hη_ub : η * ((Real.tanh β₀)⁻¹ + 1) ^ 2 ≤ 1) (t : ℕ) :
    let p := (moe2Step η 0)^[t] (β₀, w₀)
    let τ₀ := Real.tanh β₀
    β₀ ≤ p.1 ∧ w₀ ≤ p.2 ∧ 0 ≤ 1 - Real.tanh p.1 * p.2 ∧
    1 - Real.tanh p.1 * p.2 ≤ (1 - η * τ₀ ^ 2) ^ t * (1 - τ₀ * w₀) ∧
    (2 : ℝ)⁻¹ * (Real.tanh p.1 * p.2 - 1) ^ 2 ≤
      (1 - η * τ₀ ^ 2) ^ (2 * t) * ((2 : ℝ)⁻¹ * (τ₀ * w₀ - 1) ^ 2)

theorem moe2_with_wd_hard_routing_emergence {η lamW β₀ w₀ : ℝ}
    (hβ₀ : 1 ≤ β₀) (hlam0 : 0 < lamW) (hlam1 : lamW ≤ 1 / 4)
    (hw₀ : 1 / 2 ≤ w₀) (hr₀ : lamW / 4 ≤ 1 - Real.tanh β₀ * w₀)
    (hη_pos : 0 < η) (hη_ub : η ≤ lamW / 16) (t : ℕ) :
    let p := (moe2Step η lamW)^[t] (β₀, w₀)
    1 ≤ p.1 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 4 / 3 ∧
    lamW / 4 ≤ 1 - Real.tanh p.1 * p.2 ∧
    Real.exp (2 * β₀) + (η * lamW / 4) * (t : ℝ) ≤ Real.exp (2 * p.1) ∧
    1 - (Real.exp (2 * β₀) + (η * lamW / 4) * (t : ℝ))⁻¹ ≤ moeRouter ![p.1, -p.1] 0

theorem ltiCopyLoss_exact (T : ℕ) (a b : ℝ) :
    ltiCopyLoss T a b = (b * a ^ T - 1) ^ 2 + b ^ 2 * ∑ k : Fin T, a ^ (2 * k.val)

theorem lti_stable_copy_loss_lower (T : ℕ) (a b : ℝ) (ha : |a| ≤ 1) :
    (T : ℝ) / ((T : ℝ) + 1) ≤ ltiCopyLoss T a b

theorem lti_unstable_sensitivity_blowup (T : ℕ) {a b : ℝ} (hb : b * a ^ T = 1) (s : ℝ) :
    |ltiState (2 * T) a b s (fun _ => 0) - ltiState (2 * T) a b (-s) (fun _ => 0)| =
      2 * |a| ^ T * |s|

theorem selState_bibo_stable (T : ℕ) (α s : ℝ) (d : Fin T → ℝ)
    (hs : |s| ≤ 1) (hd : ∀ k : Fin T, |d k| ≤ 1) :
    |selState T α s d| ≤ 1

theorem selCopyLoss_exact (T : ℕ) (α : ℝ) :
    let p := selSigmoid α
    selCopyLoss T α = (1 - p ^ (T + 1)) ^ 2 + ((1 - p) / (1 + p)) * (1 - p ^ (2 * T))

theorem hasDerivAt_selCopyLoss (T : ℕ) (hT : 1 ≤ T) (α : ℝ) :
    HasDerivAt (selCopyLoss T) (selCopyGrad T α) α ∧ selCopyGrad T α < 0

theorem sel_ssm_gd_global_convergence (T : ℕ) (hT : 1 ≤ T) {η α₀ : ℝ}
    (hη : 0 < η) (hα₀ : 0 ≤ α₀) (t : ℕ) :
    let α := (selStep T η)^[t] α₀
    α₀ ≤ α ∧
    Real.exp (2 * α₀) + (η / 8) * (t : ℝ) ≤ Real.exp (2 * α) ∧
    1 - selSigmoid α ≤ (Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ)))⁻¹ ∧
    selCopyLoss T α ≤ (((T : ℝ) + 1) ^ 2 + 1) /
      Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ))

theorem a42_mtmoe_and_selssm_witness :
    (∀ ws wc b : ℝ, (2 : ℝ)⁻¹ ≤ (2 * (4 : ℝ))⁻¹ *
      ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2) ∧
    (∀ t : ℕ,
      let p := (moe2Step (1 / 16) 0)^[t] (1, 1 / 2)
      mtMoeBatchAuxLoss ![![0, p.1], ![0, -p.1]] switchX = 1 ∧
      (2 : ℝ)⁻¹ * (Real.tanh p.1 * p.2 - 1) ^ 2 ≤
        (1 - (9 / 256 : ℝ)) ^ (2 * t) * ((2 : ℝ)⁻¹ * (Real.tanh 1 * (1 / 2) - 1) ^ 2)) ∧
    (∀ t : ℕ,
      let p := (moe2Step (1 / 64) (1 / 4))^[t] (1, 1 / 2)
      1 - (Real.exp 2 + (t : ℝ) / 1024)⁻¹ ≤ moeRouter ![p.1, -p.1] 0) ∧
    (∀ a b : ℝ, |a| ≤ 1 → (10 / 11 : ℝ) ≤ ltiCopyLoss 10 a b) ∧
    (∀ t : ℕ,
      let α := (selStep 10 1)^[t] 0
      (∀ s d, |s| ≤ 1 → (∀ k : Fin 10, |d k| ≤ 1) → |selState 10 α s d| ≤ 1) ∧
      selCopyLoss 10 α ≤ (122 : ℝ) / Real.sqrt (1 + (t : ℝ) / 8)) ∧
    (∃ t : ℕ, selCopyLoss 10 ((selStep 10 1)^[t] 0) < (1 / 2 : ℝ))

```

### `M35` — M35 (`M-1` | `M33 × M34`): Random-Init `λ_min(K(0))` & Output Concentration, — Unconditional High-Probability Global NTK Convergence & `n > d` Non-Orthogonal `tanh` Positivity
*File*: `TheoryLab/NNSubRiemannian/M35RandomInitNTK.lean` (1573 lines | 15 theorems, 10 lemmas, 7 defs)

**Definitions**: `NeuronInit`, `initA`, `initW`, `rademacherW`, `ntkFeatPopGram`, `ntkPopGram`, `biasData3`

```lean
theorem ntkPopGram_psd_and_upper {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n d : ℕ}
    {σ' : ℝ → ℝ} {L₁ R : ℝ} (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ) (v : Fin n → ℝ) :
    0 ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v) ∧
    dotProduct v ((ntkPopGram σ' x wOf).mulVec v) ≤
      ((n : ℝ) * L₁ ^ 2 * R ^ 2) * dotProduct v v

theorem ntkPopGram_quad_ge_feature_mul_min_norm_sq {Ω : Type*} [Fintype Ω] {n d : ℕ}
    (σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (wOf : Ω → Fin d → ℝ)
    {lamH rMin : ℝ} (hlamH : 0 ≤ lamH) (hrMin : 0 ≤ rMin)
    (hH : ∀ u : Fin n → ℝ,
      lamH * dotProduct u u ≤ dotProduct u ((ntkFeatPopGram σ' x wOf).mulVec u))
    (hx : ∀ i : Fin n, rMin ≤ vecNorm (x i)) (v : Fin n → ℝ) :
    (lamH * rMin ^ 2) * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v)

theorem finite_hoeffding_abs_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Ω → ℝ) {M : ℝ} (hM : 0 < M) (hbound : ∀ ω, |g ω| ≤ M)
    (N : ℕ) (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ) :
    let μ := (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, g ω
    ((Finset.univ.filter (fun s : Fin N → Ω =>
        τ ≤ |(N : ℝ)⁻¹ * (∑ j : Fin N, g (s j)) - μ|)).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ N ≤
      2 * Real.exp (-((N : ℝ) * τ ^ 2) / (8 * M ^ 2))

theorem ntkGram_spectral_conc {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) {σ' : ℝ → ℝ} {L₁ R ε : ℝ}
    (hL₁ : 0 < L₁) (hR : 0 < R) (hε : 0 < ε)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ) :
    ((Finset.univ.filter (fun Widx : Fin N → Ω =>
        ∃ v : Fin n → ℝ,
          ε * dotProduct v v <
            |dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j)) -
              ntkPopGram σ' x wOf).mulVec v)|)).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ N ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-((N : ℝ) * ε ^ 2) / (8 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4))

theorem ntkGram_lambda_min_conc {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) {σ' : ℝ → ℝ} {L₁ R lamInf : ℝ}
    (hL₁ : 0 < L₁) (hR : 0 < R) (hlamInf : 0 < lamInf)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v)) :
    ((Finset.univ.filter (fun Widx : Fin N → Ω =>
        ¬ ∀ v : Fin n → ℝ,
          (lamInf / 2) * dotProduct v v ≤
            dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j))).mulVec v))).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ N ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4))

theorem ntkGram_lambda_min_conc_paired {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) {σ' : ℝ → ℝ} {L₁ R lamInf : ℝ}
    (hL₁ : 0 < L₁) (hR : 0 < R) (hlamInf : 0 < lamInf)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v)) :
    ((Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
        ¬ ∀ v : Fin n → ℝ,
          (lamInf / 2) * dotProduct v v ≤
            dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v))).card : ℝ) /
        (Fintype.card (NeuronInit Ω) : ℝ) ^ N ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4))

theorem ntkPred_init_conc_paired {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) {σ : ℝ → ℝ} {R Bσ t : ℝ}
    (_hR : 0 ≤ R) (hBσ : 0 < Bσ) (ht : 0 ≤ t)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ) (hw : ∀ ω, vecNorm (wOf ω) ≤ 1) :
    ((Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
        ∃ i : Fin n, t < |ntkPred (initA s) σ (initW wOf s) (x i)|)).card : ℝ) /
        (Fintype.card (NeuronInit Ω) : ℝ) ^ N ≤
      2 * (n : ℝ) * Real.exp (-(t ^ 2) / (8 * Bσ ^ 2))

theorem ntk_random_init_global_exp_conv_whp {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R Bσ lamInf η t δ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hR : 0 < R) (hBσ : 0 < Bσ)
    (hlamInf : 0 < lamInf) (hη : 0 < η) (ht : 0 ≤ t)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (wOf : Ω → Fin d → ℝ) (hw : ∀ ω, vecNorm (wOf ω) ≤ 1)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v))
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hprobK : 2 * (n : ℝ) ^ 2 *
        Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4)) ≤ δ / 2)
    (hprobF : 2 * (n : ℝ) * Real.exp (-(t ^ 2) / (8 * Bσ ^ 2)) ≤ δ / 2)
    (hW1 : 2 * (n : ℝ) * L₁ * L₂ * R ^ 3 *
        (4 * L₁ * R * Real.sqrt n * (vecNorm y + Real.sqrt n * t) /
          ((lamInf / 2) * Real.sqrt N)) ≤ (lamInf / 2) / 2) :
    let rBound := vecNorm y + Real.sqrt n * t
    let ρ := 1 - η * lamInf / 8
    let Dmax := 8 * L₁ * R * Real.sqrt n * rBound / (lamInf * Real.sqrt N)
    let Good := Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
      let W : ℕ → Fin N → Fin d → ℝ :=
        fun k => (ntkStep η (initA s) σ σ' x y)^[k] (initW wOf s)
      vecNorm (ntkRes (initA s) σ x y (initW wOf s)) ≤ rBound ∧
      (∀ v : Fin n → ℝ, (lamInf / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v)) ∧
      (∀ k : ℕ,
        vecNorm (ntkRes (initA s) σ x y (W k)) ≤ ρ ^ k * rBound ∧
        (∀ j : Fin N, vecNorm (W k j - initW wOf s j) ≤ Dmax) ∧
        (∀ v : Fin n → ℝ,
          |dotProduct v ((ntkGram σ' x (W k) - ntkGram σ' x (initW wOf s)).mulVec v)| ≤
            (lamInf / 4) * dotProduct v v) ∧
        (∀ v : Fin n → ℝ, (lamInf / 4) * dotProduct v v ≤
          dotProduct v ((ntkGram σ' x (W k)).mulVec v))))
    1 - δ ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N

theorem ntk_random_init_global_exp_conv_explicit_N {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R Bσ lamInf η δ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hR : 0 < R) (hBσ : 0 < Bσ)
    (hlamInf : 0 < lamInf) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (wOf : Ω → Fin d → ℝ) (hw : ∀ ω, vecNorm (wOf ω) ≤ 1)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v))
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hNK : (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4 / lamInf ^ 2) *
        Real.log (4 * (n : ℝ) ^ 2 / δ) ≤ (N : ℝ))
    (hNW : let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
        let rBound := vecNorm y + Real.sqrt n * t
        4096 * (n : ℝ) ^ 3 * L₁ ^ 4 * L₂ ^ 2 * R ^ 8 * rBound ^ 2 / lamInf ^ 4 ≤ (N : ℝ)) :
    let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
    let rBound := vecNorm y + Real.sqrt n * t
    let ρ := 1 - η * lamInf / 8
    let Dmax := 8 * L₁ * R * Real.sqrt n * rBound / (lamInf * Real.sqrt N)
    let Good := Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
      let W : ℕ → Fin N → Fin d → ℝ :=
        fun k => (ntkStep η (initA s) σ σ' x y)^[k] (initW wOf s)
      vecNorm (ntkRes (initA s) σ x y (initW wOf s)) ≤ rBound ∧
      (∀ v : Fin n → ℝ, (lamInf / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v)) ∧
      (∀ k : ℕ,
        vecNorm (ntkRes (initA s) σ x y (W k)) ≤ ρ ^ k * rBound ∧
        (∀ j : Fin N, vecNorm (W k j - initW wOf s j) ≤ Dmax) ∧
        (∀ v : Fin n → ℝ,
          |dotProduct v ((ntkGram σ' x (W k) - ntkGram σ' x (initW wOf s)).mulVec v)| ≤
            (lamInf / 4) * dotProduct v v) ∧
        (∀ v : Fin n → ℝ, (lamInf / 4) * dotProduct v v ≤
          dotProduct v ((ntkGram σ' x (W k)).mulVec v))))
    1 - δ ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N ∧ Good.Nonempty

theorem ntk_rademacher_init_global_exp_conv_explicit_N {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) (hd_pos : 0 < d)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R Bσ lamInf η δ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hR : 0 < R) (hBσ : 0 < Bσ)
    (hlamInf : 0 < lamInf) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x (rademacherW d)).mulVec v))
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hNK : (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4 / lamInf ^ 2) *
        Real.log (4 * (n : ℝ) ^ 2 / δ) ≤ (N : ℝ))
    (hNW : let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
        let rBound := vecNorm y + Real.sqrt n * t
        4096 * (n : ℝ) ^ 3 * L₁ ^ 4 * L₂ ^ 2 * R ^ 8 * rBound ^ 2 / lamInf ^ 4 ≤ (N : ℝ)) :
    let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
    let rBound := vecNorm y + Real.sqrt n * t
    let ρ := 1 - η * lamInf / 8
    let Dmax := 8 * L₁ * R * Real.sqrt n * rBound / (lamInf * Real.sqrt N)
    let Good := Finset.univ.filter (fun s : Fin N → NeuronInit (Fin d → Bool) =>
      let W : ℕ → Fin N → Fin d → ℝ :=
        fun k => (ntkStep η (initA s) σ σ' x y)^[k] (initW (rademacherW d) s)
      vecNorm (ntkRes (initA s) σ x y (initW (rademacherW d) s)) ≤ rBound ∧
      (∀ v : Fin n → ℝ, (lamInf / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (initW (rademacherW d) s)).mulVec v)) ∧
      (∀ k : ℕ,
        vecNorm (ntkRes (initA s) σ x y (W k)) ≤ ρ ^ k * rBound ∧
        (∀ j : Fin N, vecNorm (W k j - initW (rademacherW d) s j) ≤ Dmax) ∧
        (∀ v : Fin n → ℝ,
          |dotProduct v ((ntkGram σ' x (W k) - ntkGram σ' x (initW (rademacherW d) s)).mulVec v)| ≤
            (lamInf / 4) * dotProduct v v) ∧
        (∀ v : Fin n → ℝ, (lamInf / 4) * dotProduct v v ≤
          dotProduct v ((ntkGram σ' x (W k)).mulVec v))))
    1 - δ ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit (Fin d → Bool)) : ℝ) ^ N ∧
      Good.Nonempty

theorem ntkGram_orthogonal_det_lambda_min {N n d : ℕ} (hN : 0 < N)
    {σ' : ℝ → ℝ} {R rMin cMin : ℝ} (hrMin : 0 ≤ rMin) (hcMin : 0 ≤ cMin)
    (x : Fin n → Fin d → ℝ)
    (horth : ∀ i i' : Fin n, i ≠ i' → dotProduct (x i) (x i') = 0)
    (hnorm_lo : ∀ i : Fin n, rMin ≤ vecNorm (x i))
    (hnorm_hi : ∀ i : Fin n, vecNorm (x i) ≤ R)
    (hσ'_lo : ∀ z : ℝ, |z| ≤ R → cMin ≤ |σ' z|)
    (W : Fin N → Fin d → ℝ) (hW : ∀ j : Fin N, vecNorm (W j) ≤ 1)
    (v : Fin n → ℝ) :
    (cMin ^ 2 * rMin ^ 2) * dotProduct v v ≤ dotProduct v ((ntkGram σ' x W).mulVec v)

theorem ntkGram_antipodal_singular {N n d : ℕ}
    {σ' : ℝ → ℝ} (heven : ∀ z, σ' (-z) = σ' z)
    (x : Fin n → Fin d → ℝ) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (hant : x i₁ = -x i₀)
    (W : Fin N → Fin d → ℝ) :
    let v : Fin n → ℝ := Pi.single i₀ 1 + Pi.single i₁ 1
    dotProduct v v = 2 ∧ dotProduct v ((ntkGram σ' x W).mulVec v) = 0

theorem ntkPopGram_antipodal_singular {Ω : Type*} [Fintype Ω] {n d : ℕ}
    {σ' : ℝ → ℝ} (heven : ∀ z, σ' (-z) = σ' z)
    (x : Fin n → Fin d → ℝ) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (hant : x i₁ = -x i₀)
    (wOf : Ω → Fin d → ℝ) :
    let v : Fin n → ℝ := Pi.single i₀ 1 + Pi.single i₁ 1
    dotProduct v v = 2 ∧ dotProduct v ((ntkPopGram σ' x wOf).mulVec v) = 0

theorem tanh_ntkPopGram_n3_d2_pos (v : Fin 3 → ℝ) :
    (1 / 144 : ℝ) * dotProduct v v ≤
      dotProduct v ((ntkPopGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (rademacherW 2)).mulVec v)

theorem m35_random_init_ntk_witness :
    (∀ v : Fin 3 → ℝ,
      (1 / 144 : ℝ) * dotProduct v v ≤
        dotProduct v ((ntkPopGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (rademacherW 2)).mulVec v)) ∧
    (∀ (N : ℕ), 0 < N →
      let y : Fin 3 → ℝ := ![1, -1, 1]
      let t := Real.sqrt (8 * Real.log 120)
      let rBound := vecNorm y + Real.sqrt 3 * t
      let Dmax := 8 * Real.sqrt 2 * Real.sqrt 3 * rBound / ((1 / 144 : ℝ) * Real.sqrt N)
      ((32 * 9 * 1 * 4 / ((1 / 144 : ℝ) ^ 2)) * Real.log 360 ≤ (N : ℝ)) →
      (4096 * 27 * 1 * 4 * 16 * rBound ^ 2 / ((1 / 144 : ℝ) ^ 4) ≤ (N : ℝ)) →
      let Good := Finset.univ.filter (fun s : Fin N → NeuronInit (Fin 2 → Bool) =>
        let W : ℕ → Fin N → Fin 2 → ℝ :=
          fun k => (ntkStep (1 / 6) (initA s) Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2)
            biasData3 y)^[k] (initW (rademacherW 2) s)
        vecNorm (ntkRes (initA s) Real.tanh biasData3 y (initW (rademacherW 2) s)) ≤ rBound ∧
        (∀ v : Fin 3 → ℝ, (1 / 288 : ℝ) * dotProduct v v ≤
          dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3
            (initW (rademacherW 2) s)).mulVec v)) ∧
        (∀ k : ℕ,
          vecNorm (ntkRes (initA s) Real.tanh biasData3 y (W k)) ≤
            (1 - (1 / 6912 : ℝ)) ^ k * rBound ∧
          (∀ j : Fin N, vecNorm (W k j - initW (rademacherW 2) s j) ≤ Dmax) ∧
          (∀ v : Fin 3 → ℝ, (1 / 576 : ℝ) * dotProduct v v ≤
            dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (W k)).mulVec v))))
      (9 / 10 : ℝ) ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit (Fin 2 → Bool)) : ℝ) ^ N ∧
        Good.Nonempty) ∧
    (∀ (N : ℕ), 0 < N → ∀ (W : Fin N → Fin 2 → ℝ), (∀ j, vecNorm (W j) ≤ 1) →
      let xOrth : Fin 2 → Fin 2 → ℝ := ![![(1 : ℝ), 0], ![0, 1]]
      ∀ v : Fin 2 → ℝ, (1 / 16 : ℝ) * dotProduct v v ≤
        dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) xOrth W).mulVec v)) ∧
    (∀ (N : ℕ) (W : Fin N → Fin 2 → ℝ),
      let xAnt : Fin 2 → Fin 2 → ℝ := ![![(-1 : ℝ), 1], ![1, -1]]
      let v : Fin 2 → ℝ := Pi.single 0 1 + Pi.single 1 1
      dotProduct v v = 2 ∧
      dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) xAnt W).mulVec v) = 0 ∧
      dotProduct v ((ntkPopGram (fun z => (Real.cosh z)⁻¹ ^ 2) xAnt (rademacherW 2)).mulVec v) = 0)

```

### `D41` — D41 (`D-1` | `D38 × D40`): — Exact General-`K` Staircase Balance Identity & End-to-End `K = 3` — Simultaneous Discrete GD Convergence From Exact Zero `(0, 0, 0)`
*File*: `TheoryLab/NNSubRiemannian/D41K3StaircaseFromZero.lean` (797 lines | 9 theorems, 0 lemmas, 2 defs)

**Definitions**: `InK3Phase1`, `InK3Phase2`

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

### `O43` — O43 (`O-2` | `O03 × O39 × C01`): — General-Angle & Arbitrary-`d` Rotating-Eigenspace EoS Phase Diagrams — and Exact Multi-Step Coupled Bilinear EoS Self-Stabilization
*File*: `TheoryLab/NNSubRiemannian/O43RotatingAndBilinearEoS.lean` (1683 lines | 13 theorems, 2 lemmas, 11 defs)

**Definitions**: `cycNext`, `signedCycShiftMat`, `cycMonoMat`, `bilinearVecLoss`, `bilinearRes`, `bilinearSharp`, `bilinearImb`, `bilinearAlpha`, `bilinearBeta`, `bilinearVecStep`, `bilinearVecIter`

```lean
theorem mat2_pow_tendsto_zero_iff_jury (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ x₀ : Fin 2 → ℝ, Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀))
      atTop (𝓝 0)) ↔
    |Matrix.det M| < 1 ∧ |Matrix.trace M| < 1 + Matrix.det M

theorem rotating_eos_general_angle_iff (ω η lam₁ lam₂ : ℝ) :
    let d₁ := 1 - η * lam₁
    let d₂ := 1 - η * lam₂
    let x := fun x₀ => rotGDIter ω η lam₁ lam₂ x₀
    Matrix.trace (monoMat ω η lam₁ lam₂) = (d₁ + d₂) * Real.cos ω ∧
    Matrix.det (monoMat ω η lam₁ lam₂) = d₁ * d₂ ∧
    ((∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (x x₀ t) (x x₀ t)) atTop (𝓝 0)) ↔
      |d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos ω| < 1 + d₁ * d₂)

theorem rotating_eos_angle_monotonicity_and_opt (ω₁ ω₂ η lam₁ lam₂ : ℝ)
    (hcos : |Real.cos ω₂| ≤ |Real.cos ω₁|) :
    let d₁ := 1 - η * lam₁
    let d₂ := 1 - η * lam₂
    ((|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos ω₁| < 1 + d₁ * d₂) →
      (|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos ω₂| < 1 + d₁ * d₂)) ∧
    ((|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos ω₁| < 1 + d₁ * d₂) →
      |d₁ * d₂| < 1) ∧
    (|d₁ * d₂| < 1 ↔
      (|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos (Real.pi / 2)| < 1 + d₁ * d₂))

theorem rotating_eos_recovers_static (η lam₁ lam₂ : ℝ) :
    let d₁ := 1 - η * lam₁
    let d₂ := 1 - η * lam₂
    (|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos 0| < 1 + d₁ * d₂) ↔ (|d₁| < 1 ∧ |d₂| < 1)

theorem cyclic_rotating_eos_iff {d : ℕ} (hd : 0 < d) (η : ℝ) (lam : Fin d → ℝ) :
    let M := cycMonoMat hd η lam
    let s : ℝ := if Even d then -1 else 1
    let p : ℝ := ∏ i : Fin d, (1 - η * lam i)
    let μ : ℝ := ∏ i : Fin d, |1 - η * lam i|
    M ^ d = (s * p) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    (∀ x₀ k, dotProduct ((M ^ (k * d)).mulVec x₀) ((M ^ (k * d)).mulVec x₀) =
      μ ^ (2 * k) * dotProduct x₀ x₀) ∧
    (μ < 1 → ∀ x₀, Tendsto (fun t => dotProduct ((M ^ t).mulVec x₀) ((M ^ t).mulVec x₀))
      atTop (𝓝 0)) ∧
    (μ = 1 → ∀ x₀ k,
      dotProduct ((M ^ (k * d)).mulVec x₀) ((M ^ (k * d)).mulVec x₀) = dotProduct x₀ x₀ ∧
      (M ^ (2 * d * k)).mulVec x₀ = x₀) ∧
    (1 < μ → ∀ x₀, 0 < dotProduct x₀ x₀ →
      Tendsto (fun k => dotProduct ((M ^ (k * d)).mulVec x₀) ((M ^ (k * d)).mulVec x₀))
        atTop atTop)

theorem cyclic_rotating_eos_super_deadbeat {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ)
    {i₀ : Fin d} (h1 : lam i₀ = 1) (x₀ : Fin d → ℝ) :
    (cycMonoMat hd 1 lam ^ d).mulVec x₀ = 0

theorem hasDerivAt_bilinearVecLoss {d : ℕ} (z : ℝ) (a b : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun s => bilinearVecLoss z (Function.update a i s) b)
      (bilinearRes z a b * b i) (a i) ∧
    HasDerivAt (fun s => bilinearVecLoss z a (Function.update b i s))
      (bilinearRes z a b * a i) (b i)

theorem bilinearVec_exact_macro_step {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) :
    let (a', b') := bilinearVecStep η z (a, b)
    let r := bilinearRes z a b
    let S := bilinearSharp a b
    let C := bilinearImb a b
    let α := bilinearAlpha a b
    let β := bilinearBeta a b
    bilinearAlpha a' b' = (1 - η * r) ^ 2 * α ∧
    bilinearBeta a' b' = (1 + η * r) ^ 2 * β ∧
    bilinearAlpha a' b' * bilinearBeta a' b' = (1 - η ^ 2 * r ^ 2) ^ 2 * (α * β) ∧
    bilinearImb a' b' = (1 - η ^ 2 * r ^ 2) * C ∧
    bilinearSharp a' b' = S + η * r ^ 2 * (η * S - 4) - 4 * η * z * r ∧
    bilinearRes z a' b' = (1 - η * S) * r + η ^ 2 * r ^ 2 * (r + z) ∧
    S = α + β ∧ 2 * (r + z) = α - β ∧ S ^ 2 = 4 * (α * β) + 4 * (r + z) ^ 2 ∧
    2 * |r + z| ≤ S

theorem bilinear_z0_eos_self_stabilization {d : ℕ} {η : ℝ} (hη : 0 < η)
    (a₀ b₀ : Fin d → ℝ) (_hS0_pos : 0 < bilinearSharp a₀ b₀)
    (hS0_lt : η * bilinearSharp a₀ b₀ < 4) :
    let traj := bilinearVecIter η 0 a₀ b₀
    let r := fun t => bilinearRes 0 (traj t).1 (traj t).2
    let S := fun t => bilinearSharp (traj t).1 (traj t).2
    let C := fun t => bilinearImb (traj t).1 (traj t).2
    (∀ t, 0 ≤ S t ∧ S (t + 1) ≤ S t ∧ (r t ≠ 0 → S (t + 1) < S t)) ∧
    (∀ T, ∑ t ∈ Finset.range T, r t ^ 2 ≤ S 0 / (η * (4 - η * S 0))) ∧
    Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun t => bilinearVecLoss 0 (traj t).1 (traj t).2) atTop (𝓝 0) ∧
    (∃ S_inf : ℝ, 0 ≤ S_inf ∧ S_inf ≤ S 0 ∧ Tendsto S atTop (𝓝 S_inf) ∧
      ((∀ t, r t ≠ 0) → S_inf ≤ 2 / η)) ∧
    (η * S 0 < 2 * Real.sqrt 2 →
      ∀ t, |C (t + 1)| ≤ |C t| ∧ (r t ≠ 0 → C t ≠ 0 → |C (t + 1)| < |C t|))

theorem bilinear_z0_sharp_4_over_eta_boundary {d : ℕ} {η : ℝ} (hη : 0 < η)
    (a₀ b₀ : Fin d → ℝ) :
    let traj := bilinearVecIter η 0 a₀ b₀
    let r := fun t => bilinearRes 0 (traj t).1 (traj t).2
    let S := fun t => bilinearSharp (traj t).1 (traj t).2
    (∀ t, 4 < η * S t → r t ≠ 0 → S t < S (t + 1)) ∧
    (a₀ = b₀ → 0 < r 0 →
      (η * S 0 = 4 → ∀ t, r t = r 0 ∧ S t = 4 / η) ∧
      (4 < η * S 0 → (∀ t, r t < r (t + 1) ∧ S t < S (t + 1)) ∧
        Tendsto r atTop atTop))

theorem bilinear_z0_below_eos_contraction {d : ℕ} {η : ℝ} (hη : 0 < η)
    (a b : Fin d → ℝ) (hS_pos : 0 < bilinearSharp a b) (hS_lt : η * bilinearSharp a b < 2) :
    let (a', b') := bilinearVecStep η 0 (a, b)
    let s := η * bilinearSharp a b
    let ρ := max ((1 - s / 2) ^ 2) (s - 1)
    ρ < 1 ∧ |bilinearRes 0 a' b'| ≤ ρ * |bilinearRes 0 a b|

theorem bilinear_nonzero_target_hyperbolic_eos {d : ℕ} {η z c : ℝ}
    (hη : 0 < η) (_hz : 0 ≤ z) (hc : c < 2)
    (a₀ b₀ : Fin d → ℝ)
    (hbnd : ∀ t, η ^ 2 * (bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) ^ 2 ≤ c) :
    let traj := bilinearVecIter η z a₀ b₀
    let r := fun t => bilinearRes z (traj t).1 (traj t).2
    let S := fun t => bilinearSharp (traj t).1 (traj t).2
    let C := fun t => bilinearImb (traj t).1 (traj t).2
    let P := fun t => bilinearAlpha (traj t).1 (traj t).2 * bilinearBeta (traj t).1 (traj t).2
    (∀ t, 0 ≤ P t ∧ P (t + 1) ≤ P t ∧ (r t ≠ 0 → 0 < P t → P (t + 1) < P t)) ∧
    (∀ t, |C (t + 1)| ≤ |C t| ∧ (r t ≠ 0 → C t ≠ 0 → |C (t + 1)| < |C t|)) ∧
    ∃ P_inf : ℝ, 0 ≤ P_inf ∧ Tendsto P atTop (𝓝 P_inf) ∧
      (0 < P_inf →
        Tendsto r atTop (𝓝 0) ∧
        Tendsto S atTop (𝓝 (2 * Real.sqrt (P_inf + z ^ 2))) ∧
        ((∀ t, r t ≠ 0) → 2 * Real.sqrt (P_inf + z ^ 2) ≤ 2 / η))

theorem o43_rotating_and_bilinear_eos_witness :
    (¬ (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (rotGDIter 0 (17/40) 5 1 x₀ t)
        (rotGDIter 0 (17/40) 5 1 x₀ t)) atTop (𝓝 0)) ∧
     (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (rotGDIter (Real.pi/3) (17/40) 5 1 x₀ t)
        (rotGDIter (Real.pi/3) (17/40) 5 1 x₀ t)) atTop (𝓝 0)) ∧
     ¬ (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (rotGDIter (Real.pi/3) (11/10) 5 1 x₀ t)
        (rotGDIter (Real.pi/3) (11/10) 5 1 x₀ t)) atTop (𝓝 0)) ∧
     (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (rotGDIter (Real.pi/2) (11/10) 5 1 x₀ t)
        (rotGDIter (Real.pi/2) (11/10) 5 1 x₀ t)) atTop (𝓝 0))) ∧
    (∀ x₀ : Fin 3 → ℝ, (cycMonoMat (by decide : 0 < 3) 1 ![10, 1, 1] ^ 3).mulVec x₀ = 0) ∧
    (let tr := bilinearVecIter (1/2) 0 (![2, 1] : Fin 2 → ℝ) ![1, -1]
     bilinearSharp (tr 0).1 (tr 0).2 = 7 ∧
     bilinearSharp (tr 1).1 (tr 1).2 = 27 / 4 ∧
     bilinearSharp (tr 3).1 (tr 3).2 < 1 ∧
     Tendsto (fun t => bilinearRes 0 (tr t).1 (tr t).2) atTop (𝓝 0) ∧
     (∀ t, bilinearSharp (bilinearVecIter (1/2) 0 (![2, 0] : Fin 2 → ℝ) ![2, 0] t).1
       (bilinearVecIter (1/2) 0 (![2, 0] : Fin 2 → ℝ) ![2, 0] t).2 = 8) ∧
     Tendsto (fun t => bilinearRes 0 (bilinearVecIter (1/2) 0 (![2, 1] : Fin 2 → ℝ) ![2, 1] t).1
       (bilinearVecIter (1/2) 0 (![2, 1] : Fin 2 → ℝ) ![2, 1] t).2) atTop atTop) ∧
    (let tr := bilinearVecIter (1/2) 1 (![2, 1] : Fin 2 → ℝ) ![1/2, 1/5]
     let P := fun t => bilinearAlpha (tr t).1 (tr t).2 * bilinearBeta (tr t).1 (tr t).2
     let C := fun t => bilinearImb (tr t).1 (tr t).2
     bilinearSharp (tr 0).1 (tr 0).2 = 529 / 100 ∧
     P 2 < P 1 ∧ P 1 < P 0 ∧ C 2 < C 1 ∧ C 1 < C 0)

```

### `A41` — A41 (`A-3` | `A39 × M31`): — Trained Zero-Bias `tanh` + Real `RMSNorm_ε` Pre-Norm vs. Post-Norm Finite-Step GD Trajectories
*File*: `TheoryLab/NNSubRiemannian/A41TrainedTanhPrePostNormGD.lean` (2053 lines | 10 theorems, 22 lemmas, 16 defs)

**Definitions**: `Euc`, `tanhVec`, `stdBasis`, `tanhVecDeriv`, `matCLM`, `outerVec`, `tanhBlock`, `tanhBlockDeriv`, `postNormTanhState`, `postNormTanhLoss`, `postNormTanhGrad`, `postNormTanhGD`, `preNormTanhState`, `preNormTanhLoss`, `preNormTanhGrad`, `preNormTanhGD`

```lean
theorem hasFDerivAt_tanhVec {d : ℕ} (z : Euc d) :
    HasFDerivAt tanhVec (tanhVecDeriv z) z

theorem tanhVecDeriv_opNorm_le_one {d : ℕ} (z : Euc d) :
    ‖tanhVecDeriv z‖ ≤ 1

theorem matCLM_opNorm_le_frobNorm {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    ‖matCLM W‖ ≤ frobNorm W

theorem norm_rmsNormEps_sub_le_two {d : ℕ} {ε c₀ : ℝ} (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 < c₀)
    {h h' : Euc d} (hh : c₀ * (d : ℝ) ≤ ‖h‖ ^ 2) (hh' : c₀ * (d : ℝ) ≤ ‖h'‖ ^ 2) :
    ‖rmsNormEps ε h' - rmsNormEps ε h‖ ≤ (2 / Real.sqrt (c₀ + ε)) * ‖h' - h‖

theorem norm_rmsNormEps_taylor_rem_le {d : ℕ} {ε c₀ : ℝ} (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 < c₀)
    {h h' : Euc d} (hh : c₀ * (d : ℝ) ≤ ‖h‖ ^ 2) (hh' : c₀ * (d : ℝ) ≤ ‖h'‖ ^ 2) :
    ‖rmsNormEps ε h' - rmsNormEps ε h - rmsNormEpsDerivCLM ε h (h' - h)‖ ≤
      (3 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖h' - h‖ ^ 2

theorem postNorm_tanh_gd_early_layer_freezing {d L T : ℕ} {ε α b L_F η : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hLF : 0 ≤ L_F) (hη : 0 ≤ η)
    (x₀ yStar : Euc d) (W₀ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hden : ∀ t < T, ∀ k < L,
      let Wt := postNormTanhGD ε α η x₀ yStar W₀ t
      let F := fun j => if hj : j < L then tanhBlock (Wt ⟨j, hj⟩) else fun _ => 0
      (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
        ‖postNormEpsState ε α F x₀ k + α • F k (postNormEpsState ε α F x₀ k)‖ ^ 2 + (d : ℝ) * ε)
    (hlip : ∀ t < T, ∀ k (hk : k < L),
      let Wt := postNormTanhGD ε α η x₀ yStar W₀ t
      let F := fun j => if hj : j < L then tanhBlock (Wt ⟨j, hj⟩) else fun _ => 0
      ‖tanhBlockDeriv (Wt ⟨k, hk⟩) (postNormEpsState ε α F x₀ k)‖ ≤ L_F) :
    let q := (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)
    ∀ ℓ : Fin L,
      (∀ t < T,
        frobNorm (postNormTanhGrad ε α x₀ yStar (postNormTanhGD ε α η x₀ yStar W₀ t) ℓ) ≤
          q ^ (L - 1 - ℓ.val) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) * Real.sqrt (d : ℝ) *
            (Real.sqrt (d : ℝ) + ‖yStar‖)) ∧
      frobNorm (postNormTanhGD ε α η x₀ yStar W₀ T ℓ - W₀ ℓ) ≤
        η * (T : ℝ) * q ^ (L - 1 - ℓ.val) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) *
          Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + ‖yStar‖)

theorem postNorm_tanh_saturated_ball_freezing {L : ℕ}
    (W : Fin L → Matrix (Fin 2) (Fin 2) ℝ)
    (hball : ∀ ℓ : Fin L, frobNorm (W ℓ - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2) :
    let x₀ : Euc 2 := WithLp.toLp 2 ![1, 1]
    let F := fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0
    (∀ ℓ ≤ L, ∀ i : Fin 2,
      (4 : ℝ) / 5 ≤ postNormEpsState (1 / 4) 1 F x₀ ℓ i ∧
      postNormEpsState (1 / 4) 1 F x₀ ℓ i ≤ (6 : ℝ) / 5) ∧
    (∀ k (hk : k < L),
      (1 + (133 / 10 : ℝ) ^ 2) * 2 ≤
        ‖postNormEpsState (1 / 4) 1 F x₀ k + F k (postNormEpsState (1 / 4) 1 F x₀ k)‖ ^ 2 + 2 * (1 / 4) ∧
      ‖tanhBlockDeriv (W ⟨k, hk⟩) (postNormEpsState (1 / 4) 1 F x₀ k)‖ ≤ (1158 : ℝ) / 100) ∧
    (1 + (1158 : ℝ) / 100) / Real.sqrt (1 + (133 / 10 : ℝ) ^ 2) ≤ (19 : ℝ) / 20

theorem preNorm_tanh_ball_conditioning_and_balance {d L : ℕ} {ε R : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hR_pos : 0 < R) (hR_lt : R < 1)
    (hγ_lt : R / Real.sqrt ((1 - R) ^ 2 + ε) < 1)
    (x₀ yStar : Euc d) (hx₀_lo : Real.sqrt (d : ℝ) ≤ ‖x₀‖)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R) :
    let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
    let mv := Real.sqrt ((1 - R) ^ 2 / ((1 - R) ^ 2 + ε)) / Real.cosh (Real.sqrt (d : ℝ))
    let F := fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0
    let DF := fun k z => if hk : k < L then tanhBlockDeriv (W ⟨k, hk⟩) z else 0
    (∀ ℓ ≤ L, (1 - R) * Real.sqrt (d : ℝ) ≤ ‖preNormTanhState ε x₀ W ℓ‖) ∧
    (∀ ℓ ≤ L,
      let J := preNormEpsJac ε (1 / (L : ℝ)) F DF ℓ (L - ℓ) (preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ)
      (∀ v : Euc d, (1 - γ) * ‖v‖ ≤ ‖J v‖ ∧ ‖J v‖ ≤ Real.exp γ * ‖v‖) ∧
      (∀ v : Euc d,
        (1 - γ) * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint J v‖ ∧
        ‖ContinuousLinearMap.adjoint J v‖ ≤ Real.exp γ * ‖v‖)) ∧
    (∀ ℓ : Fin L,
      ((1 - γ) * mv * Real.sqrt (d : ℝ) / (L : ℝ)) * ‖preNormTanhState ε x₀ W L - yStar‖ ≤
        frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ∧
      frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ≤
        (Real.exp γ * Real.sqrt (d : ℝ) / (L : ℝ)) * ‖preNormTanhState ε x₀ W L - yStar‖) ∧
    (2 * ((1 - γ) * mv) ^ 2 * (d : ℝ) / (L : ℝ)) * preNormTanhLoss ε x₀ yStar W ≤
      ∑ ℓ : Fin L, frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ^ 2

theorem preNorm_tanh_global_gd_convergence {d L : ℕ} {ε R η₀ : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hR_pos : 0 < R) (hR_lt : R < 1)
    (hγ_lt : R / Real.sqrt ((1 - R) ^ 2 + ε) < 1)
    (x₀ yStar : Euc d) (hx₀_lo : Real.sqrt (d : ℝ) ≤ ‖x₀‖)
    (hη₀_pos : 0 < η₀)
    (hη₀_le :
      let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
      let c₀ := (1 - R) ^ 2
      let mv := Real.sqrt (c₀ / (c₀ + ε)) / Real.cosh (Real.sqrt (d : ℝ))
      let μ₀ := ((1 - γ) * mv) ^ 2 * (d : ℝ)
      let Lφ := 2 / Real.sqrt (c₀ + ε)
      let Kφ := 4 / (c₀ + ε) + 3 / ((c₀ + ε) * Real.sqrt (d : ℝ))
      let K1 := Lφ * Real.exp (2 * γ) * Real.sqrt (d : ℝ) + R * Kφ * Real.exp (4 * γ) * (d : ℝ)
      let Cs := Real.exp γ * Real.sqrt (d : ℝ)
      let Cpos := (Real.exp (2 * γ) * Real.sqrt (d : ℝ) + Real.exp γ * K1) ^ 2 * Cs ^ 2 +
        2 * Real.exp γ * K1 * Cs ^ 2
      η₀ * Cs ≤ 1 ∧ η₀ ≤ μ₀ / Cpos ∧ η₀ * μ₀ ≤ 1)
    (hr₀_le :
      let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
      let c₀ := (1 - R) ^ 2
      let mv := Real.sqrt (c₀ / (c₀ + ε)) / Real.cosh (Real.sqrt (d : ℝ))
      let μ₀ := ((1 - γ) * mv) ^ 2 * (d : ℝ)
      let Cs := Real.exp γ * Real.sqrt (d : ℝ)
      ‖x₀ - yStar‖ ≤ 1 ∧ (2 * Cs / μ₀) * ‖x₀ - yStar‖ ≤ R) :
    let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
    let c₀ := (1 - R) ^ 2
    let mv := Real.sqrt (c₀ / (c₀ + ε)) / Real.cosh (Real.sqrt (d : ℝ))
    let μ₀ := ((1 - γ) * mv) ^ 2 * (d : ℝ)
    let Wt := preNormTanhGD ε (η₀ * (L : ℝ)) x₀ yStar (fun _ => 0)
    ∀ t : ℕ,
      (∀ ℓ : Fin L, frobNorm (Wt t ℓ) ≤ R) ∧
      (∀ ℓ : Fin L,
        frobNorm (Wt t ℓ) ≤
          (2 * Real.exp γ * Real.sqrt (d : ℝ) / μ₀) * ‖x₀ - yStar‖) ∧
      preNormTanhLoss ε x₀ yStar (Wt t) ≤
        (1 - η₀ * μ₀) ^ t * preNormTanhLoss ε x₀ yStar (fun _ : Fin L => 0)

theorem a41_trained_tanh_pre_post_witness :
    let x₀ : Euc 2 := WithLp.toLp 2 ![1, 1]
    (∀ (L T : ℕ) (η : ℝ) (yStar : Euc 2) (W₀ : Fin L → Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ η →
      (∀ t < T, ∀ ℓ : Fin L,
        frobNorm (postNormTanhGD (1 / 4) 1 η x₀ yStar W₀ t ℓ -
          (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2) →
      ∀ ℓ : Fin L,
        frobNorm (postNormTanhGD (1 / 4) 1 η x₀ yStar W₀ T ℓ - W₀ ℓ) ≤
          η * (T : ℝ) * ((19 : ℝ) / 20) ^ (L - 1 - ℓ.val) *
            (1 / Real.sqrt (1 + (133 / 10 : ℝ) ^ 2)) * Real.sqrt 2 * (Real.sqrt 2 + ‖yStar‖)) ∧
    ((2 / 5 : ℝ) / Real.sqrt ((1 - (2 / 5 : ℝ)) ^ 2 + 1 / 4) < 4 / 7) ∧
    (∀ (L : ℕ), 0 < L →
      ∃ (η₀ r₀ : ℝ), 0 < η₀ ∧ 0 < r₀ ∧
        ∀ yStar : Euc 2, ‖x₀ - yStar‖ ≤ r₀ →
          let γ := (2 / 5 : ℝ) / Real.sqrt ((1 - (2 / 5 : ℝ)) ^ 2 + 1 / 4)
          let c₀ := (1 - (2 / 5 : ℝ)) ^ 2
          let mv := Real.sqrt (c₀ / (c₀ + 1 / 4)) / Real.cosh (Real.sqrt 2)
          let μ₀ := ((1 - γ) * mv) ^ 2 * 2
          let Wt := preNormTanhGD (1 / 4) (η₀ * (L : ℝ)) x₀ yStar (fun _ => 0)
          ∀ t : ℕ,
            (∀ ℓ : Fin L, frobNorm (Wt t ℓ) ≤ 2 / 5) ∧
            preNormTanhLoss (1 / 4) x₀ yStar (Wt t) ≤
              (1 - η₀ * μ₀) ^ t * preNormTanhLoss (1 / 4) x₀ yStar (fun _ : Fin L => 0))

```

### `M34` — M34 (`M-5` | `M29 × M31 × Support.BooleanFourierHypercontractivityAndArrow × Support.ProductAzuma`): — Fresh-Prompt-Per-Task Nonlinear Softmax Attention In-Context Retrieval & Full
*File*: `TheoryLab/NNSubRiemannian/M34SoftmaxICLFreshPrompt.lean` (2592 lines | 23 theorems, 18 lemmas, 16 defs)

**Definitions**: `Prompt`, `attnLogit`, `shiftedLogit`, `attnProb`, `matchCount`, `matchProb`, `iclCELoss`, `valueCopyMSE`, `iclCEGrad`, `iclPopCELoss`, `iclPopCEGrad`, `iclEmpCELoss`, `iclEmpCEGrad`, `iclGDStep`, `iclGDIter`, `frobBallNet`

```lean
theorem iclCELoss_eq_lse_shift {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss Q X istar =
      Real.log ((matchCount X istar : ℝ) +
          ∑ j : Fin n, if X j ≠ X istar then Real.exp (shiftedLogit Q X istar j) else 0) -
        Real.log (matchCount X istar : ℝ)

theorem pop_matchCount_exact {d n : ℕ} (hn : 0 < n) :
    (Fintype.card (Prompt d n) : ℝ)⁻¹ * ∑ p : Prompt d n, (matchCount p.1 p.2 : ℝ) =
      1 + ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d

theorem iclPopCELoss_zero_lower {d n : ℕ} (hn : 0 < n) :
    Real.log ((n : ℝ) / (1 + ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d)) ≤
      iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ)

theorem iclPopCELoss_zero_lower_of_le_pow {d n : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ d) :
    Real.log ((n : ℝ) / 2) ≤ iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ)

theorem iclCELoss_scalar_upper {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss (β • (1 : Matrix (Fin d) (Fin d) ℝ)) X istar ≤
      ((n : ℝ) - 1) * Real.exp (-2 * β)

theorem hasDerivAt_iclCELoss_dir {d n : ℕ} (Q H : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    HasDerivAt (fun t : ℝ => iclCELoss (Q + t • H) X istar)
      (frobInner (iclCEGrad Q X istar) H) 0

theorem hasDerivAt_iclCELoss_entry {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) (a b : Fin d) :
    HasDerivAt
      (fun t : ℝ => iclCELoss (Q + t • Matrix.of (fun r c => if r = a ∧ c = b then (1 : ℝ) else 0))
        X istar)
      (iclCEGrad Q X istar a b) 0

theorem iclCELoss_convex {d n : ℕ} (Q Q' : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss Q X istar + frobInner (iclCEGrad Q X istar) (Q' - Q) ≤ iclCELoss Q' X istar

theorem iclCELoss_smooth {d n : ℕ} (Q Q' : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss Q' X istar ≤
      iclCELoss Q X istar + frobInner (iclCEGrad Q X istar) (Q' - Q) +
        (4 * (d : ℝ) ^ 2 / 2) * frobNorm (Q' - Q) ^ 2

theorem iclCELoss_lipschitz {d n : ℕ} (Q Q' : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    |iclCELoss Q' X istar - iclCELoss Q X istar| ≤ 2 * (d : ℝ) * frobNorm (Q' - Q)

theorem iclCELoss_ball_bound {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    0 ≤ iclCELoss Q X istar ∧
      iclCELoss Q X istar ≤ Real.log (n : ℝ) + 2 * (d : ℝ) * frobNorm Q

theorem iclPopCEGrad_zero {d n : ℕ} (hn : 0 < n) :
    iclPopCEGrad d n (0 : Matrix (Fin d) (Fin d) ℝ) =
      -(((n : ℝ) - 1) / (n : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem iclPopCEGrad_scalar_diag {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (β : ℝ) :
    ∃ g : ℝ,
      iclPopCEGrad d n (β • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        -g • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      (2 / (d : ℝ)) *
          ((Fintype.card (Prompt d n) : ℝ)⁻¹ *
            ∑ p : Prompt d n, (1 - matchProb (β • (1 : Matrix (Fin d) (Fin d) ℝ)) p.1 p.2)) ≤ g ∧
      g ≤ 2

theorem valueCopyMSE_eq_bExp {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    bExp (fun v : Fin n → Bool =>
      ((∑ j : Fin n, attnProb Q X (X istar) j *
          (if X j = X istar then sgnB (v istar) else sgnB (v j))) - sgnB (v istar)) ^ 2) =
      valueCopyMSE Q X istar

theorem valueCopyMSE_le_two_ce {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    valueCopyMSE Q X istar ≤ 2 * iclCELoss Q X istar

theorem prob_match_le_half_le_ce_div_log2 {d n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    ((Finset.univ.filter (fun p : Prompt d n => matchProb Q p.1 p.2 ≤ 1 / 2)).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ≤
      iclPopCELoss d n Q / Real.log 2

theorem icl_emp_gd_descent {d n K : ℕ} (S : Fin K → Prompt d n) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (d : ℝ) ^ 2)) (Q : Matrix (Fin d) (Fin d) ℝ) :
    iclEmpCELoss S (iclGDStep S η Q) ≤
      iclEmpCELoss S Q - (η / 2) * frobNorm (iclEmpCEGrad S Q) ^ 2

theorem icl_emp_gd_loss_and_norm_bound {d n K T : ℕ} (hn : 0 < n) (hT : 0 < T)
    (S : Fin K → Prompt d n)
    {η β : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (d : ℝ) ^ 2)) (hβ : 0 ≤ β) :
    let QT := iclGDIter S η T (0 : Matrix (Fin d) (Fin d) ℝ)
    iclEmpCELoss S QT ≤
        ((n : ℝ) - 1) * Real.exp (-2 * β) + (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) ∧
      (2 * η * (T : ℝ) * (((n : ℝ) - 1) * Real.exp (-2 * β)) ≤ (d : ℝ) * β ^ 2 →
        frobNorm QT ≤ 3 * Real.sqrt (d : ℝ) * β)

theorem finite_hoeffding_two_sided {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) {B : ℝ} (hB : 0 < B) (hbound : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B)
    (K : ℕ) (hK : 0 < K) {τ : ℝ} (hτ : 0 ≤ τ) :
    let μ := (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω
    ((Finset.univ.filter (fun S : Fin K → Ω =>
        τ ≤ |(K : ℝ)⁻¹ * (∑ k : Fin K, f (S k)) - μ|)).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ K ≤
      2 * Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2))

theorem icl_uniform_conv_frob_ball {d n K m : ℕ} (hd : 0 < d) (hn : 0 < n) (hK : 0 < K)
    (hmd : d ≤ m) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) :
    let B := Real.log (n : ℝ) + 4 * (d : ℝ) * R
    ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ∃ Q : Matrix (Fin d) (Fin d) ℝ, frobNorm Q ≤ R ∧
          4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) + τ ≤
            |iclPopCELoss d n Q - iclEmpCELoss S Q|)).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ^ K ≤
      2 * ((2 * m + 1 : ℝ) ^ (d * d)) *
        Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2))

theorem icl_softmax_fresh_prompt_meta_gd_pac {d n K T m : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hK : 0 < K) (hT : 0 < T) (hmd : d ≤ m)
    {η β τ : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (d : ℝ) ^ 2))
    (hβ_pos : 0 < β) (hτ_pos : 0 < τ)
    (hball : 2 * η * (T : ℝ) * (((n : ℝ) - 1) * Real.exp (-2 * β)) ≤ (d : ℝ) * β ^ 2) :
    let R := 3 * Real.sqrt (d : ℝ) * β
    let B := Real.log (n : ℝ) + 4 * (d : ℝ) * R
    let eps := ((n : ℝ) - 1) * Real.exp (-2 * β) +
      (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) +
      4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) + τ
    ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ¬ (iclPopCELoss d n (iclGDIter S η T 0) ≤ eps ∧
          ((Finset.univ.filter (fun p : Prompt d n =>
              matchProb (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)).card : ℝ) /
              (Fintype.card (Prompt d n) : ℝ) ≤ eps / Real.log 2 ∧
          (Fintype.card (Prompt d n) : ℝ)⁻¹ *
              ∑ p : Prompt d n, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 2 * eps))).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ^ K ≤
      2 * ((2 * m + 1 : ℝ) ^ (d * d)) *
        Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2))

theorem icl_softmax_beats_zero_pac {d n K : ℕ} (hd : 0 < d) (hn4 : 4 ≤ n) (hle : n ≤ 2 ^ d)
    {γ : ℝ} (hγ : 0 < γ)
    (hK_ge : let β := Real.log (4 * (n : ℝ))
             let R := 3 * Real.sqrt (d : ℝ) * β
             let m := Nat.ceil (64 * (d : ℝ) ^ 2 * R) + d
             let B := Real.log (n : ℝ) + 4 * (d : ℝ) * R
             512 * B ^ 2 * (2 * ((2 * m + 1 : ℝ) ^ (d * d)) / γ) ≤ (K : ℝ)) :
    let η := 1 / (4 * (d : ℝ) ^ 2)
    let β := Real.log (4 * (n : ℝ))
    let T := Nat.ceil (8 * (d : ℝ) * β ^ 2 / η) + 1
    ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ¬ (iclPopCELoss d n (iclGDIter S η T 0) ≤ 1 / 4 ∧
          1 / 4 < iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ) ∧
          (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt d n =>
              (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) /
              (Fintype.card (Prompt d n) : ℝ) ∧
          (Fintype.card (Prompt d n) : ℝ)⁻¹ *
              ∑ p : Prompt d n, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2))).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ^ K ≤ γ

theorem m34_softmax_icl_witness :
    Real.log 2 ≤ iclPopCELoss 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      iclPopCEGrad 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) =
        -(3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      iclPopCELoss 2 4 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) < 1 / 16 ∧
      (1 : ℝ) / 16 < Real.log 2 ∧
      (let X0 : Fin 4 → Fin 2 → Bool :=
         ![![false, false], ![false, true], ![true, false], ![true, true]]
       iclCEGrad (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0 = ![![(-1 : ℝ), -1], ![-1, -1]] ∧
         iclCELoss (0 - (1 / 32 : ℝ) • iclCEGrad (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0) X0 0 <
           iclCELoss (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0) ∧
      (∃ (K : ℕ) (S : Fin K → Prompt 2 4),
        let η := (1 : ℝ) / 16
        let β := Real.log 16
        let T := Nat.ceil (16 * β ^ 2 / η) + 1
        iclPopCELoss 2 4 (iclGDIter S η T 0) ≤ 1 / 4 ∧
          1 / 4 < iclPopCELoss 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
          (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt 2 4 =>
              (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) /
              (Fintype.card (Prompt 2 4) : ℝ) ∧
          (Fintype.card (Prompt 2 4) : ℝ)⁻¹ *
              ∑ p : Prompt 2 4, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)

```
