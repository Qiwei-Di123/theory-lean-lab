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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `7a6be47`, committed `2026-12-30 05:45:37 +0000`)
- **Generated**: `2026-12-30 05:49 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 266 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `266` Lean files (`252,357` lines), **`1697`** public `theorem` declarations, **`1096`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=37 (Architecture) | `O`=39 (Optimizers) | `D`=36 (Dynamics & Generalization) | `M`=30 (Macro Effective Theory) | Base=93

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O39` — O39 (`O-2` | `O03 × E08`): — High-Dimensional Edge of Stability: Rotating Eigenspaces, Re-Stabilization Islands & Matrix Curvature
*File*: `TheoryLab/NNSubRiemannian/O39HighDimEoSRotatingCurvature.lean` (823 lines | 12 theorems, 4 lemmas, 9 defs)

**Definitions**: `outer`, `highDimEosLoss`, `highDimEosStep`, `rot2`, `diag2`, `rotHess`, `rotGDIter`, `monoMat`, `bilinearLoss`

```lean
theorem hasDerivAt_highDimEosLoss_x {d : ℕ} (x : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : Sᵀ = S) (i : Fin d) :
    HasDerivAt (fun t : ℝ => highDimEosLoss (Function.update x i (x i + t)) S)
      (S.mulVec x i) 0

theorem hasDerivAt_highDimEosLoss_S {d : ℕ} (x : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    HasDerivAt (fun t : ℝ => highDimEosLoss x (S + t • outer (fun k => if k = i then 1 else 0)
        (fun k => if k = j then 1 else 0)))
      ((1 / 2 : ℝ) * x i * x j) 0

theorem highDim_eos_sym_trace_and_energy_bounds {d : ℕ} {η : ℝ} (hη : 0 < η)
    (x₀ : Fin d → ℝ) (S₀ : Matrix (Fin d) (Fin d) ℝ) (hS₀ : S₀ᵀ = S₀) :
    let p : ℕ → (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ := fun t => (highDimEosStep η)^[t] (x₀, S₀)
    (∀ t, (p t).2ᵀ = (p t).2) ∧
    (∀ t, Matrix.trace (p (t + 1)).2 = Matrix.trace (p t).2 - (η / 2) * dotProduct (p t).1 (p t).1) ∧
    (∀ t, (p t).2 * (p (t + 1)).2 - (p (t + 1)).2 * (p t).2 =
      -(η / 2) • ((p t).2 * outer (p t).1 (p t).1 - outer (p t).1 (p t).1 * (p t).2)) ∧
    (∀ t, frobNorm ((p (t + 1)).2 - (p t).2) = (η / 2) * dotProduct (p t).1 (p t).1) ∧
    (∀ T : ℕ, (∀ v : Fin d → ℝ, 0 ≤ dotProduct v ((p T).2.mulVec v)) →
      (∑ t ∈ Finset.range T, dotProduct (p t).1 (p t).1 ≤ (2 / η) * Matrix.trace S₀) ∧
      (∑ t ∈ Finset.range T, frobNorm ((p (t + 1)).2 - (p t).2) ≤ Matrix.trace S₀))

theorem highDim_eos_rayleigh_and_crossing {d : ℕ} (_hd : 0 < d) {η : ℝ} (hη : 0 < η)
    (x₀ : Fin d → ℝ) (hx₀ : 0 < dotProduct x₀ x₀)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (hS₀ : S₀ᵀ = S₀) :
    let p : ℕ → (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ := fun t => (highDimEosStep η)^[t] (x₀, S₀)
    (∀ (x : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ), Sᵀ = S →
      dotProduct (x - η • S.mulVec x) (x - η • S.mulVec x) - dotProduct x x =
        η * (η * dotProduct (S.mulVec x) (S.mulVec x) - 2 * dotProduct x (S.mulVec x))) ∧
    (∀ (x : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ), Sᵀ = S →
      (∀ v : Fin d → ℝ, (2 / η) * dotProduct v v ≤ dotProduct v (S.mulVec v)) →
      dotProduct x x ≤ dotProduct (x - η • S.mulVec x) (x - η • S.mulVec x)) ∧
    (∃ N : ℕ, (∃ v : Fin d → ℝ, dotProduct v ((p N).2.mulVec v) < (2 / η) * dotProduct v v) ∧
      (∀ t : ℕ, (∀ s ≤ t, ∀ v : Fin d → ℝ, (2 / η) * dotProduct v v ≤ dotProduct v ((p s).2.mulVec v)) →
        Matrix.trace (p t).2 ≤ Matrix.trace S₀ - (t : ℝ) * ((η / 2) * dotProduct x₀ x₀)))

theorem rotating_gd_corotating_reduction (ω η lam₁ lam₂ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℕ) :
    let x := rotGDIter ω η lam₁ lam₂ x₀
    let M := monoMat ω η lam₁ lam₂
    (rot2 ((t : ℝ) * ω))ᵀ.mulVec (x t) = (M ^ t).mulVec x₀ ∧
    dotProduct (x t) (x t) = dotProduct ((M ^ t).mulVec x₀) ((M ^ t).mulVec x₀)

theorem rotating_eos_quarter_turn_iff (η lam₁ lam₂ : ℝ) :
    let M := monoMat (Real.pi / 2) η lam₁ lam₂
    let μ := |(1 - η * lam₁) * (1 - η * lam₂)|
    let x := fun x₀ => rotGDIter (Real.pi / 2) η lam₁ lam₂ x₀
    M ^ 2 = -((1 - η * lam₁) * (1 - η * lam₂)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (∀ x₀ k, dotProduct (x x₀ (2 * k)) (x x₀ (2 * k)) = μ ^ (2 * k) * dotProduct x₀ x₀) ∧
    (μ < 1 → ∀ x₀, Tendsto (fun t => dotProduct (x x₀ t) (x x₀ t)) atTop (𝓝 0)) ∧
    (μ = 1 → ∀ x₀ k, dotProduct (x x₀ (2 * k)) (x x₀ (2 * k)) = dotProduct x₀ x₀ ∧
      x x₀ (4 * k) = x₀) ∧
    (1 < μ → ∀ x₀, 0 < dotProduct x₀ x₀ →
      Tendsto (fun k => dotProduct (x x₀ (2 * k)) (x x₀ (2 * k))) atTop atTop)

theorem rotating_eos_isotropic_invariant (ω η lam : ℝ) (x₀ : Fin 2 → ℝ) (t : ℕ) :
    dotProduct (rotGDIter ω η lam lam x₀ t) (rotGDIter ω η lam lam x₀ t) =
      (1 - η * lam) ^ (2 * t) * dotProduct x₀ x₀

theorem rotating_eos_kappa2_uniform_expansion {η : ℝ} (hη0 : 0 < η) (hη_lt : η < 3 / 2) :
    |(1 - η * 2) * (1 - η * 1)| < 1 ∧
    (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t =>
      dotProduct (rotGDIter (Real.pi / 2) η 2 1 x₀ t) (rotGDIter (Real.pi / 2) η 2 1 x₀ t))
      atTop (𝓝 0)) ∧
    (1 < η → Tendsto (fun t => |quadGDIter η 2 1 t|) atTop atTop)

theorem hasDerivAt_bilinearLoss_a {d r : ℕ} (y : Fin d → ℝ) (a : Fin r → ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) :
    HasDerivAt (fun t : ℝ => bilinearLoss y (Function.update a j (a j + t)) B)
      (Bᵀ.mulVec (B.mulVec a - y) j) 0

theorem hasDerivAt_bilinearLoss_B {d r : ℕ} (y : Fin d → ℝ) (a : Fin r → ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (i : Fin d) (j : Fin r) :
    HasDerivAt (fun t : ℝ => bilinearLoss y a
        (B + t • outer (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)))
      ((B.mulVec a - y) i * a j) 0

theorem bilinear_highd_imbalance_cancellation {d r : ℕ} (η : ℝ) (y : Fin d → ℝ)
    (a : Fin r → ℝ) (B : Matrix (Fin d) (Fin r) ℝ) :
    let e := B.mulVec a - y
    let g := Bᵀ.mulVec e
    let a' := a - η • g
    let B' := B - η • outer e a
    B'ᵀ * B' - outer a' a' =
      (Bᵀ * B - outer a a) + η ^ 2 • (dotProduct e e • outer a a - outer g g)

theorem o39_highdim_eos_witness :
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![4, 1], ![1, 2]]
    let p := fun t => (highDimEosStep 1)^[t] (![1, 0], S₀)
    (S₀ * (p 1).2 - (p 1).2 * S₀ ≠ 0 ∧
      Matrix.trace (p 1).2 = 11 / 2 ∧
      ∃ N : ℕ, ∃ v : Fin 2 → ℝ, dotProduct v ((p N).2.mulVec v) < 2 * dotProduct v v) ∧
    (dotProduct (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] 2)
        (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] 2) = (3 / 8 : ℝ) ^ 2 ∧
      Tendsto (fun t => dotProduct (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] t)
        (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] t)) atTop (𝓝 0) ∧
      Tendsto (fun t => |quadGDIter (5 / 4) 2 1 t|) atTop atTop) ∧
    (dotProduct (rotGDIter (Real.pi / 2) (1 / 2) 10 1 ![1, 0] 2)
        (rotGDIter (Real.pi / 2) (1 / 2) 10 1 ![1, 0] 2) = 4 ∧
      (∀ x₀ : Fin 2 → ℝ, rotGDIter (Real.pi / 2) 1 10 1 x₀ 2 = 0) ∧
      dotProduct (rotGDIter (Real.pi / 2) (21 / 20) 10 1 ![1, 0] 2)
        (rotGDIter (Real.pi / 2) (21 / 20) 10 1 ![1, 0] 2) = (19 / 40 : ℝ) ^ 2) ∧
    (∀ ω η : ℝ, ∀ t : ℕ,
      dotProduct (rotGDIter ω η 2 2 ![1, 0] t) (rotGDIter ω η 2 2 ![1, 0] t) =
        (1 - 2 * η) ^ (2 * t))

```

### `A37` — A37 (`A-5` | `A07 × E08`): — Non-Commuting Selective-SSM (Mamba/DeltaNet) Stability & Learned Softmax MoE Routing Dynamics
*File*: `TheoryLab/NNSubRiemannian/A37SelectiveSSMAndLearnedMoE.lean` (1614 lines | 14 theorems, 5 lemmas, 7 defs)

**Definitions**: `selProd`, `selState`, `deltaNetMat`, `moeTaskLoss`, `moeRouterStep`, `moeNoAuxSelfStep`, `moeKL`

```lean
theorem selSSM_state_expansion {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (u : ℕ → Fin N → ℝ) (t : ℕ) :
    selState A u t = ∑ j ∈ Finset.Iic t, (selProd A j t).mulVec (u j)

theorem selProd_scalar_eq_causalDecay {N : ℕ} (a : ℕ → ℝ) {j t : ℕ} (hjt : j ≤ t) :
    selProd (fun m => a (m + 1) • (1 : Matrix (Fin N) (Fin N) ℝ)) j t =
      causalDecay a t j • (1 : Matrix (Fin N) (Fin N) ℝ)

theorem selSSM_contraction_and_bibo {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (hA : ∀ t, SpecLe (A t) ρ) :
    (∀ j t, j ≤ t → SpecLe (selProd A j t) (ρ ^ (t - j))) ∧
    (∀ (u u' : ℕ → Fin N → ℝ) (s t : ℕ), s ≤ t →
      (∀ m, s < m → m ≤ t → u m = u' m) →
      dotProduct (selState A u t - selState A u' t) (selState A u t - selState A u' t) ≤
        ρ ^ (2 * (t - s)) *
          dotProduct (selState A u s - selState A u' s) (selState A u s - selState A u' s)) ∧
    (∀ (u : ℕ → Fin N → ℝ) (U : ℝ) (t : ℕ), 0 ≤ U →
      (∀ j ≤ t, Real.sqrt (dotProduct (u j) (u j)) ≤ U) →
      Real.sqrt (dotProduct (selState A u t) (selState A u t)) ≤ U / (1 - ρ))

theorem deltaNet_specLe_and_action {N : ℕ} {α β : ℝ} (k : Fin N → ℝ)
    (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hk : dotProduct k k ≤ 1) :
    SpecLe (deltaNetMat α β k) α ∧
    (∀ v : Fin N → ℝ, dotProduct k v = 0 → (deltaNetMat α β k).mulVec v = α • v) ∧
    (dotProduct k k = 1 → (deltaNetMat α β k).mulVec k = (α * (1 - β)) • k)

theorem selSSM_common_lyapunov_stability {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) {m M γ : ℝ}
    (hm : 0 < m) (hM : m ≤ M) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlo : ∀ v : Fin N → ℝ, m * dotProduct v v ≤ dotProduct v (P.mulVec v))
    (hhi : ∀ v : Fin N → ℝ, dotProduct v (P.mulVec v) ≤ M * dotProduct v v)
    (hdec : ∀ t (v : Fin N → ℝ),
      dotProduct ((A t).mulVec v) (P.mulVec ((A t).mulVec v)) ≤
        γ ^ 2 * dotProduct v (P.mulVec v)) :
    (∀ j t, j ≤ t → SpecLe (selProd A j t) (Real.sqrt (M / m) * γ ^ (t - j))) ∧
    (∀ (u : ℕ → Fin N → ℝ) (U : ℝ) (t : ℕ), 0 ≤ U →
      (∀ j ≤ t, Real.sqrt (dotProduct (u j) (u j)) ≤ U) →
      Real.sqrt (dotProduct (selState A u t) (selState A u t)) ≤
        Real.sqrt (M / m) * U / (1 - γ))

theorem spectral_radius_lt_one_noncommuting_explosion :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 2], ![0, 0]]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![2, 0]]
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t => if Even t then A₁ else A₀
    A₀ * A₀ = 0 ∧ A₁ * A₁ = 0 ∧ A₀ * A₁ ≠ A₁ * A₀ ∧
    ∀ k : ℕ, (selProd A 0 (2 * k)).mulVec ![1, 0] = ![(4 : ℝ) ^ k, 0] ∧
      dotProduct ((selProd A 0 (2 * k)).mulVec ![1, 0])
        ((selProd A 0 (2 * k)).mulVec ![1, 0]) = (16 : ℝ) ^ k

theorem hasDerivAt_moeTaskLoss_plus_aux {E : ℕ} (hE : 0 < E) (lam : ℝ)
    (r s : Fin E → ℝ) (e : Fin E) :
    let p := moeRouter s
    let rBar := ∑ k : Fin E, p k * r k
    let pBar := ∑ k : Fin E, p k * p k
    HasDerivAt
      (fun t : ℝ =>
        moeTaskLoss r (moeRouter (Function.update s e (s e + t))) +
          lam * moeAuxLoss p (moeRouter (Function.update s e (s e + t))))
      (-(p e * (r e - rBar)) + lam * (E : ℝ) * p e * (p e - pBar)) 0

theorem moe_no_aux_self_reinforcing_collapse {E : ℕ} (hE : 2 ≤ E) {η : ℝ} (hη : 0 < η)
    (s₀ : Fin E → ℝ) (e₀ : Fin E) (hlead : ∀ e : Fin E, e ≠ e₀ → s₀ e < s₀ e₀) :
    let s : ℕ → Fin E → ℝ := fun t => (moeNoAuxSelfStep η)^[t] s₀
    (∀ t e, e ≠ e₀ → s t e < s t e₀ ∧ s t e₀ - s t e < s (t + 1) e₀ - s (t + 1) e) ∧
    (∀ M : ℝ, ∃ T : ℕ, ∀ t ≥ T, ∀ e : Fin E, e ≠ e₀ → M ≤ s t e₀ - s t e) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, 1 - ε ≤ moeRouter (s t) e₀) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ T : ℕ, ∀ t ≥ T, (E : ℝ) * (1 - ε) ^ 2 ≤ moeAuxLoss (moeRouter (s t)) (moeRouter (s t)))

theorem moeKL_l2_sandwich {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) :
    let p := moeRouter s
    (2 * (E : ℝ))⁻¹ * ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 ≤ moeKL s ∧
    moeKL s ≤ ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 / p k ∧
    0 ≤ moeKL s ∧
    (moeKL s = 0 ↔ ∀ k : Fin E, p k = (E : ℝ)⁻¹)

theorem moe_aux_global_exp_convergence {E : ℕ} (hE : 0 < E) (s₀ : Fin E → ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη_le : η ≤ (4 * (E : ℝ))⁻¹) :
    let s : ℕ → Fin E → ℝ := fun t => (moeRouterStep η 1 0)^[t] s₀
    let c₀ : ℝ := ((E : ℝ)⁻¹) ^ E * Real.exp (-(E : ℝ) * moeKL s₀)
    0 < c₀ ∧ 0 ≤ 1 - η * (E : ℝ) * c₀ ^ 2 / 2 ∧
    (∀ t, moeKL (s (t + 1)) ≤ moeKL (s t) -
      (η * (E : ℝ) / 2) * ∑ k : Fin E, moeRouter (s t) k *
        (moeRouter (s t) k - ∑ j : Fin E, moeRouter (s t) j * moeRouter (s t) j) ^ 2) ∧
    (∀ t k, c₀ ≤ moeRouter (s t) k) ∧
    (∀ t, moeKL (s t) ≤ (1 - η * (E : ℝ) * c₀ ^ 2 / 2) ^ t * moeKL s₀) ∧
    (∀ t, moeAuxLoss (moeRouter (s t)) (moeRouter (s t)) - 1 ≤
      2 * (E : ℝ) ^ 2 * (1 - η * (E : ℝ) * c₀ ^ 2 / 2) ^ t * moeKL s₀)

theorem moe_aux_starved_expert_revival {E : ℕ} (hE : 2 ≤ E) {η lam R : ℝ}
    (hη : 0 < η) (hR : 0 ≤ R) (hlam : 2 * R < lam)
    (r s : Fin E → ℝ) (hrange : ∀ i j : Fin E, r i - r j ≤ R)
    (j : Fin E) (hstarve : moeRouter s j ≤ (2 * (E : ℝ))⁻¹) :
    s j + η * moeRouter s j * (lam / 2 - R) ≤ moeRouterStep η lam r s j ∧
    s j < moeRouterStep η lam r s j

theorem moe_aux_stationary_balance {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (_hR : 0 ≤ R)
    (r s : Fin E → ℝ) (hrange : ∀ i j : Fin E, r i - r j ≤ R)
    (hstat : moeRouterStep η lam r s = s) :
    (∀ e : Fin E, (1 - R / lam) * (E : ℝ)⁻¹ ≤ moeRouter s e) ∧
    (∀ i j : Fin E, moeRouter s i - moeRouter s j ≤ R / (lam * (E : ℝ)))

theorem a37_selective_ssm_witness :
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 2], ![0, 0]]
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![1/4, 5/4], ![0, 0]]
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i => if i = 0 then B₀ else B₁
    (dotProduct ((selProd (fun t => if Even t then ![![0, 0], ![2, 0]] else ![![0, 2], ![0, 0]])
        0 10).mulVec ![1, 0])
      ((selProd (fun t => if Even t then ![![0, 0], ![2, 0]] else ![![0, 2], ![0, 0]])
        0 10).mulVec ![1, 0]) = 1048576) ∧
    (B₀ * B₁ ≠ B₁ * B₀ ∧
      1 < dotProduct (B₀.mulVec ![0, 1]) (B₀.mulVec ![0, 1]) ∧
      1 < dotProduct (B₁.mulVec ![0, 1]) (B₁.mulVec ![0, 1]) ∧
      ∀ (σ : ℕ → Fin 2) (j t : ℕ), j ≤ t →
        SpecLe (selProd (fun m => B (σ m)) j t) (4 * (1 / 2 : ℝ) ^ (t - j))) ∧
    (SpecLe (deltaNetMat (1 / 2) 1 ![1, 0]) (1 / 2) ∧
      (deltaNetMat (1 / 2) 1 ![1, 0]).mulVec ![1, 0] = 0 ∧
      (deltaNetMat (1 / 2) 1 ![1, 0]).mulVec ![0, 1] = ![0, 1 / 2] ∧
      (deltaNetMat (1 / 2) 2 ![1, 0]).mulVec ![1, 0] = ![-1 / 2, 0])

theorem a37_learned_moe_witness :
    let c₀ : ℝ := ((2 : ℝ)⁻¹) ^ 2 * Real.exp (-2 * moeKL (![1, 0] : Fin 2 → ℝ))
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ T : ℕ, ∀ t ≥ T,
        1 - ε ≤ moeRouter ((moeNoAuxSelfStep 1)^[t] ![1, 0]) 0 ∧
        2 * (1 - ε) ^ 2 ≤ moeAuxLoss (moeRouter ((moeNoAuxSelfStep 1)^[t] ![1, 0]))
          (moeRouter ((moeNoAuxSelfStep 1)^[t] ![1, 0]))) ∧
    (0 < c₀ ∧ ∀ t : ℕ,
      moeKL ((moeRouterStep (1 / 8) 1 0)^[t] ![1, 0]) ≤
        (1 - c₀ ^ 2 / 8) ^ t * moeKL (![1, 0] : Fin 2 → ℝ) ∧
      moeAuxLoss (moeRouter ((moeRouterStep (1 / 8) 1 0)^[t] ![1, 0]))
        (moeRouter ((moeRouterStep (1 / 8) 1 0)^[t] ![1, 0])) - 1 ≤
        8 * (1 - c₀ ^ 2 / 8) ^ t * moeKL (![1, 0] : Fin 2 → ℝ)) ∧
    (moeRouter (![2, 0] : Fin 2 → ℝ) 1 ≤ (4 : ℝ)⁻¹ ∧
      (![2, 0] : Fin 2 → ℝ) 1 < moeRouterStep (1 / 10) 3 ![1, 0] ![2, 0] 1 ∧
      ∀ s : Fin 2 → ℝ, moeRouterStep (1 / 10) 3 ![1, 0] s = s →
        (∀ e : Fin 2, (1 / 3 : ℝ) ≤ moeRouter s e) ∧
        (∀ i j : Fin 2, moeRouter s i - moeRouter s j ≤ (1 / 6 : ℝ)))

```

### `M30` — M30 (`M-1` | `M01 × M02 × E08`): — Multi-Step Finite-Width `μP` Macroscopic Closure, Exact Width Transfer & Nonlinear NTK Freezing
*File*: `TheoryLab/NNSubRiemannian/M30MuPMultiStepFeatureEvolution.lean` (748 lines | 4 theorems, 2 lemmas, 6 defs)

**Definitions**: `MacroState`, `extractMacro`, `mupMacroStep`, `mupNetStep`, `ntkNonlinearStep`, `featKernel`

```lean
theorem mup_multistep_exact_closure {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (η : ℝ)
    (gFn : (Fin d → ℝ) → Fin d → ℝ) (a₀ : Fin N → ℝ) (W₀ : Matrix (Fin N) (Fin d) ℝ) (t : ℕ) :
    let st := (mupNetStep η gFn)^[t] (a₀, W₀)
    let ms := (mupMacroStep η gFn)^[t] (extractMacro a₀ W₀)
    extractMacro st.1 st.2 = ms ∧
    ∀ x : Fin d → ℝ, dotProduct st.1 (st.2.mulVec x) / (N : ℝ) = dotProduct ms.p x

theorem mup_exact_width_transfer {N₁ N₂ d : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hd : 0 < d)
    (η : ℝ) (gFn : (Fin d → ℝ) → Fin d → ℝ)
    (a₁ : Fin N₁ → ℝ) (W₁ : Matrix (Fin N₁) (Fin d) ℝ)
    (a₂ : Fin N₂ → ℝ) (W₂ : Matrix (Fin N₂) (Fin d) ℝ)
    (hinit : extractMacro a₁ W₁ = extractMacro a₂ W₂) (t : ℕ) :
    let s₁ := (mupNetStep η gFn)^[t] (a₁, W₁)
    let s₂ := (mupNetStep η gFn)^[t] (a₂, W₂)
    extractMacro s₁.1 s₁.2 = extractMacro s₂.1 s₂.2 ∧
    ∀ x : Fin d → ℝ,
      dotProduct s₁.1 (s₁.2.mulVec x) / (N₁ : ℝ) =
      dotProduct s₂.1 (s₂.2.mulVec x) / (N₂ : ℝ)

theorem ntk_nonlinear_multistep_kernel_freeze {N d n T : ℕ}
    (hN : 0 < N) (hd : 0 < d) (hn : 0 < n)
    (σ σ' : ℝ → ℝ) {Lσ R B A₀ W₀ η : ℝ}
    (hLσ : 0 ≤ Lσ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hA₀ : 0 ≤ A₀) (hW₀ : 0 ≤ W₀) (hη : 0 ≤ η)
    (hσ0 : σ 0 = 0)
    (hσ_deriv : ∀ z : ℝ, HasDerivAt σ (σ' z) z)
    (hσ'_bd : ∀ z : ℝ, |σ' z| ≤ Lσ)
    (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (hX : ∀ i : Fin n, rmsNormSq (X i) ≤ R ^ 2)
    (a₀ : Fin N → ℝ) (W₀_mat : Fin N → Fin d → ℝ)
    (ha₀ : ∀ j : Fin N, |a₀ j| ≤ A₀)
    (hW₀_mat : ∀ j : Fin N, dotProduct (W₀_mat j) (W₀_mat j) ≤ W₀ ^ 2)
    (hbud_a : η * (T : ℝ) * B * Lσ * (W₀ + 1) * Real.sqrt (d : ℝ) * R / Real.sqrt (N : ℝ) ≤ A₀)
    (hbud_w : 2 * η * (T : ℝ) * A₀ * Lσ * B * Real.sqrt (d : ℝ) * R / Real.sqrt (N : ℝ) ≤ 1)
    (hloss : ∀ t : ℕ, t < T →
      let st := (ntkNonlinearStep σ σ' X y η)^[t] (a₀, W₀_mat)
      (∑ i : Fin n,
        ((∑ j : Fin N, st.1 j * σ (dotProduct (st.2 j) (X i))) / Real.sqrt (N : ℝ) - y i) ^ 2) /
        (n : ℝ) ≤ B ^ 2) :
    let traj := fun t : ℕ => (ntkNonlinearStep σ σ' X y η)^[t] (a₀, W₀_mat)
    let Cw := 2 * η * A₀ * Lσ * B * Real.sqrt (d : ℝ) * R / Real.sqrt (N : ℝ)
    let Ca := η * B * Lσ * (W₀ + 1) * Real.sqrt (d : ℝ) * R / Real.sqrt (N : ℝ)
    ∀ t : ℕ, t ≤ T →
      (∀ j : Fin N, |((traj t).1 j) - a₀ j| ≤ (t : ℝ) * Ca) ∧
      (∀ j : Fin N, dotProduct ((traj t).2 j - W₀_mat j) ((traj t).2 j - W₀_mat j) ≤
        ((t : ℝ) * Cw) ^ 2) ∧
      (∀ i₁ i₂ : Fin n, |featKernel σ X (traj t).2 i₁ i₂ - featKernel σ X W₀_mat i₁ i₂| ≤
        2 * Lσ ^ 2 * (W₀ + 1) * (d : ℝ) * R ^ 2 * ((t : ℝ) * Cw))

theorem m30_mup_ntk_sp_witness {N : ℕ} (hN : 0 < N) :
    let gFn : (Fin 1 → ℝ) → Fin 1 → ℝ := fun p _ => 1 - p 0
    let a₀ : Fin N → ℝ := fun _ => 1
    let W₀ : Matrix (Fin N) (Fin 1) ℝ := 0
    let s1 := mupNetStep (1 / 2) gFn (a₀, W₀)
    let s2 := (mupNetStep (1 / 2) gFn)^[2] (a₀, W₀)
    let W_ntk1 : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun _ _ => (1 / 2) / Real.sqrt (N : ℝ)
    let W_sp1 : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun _ _ => (1 / 2 : ℝ)
    (extractMacro s1.1 s1.2).p 0 = 1 / 2 ∧
    (extractMacro s1.1 s1.2).H 0 0 = 1 / 4 ∧
    (extractMacro s2.1 s2.2).α = 81 / 64 ∧
    (extractMacro s2.1 s2.2).p 0 = 27 / 32 ∧
    (extractMacro s2.1 s2.2).H 0 0 = 9 / 16 ∧
    (extractMacro a₀ W_ntk1).H 0 0 = 1 / (4 * (N : ℝ)) ∧
    dotProduct a₀ (W_sp1.mulVec (fun _ => 1)) = (N : ℝ) / 2

```

### `D36` — D36 (`D-5`, `D-4` | `D01 × D30 × E04`): — End-to-End Two-Stage Dynamical Grokking Transition Under Full-Batch GD + Weight Decay
*File*: `TheoryLab/NNSubRiemannian/D36GrokkingDynamicalTransition.lean` (1855 lines | 12 theorems, 6 lemmas, 10 defs)

**Definitions**: `GrokParams`, `grokNet`, `grokTrainLoss`, `grokLoss`, `grokTestLoss`, `grokFullStep`, `grokRedStep`, `signGauge`, `modParityFeature`, `xorPairFeature`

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

### `O38` — O38 (`O-3` | `O01 × O05 × E08`): — Non-Commuting Curvature Under Stateful Adaptive Preconditioning (`RMSProp` / `Adam`)
*File*: `TheoryLab/NNSubRiemannian/O38NonCommutingAdam.lean` (846 lines | 6 theorems, 1 lemmas, 4 defs)

**Definitions**: `diagPrecond`, `rot2Hess`, `rmspropStep`, `adamEma`

```lean
theorem flat_eigenmode_diag_precond_lower {d : ℕ} (hd : 0 < d)
    (H : Matrix (Fin d) (Fin d) ℝ) (D : Fin d → ℝ) (hD : ∀ i, 0 < D i)
    (uMax uMin : Fin d → ℝ) {lamMax lamMin c : ℝ}
    (hc : 0 < c) (hlamMin : 0 < lamMin)
    (hMax_eig : H.mulVec uMax = lamMax • uMax)
    (hMin_eig : H.mulVec uMin = lamMin • uMin)
    (hMax_flat : ∀ i, uMax i ^ 2 = c)
    (hMin_flat : ∀ i, uMin i ^ 2 = c) :
    let S := diagPrecond D H
    let wMax : Fin d → ℝ := fun i => Real.sqrt (D i) * uMax i
    let wMin : Fin d → ℝ := fun i => Real.sqrt (D i) * uMin i
    0 < dotProduct wMax wMax ∧
    0 < dotProduct wMin wMin ∧
    dotProduct wMax (S.mulVec wMax) / dotProduct wMax wMax =
      lamMax * ((d : ℝ) * c) / (c * ∑ i : Fin d, D i) ∧
    dotProduct wMin (S.mulVec wMin) / dotProduct wMin wMin =
      lamMin * ((d : ℝ) * c) / (c * ∑ i : Fin d, D i) ∧
    (dotProduct wMax (S.mulVec wMax) / dotProduct wMax wMax) /
      (dotProduct wMin (S.mulVec wMin) / dotProduct wMin wMin) = lamMax / lamMin

theorem rotated_2d_jacobi_cond_exact (θ : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) :
    let H := rot2Hess θ κ
    let h00 := H 0 0
    let h11 := H 1 1
    let ρ := H 0 1 / Real.sqrt (h00 * h11)
    let S := diagPrecond ![h00, h11] H
    let κEff := (1 + |ρ|) / (1 - |ρ|)
    0 < h00 ∧ 0 < h11 ∧
    S = ![![1, ρ], ![ρ, 1]] ∧
    |ρ| < 1 ∧
    S.mulVec ![1, 1] = (1 + ρ) • ![1, 1] ∧
    S.mulVec ![1, -1] = (1 - ρ) • ![1, -1] ∧
    1 + ((κ - 1) ^ 2 / (4 * κ)) * Real.sin (2 * θ) ^ 2 ≤ κEff ∧
    κEff ≤ κ

theorem rmsprop_noncommuting_global_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L η β₂ ε VMax : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η) (hη : η ≤ ε / L)
    (hβ0 : 0 ≤ β₂) (hβ1 : β₂ < 1) (hε : 0 < ε)
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ v₀ : Fin d → ℝ) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hVMax_v : ∀ i, v₀ i ≤ VMax)
    (hVMax_g : L * dotProduct x₀ (H.mulVec x₀) ≤ VMax) :
    let f : (Fin d → ℝ) → ℝ := fun x => (1 / 2 : ℝ) * dotProduct x (H.mulVec x)
    let traj : ℕ → (Fin d → ℝ) × (Fin d → ℝ) := fun t => (rmspropStep H η β₂ ε)^[t] (x₀, v₀)
    (∀ t i, 0 ≤ (traj t).2 i ∧ (traj t).2 i ≤ VMax) ∧
    (∀ t, f (traj (t + 1)).1 ≤ f (traj t).1) ∧
    (∀ t, f (traj t).1 ≤ (1 - η * μ / (Real.sqrt VMax + ε)) ^ t * f x₀)

theorem adam_ema_step_bound {β₁ β₂ ε : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hγ : β₁ ^ 2 < β₂) (hε : 0 < ε) (g : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    let mHat := adamEma β₁ g t / (1 - β₁ ^ t)
    let vHat := adamEma β₂ (fun s => g s ^ 2) t / (1 - β₂ ^ t)
    0 ≤ vHat ∧
    |mHat| / (Real.sqrt vHat + ε) ≤
      ((1 - β₁) / (1 - β₁ ^ t)) *
        Real.sqrt ((1 - β₂ ^ t) / ((1 - β₂) * (1 - β₁ ^ 2 / β₂)))

theorem rmsprop_rotated_flat_mode_stall {κ η β₂ ε c w vStar : ℝ}
    (hη : 0 ≤ η) (hβ0 : 0 ≤ β₂) (hβ1 : β₂ < 1) (hε : 0 < ε)
    (hw : 0 < w) (hgap : w < κ * c) (hv : 0 ≤ vStar) :
    let H := rot2Hess (Real.pi / 4) κ
    let st' := rmspropStep H η β₂ ε (![c + w, c - w], ![vStar, vStar])
    let w' := (st'.1 0 - st'.1 1) / 2
    w * (1 - η / (Real.sqrt (1 - β₂) * (κ * c - w) + ε)) ≤ w'

theorem o38_noncommuting_adam_witness :
    let H100 := rot2Hess (Real.pi / 4) 100
    (∀ D : Fin 2 → ℝ, (∀ i, 0 < D i) →
      let S := diagPrecond D H100
      let wMax : Fin 2 → ℝ := fun i => Real.sqrt (D i) * ![1, 1] i
      let wMin : Fin 2 → ℝ := fun i => Real.sqrt (D i) * ![1, -1] i
      (dotProduct wMax (S.mulVec wMax) / dotProduct wMax wMax) /
        (dotProduct wMin (S.mulVec wMin) / dotProduct wMin wMin) = 100) ∧
    (98 / 100 : ℝ) <
      ((rmspropStep H100 (1 / 2) (3 / 4) (1 / 100) (![2, 0], ![0, 0])).1 0 -
        (rmspropStep H100 (1 / 2) (3 / 4) (1 / 100) (![2, 0], ![0, 0])).1 1) / 2 ∧
    (rmspropStep ![![100, 0], ![0, 1]] (1 / 2) (3 / 4) (1 / 100) (![1, 1], ![0, 0])).1 1 <
      1 / 10 ∧
    (let H5 := rot2Hess (Real.pi / 4) 5
     ∀ t : ℕ,
       (1 / 2 : ℝ) * dotProduct ((rmspropStep H5 (1 / 500) (3 / 4) (1 / 100))^[t] (![1, 0], ![0, 0])).1
         (H5.mulVec ((rmspropStep H5 (1 / 500) (3 / 4) (1 / 100))^[t] (![1, 0], ![0, 0])).1) ≤
       (1 - (1 / 500 : ℝ) / (Real.sqrt 25 + 1 / 100)) ^ t * ((1 / 2 : ℝ) * dotProduct ![1, 0] (H5.mulVec ![1, 0])))

```

### `A36` — A36 (`A-3` | `A03 × A06 × E05 × E08`): — Trained Deep Residual Stack Signal & Gradient Conditioning Along Gradient Flow and Finite-Step GD
*File*: `TheoryLab/NNSubRiemannian/A36TrainedResNetConditioning.lean` (1959 lines | 12 theorems, 25 lemmas, 9 defs)

**Definitions**: `partialLinear`, `resLoss`, `resGrad`, `resGDStep`, `resGDTraj`, `nonlinearResLayer`, `nonlinearResFlow`, `nonlinearResLayerJac`, `nonlinearResJac`

```lean
theorem prod_sub_one_specLe {L d : ℕ} (B : Fin L → Matrix (Fin d) (Fin d) ℝ) {b : ℝ}
    (_hb : 0 ≤ b) (hB : ∀ k, SpecLe (B k) b) :
    (∀ (i : ℕ) (hi : i ≤ L),
      SpecLe (prefixProd (L

theorem prefixProd_taylor_frob_le {L d : ℕ} (A Δ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    {a b f : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (hA : ∀ k, SpecLe (A k) a) (hΔs : ∀ k, SpecLe (Δ k) b) (hΔf : ∀ k, frobNorm (Δ k) ≤ f) :
    ∀ (i : ℕ) (hi : i ≤ L),
      frobNorm (prefixProd (L

theorem prefixProd_taylor_spec_le {L d : ℕ} (A Δ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ k, SpecLe (A k) a) (hΔ : ∀ k, SpecLe (Δ k) b) :
    ∀ (i : ℕ) (hi : i ≤ L),
      SpecLe (prefixProd (L

theorem resFlow_balanced_conditioning {m d : ℕ} (α : ℝ)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ)
    (U : ℝ → Matrix (Fin d) (Fin d) ℝ)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hinit : W t₀ = 0)
    (hflow : ∀ τ ∈ s, ∀ k a b,
      HasDerivAt (fun r => W r k a b) (resHorizStep α (W τ) (U τ) k a b) τ)
    {cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : cLo ≤ cHi)
    (hR : ∀ v : Fin d → ℝ,
      cLo ^ 2 * dotProduct v v ≤
        dotProduct ((resRealize α (W t)).mulVec v) ((resRealize α (W t)).mulVec v) ∧
      dotProduct ((resRealize α (W t)).mulVec v) ((resRealize α (W t)).mulVec v) ≤
        cHi ^ 2 * dotProduct v v) :
    (∀ j : Fin m, resImbalance α (W t) j = 0) ∧
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ m + 1) (v : Fin d → ℝ),
      cLo ^ (2 * (ℓ : ℝ) / ((m + 1 : ℕ) : ℝ)) * dotProduct v v ≤
        dotProduct ((prefixProd (L

theorem hasDerivAt_resLoss_entry {L d : ℕ} (α : ℝ) (Y : Matrix (Fin d) (Fin d) ℝ)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) (k₀ : Fin L) (a₀ b₀ : Fin d) :
    HasDerivAt (fun τ : ℝ => resLoss α Y (fun k =>
        if k = k₀ then W k + τ • Matrix.single a₀ b₀ (1 : ℝ) else W k))
      (resGrad α Y W k₀ a₀ b₀) 0

theorem resGD_scaling_invariance {L d : ℕ} (hL : 0 < L)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (s : ℝ) (Y : Matrix (Fin d) (Fin d) ℝ) :
    ∀ t : ℕ,
      resWeights α₁ (resGDTraj (L

theorem resGD_uniform_depth_convergence_and_conditioning {L d : ℕ} (hL : 0 < L)
    {α δ s : ℝ} (hα : 0 < α) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 40) (hs0 : 0 < s) (hs : s ≤ 1 / 2)
    (Y : Matrix (Fin d) (Fin d) ℝ) (hY : SpecLe (Y - 1) δ) :
    let η := s / ((L : ℝ) * α ^ 2)
    let W := resGDTraj (L := L) α η Y
    ∀ t : ℕ,
      SpecLe (resRealize α (W t) - Y) ((1 - s / 2) ^ t * δ) ∧
      frobNorm (resRealize α (W t) - Y) ≤ (1 - s / 2) ^ t * frobNorm (1 - Y) ∧
      (∀ k : Fin L, SpecLe (W t k) (1 / (16 * (L : ℝ) * α))) ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (v : Fin d → ℝ),
        (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤
          Real.sqrt (dotProduct ((prefixProd (L

theorem hasFDerivAt_nonlinearResFlow {L d : ℕ} (α : ℝ) (σ σ' : ℝ → ℝ)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (W : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    ∀ (ℓ₁ n : ℕ) (h : ℓ₁ + n ≤ L) (x : Fin d → ℝ),
      HasFDerivAt (nonlinearResFlow α σ W ℓ₁ n h)
        ((nonlinearResJac α σ σ' W ℓ₁ n h x).mulVecLin.toContinuousLinearMap) x

theorem nonlinearRes_signal_and_jacobian_conditioning {L d : ℕ} (hL : 0 < L)
    (α : ℝ) (hα : 0 < α) (σ σ' : ℝ → ℝ)
    (hσ0 : σ 0 = 0) (hσd : ∀ z, HasDerivAt σ (σ' z) z)
    {Lσ R : ℝ} (hLσ : 0 ≤ Lσ) (hR : 0 ≤ R) (hRL : R * Lσ ≤ 1 / 16)
    (hσb : ∀ z, |σ' z| ≤ Lσ)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ k, SpecLe (W k) (R / (α * (L : ℝ)))) :
    let c := R * Lσ
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (x : Fin d → ℝ),
      (14 / 15 : ℝ) * Real.sqrt (dotProduct x x) ≤
        Real.sqrt (dotProduct (nonlinearResFlow α σ W 0 ℓ (by omega) x)
          (nonlinearResFlow α σ W 0 ℓ (by omega) x)) ∧
      Real.sqrt (dotProduct (nonlinearResFlow α σ W 0 ℓ (by omega) x)
          (nonlinearResFlow α σ W 0 ℓ (by omega) x)) ≤
        (16 / 15 : ℝ) * Real.sqrt (dotProduct x x)) ∧
    (∀ (ℓ₁ n : ℕ) (h : ℓ₁ + n ≤ L) (x v : Fin d → ℝ),
      let J := nonlinearResJac α σ σ' W ℓ₁ n h x
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ∧
      Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v) ∧
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ∧
      Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v))

theorem tanhRes_signal_and_jacobian_conditioning {L d : ℕ} (hL : 0 < L)
    (α : ℝ) (hα : 0 < α) (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ k, SpecLe (W k) (1 / (16 * α * (L : ℝ)))) :
    let σ' := fun z : ℝ => (Real.cosh z ^ 2)⁻¹
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (x : Fin d → ℝ),
      (14 / 15 : ℝ) * Real.sqrt (dotProduct x x) ≤
        Real.sqrt (dotProduct (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)
          (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)) ∧
      Real.sqrt (dotProduct (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)
          (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)) ≤
        (16 / 15 : ℝ) * Real.sqrt (dotProduct x x)) ∧
    (∀ (ℓ₁ n : ℕ) (h : ℓ₁ + n ≤ L) (x v : Fin d → ℝ),
      let J := nonlinearResJac α Real.tanh σ' W ℓ₁ n h x
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ∧
      Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v) ∧
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ∧
      Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v))

theorem resGD_unscaled_alpha_one_explosion {L d : ℕ} (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) :
    resRealize (L

theorem a36_trained_resnet_witness :
    let E01 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 40 : ℝ) • E01
    let W2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := resGDTraj (1 / 2) 1 Y 2
    SpecLe (Y - 1) (1 / 40) ∧
    (∀ (L : ℕ), 0 < L → ∀ t : ℕ,
      SpecLe (resRealize (L

```
