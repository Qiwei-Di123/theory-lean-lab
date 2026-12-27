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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `3b522b6`, committed `2026-12-27 20:06:27 +0000`)
- **Generated**: `2026-12-27 20:11 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 205 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `205` Lean files (`142,182` lines), **`1332`** public `theorem` declarations, **`452`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=43 (Architecture) | `O`=43 (Optimizers) | `D`=43 (Dynamics & Generalization) | `M`=43 (Macro Effective Theory) | Base=2

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `A43` — A43 (`A-9` | Level-2 Deepening): Contractive DEQ Parameter Sensitivity, — Anchored vs. Collapsing Looped Attention & PonderNet Geometric Halting Budget Law
*File*: `TheoryLab/NNSubRiemannian/A43DEQSensitivityAnchoredAttentionAndPonderNet.lean` (849 lines | 4 theorems, 0 lemmas, 10 defs)

**Definitions**: `supNorm`, `vecMax`, `vecMin`, `vecSpan`, `attnMul`, `anchorStep`, `dirEnergy`, `ponderSurvive`, `ponderProb`, `bernKL`

```lean
theorem contractive_deq_param_sensitivity_and_ift
    {Θ E : Type*} [SeminormedAddCommGroup Θ] [SeminormedAddCommGroup E]
    (f : Θ → E → E) (zStar : Θ → E) {L Lθ : ℝ}
    (hL0 : 0 ≤ L) (hL1 : L < 1) (hLθ : 0 ≤ Lθ)
    (hcontr : ∀ θ z₁ z₂, ‖f θ z₁ - f θ z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip : ∀ θ₁ θ₂ z, ‖f θ₁ z - f θ₂ z‖ ≤ Lθ * ‖θ₁ - θ₂‖)
    (hfix : ∀ θ, f θ (zStar θ) = zStar θ) :
    (∀ θ z, f θ z = z → ‖z - zStar θ‖ = 0) ∧
    (∀ θ₁ θ₂, ‖zStar θ₁ - zStar θ₂‖ ≤ (Lθ / (1 - L)) * ‖θ₁ - θ₂‖) ∧
    (∀ θ₁ θ₂ (k : ℕ),
      ‖(f θ₂)^[k] (zStar θ₁) - zStar θ₂‖ ≤ L ^ k * ((Lθ / (1 - L)) * ‖θ₁ - θ₂‖)) ∧
    (∀ (θ : ℕ → Θ) (z : ℕ → E) (η G : ℝ), 0 ≤ η → 0 ≤ G →
      (∀ t, z (t + 1) = f (θ (t + 1)) (z t)) →
      (∀ t, ‖θ (t + 1) - θ t‖ ≤ η * G) →
      ∀ t : ℕ, ‖z t - zStar (θ t)‖ ≤
        L ^ t * ‖z 0 - zStar (θ 0)‖ + Lθ * η * G / (1 - L) ^ 2) ∧
    (∀ θ₁ θ₂, 0 < ‖θ₁ - θ₂‖ → ‖zStar θ₁ - zStar θ₂‖ / ‖θ₁ - θ₂‖ ≤ Lθ / (1 - L)) ∧
    (∀ (g : ℝ → ℝ) (J b θ h : ℝ), J ≠ 1 → h ≠ 0 →
      (∀ u, g u = J * g u + u * b) →
      (g (θ + h) - g θ) / h = (1 - J)⁻¹ * b)

theorem looped_attention_anchoring_vs_collapse
    {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hAnn : ∀ i j, 0 ≤ A i j) (hArow : ∀ i, ∑ j : Fin n, A i j = 1) :
    (∀ γ : ℝ, 0 < γ → (∀ i j, γ ≤ A i j) →
      (n : ℝ) * γ ≤ 1 ∧
      (∀ v : Fin n → ℝ, vecSpan hn (attnMul A v) ≤ (1 - (n : ℝ) * γ) * vecSpan hn v) ∧
      (∀ h0 : Fin n → ℝ, ∀ t : ℕ,
        vecSpan hn ((attnMul A)^[t] h0) ≤ (1 - (n : ℝ) * γ) ^ t * vecSpan hn h0) ∧
      (∀ h0 : Fin n → ℝ, Tendsto (fun t : ℕ => vecSpan hn ((attnMul A)^[t] h0)) atTop (𝓝 0))) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 →
      (∀ h0 v₁ v₂ : Fin n → ℝ,
        supNorm hn (fun i => anchorStep α A h0 v₁ i - anchorStep α A h0 v₂ i) ≤
          (1 - α) * supNorm hn (fun i => v₁ i - v₂ i)) ∧
      (∀ h0 hStar v0 : Fin n → ℝ, anchorStep α A h0 hStar = hStar →
        (∀ t : ℕ, supNorm hn (fun i => (anchorStep α A h0)^[t] v0 i - hStar i) ≤
          (1 - α) ^ t * supNorm hn (fun i => v0 i - hStar i)) ∧
        Tendsto (fun t : ℕ => supNorm hn (fun i => (anchorStep α A h0)^[t] v0 i - hStar i))
          atTop (𝓝 0)) ∧
      (∀ h0 h0' hStar hStar' : Fin n → ℝ,
        anchorStep α A h0 hStar = hStar →
        anchorStep α A h0' hStar' = hStar' →
        (α / (2 - α)) * supNorm hn (fun i => h0 i - h0' i) ≤
          supNorm hn (fun i => hStar i - hStar' i))) ∧
    (∀ α β : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
      let Alazy : Matrix (Fin n) (Fin n) ℝ :=
        fun i j => (if i = j then 1 - β else 0) + β / (n : ℝ)
      let c := fun t : ℕ => α / (α + β - α * β) +
        (1 - α / (α + β - α * β)) * ((1 - α) * (1 - β)) ^ t
      (∀ h0 : Fin n → ℝ,
        (α = 0 → ∀ t : ℕ, dirEnergy ((attnMul Alazy)^[t] h0) = (1 - β) ^ (2 * t) * dirEnergy h0) ∧
        (0 < α → ∀ t : ℕ, 0 < α + β - α * β →
          dirEnergy ((anchorStep α Alazy h0)^[t] h0) = (c t) ^ 2 * dirEnergy h0 ∧
          α ^ 2 * dirEnergy h0 ≤ dirEnergy ((anchorStep α Alazy h0)^[t] h0))))

theorem pondernet_geometric_halting_budget_and_kl_reg :
    (∀ (lam : ℕ → ℝ) (N : ℕ),
      (∑ k ∈ Finset.range N, ponderProb lam k) + ponderSurvive lam N = 1) ∧
    (∀ (lam : ℕ → ℝ), (∀ k, 0 ≤ lam k ∧ lam k ≤ 1) →
      ∀ N : ℕ, 0 ≤ ponderSurvive lam N ∧ ponderSurvive lam N ≤ 1 ∧
        ∀ k, 0 ≤ ponderProb lam k) ∧
    (∀ (p : ℝ), 0 < p → p ≤ 1 →
      (∀ k : ℕ, ponderSurvive (fun _ => p) k = (1 - p) ^ k) ∧
      (∀ N : ℕ,
        (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => p) k) +
          (N : ℝ) * (1 - p) ^ N = (1 - (1 - p) ^ N) / p) ∧
      Tendsto (fun N : ℕ =>
        ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => p) k) atTop (𝓝 (1 / p))) ∧
    (∀ (lam : ℕ → ℝ) (pPrior : ℝ) (N : ℕ),
      0 < pPrior → pPrior < 1 →
      (∀ k, 0 ≤ lam k ∧ lam k < 1) →
      let klTot := ∑ k ∈ Finset.range N, ponderSurvive lam k * bernKL (lam k) pPrior
      0 ≤ klTot ∧ (klTot = 0 ↔ ∀ k < N, lam k = pPrior)) ∧
    (∀ (E0 β : ℝ), 0 < E0 → 0 < β →
      (β < E0 →
        let pStar := Real.sqrt (β / E0)
        0 < pStar ∧ pStar < 1 ∧ 1 / pStar = Real.sqrt (E0 / β) ∧
        E0 * pStar + β / pStar = 2 * Real.sqrt (E0 * β) ∧
        ∀ p : ℝ, 0 < p → p ≤ 1 → p ≠ pStar →
          E0 * pStar + β / pStar < E0 * p + β / p) ∧
      (E0 ≤ β → ∀ p : ℝ, 0 < p → p < 1 →
        E0 * 1 + β / 1 < E0 * p + β / p))

theorem deq_looped_ponder_a43_witness :
    ‖(2 : ℝ) * 1 - 2 * 0‖ ≤ (1 / (1 - 1 / 2)) * ‖(1 : ℝ) - 0‖ ∧
    ‖(fun z : ℝ => z / 2 + 1)^[3] 0 - 2‖ ≤ (1 / 2 : ℝ) ^ 3 * 2 ∧
    (let A : Matrix (Fin 3) (Fin 3) ℝ :=
       ![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4], ![1 / 4, 1 / 4, 1 / 2]]
     (∀ h0 : Fin 3 → ℝ, ∀ t : ℕ,
       vecSpan (by norm_num) ((attnMul A)^[t] h0) ≤ (1 / 4 : ℝ) ^ t * vecSpan (by norm_num) h0) ∧
     (∀ hStar hStar' : Fin 3 → ℝ,
       anchorStep (1 / 2) A ![1, 0, 0] hStar = hStar →
       anchorStep (1 / 2) A ![0, 0, 0] hStar' = hStar' →
       (1 / 3 : ℝ) ≤ supNorm (by norm_num) (fun i => hStar i - hStar' i))) ∧
    ponderProb (fun _ => 1 / 4) 0 + ponderProb (fun _ => 1 / 4) 1 +
      ponderSurvive (fun _ => 1 / 4) 2 = 1 ∧
    Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => 1 / 4) k) atTop (𝓝 4) ∧
    Real.sqrt ((1 : ℝ) / 16) = 1 / 4 ∧
    (16 : ℝ) * (1 / 4) + 1 / (1 / 4) = 8 ∧
    (8 : ℝ) < 16 * 1 + 1 / 1

```

### `M43` — M43 (`M-9` | Level-2 Deepening): Condorcet Majority Vote & Branching-Tree Phase Transition, — UCB1 / PUCT MCTS Regret & `d`-D Reverse-Diffusion Score-Error KL / `W₂` Contraction
*File*: `TheoryLab/NNSubRiemannian/M43CondorcetMCTSandReverseDiffusion.lean` (1018 lines | 4 theorems, 0 lemmas, 10 defs)

**Definitions**: `binTerm`, `majErr`, `majWin`, `gwExtinct`, `ucbRad`, `ucbScore`, `puctScore`, `vecSqNorm`, `gaussKLVec`, `diagGaussKL`

```lean
theorem majority_vote_condorcet_and_branching_backtracking :
    (∀ (p : ℝ) (m : ℕ), majErr p m + majWin p m = 1) ∧
    (∀ (p : ℝ) (m : ℕ), majErr p m + majErr (1 - p) m = 1) ∧
    (∀ m : ℕ, majErr (1 / 2) m = 1 / 2) ∧
    (∀ (p : ℝ) (m : ℕ), majErr p (m + 1) - majErr p m =
      (Nat.choose (2 * m + 1) m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) * (1 - 2 * p)) ∧
    (∀ (p : ℝ), 1 / 2 < p → p ≤ 1 →
      (∀ m : ℕ, majErr p m ≤ (1 - p) * (4 * p * (1 - p)) ^ m) ∧
      Tendsto (majErr p) atTop (𝓝 0) ∧
      (p < 1 → ∀ m : ℕ, 1 ≤ m → majErr p m < 1 - p ∧ p < majWin p m)) ∧
    (∀ (p : ℝ), 0 ≤ p → p < 1 / 2 →
      Tendsto (majErr p) atTop (𝓝 1) ∧
      (0 < p → ∀ m : ℕ, 1 ≤ m → 1 - p < majErr p m ∧ majWin p m < p)) ∧
    (∀ (p : ℝ) (B H : ℕ), 0 ≤ p → p ≤ 1 →
      0 ≤ gwExtinct p B H ∧ gwExtinct p B H ≤ gwExtinct p B (H + 1) ∧ gwExtinct p B H ≤ 1 ∧
      1 - gwExtinct p B H ≤ ((B : ℝ) * p) ^ H) ∧
    (∀ (p : ℝ) (B : ℕ), 0 ≤ p → p ≤ 1 → (B : ℝ) * p < 1 →
      Tendsto (fun H : ℕ => 1 - gwExtinct p B H) atTop (𝓝 0)) ∧
    (∀ (p : ℝ) (B : ℕ), 0 < p → p < 1 → 2 ≤ B → 1 < (B : ℝ) * p →
      ∃ qStar : ℝ, 0 < qStar ∧ qStar < 1 ∧ (1 - p + p * qStar) ^ B = qStar ∧
        ∀ H : ℕ, 1 - qStar ≤ 1 - gwExtinct p B H) ∧
    (∀ (p : ℝ), 1 / 2 < p → p ≤ 1 →
      let qStar := ((1 - p) / p) ^ 2
      qStar < 1 ∧ (1 - p + p * qStar) ^ 2 = qStar ∧
      ∀ H : ℕ, (2 * p - 1) / p ^ 2 ≤ 1 - gwExtinct p 2 H) ∧
    (∀ H : ℕ, 1 - gwExtinct (1 / 2) 2 H ≤ 4 / ((H : ℝ) + 4))

theorem ucb1_mcts_regret_and_optimistic_allocation
    {K : ℕ} (hK : 1 ≤ K) (iStar : Fin K) (μ : Fin K → ℝ)
    (hμ_lo : ∀ i : Fin K, 0 ≤ μ i) (hμ_hi : ∀ i : Fin K, μ i ≤ 1)
    (hopt : ∀ i : Fin K, μ i ≤ μ iStar)
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    let Δ := fun i : Fin K => μ iStar - μ i
    (∀ (i : Fin K) (μhat_i μhat_star t ni nStar : ℝ),
      1 ≤ t → 0 < ni → 0 < nStar → 0 < Δ i →
      |μhat_i - μ i| ≤ ucbRad c t ni →
      |μhat_star - μ iStar| ≤ ucbRad c t nStar →
      4 * c * Real.log t / (Δ i) ^ 2 ≤ ni →
      ucbScore μhat_i c t ni ≤ ucbScore μhat_star c t nStar ∧
      (4 * c * Real.log t / (Δ i) ^ 2 < ni →
        ucbScore μhat_i c t ni < ucbScore μhat_star c t nStar)) ∧
    (∀ (N : Fin K → ℕ),
      (∀ i ∈ Finset.univ.erase iStar, 0 < Δ i →
        (N i : ℝ) ≤ 4 * c * Real.log T / (Δ i) ^ 2 + 1) →
      ∑ i : Fin K, Δ i * (N i : ℝ) ≤
        ∑ i ∈ Finset.univ.erase iStar,
          (if 0 < Δ i then 4 * c * Real.log T / Δ i + Δ i else 0)) ∧
    (∀ (N : Fin K → ℕ),
      ∑ i : Fin K, (N i : ℝ) ≤ T →
      (∀ i : Fin K, 0 < Δ i → (N i : ℝ) ≤ 4 * c * Real.log T / (Δ i) ^ 2 + 1) →
      ∑ i : Fin K, Δ i * (N i : ℝ) ≤
        2 * Real.sqrt (4 * c * (K : ℝ) * T * Real.log T) + (K : ℝ)) ∧
    (∀ (N : Fin K → ℕ),
      (∀ i ∈ Finset.univ.erase iStar, T / (K : ℝ) ≤ (N i : ℝ)) →
      (T / (K : ℝ)) * ∑ i ∈ Finset.univ.erase iStar, Δ i ≤ ∑ i : Fin K, Δ i * (N i : ℝ)) ∧
    (∀ (Q1 Q2 P1 P2 cpuct N_tot n1 n2 : ℝ),
      0 < cpuct → 0 < N_tot → 0 ≤ n1 → 0 ≤ n2 →
      (Q1 < Q2 → puctScore Q1 P1 cpuct N_tot n1 < puctScore Q2 P1 cpuct N_tot n1) ∧
      (P1 < P2 → puctScore Q1 P1 cpuct N_tot n1 < puctScore Q1 P2 cpuct N_tot n1) ∧
      (0 < P1 → n1 < n2 → puctScore Q1 P1 cpuct N_tot n2 < puctScore Q1 P1 cpuct N_tot n1) ∧
      (puctScore Q1 P1 cpuct N_tot n1 = puctScore Q1 P2 cpuct N_tot n2 ↔
        P1 / (1 + n1) = P2 / (1 + n2)))

theorem multidim_reverse_diffusion_score_error_kl_and_w2
    {d K : ℕ} {E : Type*} [SeminormedAddCommGroup E] :
    (∀ (μ₁ μ₂ : Fin d → ℝ) (v : ℝ), 0 < v →
      0 ≤ gaussKLVec μ₁ μ₂ v ∧ (gaussKLVec μ₁ μ₂ v = 0 ↔ μ₁ = μ₂)) ∧
    (∀ (x sStar sHat : Fin d → ℝ) (h : ℝ), 0 < h →
      gaussKLVec (fun i => x i + h * (x i + 2 * sStar i))
        (fun i => x i + h * (x i + 2 * sHat i)) (2 * h) =
      h * vecSqNorm (fun i => sStar i - sHat i)) ∧
    (∀ (h εSq stepKL : Fin K → ℝ) (klPath klInit tv : ℝ),
      (∀ k, 0 ≤ h k) →
      (∀ k, stepKL k ≤ h k * εSq k) →
      klPath ≤ klInit + ∑ k : Fin K, stepKL k →
      0 ≤ klPath →
      tv ≤ Real.sqrt (klPath / 2) →
      klPath ≤ klInit + ∑ k : Fin K, h k * εSq k ∧
      tv ≤ Real.sqrt ((klInit + ∑ k : Fin K, h k * εSq k) / 2)) ∧
    (∀ (μ₀ v₀ : Fin d → ℝ) (β : ℝ), 0 < β → β < 1 → (∀ i, 0 < v₀ i) →
      (∀ T : ℕ,
        diagGaussKL (fun i => (Real.sqrt (1 - β)) ^ T * μ₀ i)
          (fun i => (1 - β) ^ T * v₀ i + (1 - (1 - β) ^ T)) ≤
        (1 - β) ^ T * diagGaussKL μ₀ v₀) ∧
      Tendsto (fun T : ℕ =>
        diagGaussKL (fun i => (Real.sqrt (1 - β)) ^ T * μ₀ i)
          (fun i => (1 - β) ^ T * v₀ i + (1 - (1 - β) ^ T))) atTop (𝓝 0)) ∧
    (∀ (F Fhat : E → E) (X Xhat : ℕ → E) (ξ : ℕ → E) (ρ h ε : ℝ),
      0 ≤ ρ → 0 ≤ h → 0 ≤ ε →
      (∀ k, X (k + 1) = F (X k) + ξ k) →
      (∀ k, Xhat (k + 1) = Fhat (Xhat k) + ξ k) →
      (∀ a b, ‖F a - F b‖ ≤ ρ * ‖a - b‖) →
      (∀ y, ‖F y - Fhat y‖ ≤ 2 * h * ε) →
      (∀ k : ℕ, ‖X k - Xhat k‖ ≤
        ρ ^ k * ‖X 0 - Xhat 0‖ + (∑ j ∈ Finset.range k, ρ ^ j) * (2 * h * ε)) ∧
      (ρ < 1 → ∀ k : ℕ,
        ‖X k - Xhat k‖ ≤ ρ ^ k * ‖X 0 - Xhat 0‖ + (1 - ρ ^ k) / (1 - ρ) * (2 * h * ε) ∧
        ‖X k - Xhat k‖ ≤ ρ ^ k * ‖X 0 - Xhat 0‖ + (2 * h * ε) / (1 - ρ)) ∧
      (1 < ρ → ∀ k : ℕ,
        ‖X k - Xhat k‖ ≤ ρ ^ k * ‖X 0 - Xhat 0‖ + (ρ ^ k - 1) / (ρ - 1) * (2 * h * ε)))

theorem reasoning_search_diffusion_m43_witness :
    majErr (3 / 4) 0 = 1 / 4 ∧
    majErr (3 / 4) 1 = 5 / 32 ∧
    majErr (1 / 4) 1 = 27 / 32 ∧
    (∀ m : ℕ, majErr (3 / 4) m ≤ (1 / 4) * (3 / 4) ^ m) ∧
    (∀ H : ℕ, 1 - gwExtinct (1 / 3) 2 H ≤ (2 / 3) ^ H) ∧
    (∀ H : ℕ, (8 / 9 : ℝ) ≤ 1 - gwExtinct (3 / 4) 2 H) ∧
    (∀ (T : ℝ) (N : Fin 2 → ℕ), 1 ≤ T →
      (N 1 : ℝ) ≤ 32 * Real.log T + 1 →
      (1 / 2 : ℝ) * (N 1 : ℝ) ≤ 16 * Real.log T + 1 / 2) ∧
    puctScore (1 / 2) (2 / 3) 2 16 3 = puctScore (1 / 2) (1 / 3) 2 16 1 ∧
    gaussKLVec (fun _ : Fin 4 => (0 : ℝ) + (1 / 10) * (0 + 2 * (1 / 10)))
      (fun _ : Fin 4 => 0) (2 * (1 / 10)) = 1 / 250 ∧
    (∑ _k : Fin 10, (1 / 10 : ℝ) * (1 / 25 : ℝ)) = 1 / 25 ∧
    (1 - (1 / 2 : ℝ) ^ 10) / (1 - (1 / 2 : ℝ)) * (1 / 25) ≤ 2 / 25 ∧
    (1 : ℝ) < ((3 / 2 : ℝ) ^ 10 - 1) / ((3 / 2 : ℝ) - 1) * (1 / 25)

```

### `O43` — O43 (`O-6` | Level-2 Deepening): Euler–Maruyama OU Variance Bias, Double-Well Kramers/Metropolis — Detailed-Balance Barrier Bounds & Heavy-Tailed Gradient Clipping Stabilization
*File*: `TheoryLab/NNSubRiemannian/O43EulerMaruyamaKramersHeavyTail.lean` (1575 lines | 4 theorems, 0 lemmas, 26 defs)

**Definitions**: `emMean`, `emVar`, `vInfEM`, `vGibbs`, `emRelBias`, `ouMean`, `ouVar`, `doubleWell`, `gibbsUnnorm`, `boltzmannDist`, `mhOff`, `mhStep`, `cutFlux`, `setMass`, `conductance`, `killedWalk`, `stayProb`, `paretoPdf`, ... (+8 more)

```lean
theorem euler_maruyama_ou_exact_moments_and_bias
    {lam σ v0 m0 : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) :
    (∀ η, emMean lam η m0 0 = m0 ∧
        ∀ k, emMean lam η m0 (k + 1) = (1 - η * lam) * emMean lam η m0 k) ∧
    (∀ t, HasDerivAt (ouMean lam m0) (-lam * ouMean lam m0 t) t) ∧
    (∀ t, HasDerivAt (ouVar lam σ v0) (-2 * lam * ouVar lam σ v0 t + σ ^ 2) t) ∧
    (∀ η, η * lam ≠ 2 →
        (1 - η * lam) ^ 2 * vInfEM lam σ η + η * σ ^ 2 = vInfEM lam σ η ∧
        ∀ k, emVar lam σ η v0 k =
          vInfEM lam σ η + ((1 - η * lam) ^ 2) ^ k * (v0 - vInfEM lam σ η)) ∧
    (∀ η, 0 < η →
        (|(1 - η * lam) ^ 2| < 1 ↔ η * lam < 2) ∧
        ((∀ w0, Tendsto (emVar lam σ η w0) atTop (𝓝 (vInfEM lam σ η))) ↔ η * lam < 2)) ∧
    (∀ η, 0 < η → η * lam = 2 →
        (∀ k, emVar lam σ η v0 k = v0 + (k : ℝ) * (η * σ ^ 2)) ∧
        Tendsto (emVar lam σ η v0) atTop atTop) ∧
    (∀ η, 2 < η * lam → 0 ≤ v0 → Tendsto (emVar lam σ η v0) atTop atTop) ∧
    (∀ η, 0 < η → η * lam < 2 →
        vInfEM lam σ η - vGibbs lam σ = σ ^ 2 * η / (2 * (2 - η * lam)) ∧
        0 < vInfEM lam σ η - vGibbs lam σ ∧
        (vInfEM lam σ η - vGibbs lam σ) / vGibbs lam σ = emRelBias lam η ∧
        (1 ≤ emRelBias lam η ↔ 1 ≤ η * lam)) ∧
    Tendsto (emRelBias lam) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (vInfEM lam σ) (𝓝[>] 0) (𝓝 (vGibbs lam σ)) ∧
    Tendsto (emRelBias lam) (𝓝[<] (2 / lam)) atTop ∧
    Tendsto (vInfEM lam σ) (𝓝[<] (2 / lam)) atTop ∧
    (∀ η, 0 < η → η * lam ≤ 1 →
        emRelBias lam η ≤ η * lam ∧
        vInfEM lam σ η - vGibbs lam σ ≤ (σ ^ 2 / 2) * η ∧
        ∀ k : ℕ,
          |emMean lam η m0 k - ouMean lam m0 (k * η)| ≤
            |m0| * (lam ^ 2 * (k * η) / 2) * η ∧
          |emVar lam σ η v0 k - ouVar lam σ v0 (k * η)| ≤
            (σ ^ 2 / 2 + |v0 - vGibbs lam σ| * lam ^ 2 * (k * η)) * η)

theorem kramers_double_well_gibbs_and_detailed_balance
    {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T)
    (hQ_nn : ∀ x y, 0 ≤ Q x y)
    (hQ_row : ∀ x, ∑ y : Fin n, Q x y = 1)
    (S : Finset (Fin n)) (x0 : Fin n) (hx0 : x0 ∈ S)
    {Emin Eb : ℝ} (hEmin : E x0 ≤ Emin) :
    (∀ x : ℝ, HasDerivAt doubleWell (x ^ 3 - x) x) ∧
    (∀ x : ℝ, HasDerivAt (fun u : ℝ => u ^ 3 - u) (3 * x ^ 2 - 1) x) ∧
    (∀ x : ℝ, x ^ 3 - x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1) ∧
    (∀ x, 0 ≤ doubleWell x ∧ (doubleWell x = 0 ↔ x = 1 ∨ x = -1)) ∧
    doubleWell 0 = 1 / 4 ∧
    (3 * (1 : ℝ) ^ 2 - 1 = 2 ∧ 3 * (-1 : ℝ) ^ 2 - 1 = 2 ∧ 3 * (0 : ℝ) ^ 2 - 1 = -1) ∧
    gibbsUnnorm doubleWell T 1 / gibbsUnnorm doubleWell T 0 = Real.exp (1 / (4 * T)) ∧
    gibbsUnnorm doubleWell T (-1) / gibbsUnnorm doubleWell T 0 = Real.exp (1 / (4 * T)) ∧
    (let π := boltzmannDist E T
     let P := mhStep π Q
     (∀ x, 0 < π x) ∧
     ∑ x : Fin n, π x = 1 ∧
     (∀ x y, 0 ≤ P x y) ∧
     (∀ x, ∑ y : Fin n, P x y = 1) ∧
     (∀ x y, π x * P x y = π y * P y x) ∧
     (∀ y, ∑ x : Fin n, π x * P x y = π y) ∧
     (∀ (hQ_sym : ∀ x y, Q x y = Q y x),
       (∀ x y, x ≠ y → Q x y ≠ 0 →
         P x y = Q x y * min 1 (Real.exp (-(E y - E x) / T))) ∧
       (∀ (hBar : ∀ x ∈ S, ∀ y ∈ Sᶜ, 0 < Q x y → Eb ≤ max (E x) (E y)),
         let Qcross := ∑ x ∈ S, ∑ y ∈ Sᶜ, Q x y
         cutFlux π P S = cutFlux π P Sᶜ ∧
         0 ≤ conductance π P S ∧
         conductance π P S ≤ 1 ∧
         conductance π P S ≤ Qcross * Real.exp (-(Eb - Emin) / T) ∧
         stayProb π P S 0 = 1 ∧
         (∀ t : ℕ, 1 - (t : ℝ) * conductance π P S ≤ stayProb π P S t) ∧
         (∀ t η, η ≤ 1 - stayProb π P S t → 0 < Qcross →
           η * Real.exp ((Eb - Emin) / T) / Qcross ≤ (t : ℝ)) ∧
         (0 < conductance π P S → 0 < Qcross →
           let K := Nat.floor (conductance π P S)⁻¹
           Real.exp ((Eb - Emin) / T) / (2 * Qcross) ≤
             ∑ t ∈ Finset.range K, stayProb π P S t))))

theorem heavy_tail_clipping_bias_variance_stabilization
    {n : ℕ} (p g : Fin n → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin n, p i = 1)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    {α : ℝ} (hα : 0 < α) :
    (∀ x : ℝ, |scalarClip C0 x| ≤ min |x| C0 ∧
        |scalarClip C0 x - x| ≤ if C0 < |x| then |x| else 0) ∧
    (∑ i : Fin n, p i * (scalarClip C0 (g i)) ^ 2) -
        (∑ i : Fin n, p i * scalarClip C0 (g i)) ^ 2 ≤ C0 ^ 2 ∧
    |(∑ i : Fin n, p i * scalarClip C0 (g i)) - (∑ i : Fin n, p i * g i)| ≤
        (∑ i : Fin n, if C0 < |g i| then p i * |g i| else 0) ∧
    (∀ R : ℝ, 1 ≤ R → ∫ x in (1 : ℝ)..R, paretoPdf α x = 1 - R ^ (-α)) ∧
    Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, paretoPdf α x) atTop (𝓝 1) ∧
    (∀ q R : ℝ, 1 ≤ R →
        paretoTruncMom α q R =
          if q = α then α * Real.log R else (α / (α - q)) * (1 - R ^ (q - α))) ∧
    (∀ q : ℝ, (∃ L : ℝ, Tendsto (paretoTruncMom α q) atTop (𝓝 L)) ↔ q < α) ∧
    (∀ q : ℝ, q < α → Tendsto (paretoTruncMom α q) atTop (𝓝 (α / (α - q)))) ∧
    (∀ q : ℝ, α ≤ q → Tendsto (paretoTruncMom α q) atTop atTop) ∧
    (1 < α → α ≤ 2 →
        Tendsto (paretoTruncMom α 1) atTop (𝓝 (paretoMean α)) ∧
        Tendsto (fun R : ℝ => paretoTruncMom α 2 R - (paretoTruncMom α 1 R) ^ 2) atTop atTop) ∧
    (1 < α →
        (∀ C : ℝ, 1 ≤ C →
          (∫ x in (1 : ℝ)..C, x * paretoPdf α x) + C * C ^ (-α) = paretoClipMean α C ∧
          paretoMean α - paretoClipMean α C = paretoBias α C ∧
          0 < paretoBias α C ∧
          paretoBias α C ≤ paretoMean α * C ^ (1 - α) ∧
          (∫ x in (1 : ℝ)..C, x ^ 2 * paretoPdf α x) + C ^ 2 * C ^ (-α) = paretoClipM2 α C ∧
          paretoClipM2 α C ≤ C ^ 2 ∧
          paretoClipM2 α C - (paretoClipMean α C) ^ 2 ≤ C ^ 2) ∧
        (1 < paretoMean α ∧
          ∀ C : ℝ, 1 ≤ C → C ≠ paretoMean α →
            (paretoClipM2 α (paretoMean α) - 2 * paretoMean α * paretoClipMean α (paretoMean α) +
              (paretoMean α) ^ 2) <
            (paretoClipM2 α C - 2 * paretoMean α * paretoClipMean α C + (paretoMean α) ^ 2)) ∧
        (α < 2 → ∀ N : ℝ, 1 ≤ N →
          (∀ C : ℝ, 1 ≤ C → paretoClipM2 α C ≤ (2 / (2 - α)) * C ^ (2 - α)) ∧
          (∀ C : ℝ, 0 < C →
            HasDerivAt (paretoBatchMSEProxy α N)
              (2 * C ^ (1 - 2 * α) * (C ^ α / N - 1 / (α - 1))) C) ∧
          1 < paretoOptClip α N ∧
          (∀ C : ℝ, 1 ≤ C → C ≠ paretoOptClip α N →
            paretoBatchMSEProxy α N (paretoOptClip α N) < paretoBatchMSEProxy α N C) ∧
          (∀ c : ℝ, 0 < c → paretoOptClip α (c * N) = c ^ (1 / α) * paretoOptClip α N) ∧
          Tendsto (paretoBatchMSEProxy α N) atTop atTop))

theorem sde_kramers_heavytail_o43_witness :
    vGibbs 2 2 = 1 ∧
    vInfEM 2 2 (1 / 2) = 2 ∧
    emRelBias 2 (1 / 2) = 1 ∧
    vInfEM 2 2 (1 / 4) = 4 / 3 ∧
    emVar 2 2 (1 / 2) 0 1 = 2 ∧
    Tendsto (emVar 2 2 1 0) atTop atTop ∧
    gibbsUnnorm doubleWell (1 / 8) 1 / gibbsUnnorm doubleWell (1 / 8) 0 = Real.exp 2 ∧
    (7 : ℝ) < Real.exp 2 ∧
    (let E : Fin 3 → ℝ := ![0, 1 / 4, 0]
     let Q : Matrix (Fin 3) (Fin 3) ℝ := ![![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2]]
     let π := boltzmannDist E (1 / 8)
     let P := mhStep π Q
     let S : Finset (Fin 3) := {0}
     (∀ x y, π x * P x y = π y * P y x) ∧
     (∀ y, ∑ x : Fin 3, π x * P x y = π y) ∧
     conductance π P S = (1 / 2) * Real.exp (-2) ∧
     (7 : ℝ) < ∑ t ∈ Finset.range (Nat.floor (conductance π P S)⁻¹), stayProb π P S t) ∧
    paretoMean (3 / 2) = 3 ∧
    paretoClipMean (3 / 2) 4 = 2 ∧
    paretoBias (3 / 2) 4 = 1 ∧
    paretoClipM2 (3 / 2) 4 = 5 ∧
    paretoBatchMSEProxy (3 / 2) 1 1 = 5 ∧
    paretoBatchMSEProxy (3 / 2) 1 4 = 6 ∧
    paretoBatchMSEProxy (3 / 2) 1 (paretoOptClip (3 / 2) 1) < 5 ∧
    paretoOptClip (3 / 2) 8 = 4 * paretoOptClip (3 / 2) 1

```

### `D42` — D42 (`D-6` | Level-2 Deepening): Exact Infinite-Width ReLU `TV¹` Representer Theorem, Homogeneous ReLU Noether Balance & Positive-Cone Coupled Flow, and Single-Frequency `ℤ_p` Grok
*File*: `TheoryLab/NNSubRiemannian/D42ReLUTV1NoetherAndGrokking.lean` (1165 lines | 4 theorems, 0 lemmas, 14 defs)

**Definitions**: `relu`, `reluDeriv`, `secSlope`, `discreteTV1`, `reluNet`, `zpAngle`, `genUC`, `genVC`, `genWC`, `genUS`, `genVS`, `genWS`, `fourierGen`, `fourierGenNormSq`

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

### `A42` — A42 (`A-6` | Level-2 Deepening): Dyck-1 / `a^n b^n` vs. Finite-State Automata, Associative Recall & `IP₂` Lindsey Communication Lower Bound, and Telgarsky ReLU Sawtooth Depth–Width
*File*: `TheoryLab/NNSubRiemannian/A42DyckAssociativeRecallIP2AndTelgarsky.lean` (1555 lines | 4 theorems, 0 lemmas, 29 defs)

**Definitions**: `relu`, `tokInt`, `tokVal`, `tokIsB`, `listBalInt`, `listBal`, `isDyck1`, `isAnBn`, `embBos`, `embV`, `embB`, `causalAvg`, `layer1Bos`, `layer1Bal`, `layer1SeenB`, `gateDyck`, `gateOrder`, `gateEnd`, ... (+11 more)

```lean
theorem causal_attention_dyck1_anbn_vs_fsa :
    (∀ t : ℕ, layer1Bos t = 1 / ((t + 1 : ℕ) : ℝ)) ∧
    (∀ w : List Bool,
      (dyckScore w = 0 ↔ isDyck1 w) ∧
      (dyckScoreSum w = 0 ↔ isDyck1 w) ∧
      (¬ isDyck1 w →
        1 / ((w.length + 1 : ℕ) : ℝ) ≤ dyckScoreSum w ∧
        1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ dyckScore w)) ∧
    (∀ w : List Bool,
      (anbnScore w = 0 ↔ isAnBn w) ∧
      (anbnScoreSum w = 0 ↔ isAnBn w) ∧
      (¬ isAnBn w →
        1 / ((w.length + 1 : ℕ) : ℝ) ≤ anbnScoreSum w ∧
        1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ anbnScore w)) ∧
    (∀ (Q : ℕ) (step : Fin Q → Bool → Fin Q) (q₀ : Fin Q) (accept : Fin Q → Bool),
      ¬ (∀ w : List Bool, accept (w.foldl step q₀) = true ↔ isDyck1 w) ∧
      ¬ (∀ w : List Bool, accept (w.foldl step q₀) = true ↔ isAnBn w))

theorem associative_recall_and_ip2_lindsey_lower_bound (k : ℕ) :
    (∀ (M : ℕ) (enc : (Fin k → Bool) → Fin M) (dec : Fin M → Fin k → Bool),
      (kvExactRecallGood enc dec).card ≤ M ∧
      ((kvExactRecallGood enc dec).card : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ) / ((2 ^ k : ℕ) : ℝ) ∧
      ((∀ v : Fin k → Bool, dec (enc v) = v) → 2 ^ k ≤ M)) ∧
    (∀ (hk : 2 ≤ k) (δ : ℝ), 0 < δ → δ < 1 →
      ∀ β : ℝ, Real.log ((((k : ℝ) - 1) * (1 - δ)) / δ) ≤ β →
        1 - δ ≤ softmaxMatchWeight k β) ∧
    (∀ (hk : 1 ≤ k), 2 / 3 ≤ softmaxMatchWeight k (Real.log (2 * (k : ℝ)))) ∧
    ((hadamard k).transpose = hadamard k ∧
     (hadamard k).transpose * hadamard k = ((2 ^ k : ℕ) : ℝ) • 1 ∧
     (hadamard k).rank = 2 ^ k ∧
     ∀ (u v : (Fin k → Bool) → ℝ),
       (∑ x, ∑ y, u x * hadamard k x y * v y) ^ 2 ≤
         ((2 ^ k : ℕ) : ℝ) * (∑ x, u x ^ 2) * (∑ y, v y ^ 2)) ∧
    (∀ (M R : ℕ) (p : ℝ), 1 / 2 ≤ p →
      ∀ (μ : Fin R → ℝ)
        (q : Fin R → (Fin k → Bool) → Fin M → ℝ)
        (out : Fin R → Fin M → (Fin k → Bool) → ℝ),
        (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
        (∀ r x m, 0 ≤ q r x m) → (∀ r x, ∑ m, q r x m = 1) →
        (∀ r m y, |out r m y| ≤ 1) →
        (2 * p - 1) * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
          ∑ r, μ r * (∑ x, ∑ y, hadamard k x y * (∑ m, q r x m * out r m y)) →
        (2 * p - 1) ^ 2 * ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ)) ∧
    (∀ (M : ℕ) (p : ℝ), 1 / 2 ≤ p →
      ∀ (msg : (Fin k → Bool) → Fin M) (out : Fin M → (Fin k → Bool) → ℝ),
        (∀ m y, out m y = 1 ∨ out m y = -1) →
        p * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
          ((Finset.univ.filter (fun z : (Fin k → Bool) × (Fin k → Bool) =>
            out (msg z.1) z.2 = hadamard k z.1 z.2)).card : ℝ) →
        (2 * p - 1) ^ 2 * ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ)) ∧
    (∀ (r : ℕ) (A B p : ℝ), 0 ≤ A → 0 ≤ B → 1 / 2 ≤ p →
      ∀ (a b : (Fin k → Bool) → Fin r → ℝ),
        (∀ x, ∑ j, (a x j) ^ 2 ≤ A ^ 2) →
        (∀ y, ∑ j, (b y j) ^ 2 ≤ B ^ 2) →
        (2 * p - 1) * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
          ∑ x, ∑ y, hadamard k x y * (∑ j, a x j * b y j) →
        (2 * p - 1) * Real.sqrt ((2 ^ k : ℕ) : ℝ) ≤ A * B)

theorem telgarsky_relu_sawtooth_depth_width_separation (L : ℕ) (hL : 1 ≤ L) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, sawtooth L x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ m : ℕ, m ≤ 2 ^ L → sawtooth L ((m : ℝ) / ((2 ^ L : ℕ) : ℝ)) = if Even m then 0 else 1) ∧
    (∀ (K : ℕ), K < 2 ^ (L - 1) →
      ∀ (a w b : Fin K → ℝ) (c : ℝ),
        ∃ m : ℕ, m ≤ 2 ^ L ∧
          (m : ℝ) / ((2 ^ L : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 / 2 : ℝ) ≤ |shallowReLU a w b c ((m : ℝ) / ((2 ^ L : ℕ) : ℝ)) -
            sawtooth L ((m : ℝ) / ((2 ^ L : ℕ) : ℝ))|)

theorem expressivity_a42_witness :
    let w1 := [true, true, false, false]
    let w2 := [true, false, true, false]
    let w3 := [false, true]
    (isDyck1 w1 ∧ isAnBn w1 ∧ dyckScore w1 = 0 ∧ anbnScore w1 = 0) ∧
    (isDyck1 w2 ∧ ¬ isAnBn w2 ∧ dyckScore w2 = 0 ∧ (1 / 25 : ℝ) ≤ anbnScore w2) ∧
    (¬ isDyck1 w3 ∧ ¬ isAnBn w3 ∧ (1 / 9 : ℝ) ≤ dyckScore w3 ∧ (1 / 9 : ℝ) ≤ anbnScore w3) ∧
    (∀ (M : ℕ) (enc : (Fin 4 → Bool) → Fin M) (dec : Fin M → Fin 4 → Bool),
      M < 16 → ((kvExactRecallGood enc dec).card : ℝ) / 16 < 1) ∧
    ((9 / 10 : ℝ) < softmaxMatchWeight 4 4) ∧
    ((hadamard 3).transpose * hadamard 3 = (8 : ℝ) • 1 ∧ (hadamard 3).rank = 8 ∧
      (∀ (M R : ℕ) (μ : Fin R → ℝ)
        (q : Fin R → (Fin 3 → Bool) → Fin M → ℝ)
        (out : Fin R → Fin M → (Fin 3 → Bool) → ℝ),
        (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
        (∀ r x m, 0 ≤ q r x m) → (∀ r x, ∑ m, q r x m = 1) →
        (∀ r m y, |out r m y| ≤ 1) →
        (1 / 2 : ℝ) * 64 ≤
          ∑ r, μ r * (∑ x, ∑ y, hadamard 3 x y * (∑ m, q r x m * out r m y)) →
        (2 : ℝ) ≤ (M : ℝ)) ∧
      (∀ (r : ℕ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
        ∀ (a b : (Fin 3 → Bool) → Fin r → ℝ),
        (∀ x, ∑ j, (a x j) ^ 2 ≤ A ^ 2) →
        (∀ y, ∑ j, (b y j) ^ 2 ≤ B ^ 2) →
        (1 / 2 : ℝ) * 64 ≤ ∑ x, ∑ y, hadamard 3 x y * (∑ j, a x j * b y j) →
        Real.sqrt 2 ≤ A * B)) ∧
    (∀ (K : ℕ), K < 8 → ∀ (a w b : Fin K → ℝ) (c : ℝ),
      ∃ m : ℕ, m ≤ 16 ∧ (1 / 2 : ℝ) ≤ |shallowReLU a w b c ((m : ℝ) / 16) - sawtooth 4 ((m : ℝ) / 16)|) ∧
    (∀ (K : ℕ), K < 512 → ∀ (a w b : Fin K → ℝ) (c : ℝ),
      ∃ m : ℕ, m ≤ 1024 ∧ (1 / 2 : ℝ) ≤ |shallowReLU a w b c ((m : ℝ) / 1024) - sawtooth 10 ((m : ℝ) / 1024)|)

```

### `M42` — M42 (`M-8` | Level-2 Deepening toward `✅ SOLID`: Mean-Field / Wasserstein Gradient Flow): — Entropic Optimal Transport & Sinkhorn Duality, 1D Gaussian `W₂` Displacement Convexity &
*File*: `TheoryLab/NNSubRiemannian/M42EntropicOTJKOLSIAndGronwall.lean` (2057 lines | 4 theorems, 0 lemmas, 26 defs)

**Definitions**: `IsPosProb`, `IsCoupling`, `prodCoupling`, `flattenMat`, `klGen1D`, `klGen2D`, `otPrimal`, `gibbsKernel`, `gibbsNorm`, `otDual`, `otDualNorm`, `sinkhornRow`, `sinkhornCol`, `gaussW2Sq`, `gaussFreeEnergy`, `jkoMean`, `jkoStd`, `jkoStep`, ... (+8 more)

```lean
theorem entropic_ot_sinkhorn_duality_and_limits {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {μ : Fin m → ℝ} {ν : Fin n → ℝ} (hμ : IsPosProb μ) (hν : IsPosProb ν)
    (C : Fin m → Fin n → ℝ) :
    (∀ {ε : ℝ} (_ : 0 < ε) (P : Fin m → Fin n → ℝ) (_ : IsCoupling μ ν P)
        (f : Fin m → ℝ) (g : Fin n → ℝ),
      otPrimal C ε P - otDual μ ν C ε f g = ε * klGen2D P (gibbsKernel C ε f g) ∧
      0 ≤ klGen2D P (gibbsKernel C ε f g) ∧
      (otPrimal C ε P = otDual μ ν C ε f g ↔ P = gibbsKernel C ε f g)) ∧
    (∀ {ε : ℝ} (_ : 0 < ε) (P : Fin m → Fin n → ℝ) (_ : IsCoupling μ ν P)
        (f : Fin m → ℝ) (g : Fin n → ℝ),
      otPrimal C ε P - otDualNorm μ ν C ε f g =
        ε * M38.klDiv (Function.uncurry P) (Function.uncurry (gibbsNorm C ε f g)) ∧
      otDualNorm μ ν C ε f g ≤ otPrimal C ε P ∧
      (otPrimal C ε P = otDualNorm μ ν C ε f g ↔ P = gibbsNorm C ε f g)) ∧
    (∀ {ε : ℝ} (_ : 0 < ε) (fStar : Fin m → ℝ) (gStar : Fin n → ℝ)
        (_ : IsCoupling μ ν (gibbsKernel C ε fStar gStar)),
      otDual μ ν C ε fStar gStar = otPrimal C ε (gibbsKernel C ε fStar gStar) ∧
      otDualNorm μ ν C ε fStar gStar = otPrimal C ε (gibbsKernel C ε fStar gStar) ∧
      ∀ P : Fin m → Fin n → ℝ, IsCoupling μ ν P →
        otPrimal C ε P - otPrimal C ε (gibbsKernel C ε fStar gStar) =
          ε * M38.klDiv (Function.uncurry P) (Function.uncurry (gibbsKernel C ε fStar gStar)) ∧
        otPrimal C ε (gibbsKernel C ε fStar gStar) ≤ otPrimal C ε P ∧
        (otPrimal C ε P = otPrimal C ε (gibbsKernel C ε fStar gStar) ↔
          P = gibbsKernel C ε fStar gStar)) ∧
    (∀ {ε : ℝ} (_ : 0 < ε) (f : Fin m → ℝ) (g : Fin n → ℝ),
      let f' := sinkhornRow μ C ε g
      let K := gibbsKernel C ε f g
      let K' := gibbsKernel C ε f' g
      let r : Fin m → ℝ := fun i => ∑ j : Fin n, K i j
      let Z := ∑ i : Fin m, r i
      (∀ i, ∑ j : Fin n, K' i j = μ i) ∧
      (∑ i : Fin m, ∑ j : Fin n, K' i j = 1) ∧
      otDual μ ν C ε f' g - otDual μ ν C ε f g = ε * klGen1D μ r ∧
      0 ≤ klGen1D μ r ∧
      (otDual μ ν C ε f' g = otDual μ ν C ε f g ↔ ∀ i, r i = μ i) ∧
      otDualNorm μ ν C ε f' g - otDualNorm μ ν C ε f g =
        ε * M38.klDiv μ (fun i => r i / Z) ∧
      0 ≤ M38.klDiv μ (fun i => r i / Z) ∧
      (∀ P : Fin m → Fin n → ℝ, IsCoupling μ ν P →
        klGen2D P K - M38.klDiv (Function.uncurry P) (Function.uncurry K') = klGen1D μ r ∧
        M38.klDiv (Function.uncurry P) (Function.uncurry K') ≤ klGen2D P K)) ∧
    (∀ {ε : ℝ} (_ : 0 < ε) (f : Fin m → ℝ) (g : Fin n → ℝ),
      let g' := sinkhornCol ν C ε f
      let K := gibbsKernel C ε f g
      let K' := gibbsKernel C ε f g'
      let c : Fin n → ℝ := fun j => ∑ i : Fin m, K i j
      let Z := ∑ j : Fin n, c j
      (∀ j, ∑ i : Fin m, K' i j = ν j) ∧
      (∑ i : Fin m, ∑ j : Fin n, K' i j = 1) ∧
      otDual μ ν C ε f g' - otDual μ ν C ε f g = ε * klGen1D ν c ∧
      0 ≤ klGen1D ν c ∧
      (otDual μ ν C ε f g' = otDual μ ν C ε f g ↔ ∀ j, c j = ν j) ∧
      otDualNorm μ ν C ε f g' - otDualNorm μ ν C ε f g =
        ε * M38.klDiv ν (fun j => c j / Z) ∧
      0 ≤ M38.klDiv ν (fun j => c j / Z) ∧
      (∀ P : Fin m → Fin n → ℝ, IsCoupling μ ν P →
        klGen2D P K - M38.klDiv (Function.uncurry P) (Function.uncurry K') = klGen1D ν c ∧
        M38.klDiv (Function.uncurry P) (Function.uncurry K') ≤ klGen2D P K)) ∧
    ((∀ i j, Filter.Tendsto
        (fun ε : ℝ => gibbsNorm C ε (fun a => ε * Real.log (μ a))
          (fun b => ε * Real.log (ν b)) i j)
        Filter.atTop (nhds (prodCoupling μ ν i j))) ∧
      (∀ (MC : ℝ) (_ : ∀ i j, |C i j| ≤ MC) (P : ℝ → Fin m → Fin n → ℝ)
          (_ : ∀ ε : ℝ, 0 < ε → IsCoupling μ ν (P ε))
          (_ : ∀ ε : ℝ, 0 < ε → otPrimal C ε (P ε) ≤ otPrimal C ε (prodCoupling μ ν)),
        (∀ ε : ℝ, 0 < ε →
          M38.klDiv (Function.uncurry (P ε)) (Function.uncurry (prodCoupling μ ν)) ≤
            2 * MC / ε) ∧
        (∀ ε : ℝ, 0 < ε →
          ∑ i : Fin m, ∑ j : Fin n, |P ε i j - prodCoupling μ ν i j| ≤
            2 * Real.sqrt (MC / ε)) ∧
        (∀ i j, Filter.Tendsto (fun ε : ℝ => P ε i j)
          Filter.atTop (nhds (prodCoupling μ ν i j)))))

theorem gaussian_w2_displacement_convexity_and_jko :
    (∀ {k : ℕ} (p z₀ z₁ : Fin k → ℝ) (_ : M38.IsProb p)
        (_ : ∑ i, p i * z₀ i = 0) (_ : ∑ i, p i * z₁ i = 0)
        (_ : ∑ i, p i * (z₀ i) ^ 2 = 1) (_ : ∑ i, p i * (z₁ i) ^ 2 = 1)
        (m₀ σ₀ m₁ σ₁ : ℝ) (_ : 0 < σ₀) (_ : 0 < σ₁),
      gaussW2Sq m₀ σ₀ m₁ σ₁ ≤
        ∑ i, p i * ((m₀ + σ₀ * z₀ i) - (m₁ + σ₁ * z₁ i)) ^ 2 ∧
      (∑ i, p i * ((m₀ + σ₀ * z₀ i) - (m₁ + σ₁ * z₁ i)) ^ 2 = gaussW2Sq m₀ σ₀ m₁ σ₁ ↔
        ∑ i, p i * (z₀ i - z₁ i) ^ 2 = 0)) ∧
    (∀ {lam τ m₀ σ₀ m₁ σ₁ t : ℝ} (_ : 0 < lam) (_ : 0 < τ)
        (_ : 0 < σ₀) (_ : 0 < σ₁) (_ : 0 < t) (_ : t < 1),
      let mt := fun u => (1 - u) * m₀ + u * m₁
      let σt := fun u => (1 - u) * σ₀ + u * σ₁
      let g := fun u => gaussFreeEnergy lam τ (mt u) (σt u)
      let g' := fun u => lam * (mt u * (m₁ - m₀) + σt u * (σ₁ - σ₀)) - τ * (σ₁ - σ₀) / σt u
      0 < σt t ∧
      g t ≤ (1 - t) * g 0 + t * g 1 - (lam / 2) * t * (1 - t) * gaussW2Sq m₀ σ₀ m₁ σ₁ ∧
      ((m₀, σ₀) ≠ (m₁, σ₁) →
        g t < (1 - t) * g 0 + t * g 1 - (lam / 2) * t * (1 - t) * gaussW2Sq m₀ σ₀ m₁ σ₁ ∨
          (σ₀ = σ₁ ∧ m₀ ≠ m₁)) ∧
      HasDerivAt g (g' t) t ∧
      HasDerivAt g' (lam * gaussW2Sq m₀ σ₀ m₁ σ₁ + τ * (σ₁ - σ₀) ^ 2 / (σt t) ^ 2) t) ∧
    (∀ {lam τ η m σ : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < η) (_ : 0 < σ),
      let m' := jkoMean lam η m
      let σ' := jkoStd lam τ η σ
      0 < σ' ∧
      (1 + η * lam) * σ' ^ 2 - σ * σ' - η * τ = 0 ∧
      (∀ m'' σ'' : ℝ, 0 < σ'' →
        ((1 + η * lam) / (2 * η)) * gaussW2Sq m' σ' m'' σ'' ≤
          jkoObj lam τ η m σ m'' σ'' - jkoObj lam τ η m σ m' σ' ∧
        (jkoObj lam τ η m σ m'' σ'' = jkoObj lam τ η m σ m' σ' ↔ m'' = m' ∧ σ'' = σ')) ∧
      gaussFreeEnergy lam τ m' σ' + (1 / (2 * η) + lam / 2) * gaussW2Sq m σ m' σ' ≤
        gaussFreeEnergy lam τ m σ) ∧
    (∀ {lam τ η : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < η),
      let σs := Real.sqrt (τ / lam)
      (0 < σs) ∧
      (∀ m σ : ℝ, 0 < σ →
        (jkoStep lam τ η (m, σ) = (m, σ) ↔ m = 0 ∧ σ = σs)) ∧
      (∀ m σ : ℝ, 0 < σ →
        (lam / 2) * gaussW2Sq 0 σs m σ ≤
          gaussFreeEnergy lam τ m σ - gaussFreeEnergy lam τ 0 σs) ∧
      (∀ m σ : ℝ, 0 < σ →
        let p' := jkoStep lam τ η (m, σ)
        (1 + η * lam + η * lam * σs / p'.2) * (p'.2 - σs) = σ - σs ∧
        gaussW2Sq p'.1 p'.2 0 σs ≤ gaussW2Sq m σ 0 σs / (1 + η * lam) ^ 2 ∧
        (σ ≠ σs → gaussW2Sq p'.1 p'.2 0 σs < gaussW2Sq m σ 0 σs / (1 + η * lam) ^ 2)) ∧
      (∀ (k : ℕ) (m σ : ℝ), 0 < σ →
        let pk := (jkoStep lam τ η)^[k] (m, σ)
        0 < pk.2 ∧
        gaussW2Sq pk.1 pk.2 0 σs ≤ gaussW2Sq m σ 0 σs / (1 + η * lam) ^ (2 * k)))

theorem lsi_kl_decay_and_mckean_vlasov_gronwall :
    (∀ {lam τ m σ : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < σ),
      let σs := Real.sqrt (τ / lam)
      τ * gaussKL m σ σs = gaussFreeEnergy lam τ m σ - gaussFreeEnergy lam τ 0 σs ∧
      0 ≤ gaussKL m σ σs ∧
      (gaussKL m σ σs = 0 ↔ m = 0 ∧ σ = σs) ∧
      2 * (1 / σs ^ 2) * gaussKL m σ σs ≤ gaussFisher m σ σs ∧
      (2 * (1 / σs ^ 2) * gaussKL m σ σs = gaussFisher m σ σs ↔ σ = σs) ∧
      gaussW2Sq m σ 0 σs / 2 ≤ σs ^ 2 * gaussKL m σ σs ∧
      (gaussW2Sq m σ 0 σs / 2 = σs ^ 2 * gaussKL m σ σs ↔ σ = σs)) ∧
    (∀ (kl fish : ℝ → ℝ) {α T : ℝ} (_ : 0 ≤ T)
        (_ : ∀ u ∈ Set.Icc 0 T, HasDerivAt kl (-fish u) u ∧ 2 * α * kl u ≤ fish u),
      kl T ≤ Real.exp (-2 * α * T) * kl 0) ∧
    (∀ {lam τ m₀ σ₀ T : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < σ₀) (_ : 0 ≤ T),
      let σs := Real.sqrt (τ / lam)
      0 < ouStd lam σ₀ σs T ∧
      HasDerivAt (fun u => gaussKL (ouMean lam m₀ u) (ouStd lam σ₀ σs u) σs)
        (-τ * gaussFisher (ouMean lam m₀ T) (ouStd lam σ₀ σs T) σs) T ∧
      gaussKL (ouMean lam m₀ T) (ouStd lam σ₀ σs T) σs ≤
        Real.exp (-2 * lam * T) * gaussKL m₀ σ₀ σs ∧
      gaussW2Sq (ouMean lam m₀ T) (ouStd lam σ₀ σs T) 0 σs / 2 ≤
        σs ^ 2 * Real.exp (-2 * lam * T) * gaussKL m₀ σ₀ σs) ∧
    (∀ {α s : ℝ} (_ : 0 < α) (_ : |s| < 1),
      0 ≤ binKL s ∧
      (binKL s = 0 ↔ s = 0) ∧
      binDirichlet α s - 2 * α * binKL s = -α * Real.log (1 - s ^ 2) ∧
      2 * α * binKL s ≤ binDirichlet α s ∧
      (∀ {T : ℝ}, 0 ≤ T →
        binKL (s * Real.exp (-2 * α * T)) ≤ Real.exp (-2 * α * T) * binKL s)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (_ : 0 < m)
        (b : E → E) (K : E → E → E) {κb L₁ L₂ δ T : ℝ}
        (_ : 0 ≤ L₁) (_ : 0 ≤ L₂) (_ : 0 ≤ δ) (_ : 0 ≤ T)
        (_ : ∀ u v : E, inner ℝ (u - v) (b u - b v) ≤ κb * ‖u - v‖ ^ 2)
        (_ : ∀ u₁ u₂ v₁ v₂ : E, ‖K u₁ u₂ - K v₁ v₂‖ ≤ L₁ * ‖u₁ - v₁‖ + L₂ * ‖u₂ - v₂‖)
        (x y r : ℝ → Fin m → E)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
          HasDerivAt (fun u => x u i)
            (b (x t i) + ((m : ℝ)⁻¹ • ∑ j : Fin m, K (x t i) (x t j)) + r t i) t)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
          HasDerivAt (fun u => y u i)
            (b (y t i) + (m : ℝ)⁻¹ • ∑ j : Fin m, K (y t i) (y t j)) t)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m, ‖r t i‖ ≤ δ),
      let G₀ := 2 * (κb + L₁ + L₂)
      (δ = 0 → particleMSE (x T) (y T) ≤ Real.exp (G₀ * T) * particleMSE (x 0) (y 0)) ∧
      (∀ μ : ℝ, 0 < μ → G₀ + μ ≠ 0 →
        particleMSE (x T) (y T) ≤
          Real.exp ((G₀ + μ) * T) * particleMSE (x 0) (y 0) +
            (δ ^ 2 / (μ * (G₀ + μ))) * (Real.exp ((G₀ + μ) * T) - 1)) ∧
      (∀ c μ : ℝ, 0 < c → 0 < μ → G₀ + μ = -2 * c →
        particleMSE (x T) (y T) ≤
          Real.exp (-2 * c * T) * particleMSE (x 0) (y 0) + δ ^ 2 / (2 * c * μ)))

theorem ot_jko_lsi_m42_witness :
    (let μ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let C : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
     let f : Fin 2 → ℝ := ![1, 0]
     let g : Fin 2 → ℝ := ![0, 0]
     let f' := sinkhornRow μ C 1 g
     (∀ i, ∑ j : Fin 2, gibbsKernel C 1 f' g i j = μ i) ∧
     otDual μ ν C 1 f g < otDual μ ν C 1 f' g) ∧
    (let p' := jkoStep 1 1 1 (2, 2)
     p'.1 = 1 ∧ 1 < p'.2 ∧ p'.2 < 2 ∧ gaussW2Sq p'.1 p'.2 0 1 < gaussW2Sq 2 2 0 1 / 4) ∧
    (0 < gaussKL 1 2 1 ∧
     gaussKL (ouMean 1 1 1) (ouStd 1 2 1 1) 1 ≤ Real.exp (-2) * gaussKL 1 2 1 ∧
     0 < binKL (1 / 2) ∧
     binKL ((1 / 2) * Real.exp (-2)) ≤ Real.exp (-2) * binKL (1 / 2)) ∧
    (let x : ℝ → Fin 2 → ℝ := fun t i =>
       if i = 0 then Real.exp (-(5 / 2 : ℝ) * t) else -Real.exp (-(5 / 2 : ℝ) * t)
     let y : ℝ → Fin 2 → ℝ := fun _ _ => 0
     particleMSE (x 1) (y 1) ≤ Real.exp (-2) * particleMSE (x 0) (y 0))

```
