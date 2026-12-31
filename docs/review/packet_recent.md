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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `fa44edc`, committed `2026-12-31 01:37:04 +0000`)
- **Generated**: `2026-12-31 01:42 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 302 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `302` Lean files (`303,741` lines), **`2145`** public `theorem` declarations, **`1418`** public `lemma` declarations, **`1`** audited real paper(s) (`8` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=44 (Architecture) | `O`=50 (Optimizers) | `D`=45 (Dynamics & Generalization) | `M`=39 (Macro Effective Theory) | Base=93

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O49` — O49 (`O-4` | `O05 × D04 × O37`): — Non-Quadratic Critical Batch Size Under Trajectory-Dependent Sampling — (With/Without Replacement, Expected Smoothness, `PL` Phase Transitions & 
*File*: `TheoryLab/NNSubRiemannian/O49NonQuadraticCriticalBatch.lean` (1900 lines | 21 theorems, 26 lemmas, 21 defs)

**Definitions**: `empMean`, `empVar`, `batchAvgWR`, `batchAvgWO`, `unifExpectWR`, `unifExpectWRVec`, `unifExpectWO`, `unifExpectWOVec`, `sampleCoeffWR`, `sampleCoeffWO`, `IsLSmooth`, `IsMuPL`, `mbStepWR`, `mbStepWO`, `trajExpectWR`, `trajExpectWO`, `evalFactorWO`, `nonconvexPLObj`, ... (+3 more)

```lean
theorem finset_mb_mean_and_var_with_repl {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (g : Fin n → E) :
    unifExpectWRVec (batchAvgWR (B

theorem finset_mb_mean_and_var_without_repl {n B : ℕ}
    (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (g : Fin n → E) :
    unifExpectWOVec (B

theorem wo_onestep_optimal_step_and_improvement {n B : ℕ}
    (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n) {L : ℝ} (hL : 0 < L)
    (g : Fin n → E) (hμ : 0 < ‖empMean g‖ ^ 2) :
    let gSq := ‖empMean g‖ ^ 2
    let σSq := empVar g
    let α := ((n : ℝ) - (B : ℝ)) / ((n : ℝ) - 1)
    let ηWO := (1 / L) * ((B : ℝ) / ((B : ℝ) + α * σSq / gSq))
    let ΔWO := (gSq / (2 * L)) * ((B : ℝ) / ((B : ℝ) + α * σSq / gSq))
    let ΔWR := (gSq / (2 * L)) * ((B : ℝ) / ((B : ℝ) + σSq / gSq))
    (∀ η : ℝ, batchDescent L gSq (α * σSq) η (B : ℝ) ≤ ΔWO ∧
      (batchDescent L gSq (α * σSq) η (B : ℝ) = ΔWO ↔ η = ηWO)) ∧
    ΔWR ≤ ΔWO ∧
    (2 ≤ B → 0 < σSq → ΔWR < ΔWO) ∧
    (B = n → ηWO = 1 / L ∧ ΔWO = gSq / (2 * L))

theorem individual_smooth_implies_expected_smoothness {n : ℕ} (hn : 0 < n)
    {Lmax FStar : ℝ} {Li : Fin n → ℝ} {fStarI : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hLi_nn : ∀ i : Fin n, 0 ≤ Li i) (hLi_le : ∀ i : Fin n, Li i ≤ Lmax)
    (hs : ∀ i : Fin n, IsLSmooth (Li i) (f i) (g i))
    (hlb : ∀ i : Fin n, ∀ y : E, fStarI i ≤ f i y) (x : E) :
    let F_x := (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
    let avgStar := (n : ℝ)⁻¹ * ∑ i : Fin n, fStarI i
    empVar (fun i => g i x) ≤
      2 * Lmax * (F_x - FStar) + 2 * Lmax * (FStar - avgStar) - ‖empMean (fun i => g i x)‖ ^ 2

theorem trajectory_nsr_two_sided_sandwich {n : ℕ} {L μ fStar ρ ρLo σSq σLoSq : ℝ}
    {F : E → ℝ} {gradF : E → E} {g : Fin n → E → E}
    (hs : IsLSmooth L F gradF) (hpl : IsMuPL μ fStar F gradF) (hL : 0 < L) (hμ : 0 < μ)
    (hvar_up : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖gradF x‖ ^ 2 + σSq)
    (hvar_lo : ∀ x : E, (ρLo - 1) * ‖gradF x‖ ^ 2 + σLoSq ≤ empVar (fun i => g i x))
    (hσ_nn : 0 ≤ σSq) (hσLo_nn : 0 ≤ σLoSq) (x : E) (hx : fStar < F x) :
    (ρLo - 1) + σLoSq / (2 * L * (F x - fStar)) ≤ empVar (fun i => g i x) / ‖gradF x‖ ^ 2 ∧
    empVar (fun i => g i x) / ‖gradF x‖ ^ 2 ≤ (ρ - 1) + σSq / (2 * μ * (F x - fStar))

theorem trajExpectWR_unroll_exact {n B : ℕ} (hn : 0 < n) (step : E → (Fin B → Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ x, unifExpectWR (fun idx => Δ (step x idx)) ≤ q * Δ x + d) :
    ∀ t x, trajExpectWR step Δ t x ≤ q ^ t * Δ x + d * ((1 - q ^ t) / (1 - q))
  | 0, x => by simp [trajExpectWR]
  | t + 1, x => by
    have h1q : (1 - q) ≠ 0

theorem trajExpectWR_unroll {n B : ℕ} (hn : 0 < n) (step : E → (Fin B → Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hd : 0 ≤ d)
    (hstep : ∀ x, unifExpectWR (fun idx => Δ (step x idx)) ≤ q * Δ x + d) (t : ℕ) (x : E) :
    trajExpectWR step Δ t x ≤ q ^ t * Δ x + d / (1 - q)

theorem trajExpectWO_unroll_exact {n B : ℕ} (hBn : B ≤ n) (step : E → Finset (Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ x, unifExpectWO (B

theorem trajExpectWO_unroll {n B : ℕ} (hBn : B ≤ n) (step : E → Finset (Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hd : 0 ≤ d)
    (hstep : ∀ x, unifExpectWO (B

theorem nonquad_onestep_descent_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x))) (η : ℝ) (x : E) :
    let gradF_x := empMean (fun i => g i x)
    unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR g η x idx)) ≤
      F x - η * (1 - L * η / 2) * ‖gradF_x‖ ^ 2 +
        (L * sampleCoeffWR B * η ^ 2 / 2) * empVar (fun i => g i x)

theorem nonquad_onestep_descent_wo {n B : ℕ} (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {L : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x))) (η : ℝ) (x : E) :
    let gradF_x := empMean (fun i => g i x)
    unifExpectWO (B

theorem nonquad_interp_global_linear_conv_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L μ fStar ρ : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 1 ≤ ρ)
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ fStar F (fun x => empMean (fun i => g i x)))
    (hsgc : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖empMean (fun i => g i x)‖ ^ 2)
    (t : ℕ) (x₀ : E) :
    let ηStar := 1 / (L * (1 + sampleCoeffWR B * (ρ - 1)))
    let qStar := 1 - μ * ηStar
    0 ≤ qStar ∧ qStar < 1 ∧
    trajExpectWR (B := B) (mbStepWR (B := B) g ηStar) (fun x => F x - fStar) t x₀ ≤ qStar ^ t * (F x₀ - fStar)

theorem nonquad_interp_global_linear_conv_wo {n B : ℕ}
    (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {L μ fStar ρ : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 1 ≤ ρ)
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ fStar F (fun x => empMean (fun i => g i x)))
    (hsgc : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖empMean (fun i => g i x)‖ ^ 2)
    (t : ℕ) (x₀ : E) :
    let ηStar := 1 / (L * (1 + sampleCoeffWO n B * (ρ - 1)))
    let qStar := 1 - μ * ηStar
    0 ≤ qStar ∧ qStar < 1 ∧
    trajExpectWO (B

theorem nonquad_wo_eval_dichotomy {n : ℕ} (h2 : 2 ≤ n) (ρ : ℝ) :
    (∀ B : ℕ, 1 ≤ B → B ≤ n →
      evalFactorWO n B ρ = (B : ℝ) + (((n : ℝ) - (B : ℝ)) / ((n : ℝ) - 1)) * (ρ - 1)) ∧
    (∀ B₁ B₂ : ℕ, 1 ≤ B₁ → 1 ≤ B₂ →
      evalFactorWO n B₁ ρ - evalFactorWO n B₂ ρ =
        ((B₁ : ℝ) - (B₂ : ℝ)) * (((n : ℝ) - ρ) / ((n : ℝ) - 1))) ∧
    (ρ < (n : ℝ) → ∀ B : ℕ, 2 ≤ B → B ≤ n → evalFactorWO n 1 ρ < evalFactorWO n B ρ) ∧
    (ρ = (n : ℝ) → ∀ B : ℕ, 1 ≤ B → B ≤ n → evalFactorWO n B ρ = (n : ℝ)) ∧
    ((n : ℝ) < ρ → ∀ B : ℕ, 1 ≤ B → B < n → evalFactorWO n n ρ < evalFactorWO n B ρ)

theorem nonquad_noninterp_target_phase_transition_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L μ fStar ρ σSq ε : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 1 ≤ ρ) (hσ : 0 < σSq) (hε : 0 < ε)
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ fStar F (fun x => empMean (fun i => g i x)))
    (hvar : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖empMean (fun i => g i x)‖ ^ 2 + σSq) :
    let Bcrit := σSq / (μ * ε) - (ρ - 1)
    let ηCurv := 1 / (L * (1 + sampleCoeffWR B * (ρ - 1)))
    let ηNoise := μ * ε * (B : ℝ) / (L * σSq)
    let ηAdm := min ηCurv ηNoise
    (ηCurv ≤ ηNoise ↔ Bcrit ≤ (B : ℝ)) ∧
    (σSq / ρ ≤ μ * ε → Bcrit ≤ 1 ∧ ηAdm = ηCurv) ∧
    (μ * ε < σSq / ρ → 1 < Bcrit) ∧
    ((B : ℝ) ≤ Bcrit → ηAdm = ηNoise ∧
      (B : ℝ) / (μ * ηAdm) = L * σSq / (μ ^ 2 * ε)) ∧
    (Bcrit ≤ (B : ℝ) → ηAdm = ηCurv ∧
      (B : ℝ) / (μ * ηAdm) = (L / μ) * ((B : ℝ) + (ρ - 1))) ∧
    (∀ (t : ℕ) (x₀ : E), 0 < F x₀ - fStar →
      Real.log (2 * (F x₀ - fStar) / ε) / (μ * ηAdm) ≤ (t : ℝ) →
      trajExpectWR (B := B) (mbStepWR (B := B) g ηAdm) (fun x => F x - fStar) t x₀ ≤ ε)

theorem nonquad_expected_smoothness_pl_conv_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L Lmax μ FStar : ℝ} {Li : Fin n → ℝ} {fStarI : Fin n → ℝ}
    {F : E → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (_hLmax : 0 < Lmax) (hμ : 0 < μ) (hμL : μ ≤ L) (hμLmax : μ ≤ Lmax)
    (hLi_nn : ∀ i, 0 ≤ Li i) (hLi_le : ∀ i, Li i ≤ Lmax)
    (hsI : ∀ i, IsLSmooth (Li i) (f i) (g i))
    (hlbI : ∀ i y, fStarI i ≤ f i y)
    (hF_def : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
    (hsF : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ FStar F (fun x => empMean (fun i => g i x)))
    (hσ_nn : 0 ≤ 2 * Lmax * (FStar - (n : ℝ)⁻¹ * ∑ i : Fin n, fStarI i))
    (t : ℕ) (x₀ : E) :
    let σInt := 2 * Lmax * (FStar - (n : ℝ)⁻¹ * ∑ i : Fin n, fStarI i)
    let c := sampleCoeffWR B
    let ηStar := (1 / L) * (1 / (1 + c * (Lmax / μ - 1)))
    let qStar := 1 - μ * ηStar
    0 ≤ qStar ∧ qStar < 1 ∧
    trajExpectWR (B

theorem nonconvexPLObj_strictly_nonconvex :
    deriv (deriv nonconvexPLObj) (Real.pi / 2) = -1 ∧
    deriv (deriv nonconvexPLObj) (Real.pi / 2) < 0

theorem nonconvexPLObj_smooth_and_pl :
    IsLSmooth 3 nonconvexPLObj nonconvexPLGrad ∧
    IsMuPL (1 / 27 : ℝ) 0 nonconvexPLObj nonconvexPLGrad

theorem nonconvex_pl_nsr_interp_vs_noisy :
    let gInterp : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then (1 / 2 : ℝ) * nonconvexPLGrad x else (3 / 2 : ℝ) * nonconvexPLGrad x
    let gNoisy : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then nonconvexPLGrad x - 1 else nonconvexPLGrad x + 1
    (∀ x : ℝ, empMean (fun i => gInterp i x) = nonconvexPLGrad x) ∧
    (∀ x : ℝ, empVar (fun i => gInterp i x) = (1 / 4 : ℝ) * (nonconvexPLGrad x) ^ 2) ∧
    (∀ (t : ℕ) (x₀ : ℝ),
      trajExpectWR (B

theorem interp2D_dynamic_nsr_jump_and_proxy_failure :
    let xFast : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let xSlow : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x => empMean (fun i => interp2DG i x)
    IsLSmooth 4 interp2DF gradF ∧
    IsMuPL 1 0 interp2DF gradF ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), empVar (fun i => interp2DG i x) ≤ 4 * ‖gradF x‖ ^ 2) ∧
    empVar (fun i => interp2DG i xFast) / ‖gradF xFast‖ ^ 2 = 1 / 4 ∧
    empVar (fun i => interp2DG i xSlow) / ‖gradF xSlow‖ ^ 2 = 4 ∧
    evalFactorWO 2 1 (5 / 4) < evalFactorWO 2 2 (5 / 4) ∧
    evalFactorWO 2 2 5 < evalFactorWO 2 1 5 ∧
    unifExpectWR (B

theorem o49_nonquad_critical_batch_witness :
    sampleCoeffWO 4 2 = 1 / 3 ∧
    sampleCoeffWO 4 2 < sampleCoeffWR 2 ∧
    ((1 : ℝ) / (1 * (1 / 100)) - (2 - 1) = 99) ∧
    ((1 : ℝ) / (1 * (1 / 10000)) - (2 - 1) = 9999) ∧
    (100 * ((1 : ℝ) / (1 * (1 / 100)) - (2 - 1)) < (1 : ℝ) / (1 * (1 / 10000)) - (2 - 1)) ∧
    deriv (deriv nonconvexPLObj) (Real.pi / 2) < 0

```

### `M38` — M38 (`M-5` | `M29 × M34 × A44`): — Two-Layer Causal Induction Heads: Sharp 1-Layer Impossibility, Exact `S_d` Full-Matrix — Symmetry Reduction, 3-Stage Circuit Emergence & Uncondit
*File*: `TheoryLab/NNSubRiemannian/M38TwoLayerInductionHead.lean` (1902 lines | 15 theorems, 34 lemmas, 32 defs)

**Definitions**: `oneHot`, `vecDot`, `vecNormSq`, `matVec`, `matFrobInner`, `oneLayerAttn`, `projCenter`, `attn1Prob`, `sVal`, `sValDeriv`, `attn2Prob`, `outZ`, `outQ`, `outQOff`, `indLossAt`, `indPopCE`, `layer1Out`, `fullAttn2Prob`, ... (+14 more)

```lean
theorem oneLayerAttn_perm_inv {m d : ℕ} (Q K Wv Wo : Matrix (Fin d) (Fin d) ℝ)
    (q : Fin d) (y : Fin m ↪ Fin d) (σ : Equiv.Perm (Fin m)) :
    oneLayerAttn Q K Wv Wo q (σ.toEmbedding.trans y) = oneLayerAttn Q K Wv Wo q y

theorem oneLayer_permEquiv_mse_lower {m d : ℕ} (hm : 0 < m)
    (y : Fin m ↪ Fin d) (f : Fin d → ℝ) :
    ((m : ℝ) - 1) / (m : ℝ) ≤
      (1 / (m : ℝ)) * ∑ t : Fin m, vecNormSq (fun i => f i - oneHot (y t) i)

theorem oneLayer_permEquiv_ce_lower {m d : ℕ} (hm : 0 < m)
    (y : Fin m ↪ Fin d) (p : Fin d → ℝ)
    (hp_pos : ∀ c : Fin d, 0 < p c) (hp_sum : ∑ c : Fin d, p c = 1) :
    Real.log (m : ℝ) ≤ (1 / (m : ℝ)) * ∑ t : Fin m, (-Real.log (p (y t)))

theorem oneLayer_permEquiv_top1_upper {m d : ℕ} (hm : 0 < m)
    (y : Fin m ↪ Fin d) (pred : Fin d) :
    (1 / (m : ℝ)) * (∑ t : Fin m, if pred = y t then (1 : ℝ) else 0) ≤ 1 / (m : ℝ)

theorem matrix_eq_smul_projCenter_of_perm_inv_rowSum_zero {d : ℕ} (hd : 2 ≤ d)
    (G : Matrix (Fin d) (Fin d) ℝ)
    (hperm : ∀ (π : Equiv.Perm (Fin d)) (i j : Fin d), G (π i) (π j) = G i j)
    (hrow : ∀ i : Fin d, ∑ j : Fin d, G i j = 0) :
    G = (matFrobInner G (projCenter d) / ((d : ℝ) - 1)) • projCenter d

theorem fullIndPopCE_eq_reduced {m d : ℕ} (hm : 0 < m) (hmd : m < d) (α β w : ℝ) :
    fullIndPopCE m d α (β • projCenter d) (w • projCenter d) = indPopCE m d α β w

theorem fullGradW_eq_smul_projCenter {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (α β w : ℝ) :
    fullGradW m d α (β • projCenter d) (w • projCenter d) =
      (gradW m d α β w / ((d : ℝ) - 1)) • projCenter d

theorem fullGradB_eq_smul_projCenter {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (α β w : ℝ) :
    fullGradB m d α (β • projCenter d) (w • projCenter d) =
      (gradBeta m d α β w / ((d : ℝ) - 1)) • projCenter d

theorem hasDerivAt_fullIndPopCE_alpha_sym {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (α β w : ℝ) :
    HasDerivAt (fun α' => fullIndPopCE m d α' (β • projCenter d) (w • projCenter d))
      (gradAlpha m d α β w) α

theorem fullIndGD_stays_on_sym_manifold {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (η : ℕ → ℝ) (t : ℕ) :
    let s := indGD m d η t
    fullIndGD m d η t = (s.1, s.2.1 • projCenter d, s.2.2 • projCenter d)

theorem indDelta_lower_and_pos {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (w : ℝ) (u : Fin m) :
    attn2Prob α β u u * ((d : ℝ) - (m : ℝ)) * outQOff m d α β w u ≤ indDelta m d α β w u ∧
    0 < indDelta m d α β w u

theorem indPopCE_grad_signs {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {α β w : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    gradW m d α β w < 0 ∧
    gradBeta m d α β w ≤ 0 ∧ (0 < w → gradBeta m d α β w < 0) ∧
    gradAlpha m d α β w ≤ 0 ∧ (0 < β → 0 < w → gradAlpha m d α β w < 0)

theorem indGD_three_stage_emergence {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {η : ℕ → ℝ} (hη : ∀ t, 0 < η t) :
    let s1 := indGD m d η 1
    let s2 := indGD m d η 2
    let s3 := indGD m d η 3
    s1.1 = 0 ∧ s1.2.1 = 0 ∧ s1.2.2 = η 0 * (1 / (m : ℝ) - 1 / (d : ℝ)) ∧ 0 < s1.2.2 ∧
    s2.1 = 0 ∧ 0 < s2.2.1 ∧ s1.2.2 < s2.2.2 ∧
    0 < s3.1 ∧ s2.2.1 < s3.2.1 ∧ s2.2.2 < s3.2.2

theorem twoLayer_induction_global_convergence {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {η : ℕ → ℝ} (hη : ∀ t, 0 < η t)
    (hsum_div : Filter.Tendsto (fun t => ∑ s ∈ Finset.range t, η s) Filter.atTop Filter.atTop) :
    let traj := fullIndGD m d η
    let red := indGD m d η
    (∀ t : ℕ, traj t = ((red t).1, (red t).2.1 • projCenter d, (red t).2.2 • projCenter d)) ∧
    Filter.Tendsto (fun t => (red t).2.2) Filter.atTop Filter.atTop ∧
    (∀ t : ℕ, 2 ≤ t → ∀ (x : Fin (m + 1) ↪ Fin d) (u : Fin m) (i : Fin d), i ≠ x u.succ →
      fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u i <
      fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u (x u.succ)) ∧
    Filter.Tendsto (fun t => fullIndPopCE m d (traj t).1 (traj t).2.1 (traj t).2.2)
      Filter.atTop (nhds 0)

theorem m38_induction_head_witness :
    (∀ (y : Fin 2 ↪ Fin 3) (f : Fin 3 → ℝ) (p : Fin 3 → ℝ) (pred : Fin 3),
      (∀ c, 0 < p c) → ∑ c, p c = 1 →
      (1 / 2 : ℝ) ≤ (1 / 2) * ∑ t : Fin 2, vecNormSq (fun i => f i - oneHot (y t) i) ∧
      Real.log 2 ≤ (1 / 2) * ∑ t : Fin 2, (-Real.log (p (y t))) ∧
      (1 / 2 : ℝ) * (∑ t : Fin 2, if pred = y t then (1 : ℝ) else 0) ≤ 1 / 2) ∧
    (let traj := fullIndGD 2 3 (fun _ => 1)
     let red := indGD 2 3 (fun _ => 1)
     (red 1).2.2 = 1 / 6 ∧
     0 < (red 3).1 ∧ 0 < (red 3).2.1 ∧ 0 < (red 3).2.2 ∧
     (∀ t : ℕ, 2 ≤ t → ∀ (x : Fin 3 ↪ Fin 3) (u : Fin 2) (i : Fin 3), i ≠ x u.succ →
       fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u i <
       fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u (x u.succ)) ∧
     Filter.Tendsto (fun t => fullIndPopCE 2 3 (traj t).1 (traj t).2.1 (traj t).2.2)
       Filter.atTop (nhds 0)) ∧
    (∀ (y : Fin 3 ↪ Fin 4) (f : Fin 4 → ℝ) (p : Fin 4 → ℝ) (pred : Fin 4),
      (∀ c, 0 < p c) → ∑ c, p c = 1 →
      (2 / 3 : ℝ) ≤ (1 / 3) * ∑ t : Fin 3, vecNormSq (fun i => f i - oneHot (y t) i) ∧
      Real.log 3 ≤ (1 / 3) * ∑ t : Fin 3, (-Real.log (p (y t))) ∧
      (1 / 3 : ℝ) * (∑ t : Fin 3, if pred = y t then (1 : ℝ) else 0) ≤ 1 / 3) ∧
    (let traj := fullIndGD 3 4 (fun _ => 1)
     Filter.Tendsto (fun t => fullIndPopCE 3 4 (traj t).1 (traj t).2.1 (traj t).2.2)
       Filter.atTop (nhds 0))

```

### `A44` — A44 (`A-3` | `A39 × A41 × A43`): — Exact Backpropagation PL, Multi-Step Joint `(B_t, W_t)` Pre-Norm Self-Attention GD — & Non-Uniform Learned-`B` Post-Norm Contraction
*File*: `TheoryLab/NNSubRiemannian/A44PreNormAttnExactGradGD.lean` (4713 lines | 13 theorems, 45 lemmas, 14 defs)

**Definitions**: `attnAvgDeriv`, `attnAdjG`, `layerGradW`, `layerGradB`, `layerPullback`, `deltaFromTop`, `deltaAt`, `exactGradW`, `exactGradB`, `colMaxProb`, `paramDistSq`, `paramDist`, `smoothConst0`, `jointGDState`

```lean
theorem rmsNormEpsDerivCLM_symm {d : ℕ} (ε : ℝ) (x u v : Euc d) :
    inner ℝ u (rmsNormEpsDerivCLM ε x v) = inner ℝ (rmsNormEpsDerivCLM ε x u) v

theorem rmsNormEpsDerivCLM_opNorm_le_div {d : ℕ} {ε c₀ : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 ≤ c₀) {x : Euc d} (hx : c₀ ^ 2 * (d : ℝ) ≤ ‖x‖ ^ 2) :
    ‖rmsNormEpsDerivCLM ε x‖ ≤ 1 / Real.sqrt (c₀ ^ 2 + ε)

theorem rmsNormEpsDerivCLM_sub_le {d : ℕ} {ε c₀ : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 ≤ c₀)
    {x y : Euc d} (hx : c₀ ^ 2 * (d : ℝ) ≤ ‖x‖ ^ 2) (hy : c₀ ^ 2 * (d : ℝ) ≤ ‖y‖ ^ 2)
    (v : Euc d) :
    ‖rmsNormEpsDerivCLM ε x v - rmsNormEpsDerivCLM ε y v‖ ≤
      (6 / (Real.sqrt (d : ℝ) * (c₀ ^ 2 + ε))) * ‖x - y‖ * ‖v‖

theorem hasDerivAt_attnAvg_curve {T d : ℕ} (hT : 0 < T)
    (Bf : ℝ → Matrix (Fin d) (Fin d) ℝ) (Zf : ℝ → Fin T → Euc d)
    (ΔB : Matrix (Fin d) (Fin d) ℝ) (ΔZ : Fin T → Euc d) {t : ℝ}
    (hB : ∀ p q : Fin d, HasDerivAt (fun τ => Bf τ p q) (ΔB p q) t)
    (hZ : ∀ j : Fin T, HasDerivAt (fun τ => Zf τ j) (ΔZ j) t) (i : Fin T) :
    HasDerivAt (fun τ => attnAvg (Bf τ) (Zf τ) i) (attnAvgDeriv (Bf t) (Zf t) ΔB ΔZ i) t

theorem sum_inner_attnAvgDeriv_eq_adjoint {T d : ℕ}
    (B W : Matrix (Fin d) (Fin d) ℝ) (Z δ ΔZ : Fin T → Euc d) (ΔB : Matrix (Fin d) (Fin d) ℝ) :
    let p := attnProb B Z
    let zbar := attnAvg B Z
    let w : Fin T → Fin T → ℝ := fun i j => p i j * inner ℝ (matCLM Wᵀ (δ i)) (Z j - zbar i)
    ∑ i : Fin T, inner ℝ (δ i) (matCLM W (attnAvgDeriv B Z ΔB ΔZ i)) =
      frobInner (∑ i : Fin T, ∑ j : Fin T, w i j • outerVec (Z i) (Z j)) ΔB +
        ∑ k : Fin T, inner ℝ (attnAdjG B W Z δ k) (ΔZ k)

theorem hasDerivAt_preNormAttnLoss_line {T d L : ℕ} {ε : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (B W ΔB ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (X₀ YStar : Fin T → Euc d) (t : ℝ) :
    let Bt : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => B ℓ + t • ΔB ℓ
    let Wt : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => W ℓ + t • ΔW ℓ
    HasDerivAt
      (fun τ => preNormAttnLoss ε (fun ℓ => B ℓ + τ • ΔB ℓ) (fun ℓ => W ℓ + τ • ΔW ℓ) X₀ YStar)
      (∑ ℓ : Fin L,
        (frobInner (exactGradB ε Bt Wt X₀ YStar ℓ) (ΔB ℓ) +
         frobInner (exactGradW ε Bt Wt X₀ YStar ℓ) (ΔW ℓ))) t

theorem backprop_delta_bounds {T d L : ℕ} {ε R_W M_B C_col : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_nn : 0 ≤ R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B) (hC : 0 ≤ C_col)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W)
    (hX_lo : ∀ k < L, ∀ i : Fin T, (1 - R_W) * Real.sqrt (d : ℝ) ≤
      ‖preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i‖)
    (hcol : ∀ ℓ : Fin L, colMaxProb hT (B ℓ)
      (rnSeq ε (preNormAttnState ε (1 / (L : ℝ)) B W X₀ ℓ.val)) ≤ C_col) :
    let Lφ := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
    let Kg := Real.sqrt C_col + 2 * (d : ℝ) * M_B * (1 + Real.sqrt C_col)
    let γ := Lφ * Kg * R_W
    let r := fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i
    ∀ ℓ ≤ L,
      Real.sqrt (tokNormSq (deltaAt ε B W X₀ YStar ℓ)) ≤ Real.exp γ * Real.sqrt (tokNormSq r) ∧
      Real.sqrt (tokNormSq (fun i => deltaAt ε B W X₀ YStar ℓ i - r i)) ≤
        (Real.exp γ - 1) * Real.sqrt (tokNormSq r)

theorem preNorm_attn_exact_grad_pl_lower {T d L : ℕ} {ε β R_W R_B : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hTd : T ≤ d)
    (hε : 0 < ε) (hβ : 0 < β) (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hRB : 0 ≤ R_B)
    (YStar : Fin T → Euc d)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ - β • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ R_B)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W)
    (hcol_small :
      let Lφ2 := 2 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let δZ := Lφ2 * R_W * Real.sqrt (d : ℝ)
      (T : ℝ) * (2 * (d : ℝ) * R_B + 4 * Real.sqrt (d : ℝ) * (β * Real.sqrt (d : ℝ)) * δZ) ≤ 1)
    (hpert :
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let δZ := (1 + 4 * (d : ℝ) * (β * Real.sqrt (d : ℝ))) * (2 * Lφ1) * R_W * Real.sqrt (d : ℝ) +
                2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_B
      let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
      let γbk := Lφ1 * Kg2 * R_W
      Real.sqrt (T : ℝ) * δZ + Real.sqrt ((T : ℝ) * (d : ℝ)) * (Real.exp γbk - 1) ≤ s₀ * gap / 2) :
    let X₀ := orthTokens hTd
    let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
    let s := β * ((d : ℝ) / (1 + ε))
    let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
    let μ₀ := (s₀ * gap) ^ 2 / 4
    0 < μ₀ ∧
    (2 * μ₀ / (L : ℝ)) * preNormAttnLoss ε B W X₀ YStar ≤
      ∑ ℓ : Fin L, frobNorm (exactGradW ε B W X₀ YStar ℓ) ^ 2 ∧
    (2 * μ₀ / (L : ℝ)) * preNormAttnLoss ε B W X₀ YStar ≤
      ∑ ℓ : Fin L, (frobNorm (exactGradB ε B W X₀ YStar ℓ) ^ 2 +
        frobNorm (exactGradW ε B W X₀ YStar ℓ) ^ 2)

theorem exactGrad_lipschitz_on_ball {T d L : ℕ} {ε R_W M_B R_r : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B) (hRr : 0 ≤ R_r)
    (X₀ YStar : Fin T → Euc d) (hX₀_lo : ∀ i : Fin T, Real.sqrt (d : ℝ) ≤ ‖X₀ i‖)
    (B W B' W' : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W) (hW' : ∀ ℓ : Fin L, frobNorm (W' ℓ) ≤ R_W)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B) (hB' : ∀ ℓ : Fin L, frobNorm (B' ℓ) ≤ M_B)
    (hr_le : Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i)) ≤ R_r)
    (hr'_le : Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ L i - YStar i)) ≤ R_r) :
    paramDist (fun ℓ => exactGradB ε B' W' X₀ YStar ℓ - exactGradB ε B W X₀ YStar ℓ)
      (fun ℓ => exactGradW ε B' W' X₀ YStar ℓ - exactGradW ε B W X₀ YStar ℓ) ≤
    (smoothConst0 T d ε R_W M_B R_r / (L : ℝ)) *
      paramDist (fun ℓ => B' ℓ - B ℓ) (fun ℓ => W' ℓ - W ℓ)

theorem preNorm_attn_gd_descent_step {T d L : ℕ} {ε R_W M_B R_r η : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B) (hRr : 0 ≤ R_r)
    (hη_pos : 0 < η) (hη_le : η ≤ (L : ℝ) / smoothConst0 T d ε R_W M_B R_r)
    (X₀ YStar : Fin T → Euc d) (hX₀_lo : ∀ i : Fin T, Real.sqrt (d : ℝ) ≤ ‖X₀ i‖)
    (hRr_ball : Real.sqrt (T : ℝ) * (tokMax hT X₀ + R_W * Real.sqrt (d : ℝ)) +
      Real.sqrt (tokNormSq YStar) ≤ R_r)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W) (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B)
    (hW' : ∀ ℓ : Fin L, frobNorm (W ℓ - η • exactGradW ε B W X₀ YStar ℓ) ≤ R_W)
    (hB' : ∀ ℓ : Fin L, frobNorm (B ℓ - η • exactGradB ε B W X₀ YStar ℓ) ≤ M_B) :
    let gB := exactGradB ε B W X₀ YStar
    let gW := exactGradW ε B W X₀ YStar
    preNormAttnLoss ε (fun ℓ => B ℓ - η • gB ℓ) (fun ℓ => W ℓ - η • gW ℓ) X₀ YStar ≤
      preNormAttnLoss ε B W X₀ YStar - (η / 2) * paramDistSq gB gW

theorem preNorm_attn_joint_gd_global_convergence {T d L : ℕ} {ε β R_W R_B c_η : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hTd : T ≤ d)
    (hε : 0 < ε) (hβ : 0 < β) (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hRB_pos : 0 < R_B)
    (YStar : Fin T → Euc d)
    (B₀ W₀ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB₀ : ∀ ℓ : Fin L, frobNorm (B₀ ℓ - β • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ R_B / 2)
    (hW₀ : ∀ ℓ : Fin L, frobNorm (W₀ ℓ) ≤ R_W / 2)
    (hcol_small :
      let Lφ2 := 2 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let δZ := Lφ2 * R_W * Real.sqrt (d : ℝ)
      (T : ℝ) * (2 * (d : ℝ) * R_B + 4 * Real.sqrt (d : ℝ) * (β * Real.sqrt (d : ℝ)) * δZ) ≤ 1)
    (hpert :
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let δZ := (1 + 4 * (d : ℝ) * (β * Real.sqrt (d : ℝ))) * (2 * Lφ1) * R_W * Real.sqrt (d : ℝ) +
                2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_B
      let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
      let γbk := Lφ1 * Kg2 * R_W
      Real.sqrt (T : ℝ) * δZ + Real.sqrt ((T : ℝ) * (d : ℝ)) * (Real.exp γbk - 1) ≤ s₀ * gap / 2)
    (hη_pos : 0 < c_η)
    (hη_beta :
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let X₀ := orthTokens hTd
      let R_r := Real.sqrt (T : ℝ) * (tokMax hT X₀ + R_W * Real.sqrt (d : ℝ)) + Real.sqrt (tokNormSq YStar)
      c_η ≤ 1 / smoothConst0 T d ε R_W M_B R_r)
    (hη_mu :
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let μ₀ := (s₀ * gap) ^ 2 / 4
      c_η ≤ 1 / (2 * μ₀))
    (hr₀_W :
      let X₀ := orthTokens hTd
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let μ₀ := (s₀ * gap) ^ 2 / 4
      let q := 1 - c_η * μ₀
      let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
      let C_W := Real.sqrt ((T : ℝ) * (d : ℝ)) * Real.exp (Lφ1 * Kg2 * R_W)
      let r₀ := Real.sqrt (2 * preNormAttnLoss ε B₀ W₀ X₀ YStar)
      c_η * C_W * r₀ / (1 - Real.sqrt q) ≤ R_W / 2)
    (hr₀_B :
      let X₀ := orthTokens hTd
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let μ₀ := (s₀ * gap) ^ 2 / 4
      let q := 1 - c_η * μ₀
      let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
      let C_B := 2 * (d : ℝ) * R_W * Real.sqrt ((T : ℝ) * (d : ℝ)) * Real.exp (Lφ1 * Kg2 * R_W)
      let r₀ := Real.sqrt (2 * preNormAttnLoss ε B₀ W₀ X₀ YStar)
      c_η * C_B * r₀ / (1 - Real.sqrt q) ≤ R_B / 2) :
    let X₀ := orthTokens hTd
    let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
    let s := β * ((d : ℝ) / (1 + ε))
    let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
    let μ₀ := (s₀ * gap) ^ 2 / 4
    let q := 1 - c_η * μ₀
    let traj := jointGDState ε (c_η * (L : ℝ)) B₀ W₀ X₀ YStar
    0 < μ₀ ∧ 0 < q ∧ q < 1 ∧
    (∀ t : ℕ,
      (∀ ℓ : Fin L, frobNorm ((traj t).2 ℓ) ≤ R_W) ∧
      (∀ ℓ : Fin L, frobNorm ((traj t).1 ℓ - β • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ R_B) ∧
      preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar ≤ q ^ t * preNormAttnLoss ε B₀ W₀ X₀ YStar) ∧
    Filter.Tendsto (fun t => preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar) Filter.atTop (nhds 0)

theorem postNorm_attn_learnedB_contraction {T : ℕ} (hT : 0 < T)
    (B W : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : frobNorm B ≤ 1 / 500)
    (hW : frobNorm (W - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2) :
    let layer := fun (X : Fin T → Euc 2) (i : Fin T) =>
      rmsNormEps (1 / 4) (X i + matCLM W (tanhVec (attnAvg B X i)))
    (∀ X : Fin T → Euc 2, (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
      ∀ i k, (4 / 5 : ℝ) ≤ layer X i k ∧ layer X i k ≤ 6 / 5) ∧
    (∀ X X' : Fin T → Euc 2,
      (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
      (∀ i k, (4 / 5 : ℝ) ≤ X' i k ∧ X' i k ≤ 6 / 5) →
      tokMax hT (fun i => layer X' i - layer X i) ≤
        (97 / 100 : ℝ) * tokMax hT (fun i => X' i - X i))

theorem a44_exact_grad_gd_and_learnedB_post_witness :
    (let B_nu : Matrix (Fin 2) (Fin 2) ℝ := (1 / 1000 : ℝ) • Matrix.of ![![1, 0], ![0, -1]]
     let X_nu : Fin 2 → Euc 2 := ![WithLp.toLp 2 ![4 / 5, 6 / 5], WithLp.toLp 2 ![6 / 5, 4 / 5]]
     frobNorm B_nu ≤ 1 / 500 ∧
     attnProb B_nu X_nu 0 0 < attnProb B_nu X_nu 0 1 ∧
     ∀ (T : ℕ) (hT : 0 < T) (X X' : Fin T → Euc 2),
       (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
       (∀ i k, (4 / 5 : ℝ) ≤ X' i k ∧ X' i k ≤ 6 / 5) →
       tokMax hT (fun i =>
         rmsNormEps (1 / 4) (X' i + matCLM ((20 : ℝ) • 1) (tanhVec (attnAvg B_nu X' i))) -
         rmsNormEps (1 / 4) (X i + matCLM ((20 : ℝ) • 1) (tanhVec (attnAvg B_nu X i)))) ≤
       (97 / 100 : ℝ) * tokMax hT (fun i => X' i - X i)) ∧
    (∀ (L : ℕ) (hL : 0 < L),
      let X₀ := orthTokens (le_refl 2)
      let B₀ : Fin L → Matrix (Fin 2) (Fin 2) ℝ := fun _ => (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let W₀ : Fin L → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
      ∃ (c_η q r_max : ℝ), 0 < c_η ∧ 0 < q ∧ q < 1 ∧ 0 < r_max ∧
        ∀ (YStar : Fin 2 → Euc 2),
          Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) ≤ r_max →
          let traj := jointGDState (1 / 4) (c_η * (L : ℝ)) B₀ W₀ X₀ YStar
          (∀ t : ℕ, preNormAttnLoss (1 / 4) (traj t).1 (traj t).2 X₀ YStar ≤
            q ^ t * preNormAttnLoss (1 / 4) B₀ W₀ X₀ YStar) ∧
          Filter.Tendsto (fun t => preNormAttnLoss (1 / 4) (traj t).1 (traj t).2 X₀ YStar)
            Filter.atTop (nhds 0))

```

### `D43` — D43 (`D43-R` | `O15 × O41 × O45 × O39` | Motivated by `P01`): — Sharp Two-Sided Operator-Norm Amplification Under Non-Commuting Moving Shaped Weight Decay
*File*: `TheoryLab/NNSubRiemannian/D43MovingShapedWDAmplification.lean` (668 lines | 3 theorems, 0 lemmas, 2 defs)

**Definitions**: `SPDContraction`, `backVec`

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

```

### `M37` — M37 (`M37-R` | `M01 × O05 × O07 × O45` | Motivated by `P01`): — Rectangularity-Dependent Optimal Asymmetric Preconditioning, — Wide-Matrix Projector Derivative & Batch-Size No-Go T
*File*: `TheoryLab/NNSubRiemannian/M37WidePolarRiskAndBatchNoGo.lean` (594 lines | 7 theorems, 0 lemmas, 3 defs)

**Definitions**: `HasMatDerivAt`, `batchSignalFactor`, `oneStepRisk`

```lean
theorem rowspace_projector_hasDerivAt {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Ginv : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (Ginv' : Matrix (Fin m) (Fin m) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) {a₀ : ℝ}
    (hL : Lᵀ = L)
    (hA : HasMatDerivAt A (-(A a₀ * L)) a₀)
    (hGinv : HasMatDerivAt Ginv Ginv' a₀)
    (hinv_left : ∀ a, Ginv a * (A a * (A a)ᵀ) = 1)
    (hinv_right0 : (A a₀ * (A a₀)ᵀ) * Ginv a₀ = 1) :
    let Proj : ℝ → Matrix (Fin n) (Fin n) ℝ := fun a => (A a)ᵀ * Ginv a * A a
    HasMatDerivAt Proj (-(Proj a₀ * L * (1 - Proj a₀) + (1 - Proj a₀) * L * Proj a₀)) a₀

theorem wide_projector_curvature_cost_hasDerivAt {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (Proj : ℝ → Matrix (Fin n) (Fin n) ℝ) {b a₀ : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hP_symm : (Proj a₀)ᵀ = Proj a₀) (hP_idem : Proj a₀ * Proj a₀ = Proj a₀)
    (hP_deriv : HasMatDerivAt Proj
      (-(Proj a₀ * orthDiag Q (fun i => Real.log (c i)) * (1 - Proj a₀) +
        (1 - Proj a₀) * orthDiag Q (fun i => Real.log (c i)) * Proj a₀)) a₀) :
    let M := orthDiag Q (fun i => c i ^ (1 - 2 * b))
    let g' := -∑ i : Fin n, ∑ j : Fin n,
      (c i ^ (1 - 2 * b) - c j ^ (1 - 2 * b)) *
      (Real.log (c i) - Real.log (c j)) *
      (Qᵀ * Proj a₀ * Q) i j ^ 2
    HasDerivAt (fun a => Matrix.trace (M * Proj a)) g' a₀ ∧
    (b < 1 / 2 → g' ≤ 0) ∧
    (b < 1 / 2 → (∃ i j : Fin n, c i ≠ c j ∧ (Qᵀ * Proj a₀ * Q) i j ≠ 0) → g' < 0)

theorem tall_square_risk_minimizer_eq_b {mn B τ h b g₀ : ℝ} {f g : ℝ → ℝ}
    (hB : 0 < B) (hh : 0 < h)
    (hg : ∀ a, g a = g₀)
    (hf_max : ∀ a, a ≠ b → f a < f b) :
    ∀ a, a ≠ b → oneStepRisk mn B τ h f g b < oneStepRisk mn B τ h f g a

theorem wide_risk_minimizer_strictly_gt_b {mn B τ h b g' : ℝ} {f g : ℝ → ℝ}
    (hh : 0 < h) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hf_max : ∀ a ∈ Set.Icc (0 : ℝ) 1, f a ≤ f b)
    (hf_deriv : HasDerivAt f 0 b)
    (hg_anti : ∀ a ∈ Set.Icc (0 : ℝ) b, g b ≤ g a)
    (hg_deriv : HasDerivAt g g' b) (hg'_neg : g' < 0) :
    HasDerivAt (oneStepRisk mn B τ h f g) ((h ^ 2 / 2) * g') b ∧
    (h ^ 2 / 2) * g' < 0 ∧
    (∀ a ∈ Set.Icc (0 : ℝ) b, ∃ a' ∈ Set.Ioc b 1,
      oneStepRisk mn B τ h f g a' < oneStepRisk mn B τ h f g a) ∧
    (∀ aStar ∈ Set.Icc (0 : ℝ) 1,
      (∀ a ∈ Set.Icc (0 : ℝ) 1, oneStepRisk mn B τ h f g aStar ≤ oneStepRisk mn B τ h f g a) →
      b < aStar)

theorem fixed_step_batch_comparative_statics {mn B₁ B₂ τ h : ℝ} {f g : ℝ → ℝ}
    {S : Set ℝ} {a₁ a₂ : ℝ}
    (hB1 : 0 < B₁) (hB12 : B₁ < B₂) (hτ : 0 < τ) (hh : 0 < h)
    (ha1 : a₁ ∈ S) (ha2 : a₂ ∈ S)
    (hmin1 : ∀ a ∈ S, oneStepRisk mn B₁ τ h f g a₁ ≤ oneStepRisk mn B₁ τ h f g a)
    (hmin2 : ∀ a ∈ S, oneStepRisk mn B₂ τ h f g a₂ ≤ oneStepRisk mn B₂ τ h f g a) :
    f a₁ ≤ f a₂ ∧
    g a₁ ≤ g a₂ ∧
    (StrictAntiOn f S → a₂ ≤ a₁)

theorem lr_optimized_batch_size_nogo {mn B₁ B₂ τ : ℝ} {f g : ℝ → ℝ}
    (hB1 : 0 < B₁) (hB2 : 0 < B₂) :
    (∀ B : ℝ, 0 < B → ∀ a : ℝ, 0 < f a → 0 < g a →
      let hStar := batchSignalFactor B τ * f a / g a
      0 < hStar ∧
      oneStepRisk mn B τ hStar f g a =
        mn / 2 - (1 / (2 * (1 + τ ^ 2 / B))) * (f a ^ 2 / g a) ∧
      ∀ h : ℝ, oneStepRisk mn B τ hStar f g a ≤ oneStepRisk mn B τ h f g a) ∧
    (∀ (S : Set ℝ) (aStar : ℝ), (∀ a ∈ S, 0 < f a ∧ 0 < g a) → aStar ∈ S →
      ((∀ a ∈ S,
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f a / g a) f g a) ↔
       (∀ a ∈ S, f a ^ 2 / g a ≤ f aStar ^ 2 / g aStar)) ∧
      ((∀ a ∈ S,
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f a / g a) f g a) ↔
       (∀ a ∈ S,
          oneStepRisk mn B₂ τ (batchSignalFactor B₂ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₂ τ (batchSignalFactor B₂ τ * f a / g a) f g a)))

theorem m37_wide_polar_risk_witness :
    let c : Fin 2 → ℝ := ![4, 1]
    let Proj₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • !![4, 2; 2, 1]
    Proj₀ᵀ = Proj₀ ∧
    Proj₀ * Proj₀ = Proj₀ ∧
    (-∑ i : Fin 2, ∑ j : Fin 2,
      (c i ^ (1 - 2 * (0 : ℝ)) - c j ^ (1 - 2 * (0 : ℝ))) *
      (Real.log (c i) - Real.log (c j)) * Proj₀ i j ^ 2) = -(24 / 25 : ℝ) * Real.log 4 ∧
    -(24 / 25 : ℝ) * Real.log 4 < 0

```

### `O46` — O46 (`O46-R` | `O41 × O44 × O45 × E07` | Motivated by `P01`): — Wide Asymmetric Polar Descent: Convex Even Lyapunov Potential, Asymptotic Sign Reversal, — Top-`m` Two-Cycle Global 
*File*: `TheoryLab/NNSubRiemannian/O46WideAsymmetricPolarTwoCycle.lean` (1337 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem wide_polar_lyapunov_descent_and_sign_reversal {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam k : Fin n → ℝ)
    (Z P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {η s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s)
    (hpol : ∀ t, IsRectPolar (Z t * orthDiag Q (fun i => Real.sqrt (k i))) (P t) (S t))
    (hstep : ∀ t, Z (t + 1) =
      Z t * (1 - orthDiag Q lam) - (η * s) • (P t * orthDiag Q (fun i => Real.sqrt (k i)))) :
    let Λs := orthDiag Q (fun i => Real.sqrt (lam i))
    let V : ℕ → ℝ := fun t =>
      frobInner (Z t) (Z t) - (1 / 2) * frobInner (Z t * Λs) (Z t * Λs) -
      (η * s) * Matrix.trace (S t)
    (∀ t : ℕ, V (t + 1) - V t ≤
      -(1 / 2) * frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs)) ∧
    (∀ t : ℕ, -((η * s) ^ 2 / 2) * ∑ i : Fin n, (k i / (2 - lam i)) ≤ V t) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs) ≤
        2 * (V 0 + ((η * s) ^ 2 / 2) * ∑ i : Fin n, (k i / (2 - lam i)))) ∧
    Filter.Tendsto (fun t : ℕ => frobInner (Z t + Z (t + 1)) (Z t + Z (t + 1)))
      Filter.atTop (nhds 0)

theorem wide_polar_two_cycle_classification_and_top_m_minimum {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam k : Fin n → ℝ)
    {η s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s) :
    let Λ := orthDiag Q lam
    let Λs := orthDiag Q (fun i => Real.sqrt (lam i))
    let Ks := orthDiag Q (fun i => Real.sqrt (k i))
    let B := orthDiag Q (fun i => 2 - lam i)
    let Binv := orthDiag Q (fun i => (2 - lam i)⁻¹)
    (∀ (Z P : Matrix (Fin m) (Fin n) ℝ),
      Z * (1 - Λ) - (η * s) • (P * Ks) = -Z ↔ Z * B = (η * s) • (P * Ks)) ∧
    (∀ (S : Finset (Fin n)) (P_S : Matrix (Fin m) (Fin n) ℝ),
      SpecLe P_S 1 →
      P_Sᵀ * P_S = orthDiag Q (fun i => if i ∈ S then (1 : ℝ) else 0) →
      let Z_S := (η * s) • (P_S * Ks * Binv)
      let S_mat := (η * s) • orthDiag Q (fun i => if i ∈ S then k i / (2 - lam i) else 0)
      IsRectPolar (Z_S * Ks) P_S S_mat ∧
      Z_S * (1 - Λ) - (η * s) • (P_S * Ks) = -Z_S ∧
      frobInner Z_S Z_S - (1 / 2) * frobInner (Z_S * Λs) (Z_S * Λs) - (η * s) * Matrix.trace S_mat =
        -((η * s) ^ 2 / 2) * ∑ i ∈ S, (k i / (2 - lam i)))

theorem wide_polar_1xn_saddle_and_local_contraction {n : ℕ} (hn : 0 < n)
    (lam k : Fin n → ℝ)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1) (hk : ∀ i, 0 < k i)
    (htop : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → k i / (2 - lam i) < k ⟨0, hn⟩ / (2 - lam ⟨0, hn⟩)) :
    let b : Fin n → ℝ := fun i => 2 - lam i
    let μ : Fin n → ℝ := fun i => k i / b i
    (∀ j : Fin n, j ≠ ⟨0, hn⟩ → 1 < 1 + b ⟨0, hn⟩ * (μ ⟨0, hn⟩ / μ j - 1)) ∧
    (∀ i : Fin n, i ≠ ⟨0, hn⟩ → |1 + b i * (μ i / μ ⟨0, hn⟩ - 1)| < 1)

theorem wide_polar_1xn_global_top_mode_convergence {n : ℕ} (hn : 0 < n)
    (lam k : Fin n → ℝ) (Y : ℕ → (Fin n → ℝ)) {η s : ℝ}
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s)
    (htop : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → k i / (2 - lam i) < k ⟨0, hn⟩ / (2 - lam ⟨0, hn⟩))
    (hY0_ne : ∀ t : ℕ, Y t ⟨0, hn⟩ ≠ 0)
    (hstep : ∀ t i, Y (t + 1) i =
      (1 - lam i) * Y t i - (η * s) * (k i * Y t i / vecNorm2 (fun j => k j * Y t j))) :
    let b : Fin n → ℝ := fun i => 2 - lam i
    let μ : Fin n → ℝ := fun i => k i / b i
    let α : ℕ → ℝ := fun t => (η * s) / vecNorm2 (fun j => k j * Y t j)
    Filter.Tendsto α Filter.atTop (nhds (1 / μ ⟨0, hn⟩)) ∧
    (∀ i : Fin n, i ≠ ⟨0, hn⟩ → Filter.Tendsto (fun t => Y t i) Filter.atTop (nhds 0)) ∧
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Filter.Tendsto (fun t => (-1 : ℝ) ^ t * Y t ⟨0, hn⟩) Filter.atTop
        (nhds (σ * (η * s / b ⟨0, hn⟩))))

```
