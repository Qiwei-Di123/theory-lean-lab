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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `77e627a`, committed `2027-01-01 17:10:37 +0000`)
- **Generated**: `2027-01-01 17:15 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 350 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `350` Lean files (`370,758` lines), **`2568`** public `theorem` declarations, **`1881`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=54 (Architecture) | `O`=63 (Optimizers) | `D`=56 (Dynamics & Generalization) | `M`=51 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O59` — O59 (`O-4` | `O56 × O49`): — Optimal Importance-Sampling `PAGE` (`O(n + √n L̄ / ε)` Non-Convex Stationary & — Single-Loop `μ`-PL Linear Convergence, `n^{1/6}` Separation vs. `SVRG`
*File*: `TheoryLab/NNSubRiemannian/O59ImportanceSamplingPAGE.lean` (1318 lines | 10 theorems, 26 lemmas, 11 defs)

**Definitions**: `batchWeight`, `batchExpect`, `batchMean`, `pageDiff`, `pageUpdate`, `pageStepExpect`, `pageIterExpect`, `pageSumExpect`, `pageOptEta`, `pagePLEta`, `pageOraclePerStep`

```lean
theorem pageUpdate_error_var_exact {n b : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (hb : 1 ≤ b)
    (grad : Fin n → E → E) (x x' g : E) :
    let μ := empMean (fun i => grad i x') - empMean (fun i => grad i x)
    batchExpect (b

theorem page_nonconvex_stationary_rate {n b T : ℕ} {q : ℝ} {p : Fin n → ℝ}
    (hp : IsProbVec p) (hb : 1 ≤ b) (hT : 1 ≤ T) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f fStar η : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hlb : ∀ x : E, fStar ≤ f x)
    (hη_pos : 0 < η) (hden_pos : 0 < L_f + Real.sqrt ((1 - q) / (q * (b : ℝ))) * leff n p L)
    (hη_le : η ≤ pageOptEta L_f (leff n p L) q b) (x0 : E) :
    let gFull := fun y => empMean (fun i => grad i y)
    (T : ℝ)⁻¹ * pageSumExpect b q p grad η T (fun s => ‖gFull s.1‖ ^ 2) (x0, gFull x0) ≤
      2 * (f x0 - fStar) / (η * (T : ℝ))

theorem page_optimal_oracle_complexity {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f fStar ε : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hlb : ∀ x : E, fStar ≤ f x) (hLeff_pos : 0 < leff n p L) (hε : 0 < ε) (x0 : E)
    (hgap_pos : 0 < f x0 - fStar) :
    let b := Nat.ceil (Real.sqrt (n : ℝ))
    let q := (b : ℝ) / ((n : ℝ) + (b : ℝ))
    let L_eff := leff n p L
    let η := 1 / (L_f + L_eff)
    let T := Nat.ceil (2 * (L_f + L_eff) * (f x0 - fStar) / ε)
    let gFull := fun y => empMean (fun i => grad i y)
    1 ≤ b ∧ 0 < q ∧ q < 1 ∧ η ≤ pageOptEta L_f L_eff q b ∧
    pageOraclePerStep n b q ≤ 3 * (Real.sqrt (n : ℝ) + 1) ∧
    (T : ℝ)⁻¹ * pageSumExpect b q p grad η T (fun s => ‖gFull s.1‖ ^ 2) (x0, gFull x0) ≤ ε ∧
    (n : ℝ) + (T : ℝ) * pageOraclePerStep n b q ≤
      (n : ℝ) + 3 * (Real.sqrt (n : ℝ) + 1) * (2 * (L_f + L_eff) * (f x0 - fStar) / ε + 1)

theorem page_nonconvex_pl_global_linear_conv {n b : ℕ} {q : ℝ} {p : Fin n → ℝ}
    (hp : IsProbVec p) (hb : 1 ≤ b) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f μ fStar η : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hPL : IsMuPL μ fStar f (fun x => empMean (fun i => grad i x)))
    (hμ : 0 < μ) (hη_pos : 0 < η)
    (hden_pos : 0 < L_f + Real.sqrt (2 * (1 - q) / (q * (b : ℝ))) * leff n p L)
    (hη_le : η ≤ pagePLEta L_f (leff n p L) q b) (x0 : E) :
    let gFull := fun y => empMean (fun i => grad i y)
    let ρ := max (1 - η * μ) (1 - q / 2)
    1 / 2 ≤ ρ ∧ ρ < 1 ∧
    (∀ T : ℕ,
      pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0) ≤
        ρ ^ T * (f x0 - fStar)) ∧
    Tendsto (fun T : ℕ =>
      pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0)) atTop (𝓝 0)

theorem page_pl_optimal_oracle_complexity {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f μ fStar ε : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hPL : IsMuPL μ fStar f (fun x => empMean (fun i => grad i x)))
    (hμ : 0 < μ) (hLeff_pos : 0 < leff n p L) (hε : 0 < ε) (x0 : E)
    (hε_lt : ε < f x0 - fStar) :
    let b := Nat.ceil (Real.sqrt (n : ℝ))
    let q := (b : ℝ) / ((n : ℝ) + (b : ℝ))
    let L_eff := leff n p L
    let η := 1 / (L_f + Real.sqrt 2 * L_eff)
    let κ_eff := (L_f + Real.sqrt 2 * L_eff) / μ
    let T := Nat.ceil ((κ_eff + 2 * Real.sqrt (n : ℝ) + 2) * Real.log ((f x0 - fStar) / ε))
    let gFull := fun y => empMean (fun i => grad i y)
    pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0) ≤ ε ∧
    (n : ℝ) + (T : ℝ) * pageOraclePerStep n b q ≤
      (n : ℝ) + 3 * (Real.sqrt (n : ℝ) + 1) *
        ((κ_eff + 2 * Real.sqrt (n : ℝ) + 2) * Real.log ((f x0 - fStar) / ε) + 1)

theorem page_q_one_eq_gd {n b : ℕ} (p : Fin n → ℝ) (grad : Fin n → E → E)
    (L_f L_eff η : ℝ) (φ : E × E → ℝ) (s : E × E) :
    pageStepExpect b 1 p grad η φ s =
      φ (s.1 - η • s.2, empMean (fun i => grad i (s.1 - η • s.2))) ∧
    pageOptEta L_f L_eff 1 b = 1 / L_f ∧
    pagePLEta L_f L_eff 1 b = 1 / L_f

theorem page_optimal_importance_vs_uniform {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (L : Fin n → ℝ) (hL : ∀ i, 0 < L i) (hne : ∃ i j : Fin n, L i ≠ L j)
    {L_f q : ℝ} (hLf : 0 ≤ L_f) (hq0 : 0 < q) (hq1 : q < 1) :
    let pOpt := optProb L
    let pUnif := unifProb n
    leff n pOpt L < leff n pUnif L ∧
    pageOptEta L_f (leff n pUnif L) q b < pageOptEta L_f (leff n pOpt L) q b ∧
    pagePLEta L_f (leff n pUnif L) q b < pagePLEta L_f (leff n pOpt L) q b

theorem page_vs_svrg_complexity_separation {κ : ℝ} (hκ : 0 < κ) :
    (∀ n : ℕ, 2 ≤ n →
      Real.sqrt (n : ℝ) * κ < (n : ℝ) ^ ((2 : ℝ) / 3) * κ ∧
      ((n : ℝ) ^ ((2 : ℝ) / 3) * κ) / (Real.sqrt (n : ℝ) * κ) = (n : ℝ) ^ ((1 : ℝ) / 6)) ∧
    (∀ C : ℝ, ∃ n : ℕ, 2 ≤ n ∧ C * (Real.sqrt (n : ℝ) * κ) < (n : ℝ) ^ ((2 : ℝ) / 3) * κ)

theorem page_q_zero_nonconv_counterexample {η x0 : ℝ} (hη : 0 < η) (hx0 : x0 ≠ 0) :
    let f : ℝ → ℝ := fun x => x ^ 2 / 2
    let gComp : Fin 2 → ℝ → ℝ := ![fun x => 2 * x, fun _ => 0]
    let p : Fin 2 → ℝ := unifProb 2
    (∀ t : ℕ, η ^ 2 * x0 ^ 2 ≤
      pageIterExpect 1 0 p gComp η (t + 1) (fun s => (s.2 - s.1) ^ 2) (x0, x0)) ∧
    ¬ Tendsto (fun t : ℕ => pageIterExpect 1 0 p gComp η t (fun s => f s.1) (x0, x0))
        atTop (𝓝 0)

theorem o59_importance_page_witness :
    let f : ℝ → ℝ := fun x => 5 * nonconvexPLObj x
    let gComp : Fin 2 → ℝ → ℝ :=
      ![fun x => 9 * nonconvexPLGrad x + 1, fun x => nonconvexPLGrad x - 1]
    let Lnc : Fin 2 → ℝ := ![27, 3]
    let pOpt : Fin 2 → ℝ := optProb Lnc
    empVar (fun i => gComp i 0) = 1 ∧
    leff 2 pOpt Lnc = 15 ∧
    pagePLEta 15 (leff 2 (unifProb 2) Lnc) (1 / 2) 1 <
      pagePLEta 15 (leff 2 pOpt Lnc) (1 / 2) 1 ∧
    (∀ x0 : ℝ,
      (∀ T : ℕ, pageIterExpect 1 (1 / 2) pOpt gComp (1 / 37) T (fun s => f s.1)
          (x0, empMean (fun i => gComp i x0)) ≤ (994 / 999 : ℝ) ^ T * f x0) ∧
      Tendsto (fun T : ℕ => pageIterExpect 1 (1 / 2) pOpt gComp (1 / 37) T (fun s => f s.1)
          (x0, empMean (fun i => gComp i x0))) atTop (𝓝 0)) ∧
    (∀ x0 : ℝ, ∀ T : ℕ,
      pageIterExpect 1 1 pOpt gComp (1 / 15) T (fun s => f s.1)
        (x0, empMean (fun i => gComp i x0)) ≤ (80 / 81 : ℝ) ^ T * f x0) ∧
    (Real.sqrt (1000000 : ℝ) = 1000 ∧ (1000000 : ℝ) ^ ((2 : ℝ) / 3) = 10000 ∧
      ((1000000 : ℝ) ^ ((2 : ℝ) / 3) * 1) / (Real.sqrt (1000000 : ℝ) * 1) = 10) ∧
    ((∀ t : ℕ, (1 / 4 : ℝ) ≤
        pageIterExpect 1 0 (unifProb 2) ![fun x => 2 * x, fun _ => 0] (1 / 2) (t + 1)
          (fun s => (s.2 - s.1) ^ 2) (1, 1)) ∧
      ¬ Tendsto (fun t : ℕ =>
        pageIterExpect 1 0 (unifProb 2) ![fun x => 2 * x, fun _ => 0] (1 / 2) t
          (fun s => s.1 ^ 2 / 2) (1, 1)) atTop (𝓝 0))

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

### `M47` — M47 (`M-5` | `M46 × C01 × O-2`): — Global Period-2 EoS Limit Cycle Existence for Factored Conflicting-Target Induction Heads — (`η > 1 / (δ* π (1 - π))`), Exact Factored-vs-Unfacto
*File*: `TheoryLab/NNSubRiemannian/M47FactoredDupPeriod2EoS.lean` (297 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem factoredDup_balanced_period2_of_gt {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη_gt : 1 / (Real.log (p / r) * ((p / (p + r)) * (1 - p / (p + r)))) < η) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let xs := Real.sqrt δs
    let f := factoredBalStep p r η
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < xs ∧ xs < x₂ ∧ f x₁ = x₂ ∧ f x₂ = x₁ ∧
      binEntropy π < dupLogitCE p r (x₁ ^ 2) ∧
      binEntropy π < dupLogitCE p r (x₂ ^ 2)

theorem factoredDup_vs_unfactored_eos_window {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hδ_half : Real.exp (1 / 2) < p / r)
    (hη_lo : 1 / (Real.log (p / r) * ((p / (p + r)) * (1 - p / (p + r)))) < η)
    (hη_hi : η ≤ 2 / ((p / (p + r)) * (1 - p / (p + r)))) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let xs := Real.sqrt δs
    (1 / (δs * (π * (1 - π))) < 2 / (π * (1 - π))) ∧
    (∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < xs ∧ xs < x₂ ∧
      factoredBalStep p r η x₁ = x₂ ∧ factoredBalStep p r η x₂ = x₁) ∧
    (¬ ∃ δ₁ δ₂ : ℝ, δ₁ ≠ δ₂ ∧
      dupLogitGDStep p r η δ₁ = δ₂ ∧ dupLogitGDStep p r η δ₂ = δ₁)

theorem factoredDup_discrete_imbalance_envelope {p r η ρ : ℝ}
    (st₀ : ℝ × ℝ) (hρ1 : ρ < 1)
    (hstep_bd : ∀ t : ℕ,
      let st := (factoredDupGDStep p r η)^[t] st₀
      |η * (selSigmoid (st.1 * st.2) - p / (p + r))| ≤ ρ) :
    let imb := fun t => ((factoredDupGDStep p r η)^[t] st₀).1 ^ 2 -
      ((factoredDupGDStep p r η)^[t] st₀).2 ^ 2
    (∀ t, |imb (t + 1)| ≤ |imb t|) ∧
    (∀ t, |imb t| ≤ |imb 0|) ∧
    (st₀.1 = st₀.2 → ∀ t, ((factoredDupGDStep p r η)^[t] st₀).1 =
      ((factoredDupGDStep p r η)^[t] st₀).2)

theorem m47_factored_period2_eos_witness :
    (1 / (Real.log 3 * ((3 / 4 : ℝ) * (1 - 3 / 4))) < 6) ∧
    (∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < Real.sqrt (Real.log 3) ∧ Real.sqrt (Real.log 3) < x₂ ∧
      factoredBalStep 3 1 6 x₁ = x₂ ∧ factoredBalStep 3 1 6 x₂ = x₁ ∧
      binEntropy (3 / 4) < dupLogitCE 3 1 (x₁ ^ 2) ∧
      binEntropy (3 / 4) < dupLogitCE 3 1 (x₂ ^ 2)) ∧
    (¬ ∃ δ₁ δ₂ : ℝ, δ₁ ≠ δ₂ ∧
      dupLogitGDStep 3 1 6 δ₁ = δ₂ ∧ dupLogitGDStep 3 1 6 δ₂ = δ₁)

```

### `A54` — A54 (`A-4` | `A48 × A49 × A53 × O58`): — `SwiGLU` `η silu(s) = 2` Full 3-Branch Horseshoe & Sub-Escape Period-3, — Coupled 2D Discrete-GD No-Stationary-Point Law, Forced EoS Oversh
*File*: `TheoryLab/NNSubRiemannian/A54SwiGLUCoupled2DGDEoSAndHorseshoe.lean` (692 lines | 13 theorems, 1 lemmas, 0 defs)

```lean
theorem condSel_exists_s_for_target_mu {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ) :
    ∃ s : ℝ, 0 < s ∧ η * silu s = μ

theorem condSel_readout_escape_threshold_iff {η s : ℝ} (hη : 0 < η) (hs : 0 < s) :
    let ζ := η * silu s
    let α := condSelAlpha s
    let u := fun c₀ t => ζ * α * ((condSelReadoutStep η s)^[t] c₀) ^ 2
    (4 * (1 + ζ) ^ 3 - 27 * (2 + ζ) = (ζ - 2) * (2 * ζ + 5) ^ 2) ∧
    (ζ ≤ 2 → ∀ c₀, 0 ≤ u c₀ 0 → u c₀ 0 ≤ 2 + ζ → ∀ t, 0 ≤ u c₀ t ∧ u c₀ t ≤ 2 + ζ) ∧
    (∀ c₀, 2 + ζ < u c₀ 0 →
      Tendsto (u c₀) atTop atTop ∧
      Tendsto (fun t => condSelLoss ((condSelReadoutStep η s)^[t] c₀) s) atTop atTop) ∧
    (2 < ζ → ∀ c₀, u c₀ 0 = (1 + ζ) / 3 →
      2 + ζ < u c₀ 1 ∧ Tendsto (u c₀) atTop atTop)

theorem condSel_readout_mu_two_horseshoe {η s : ℝ} (_hη : 0 < η) (hs : 0 < s)
    (hμ2 : η * silu s = 2) :
    let α := condSelAlpha s
    let u := fun c₀ t => 2 * α * ((condSelReadoutStep η s)^[t] c₀) ^ 2
    (∀ σ : ℕ → Fin 3, ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ t : ℕ, u c₀ t ∈ horseInt (σ t)) ∧
    (∀ p : ℕ, 0 < p → ∃ c₀ : ℝ, 0 < c₀ ∧
      u c₀ p = u c₀ 0 ∧ ∀ k : ℕ, 0 < k → k < p → u c₀ k ≠ u c₀ 0)

theorem condSel_readout_subtwo_period3 {η s : ℝ} (_hη : 0 < η) (hs : 0 < s)
    (hμ : η * silu s = 17 / 10) :
    let α := condSelAlpha s
    let u := fun c₀ t => (17 / 10) * α * ((condSelReadoutStep η s)^[t] c₀) ^ 2
    ∃ c₀ : ℝ, 0 < c₀ ∧
      u c₀ 0 ∈ Set.Ioo (1 / 5 : ℝ) (1 / 4) ∧
      u c₀ 0 < u c₀ 1 ∧ u c₀ 1 < u c₀ 2 ∧ u c₀ 3 = u c₀ 0

theorem signedCondSelGradS_at_optU {s : ℝ} (hs : s ≠ 0) :
    signedCondSelGradS (condSelOptU s) s =
      -(1 / 2 : ℝ) * Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2 ∧
    signedCondSelGradS (condSelOptU s) s < 0

theorem condSelGradS_neg_of_le_optU {c s : ℝ} (hc : c ≠ 0) (hs : 0 < s)
    (hle : c ^ 2 ≤ condSelOptU s) :
    condSelGradS c s < 0

theorem condSel_no_finite_stationary_point {c s : ℝ} (hc : c ≠ 0) :
    ¬ (condSelGradC c s = 0 ∧ condSelGradS c s = 0)

theorem condSel_coupled_no_conv_finite {η c_star s_star : ℝ} (hη : 0 < η) (hc_star : c_star ≠ 0)
    (p₀ : ℝ × ℝ)
    (hlim : Tendsto (fun t => (condSelGDStep η)^[t] p₀) atTop (nhds (c_star, s_star))) :
    False

theorem condSel_coupled_periodic_must_overshoot {η : ℝ} (hη : 0 < η) {p : ℕ} (hp : 0 < p)
    (p₀ : ℝ × ℝ)
    (hper : (condSelGDStep η)^[p] p₀ = p₀)
    (hc : ∀ t < p, ((condSelGDStep η)^[t] p₀).1 ≠ 0)
    (hs : ∀ t < p, 0 < ((condSelGDStep η)^[t] p₀).2) :
    (∑ t ∈ Finset.range p,
      condSelGradS ((condSelGDStep η)^[t] p₀).1 ((condSelGDStep η)^[t] p₀).2 = 0) ∧
    (∃ t < p, condSelOptU ((condSelGDStep η)^[t] p₀).2 <
      ((condSelGDStep η)^[t] p₀).1 ^ 2)

theorem negCondSel_no_finite_stationary_point {c s : ℝ} (hc : c ≠ 0) :
    ¬ (negCondSelGradC c s = 0 ∧ negCondSelGradS c s = 0)

theorem negCondSel_discrete_escape_past_zero :
    let p₁ := negCondSelGDStep (1 / 2) (2, -1)
    0 < p₁.2

theorem condSel_coupled_phase0_two_step_escape {η c₀ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1) :
    let p₁ := condSelGDStep η (c₀, 0)
    let p₂ := condSelGDStep η p₁
    p₁.1 = c₀ ∧ p₁.2 = η * c₀ ^ 2 / 4 ∧ 0 < p₁.2 ∧ p₁.2 ≤ 1 / 4 ∧
    condSelLoss p₁.1 p₁.2 < 1 / 4 ∧ p₁.2 < p₂.2

theorem a54_swiglu_coupled_2d_and_horseshoe_witness :
    (∃ s > 0, silu s = 2 ∧
      (∃ c₀ > 0,
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[3] c₀) ^ 2 = 2 * condSelAlpha s * c₀ ^ 2 ∧
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[1] c₀) ^ 2 ≠ 2 * condSelAlpha s * c₀ ^ 2 ∧
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[2] c₀) ^ 2 ≠ 2 * condSelAlpha s * c₀ ^ 2) ∧
      (∃ c₀ > 0,
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[4] c₀) ^ 2 = 2 * condSelAlpha s * c₀ ^ 2 ∧
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[1] c₀) ^ 2 ≠ 2 * condSelAlpha s * c₀ ^ 2 ∧
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[2] c₀) ^ 2 ≠ 2 * condSelAlpha s * c₀ ^ 2 ∧
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[3] c₀) ^ 2 ≠ 2 * condSelAlpha s * c₀ ^ 2)) ∧
    (∃ s > 0, silu s = 17 / 10 ∧
      ∃ c₀ > 0,
        (17 / 10) * condSelAlpha s * c₀ ^ 2 <
          (17 / 10) * condSelAlpha s * ((condSelReadoutStep 1 s)^[1] c₀) ^ 2 ∧
        (17 / 10) * condSelAlpha s * ((condSelReadoutStep 1 s)^[1] c₀) ^ 2 <
          (17 / 10) * condSelAlpha s * ((condSelReadoutStep 1 s)^[2] c₀) ^ 2 ∧
        (17 / 10) * condSelAlpha s * ((condSelReadoutStep 1 s)^[3] c₀) ^ 2 =
          (17 / 10) * condSelAlpha s * c₀ ^ 2) ∧
    (∃ s > 0, silu s = 5 / 2 ∧
      ∃ c₀ : ℝ,
        (9 / 2 : ℝ) < (5 / 2) * condSelAlpha s * ((condSelReadoutStep 1 s)^[1] c₀) ^ 2 ∧
        Tendsto (fun t => (5 / 2) * condSelAlpha s * ((condSelReadoutStep 1 s)^[t] c₀) ^ 2)
          atTop atTop) ∧
    (0 < (negCondSelGDStep (1 / 2) (2, -1)).2) ∧
    (∀ c_star s_star : ℝ, c_star ≠ 0 →
      ¬ Tendsto (fun t => (condSelGDStep 1)^[t] (1 / 2, 0)) atTop (nhds (c_star, s_star)))

```

### `O58` — O58 (`O-2` | `O52 × O54 × O55 × O57`): — Bilinear EoS Global Escape Threshold (`η z = 2`), Full 3-Branch Horseshoe, — Sub-Escape Period-3 Chaos, and 2D Unbalanced Triple-Exponentia
*File*: `TheoryLab/NNSubRiemannian/O58BilinearHorseshoeAndBlowup.lean` (1216 lines | 18 theorems, 12 lemmas, 1 defs)

**Definitions**: `horseInt`

```lean
theorem balG_peak_vs_right_fixed (μ : ℝ) :
    4 * (1 + μ) ^ 3 - 27 * (2 + μ) = (μ - 2) * (2 * μ + 5) ^ 2 ∧
    (0 < μ → ((4 / 27) * (1 + μ) ^ 3 < 2 + μ ↔ μ < 2)) ∧
    (0 < μ → ((4 / 27) * (1 + μ) ^ 3 = 2 + μ ↔ μ = 2)) ∧
    (0 < μ → (2 + μ < (4 / 27) * (1 + μ) ^ 3 ↔ 2 < μ))

theorem balG_invariant_Icc_of_le_two {μ x : ℝ} (_hμ0 : 0 < μ) (hμ2 : μ ≤ 2)
    (hx0 : 0 ≤ x) (hx2 : x ≤ 2 + μ) :
    0 ≤ balG μ x ∧ balG μ x ≤ 2 + μ

theorem balG_above_right_fixed_blowup {μ A₀ : ℝ} (hμ0 : 0 < μ) (hA₀ : 2 + μ < A₀) :
    let seq := fun t => (balG μ)^[t] A₀
    (∀ t, 2 + μ < seq t) ∧
    (∀ t, seq t < seq (t + 1)) ∧
    Tendsto seq atTop atTop ∧
    (∀ t, seq t ≥ 2 * (1 + μ) → (1 / 4 : ℝ) * (seq t) ^ 3 ≤ seq (t + 1))

theorem bilinear_balanced_above_escape_blowup {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (a₀ : Fin d → ℝ)
    (hA₀ : 2 + η * z < η * dotProduct a₀ a₀) :
    let traj := bilinearVecIter η z a₀ a₀
    Tendsto (fun t => bilinA η (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop atTop

theorem bilinear_balanced_super_two_peak_blowup {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hsuper : 2 < η * z) (a₀ : Fin d → ℝ)
    (hpeak : η * dotProduct a₀ a₀ = (1 + η * z) / 3) :
    let traj := bilinearVecIter η z a₀ a₀
    2 + η * z < bilinA η (traj 1).1 (traj 1).2 ∧
    Tendsto (fun t => bilinA η (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop atTop

theorem balG_two_full_horseshoe_tracking (s : ℕ → Fin 3) :
    ∃ x ∈ Set.Icc (0 : ℝ) 4, ∀ t : ℕ, (balG 2)^[t] x ∈ horseInt (s t)

theorem balG_two_periodic_word {p : ℕ} (hp : 0 < p) (w : Fin p → Fin 3) :
    ∃ x ∈ Set.Icc (0 : ℝ) 4,
      (balG 2)^[p] x = x ∧
      ∀ t : ℕ, (balG 2)^[t] x ∈ horseInt (w ⟨t % p, Nat.mod_lt t hp⟩)

theorem balG_two_all_minimal_periods {p : ℕ} (hp : 0 < p) :
    ∃ x ∈ Set.Icc (0 : ℝ) 4,
      (balG 2)^[p] x = x ∧ ∀ k : ℕ, 0 < k → k < p → (balG 2)^[k] x ≠ x

theorem balG_two_branch_divergence (s : ℕ → Fin 3) (k : ℕ) :
    ∃ x ∈ Set.Icc (0 : ℝ) 4, ∃ y ∈ Set.Icc (0 : ℝ) 4,
      (∀ t < k, (balG 2)^[t] x ∈ horseInt (s t) ∧ (balG 2)^[t] y ∈ horseInt (s t)) ∧
      2 ≤ |(balG 2)^[k] x - (balG 2)^[k] y|

theorem bilinear_balanced_mu_two_horseshoe {d : ℕ} (hd : 0 < d) {η z : ℝ}
    (hη : 0 < η) (hμ2 : η * z = 2) :
    (∀ s : ℕ → Fin 3, ∃ a₀ : Fin d → ℝ,
      ∀ t : ℕ, bilinA η (bilinearVecIter η z a₀ a₀ t).1 (bilinearVecIter η z a₀ a₀ t).2 ∈
        horseInt (s t)) ∧
    (∀ p : ℕ, 0 < p → ∃ a₀ : Fin d → ℝ,
      bilinA η (bilinearVecIter η z a₀ a₀ p).1 (bilinearVecIter η z a₀ a₀ p).2 =
        bilinA η a₀ a₀ ∧
      ∀ k : ℕ, 0 < k → k < p →
        bilinA η (bilinearVecIter η z a₀ a₀ k).1 (bilinearVecIter η z a₀ a₀ k).2 ≠
          bilinA η a₀ a₀)

theorem balG_subtwo_period3 :
    (∀ x ∈ Set.Icc (0 : ℝ) (2916 / 1000), balG (17 / 10) x ∈ Set.Icc (0 : ℝ) (2916 / 1000)) ∧
    ∃ x₀ ∈ Set.Ioo (1 / 5 : ℝ) (1 / 4),
      balG (17 / 10) (balG (17 / 10) (balG (17 / 10) x₀)) = x₀ ∧
      x₀ < balG (17 / 10) x₀ ∧
      balG (17 / 10) x₀ < balG (17 / 10) (balG (17 / 10) x₀) ∧
      (balG (17 / 10))^[3] x₀ = x₀ ∧
      balG (17 / 10) x₀ ≠ x₀ ∧
      (balG (17 / 10))^[2] x₀ ≠ x₀

theorem bilinear_balanced_subtwo_period3 {d : ℕ} (hd : 0 < d) {η z : ℝ}
    (hη : 0 < η) (hμ : η * z = 17 / 10) :
    ∃ a₀ : Fin d → ℝ,
      let traj := bilinearVecIter η z a₀ a₀
      bilinA η (traj 0).1 (traj 0).2 < bilinA η (traj 1).1 (traj 1).2 ∧
      bilinA η (traj 1).1 (traj 1).2 < bilinA η (traj 2).1 (traj 2).2 ∧
      bilinA η (traj 3).1 (traj 3).2 = bilinA η (traj 0).1 (traj 0).2

theorem abStep_excessB_blowup {μ A₀ B₀ : ℝ} (hμ : 0 < μ) (hA₀ : 0 ≤ A₀) (hB₀ : 0 < B₀)
    (hr4 : 4 ≤ B₀ - A₀ + μ) (hrμ : 2 * μ ≤ B₀ - A₀ + μ)
    (hrat : 8 * B₀ ≤ (B₀ - A₀ + μ) * (B₀ - A₀)) :
    let seq := fun t => (abStep μ)^[t] (A₀, B₀)
    let r := fun t => (seq t).2 - (seq t).1 + μ
    (∀ t, 0 ≤ (seq t).1 ∧ 0 < (seq t).2 ∧ 4 ≤ r t ∧ 2 * μ ≤ r t ∧
      8 * (seq t).2 ≤ r t * ((seq t).2 - (seq t).1)) ∧
    (∀ t, (r t) ^ 2 ≤ r (t + 1)) ∧
    (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ r t) ∧
    (∀ t, (r t - 1) ^ 2 * (seq t).2 = (seq (t + 1)).2)

theorem abStep_excessA_blowup {μ A₀ B₀ : ℝ} (hμ : 0 < μ) (hA₀ : 0 < A₀) (hB₀ : 0 ≤ B₀)
    (hR4 : 4 ≤ A₀ - B₀ - μ) (hRμ : 2 * μ ≤ A₀ - B₀ - μ)
    (hrat : 8 * A₀ ≤ (A₀ - B₀ - μ) * (A₀ - B₀)) :
    let seq := fun t => (abStep μ)^[t] (A₀, B₀)
    let R := fun t => (seq t).1 - (seq t).2 - μ
    (∀ t, 0 < (seq t).1 ∧ 0 ≤ (seq t).2 ∧ 4 ≤ R t ∧ 2 * μ ≤ R t ∧
      8 * (seq t).1 ≤ R t * ((seq t).1 - (seq t).2)) ∧
    (∀ t, (R t) ^ 2 ≤ R (t + 1)) ∧
    (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ R t) ∧
    (∀ t, (R t - 1) ^ 2 * (seq t).1 = (seq (t + 1)).1)

theorem bilinear_unbalanced_excessB_blowup {d : ℕ} {η z : ℝ} (hη : 0 < η) (hz : 0 < z)
    (a₀ b₀ : Fin d → ℝ)
    (hr4 : 4 ≤ bilinB η a₀ b₀ - bilinA η a₀ b₀ + η * z)
    (hrμ : 2 * (η * z) ≤ bilinB η a₀ b₀ - bilinA η a₀ b₀ + η * z)
    (hrat : 8 * bilinB η a₀ b₀ ≤
      (bilinB η a₀ b₀ - bilinA η a₀ b₀ + η * z) * (bilinB η a₀ b₀ - bilinA η a₀ b₀)) :
    let traj := bilinearVecIter η z a₀ b₀
    let r := fun t => -(η * bilinearRes z (traj t).1 (traj t).2)
    (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ r t) ∧
    Tendsto r atTop atTop ∧
    Tendsto (fun t => bilinB η (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop atTop

theorem bilinear_unbalanced_excessA_blowup {d : ℕ} {η z : ℝ} (hη : 0 < η) (hz : 0 < z)
    (a₀ b₀ : Fin d → ℝ)
    (hR4 : 4 ≤ bilinA η a₀ b₀ - bilinB η a₀ b₀ - η * z)
    (hRμ : 2 * (η * z) ≤ bilinA η a₀ b₀ - bilinB η a₀ b₀ - η * z)
    (hrat : 8 * bilinA η a₀ b₀ ≤
      (bilinA η a₀ b₀ - bilinB η a₀ b₀ - η * z) * (bilinA η a₀ b₀ - bilinB η a₀ b₀)) :
    let traj := bilinearVecIter η z a₀ b₀
    let R := fun t => η * bilinearRes z (traj t).1 (traj t).2
    (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ R t) ∧
    Tendsto R atTop atTop ∧
    Tendsto (fun t => bilinA η (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop atTop

theorem bilinear_unbalanced_wedge_blowup {d : ℕ} {η z : ℝ} (hη : 0 < η) (hz : 0 < z)
    (a₀ b₀ : Fin d → ℝ)
    (hR4 : 4 ≤ |η * bilinearRes z a₀ b₀|)
    (hRμ : 2 * (η * z) ≤ |η * bilinearRes z a₀ b₀|)
    (hwedge : 16 * max (bilinA η a₀ b₀) (bilinB η a₀ b₀) ≤ (η * bilinearRes z a₀ b₀) ^ 2) :
    let traj := bilinearVecIter η z a₀ b₀
    (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ |η * bilinearRes z (traj t).1 (traj t).2|) ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop atTop

theorem o58_bilinear_horseshoe_and_blowup_witness :
    (∃ a₀ : Fin 2 → ℝ,
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 3).1 (bilinearVecIter 1 2 a₀ a₀ 3).2 = bilinA 1 a₀ a₀ ∧
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 1).1 (bilinearVecIter 1 2 a₀ a₀ 1).2 ≠ bilinA 1 a₀ a₀ ∧
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 2).1 (bilinearVecIter 1 2 a₀ a₀ 2).2 ≠ bilinA 1 a₀ a₀) ∧
    (∃ a₀ : Fin 2 → ℝ,
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 4).1 (bilinearVecIter 1 2 a₀ a₀ 4).2 = bilinA 1 a₀ a₀ ∧
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 1).1 (bilinearVecIter 1 2 a₀ a₀ 1).2 ≠ bilinA 1 a₀ a₀ ∧
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 2).1 (bilinearVecIter 1 2 a₀ a₀ 2).2 ≠ bilinA 1 a₀ a₀ ∧
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 3).1 (bilinearVecIter 1 2 a₀ a₀ 3).2 ≠ bilinA 1 a₀ a₀) ∧
    (∃ a₀ : Fin 2 → ℝ,
      bilinA 1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 0).1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 0).2 <
        bilinA 1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 1).1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 1).2 ∧
      bilinA 1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 1).1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 1).2 <
        bilinA 1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 2).1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 2).2 ∧
      bilinA 1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 3).1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 3).2 =
        bilinA 1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 0).1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 0).2) ∧
    (∃ a₀ : Fin 2 → ℝ,
      (9 / 2 : ℝ) < bilinA 1 (bilinearVecIter 1 (5 / 2) a₀ a₀ 1).1 (bilinearVecIter 1 (5 / 2) a₀ a₀ 1).2 ∧
      Tendsto (fun t => bilinearVecLoss (5 / 2) (bilinearVecIter 1 (5 / 2) a₀ a₀ t).1
        (bilinearVecIter 1 (5 / 2) a₀ a₀ t).2) atTop atTop) ∧
    (let a₀ : Fin 2 → ℝ := ![Real.sqrt (1801 / 2), Real.sqrt 1000]
     let b₀ : Fin 2 → ℝ := ![Real.sqrt (1801 / 2), -Real.sqrt 1000]
     (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ |bilinearRes (1 / 2) (bilinearVecIter 1 (1 / 2) a₀ b₀ t).1
       (bilinearVecIter 1 (1 / 2) a₀ b₀ t).2|) ∧
     Tendsto (fun t => bilinearVecLoss (1 / 2) (bilinearVecIter 1 (1 / 2) a₀ b₀ t).1
       (bilinearVecIter 1 (1 / 2) a₀ b₀ t).2) atTop atTop) ∧
    (let a₀ : Fin 2 → ℝ := ![Real.sqrt 1000, Real.sqrt (1799 / 2)]
     let b₀ : Fin 2 → ℝ := ![Real.sqrt 1000, -Real.sqrt (1799 / 2)]
     (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ |bilinearRes (1 / 2) (bilinearVecIter 1 (1 / 2) a₀ b₀ t).1
       (bilinearVecIter 1 (1 / 2) a₀ b₀ t).2|) ∧
     Tendsto (fun t => bilinearVecLoss (1 / 2) (bilinearVecIter 1 (1 / 2) a₀ b₀ t).1
       (bilinearVecIter 1 (1 / 2) a₀ b₀ t).2) atTop atTop)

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
