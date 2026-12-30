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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `03f0a1a`, committed `2026-12-30 10:22:12 +0000`)
- **Generated**: `2026-12-30 10:26 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 275 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `275` Lean files (`262,234` lines), **`1824`** public `theorem` declarations, **`1134`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=39 (Architecture) | `O`=41 (Optimizers) | `D`=39 (Dynamics & Generalization) | `M`=32 (Macro Effective Theory) | Base=93

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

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

### `M32` — M32 (`M-4` | `M04`): — First-Principles Spectral Emergence & Systems-Overhead Distortion for Neural Scaling Laws
*File*: `TheoryLab/NNSubRiemannian/M32SpectralEmergenceAndOverhead.lean` (1195 lines | 14 theorems, 0 lemmas, 5 defs)

**Definitions**: `generalSpectralLoss`, `hierTreeCov`, `haarVec`, `hierTreeEig`, `lapEig`

```lean
theorem spectral_transfer_to_m04 {a b κ_lo κ_hi μ_lo μ_hi : ℝ} {lam cSq : ℕ → ℝ} {M : ℕ}
    (ha : 0 < a) (hb : 1 < b) (hκlo : 0 < κ_lo) (hκhi : 0 < κ_hi)
    (hμlo : 0 < μ_lo) (hμhi : 0 < μ_hi)
    (hlam_lo : ∀ k ∈ Finset.Icc 1 M, κ_lo * (k : ℝ) ^ (-a) ≤ lam k)
    (hlam_hi : ∀ k ∈ Finset.Icc 1 M, lam k ≤ κ_hi * (k : ℝ) ^ (-a))
    (hc_lo : ∀ k ∈ Finset.Icc 1 M, μ_lo * (k : ℝ) ^ (-b) ≤ cSq k)
    (hc_hi : ∀ k ∈ Finset.Icc 1 M, cSq k ≤ μ_hi * (k : ℝ) ^ (-b)) :
    let γ : ℝ := (b - 1) / a
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
      generalSpectralLoss lam cSq M t ≤ μ_hi * c_hi * (κ_lo * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_hi * t → 2 * Nat.ceil ((κ_hi * t) ^ (1 / a)) ≤ M →
      μ_lo * c_lo * (κ_hi * t) ^ (-γ) ≤ generalSpectralLoss lam cSq M t)

theorem hierTreeCov_haar_eigenvalue_exact (L : ℕ) (q : ℝ) {d m : ℕ}
    (hd : d < L) (hm : m < 2 ^ d) :
    ((hierTreeCov L q).mulVec (haarVec L d m) = fun i => hierTreeEig L d q * haarVec L d m i) ∧
    ((hierTreeCov L q).mulVec (fun _ => (1 : ℝ)) =
      fun _ => ∑ d' ∈ Finset.range (L + 1), q ^ d' * (2 : ℝ) ^ (L - d'))

theorem haarVec_orthogonal {L d₁ m₁ d₂ m₂ : ℕ}
    (hd₁ : d₁ < L) (hm₁ : m₁ < 2 ^ d₁) (hd₂ : d₂ < L) (hm₂ : m₂ < 2 ^ d₂) :
    (∑ i : Fin (2 ^ L), haarVec L d₁ m₁ i = 0) ∧
    (∑ i : Fin (2 ^ L), haarVec L d₁ m₁ i * haarVec L d₂ m₂ i =
      if d₁ = d₂ ∧ m₁ = m₂ then (2 : ℝ) ^ (L - d₁) else 0)

theorem hierTree_emergent_powerlaw_scaling {L : ℕ} {q s : ℝ}
    (hq0 : 0 < q) (hq2 : q < 2) (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    let r : ℝ := q / 2
    let a : ℝ := Real.log (2 / q) / Real.log 2
    let b : ℝ := Real.log (1 / s) / Real.log 2
    let γ : ℝ := Real.log (1 / (2 * s)) / Real.log (2 / q)
    let lam : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ L * hierTreeEig L (Nat.log 2 k) q
    let cSq : ℕ → ℝ := fun k => s ^ Nat.log 2 k
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (0 < a ∧ 1 < b ∧ γ = (b - 1) / a) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ r * t →
      generalSpectralLoss lam cSq (2 ^ L - 1) t ≤ s⁻¹ * c_hi * (r * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ (1 / (1 - r)) * t →
      2 * Nat.ceil (((1 / (1 - r)) * t) ^ (1 / a)) ≤ 2 ^ L - 1 →
      c_lo * ((1 / (1 - r)) * t) ^ (-γ) ≤ generalSpectralLoss lam cSq (2 ^ L - 1) t)

theorem discrete_laplacian_eig_exact {N : ℕ} (hN : 1 ≤ N) (k x : ℤ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
    2 * ω ^ x - ω ^ (x - 1) - ω ^ (x + 1) = (lapEig N k.natAbs : ℂ) * ω ^ x

theorem discrete_laplacian_two_sided_bound {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) :
    16 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ lapEig N k ∧
    lapEig N k ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2

theorem sobolev_energy_tail_bound {N K M : ℕ} {s B : ℝ} {cSq : ℕ → ℝ}
    (hN : 2 ≤ N) (hM : 2 * M ≤ N) (hK : 1 ≤ K) (hs : 0 < s)
    (hc_nn : ∀ k ∈ Finset.Icc 1 M, 0 ≤ cSq k)
    (hsob : ∑ k ∈ Finset.Icc 1 M, ((N : ℝ) ^ 2 * lapEig N k) ^ s * cSq k ≤ B ^ 2) :
    ∑ k ∈ Finset.Icc K M, cSq k ≤ B ^ 2 * ((16 : ℝ) ^ (-s)) * (K : ℝ) ^ (-2 * s)

theorem sobolev_matern_emergent_scaling {N M : ℕ} {α s : ℝ}
    (hN : 2 ≤ N) (hM : 2 * M ≤ N) (hα : 0 < α) (hs : 1 / 2 < s) :
    let lam : ℕ → ℝ := fun k => ((N : ℝ) ^ 2 * lapEig N k) ^ (-α)
    let cSq : ℕ → ℝ := fun k => ((N : ℝ) ^ 2 * lapEig N k) ^ (-s)
    let a : ℝ := 2 * α
    let b : ℝ := 2 * s
    let γ : ℝ := (2 * s - 1) / (2 * α)
    let κ_lo : ℝ := (4 * Real.pi ^ 2) ^ (-α)
    let κ_hi : ℝ := (16 : ℝ) ^ (-α)
    let μ_lo : ℝ := (4 * Real.pi ^ 2) ^ (-s)
    let μ_hi : ℝ := (16 : ℝ) ^ (-s)
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
      generalSpectralLoss lam cSq M t ≤ μ_hi * c_hi * (κ_lo * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_hi * t → 2 * Nat.ceil ((κ_hi * t) ^ (1 / a)) ≤ M →
      μ_lo * c_lo * (κ_hi * t) ^ (-γ) ≤ generalSpectralLoss lam cSq M t)

theorem exp_kernel_rough_target_log_plateau {α b t : ℝ} {M : ℕ}
    (hα : 0 < α) (hb : 1 < b) (ht : 1 ≤ t)
    (hM : 2 * max 1 (Nat.ceil (Real.log t / α)) ≤ M) :
    (2 : ℝ) ^ (-b) * Real.exp (-2) * (Real.log t / α + 1) ^ (-(b - 1)) ≤
      generalSpectralLoss (fun k => Real.exp (-α * (k : ℝ))) (fun k => (k : ℝ) ^ (-b)) M t

theorem log_plateau_beats_every_powerlaw {α b γ C₁ C₂ : ℝ}
    (hα : 0 < α) (hb : 1 < b) (hγ : 0 < γ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∀ᶠ t : ℝ in atTop, C₂ * t ^ (-γ) < C₁ * (Real.log t / α + 1) ^ (-(b - 1))

theorem powerlaw_kernel_analytic_target_stretched_exp {a β t : ℝ} {M : ℕ}
    (ha : 0 < a) (hβ : 0 < β) (ht : 1 ≤ t) :
    generalSpectralLoss (fun k => (k : ℝ) ^ (-a)) (fun k => Real.exp (-β * (k : ℝ))) M t ≤
      (2 / (1 - Real.exp (-β))) * Real.exp (-min 2 β * t ^ (1 / (a + 1)))

theorem fixed_overhead_apparent_plateau_and_recovery {cStep cFixed γ c_lo c_hi t L : ℝ}
    (hcs : 0 < cStep) (hcf : 0 < cFixed) (hγ : 0 < γ) (hlo : 0 < c_lo) (hhi : 0 < c_hi)
    (ht : 0 < t) (hL_lo : c_lo * t ^ (-γ) ≤ L) (hL_hi : L ≤ c_hi * t ^ (-γ)) :
    let C := cStep * t + cFixed
    (t ≤ cFixed / cStep → cFixed ≤ C ∧ C ≤ 2 * cFixed ∧ c_lo * (cFixed / cStep) ^ (-γ) ≤ L) ∧
    (cFixed / cStep ≤ t →
      cStep * t ≤ C ∧ C ≤ 2 * cStep * t ∧
      c_lo * cStep ^ γ * C ^ (-γ) ≤ L ∧ L ≤ c_hi * (2 * cStep) ^ γ * C ^ (-γ))

theorem superlinear_overhead_degrades_exponent {cLo cHi β γ c_lo c_hi t C L : ℝ}
    (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hβ : 1 < β) (hγ : 0 < γ)
    (hlo : 0 < c_lo) (hhi : 0 < c_hi) (ht : 0 < t)
    (hC_lo : cLo * t ^ β ≤ C) (hC_hi : C ≤ cHi * t ^ β)
    (hL_lo : c_lo * t ^ (-γ) ≤ L) (hL_hi : L ≤ c_hi * t ^ (-γ)) :
    γ / β < γ ∧
    c_lo * cLo ^ (γ / β) * C ^ (-(γ / β)) ≤ L ∧
    L ≤ c_hi * cHi ^ (γ / β) * C ^ (-(γ / β))

theorem m32_spectral_emergence_witness :
    (hierTreeEig 3 0 1 = 7 ∧ hierTreeEig 3 1 1 = 3 ∧ hierTreeEig 3 2 1 = 1 ∧
      (∑ i : Fin (2 ^ 3), haarVec 3 0 0 i * haarVec 3 0 0 i = 8) ∧
      (∑ i : Fin (2 ^ 3), haarVec 3 0 0 i * haarVec 3 1 0 i = 0) ∧
      Real.log (1 / (2 * (1 / 4 : ℝ))) / Real.log (2 / (1 : ℝ)) = 1) ∧
    (lapEig 8 2 = 2 ∧ lapEig 8 4 = 4 ∧
      16 * (2 : ℝ) ^ 2 / (8 : ℝ) ^ 2 ≤ lapEig 8 2 ∧
      lapEig 8 2 ≤ 4 * Real.pi ^ 2 * (2 : ℝ) ^ 2 / (8 : ℝ) ^ 2) ∧
    ((∀ t : ℝ, 1 ≤ t → ∀ M : ℕ, 2 * max 1 (Nat.ceil (Real.log t / 1)) ≤ M →
        (1 / 4 : ℝ) * Real.exp (-2) * (Real.log t + 1) ^ (-(1 : ℝ)) ≤
          generalSpectralLoss (fun k => Real.exp (-1 * (k : ℝ))) (fun k => (k : ℝ) ^ (-(2 : ℝ))) M t) ∧
      (∀ t : ℝ, 1 ≤ t → ∀ M : ℕ,
        generalSpectralLoss (fun k => (k : ℝ) ^ (-(1 : ℝ))) (fun k => Real.exp (-1 * (k : ℝ))) M t ≤
          (2 / (1 - Real.exp (-1))) * Real.exp (-t ^ (1 / 2 : ℝ)))) ∧
    ((1 : ℝ) / 2 < 1 ∧ ∀ t : ℝ, 0 < t →
      (1 : ℝ) * (1 : ℝ) ^ ((1 : ℝ) / 2) * (t ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 : ℝ)))

```

### `D38` — D38 (`D-1` | `D01 × D08 × M31`): — Coupled Hierarchical Staircase Learning on `Bool^d` vs. Pure Leap-`K` Parity Saddle Trap
*File*: `TheoryLab/NNSubRiemannian/D38CoupledStaircaseLearning.lean` (1274 lines | 12 theorems, 2 lemmas, 13 defs)

**Definitions**: `bitSign`, `unifCube`, `stairChi`, `prefixProdW`, `prodExcept`, `stairNet`, `stairTarget`, `staircaseLoss`, `leapLoss`, `stairNegGrad`, `stairGD`, `leapGD`, `InStairTrapezoid`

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

### `O40` — O40 (`O-5` | `E04 × E07 × O08`): — Self-Consistent `ε > 0` RMSNorm Leakage, Weight-Decay Bifurcation & Coupled `AdamW` Dynamics
*File*: `TheoryLab/NNSubRiemannian/O40SelfConsistentEpsRMSNormWD.lean` (1588 lines | 15 theorems, 0 lemmas, 4 defs)

**Definitions**: `rmsNormEpsDeriv`, `epsSgdwMap`, `epsSgdwEqSq`, `epsRadialMap`

```lean
theorem rmsNormEps_fderiv_exact {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (rmsNormEps (d := d) ε) v h = rmsNormEpsDeriv ε v h

theorem rmsNormEps_fderiv_selfAdjoint {d : ℕ} (ε : ℝ)
    (v h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (rmsNormEpsDeriv ε v h₁) h₂ = inner ℝ h₁ (rmsNormEpsDeriv ε v h₂)

theorem rmsNormEps_pullback_split {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (h : EuclideanSpace ℝ (Fin d)) :
    let r := ‖v‖
    let γ := (d : ℝ) * ε
    let s := r ^ 2 + γ
    let α := rmsNormEpsLeakage ε v
    let vHat := r⁻¹ • v
    let a := inner ℝ vHat h
    let hPerp := h - a • vHat
    let g := rmsNormEpsDeriv ε v h
    (inner ℝ v g = α * (Real.sqrt (d : ℝ) / Real.sqrt s) * r * a) ∧
    (‖g‖ ^ 2 = ((d : ℝ) / s) * (‖hPerp‖ ^ 2 + α ^ 2 * a ^ 2)) ∧
    (|inner ℝ v g| ≤ (|a| / Real.sqrt ε) * r) ∧
    (|inner ℝ v g| ≤ (γ * Real.sqrt (d : ℝ) * |a|) / r ^ 2)

theorem rmsnormEps_sgdw_tangential_step {d : ℕ} {ε η lam b : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (W h : EuclideanSpace ℝ (Fin d)) (horth : inner ℝ W h = 0) (hb : ‖h‖ = b) :
    let g := rmsNormEpsDeriv ε W h
    let W' := (1 - η * lam) • W + η • g
    ‖W'‖ ^ 2 = epsSgdwMap ((1 - η * lam) ^ 2) (η ^ 2 * (d : ℝ) * b ^ 2) ((d : ℝ) * ε) (‖W‖ ^ 2)

theorem rmsnormEps_sgdw_unique_eq_and_scaling {d : ℕ} {η lam b ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hb : 0 < b) (hε : 0 < ε) :
    let γ := (d : ℝ) * ε
    let q := (1 - η * lam) ^ 2
    let K := η ^ 2 * (d : ℝ) * b ^ 2
    let u₀ := rotEqRadius η lam ((d : ℝ) * b ^ 2) ^ 2
    let uStar := epsSgdwEqSq γ u₀
    (0 < uStar ∧ uStar * (uStar + γ) = u₀ ^ 2) ∧
    (∃! u : ℝ, 0 < u ∧ epsSgdwMap q K γ u = u) ∧
    (uStar < u₀ ∧ uStar < u₀ ^ 2 / γ ∧
      η * Real.sqrt (d : ℝ) / Real.sqrt (uStar + γ) < η / Real.sqrt ε) ∧
    (γ ≤ u₀ → u₀ / 2 ≤ uStar) ∧
    (u₀ ≤ γ → u₀ ^ 2 / (2 * γ) ≤ uStar)

theorem rmsnormEps_sgdw_global_contraction_and_chaos_cure {q K γ uStar : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hK : 0 < K) (hγ : 0 < γ)
    (huStar_pos : 0 < uStar) (hfix : epsSgdwMap q K γ uStar = uStar) :
    let ρ := max q ((1 - q) * uStar / γ - q)
    (∀ u : ℝ, 0 ≤ u →
      epsSgdwMap q K γ u - uStar = (u - uStar) * (q - (1 - q) * uStar / (u + γ))) ∧
    ((1 - q) * uStar < (1 + q) * γ →
      0 ≤ ρ ∧ ρ < 1 ∧
      (∀ u₀ : ℝ, 0 ≤ u₀ → ∀ n : ℕ,
        |(epsSgdwMap q K γ)^[n] u₀ - uStar| ≤ ρ ^ n * |u₀ - uStar|)) ∧
    (HasDerivAt (epsSgdwMap q K γ) (q - (1 - q) * uStar / (uStar + γ)) uStar ∧
      |q - (1 - q) * uStar / (uStar + γ)| < 1)

theorem rmsnormEps_radial_step_exact {d : ℕ} {η lam a₀ ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (h1m : 0 ≤ 1 - η * lam) (hη : 0 ≤ η) (ha₀ : 0 ≤ a₀)
    (W : EuclideanSpace ℝ (Fin d)) :
    let h := a₀ • W
    let W' := (1 - η * lam) • W + η • rmsNormEpsDeriv ε W h
    ‖W'‖ = epsRadialMap d η lam a₀ ε ‖W‖

theorem rmsnormEps_origin_collapse_subcritical {d : ℕ} {η lam a₀ ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (ha₀ : 0 < a₀) (hε_gt : (a₀ / lam) ^ 2 < ε) :
    let μ := (1 - η * lam) + η * a₀ / Real.sqrt ε
    (0 < μ ∧ μ < 1) ∧
    (∀ r₀ : ℝ, 0 ≤ r₀ →
      (∀ n : ℕ, (epsRadialMap d η lam a₀ ε)^[n] r₀ ≤ μ ^ n * r₀) ∧
      Tendsto (fun n : ℕ => (epsRadialMap d η lam a₀ ε)^[n] r₀) atTop (nhds 0))

theorem rmsnormEps_origin_collapse_critical {d : ℕ} {η lam a₀ ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (ha₀ : 0 < a₀) (hε_eq : ε = (a₀ / lam) ^ 2) :
    ∀ r₀ : ℝ, 0 < r₀ →
      (∀ n : ℕ, epsRadialMap d η lam a₀ ε ((epsRadialMap d η lam a₀ ε)^[n] r₀) <
        (epsRadialMap d η lam a₀ ε)^[n] r₀) ∧
      Tendsto (fun n : ℕ => (epsRadialMap d η lam a₀ ε)^[n] r₀) atTop (nhds 0)

theorem rmsnormEps_radial_supercritical_convergence {d : ℕ} {η lam a₀ ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (ha₀ : 0 < a₀) (hε_pos : 0 < ε)
    (hε_lt : ε < (a₀ / lam) ^ 2) (hstep_ok : η * (lam + 2 * a₀ / Real.sqrt ε) ≤ 1) :
    let rStar := Real.sqrt ((d : ℝ) * ((ε * a₀ / lam) ^ ((2 : ℝ) / 3) - ε))
    (0 < rStar ∧ epsRadialMap d η lam a₀ ε rStar = rStar) ∧
    (∀ r₀ : ℝ, 0 < r₀ →
      Tendsto (fun n : ℕ => (epsRadialMap d η lam a₀ ε)^[n] r₀) atTop (nhds rStar))

theorem rmsnormEps_sgdw_self_consistent_annulus {d : ℕ} {η lam ε b₀ B A : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1) (hε : 0 < ε)
    (hb₀ : 0 < b₀) (hB : b₀ ≤ B) (hA : 0 ≤ A)
    (W h : ℕ → EuclideanSpace ℝ (Fin d))
    (hstep : ∀ n, W (n + 1) = (1 - η * lam) • W n + η • rmsNormEpsDeriv ε (W n) (h n))
    (hrad : ∀ n, W n ≠ 0 → |inner ℝ (‖W n‖⁻¹ • W n) (h n)| ≤ A)
    (hperp_lo : ∀ n, W n ≠ 0 → b₀ ≤ ‖h n - inner ℝ (‖W n‖⁻¹ • W n) (h n) • (‖W n‖⁻¹ • W n)‖)
    (hperp_hi : ∀ n, ‖h n‖ ≤ Real.sqrt (B ^ 2 + A ^ 2)) :
    let αMax := Real.sqrt ((B ^ 2 + A ^ 2) / ε)
    let δMax := A / Real.sqrt ε
    let rHi := leakageAbsorbRadius η lam αMax δMax
    let rLo := η * b₀ * Real.sqrt (d : ℝ) / Real.sqrt (rHi ^ 2 + (d : ℝ) * ε)
    let ρ := (1 + (1 - η * lam) ^ 2) / 2
    0 < rLo ∧ rLo ≤ rHi ∧
    (∀ n, max (‖W n‖ ^ 2 - rHi ^ 2) 0 ≤ ρ ^ n * max (‖W 0‖ ^ 2 - rHi ^ 2) 0) ∧
    (∀ n, rLo ≤ ‖W n‖ → ‖W n‖ ≤ rHi →
      rLo ≤ ‖W (n + 1)‖ ∧ ‖W (n + 1)‖ ≤ rHi ∧
      rmsNormEpsLeakage ε (W n) ≤ (d : ℝ) * ε / (rLo ^ 2 + (d : ℝ) * ε) ∧
      η * Real.sqrt (d : ℝ) / Real.sqrt (rHi ^ 2 + (d : ℝ) * ε) ≤
        η * Real.sqrt (d : ℝ) / Real.sqrt (‖W n‖ ^ 2 + (d : ℝ) * ε) ∧
      η * Real.sqrt (d : ℝ) / Real.sqrt (‖W n‖ ^ 2 + (d : ℝ) * ε) ≤
        η * Real.sqrt (d : ℝ) / Real.sqrt (rLo ^ 2 + (d : ℝ) * ε))

theorem adamw_rmsnormEps_double_eps_equilibrium {d : ℕ} {η lam b εn εa : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hb : 0 < b) (hεn : 0 < εn) (hεa : 0 < εa) :
    let uAdam := normEqRadius η lam 1 ^ 2
    let vOf := fun u : ℝ => (d : ℝ) * b ^ 2 / (u + (d : ℝ) * εn)
    (∃! u : ℝ, 0 < u ∧ u = uAdam * (vOf u / (Real.sqrt (vOf u) + εa) ^ 2)) ∧
    (∀ u : ℝ, 0 < u → u = uAdam * (vOf u / (Real.sqrt (vOf u) + εa) ^ 2) →
      vOf u < b ^ 2 / εn ∧ u < uAdam ∧
      (b ≤ εa * Real.sqrt εn →
        Real.sqrt (vOf u) < εa ∧ u < uAdam * b ^ 2 / (εn * εa ^ 2))) ∧
    (∀ u : ℝ, 0 < u →
      (u = uAdam * (vOf u / (Real.sqrt (vOf u) + 0) ^ 2) ↔ u = uAdam))

theorem adamw_rmsnormEps_coupled_invariant_trap {d : ℕ} {η lam β₂ εn εa B : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hεn : 0 < εn) (hεa : 0 < εa) (hB : 0 ≤ B)
    (W h : ℕ → EuclideanSpace ℝ (Fin d)) (v : ℕ → ℝ)
    (hv0 : 0 ≤ v 0) (hh : ∀ n, ‖h n‖ ≤ B)
    (hvstep : ∀ n, v (n + 1) = β₂ * v n + (1 - β₂) * ‖rmsNormEpsDeriv εn (W n) (h n)‖ ^ 2)
    (hWstep : ∀ n, W (n + 1) = (1 - η * lam) • W n +
      (η / (Real.sqrt (v (n + 1)) + εa)) • rmsNormEpsDeriv εn (W n) (h n)) :
    let vCap := max (v 0) (B ^ 2 / εn)
    let rCap := max ‖W 0‖ (B / (lam * Real.sqrt εn * εa))
    ∀ n : ℕ, 0 ≤ v n ∧ v n ≤ vCap ∧ ‖W n‖ ≤ rCap

theorem rmsprop_zero_eps_adam_step1_cancel {d : ℕ} {η lam β₂ εn b : ℝ}
    (hd : 0 < d) (hεn : 0 < εn) (hβ₂1 : β₂ < 1) (hb : 0 < b)
    (W₀ h₀ : EuclideanSpace ℝ (Fin d)) (horth : inner ℝ W₀ h₀ = 0) (hnorm : ‖h₀‖ = b) :
    let g₀ := rmsNormEpsDeriv εn W₀ h₀
    let v₁ := (1 - β₂) * ‖g₀‖ ^ 2
    let W₁ := (1 - η * lam) • W₀ + (η / Real.sqrt v₁) • g₀
    ‖W₁‖ ^ 2 = (1 - η * lam) ^ 2 * ‖W₀‖ ^ 2 + η ^ 2 / (1 - β₂)

theorem o40_self_consistent_eps_witness :
    (let uStar := epsSgdwEqSq 1 1
     uStar = (Real.sqrt 5 - 1) / 2 ∧
     ∀ u₀ : ℝ, 0 ≤ u₀ → ∀ n : ℕ,
       |(epsSgdwMap 0 1 1)^[n] u₀ - uStar| ≤ uStar ^ n * |u₀ - uStar|) ∧
    (∀ r₀ : ℝ, 0 ≤ r₀ →
      (∀ n : ℕ, (epsRadialMap 1 (1 / 2) 1 1 4)^[n] r₀ ≤ (3 / 4) ^ n * r₀) ∧
      Tendsto (fun n : ℕ => (epsRadialMap 1 (1 / 2) 1 1 4)^[n] r₀) atTop (nhds 0)) ∧
    (∀ r₀ : ℝ, 0 < r₀ →
      Tendsto (fun n : ℕ => (epsRadialMap 1 (1 / 8) 1 1 (1 / 8))^[n] r₀) atTop
        (nhds (Real.sqrt (1 / 8)))) ∧
    (∃! u : ℝ, 0 < u ∧
      u = normEqRadius (1 / 2) 1 1 ^ 2 *
        ((1 * 1 ^ 2 / (u + 1 * (1 / 4))) / (Real.sqrt (1 * 1 ^ 2 / (u + 1 * (1 / 4))) + 3) ^ 2) ∧
      Real.sqrt (1 * 1 ^ 2 / (u + 1 * (1 / 4))) < 3) ∧
    (let u₀ := rotEqRadius (1 / 4) 1 (1 * 1 ^ 2) ^ 2
     u₀ / 2 ≤ epsSgdwEqSq (1 / 100) u₀ ∧
     u₀ ^ 2 / 20 ≤ epsSgdwEqSq 10 u₀ ∧ epsSgdwEqSq 10 u₀ < u₀ ^ 2 / 10)

```
