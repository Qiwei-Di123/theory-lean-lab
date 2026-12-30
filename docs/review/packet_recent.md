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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `b2e8b22`, committed `2026-12-30 09:23:12 +0000`)
- **Generated**: `2026-12-30 09:27 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 273 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `273` Lean files (`260,605` lines), **`1789`** public `theorem` declarations, **`1130`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=39 (Architecture) | `O`=40 (Optimizers) | `D`=38 (Dynamics & Generalization) | `M`=32 (Macro Effective Theory) | Base=93

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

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

### `A38` — A38 (`A-4` | `A11 × M31`): — SwiGLU Exact Gate–Value Balance, SiLU Euler Asymmetry & Multi-Feature Specialization Dynamics
*File*: `TheoryLab/NNSubRiemannian/A38SwiGLUBalanceAndSpecialization.lean` (382 lines | 8 theorems, 2 lemmas, 4 defs)

**Definitions**: `siluDeriv`, `vdot`, `pairedSwiGLU`, `multiFeatureSwiGLULoss`

```lean
theorem silu_sub_neg_eq_id (z : ℝ) : silu z - silu (-z) = z

theorem swiglu_antipodal_pair_eq_mul (u v : ℝ) :
    swiglu u v + swiglu (-u) (-v) = u * v

theorem silu_euler_residual_identity (z : ℝ) :
    z * siluDeriv z - silu z = z ^ 2 * sigmoid z * (1 - sigmoid z) ∧
    0 ≤ z * siluDeriv z - silu z ∧
    (z ≠ 0 → 0 < z * siluDeriv z - silu z)

theorem swiglu_tail_bounds :
    (∀ z : ℝ, 0 < z → z / 2 < silu z ∧ silu z < z) ∧
    (∀ z : ℝ, z < 0 → silu z < 0 ∧ |silu z| ≤ |z| * Real.exp z)

theorem swiglu_balance_and_gate_excess_ode {m d N : ℕ} (lam : ℝ)
    (X : Fin N → Fin d → ℝ)
    {a : ℝ → Fin m → ℝ} {Wg Wv : ℝ → Fin m → Fin d → ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * swiglu (vdot (Wg t j) (X α)) (vdot (Wv t j) (X α))) t)
    (hWv : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => Wv s j k)
        (-lam * Wv t j k + a t j * ∑ α : Fin N, u t α * silu (vdot (Wg t j) (X α)) * X α k) t)
    (hWg : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => Wg s j k)
        (-lam * Wg t j k +
          a t j * ∑ α : Fin N, u t α * siluDeriv (vdot (Wg t j) (X α)) * vdot (Wv t j) (X α) * X α k) t)
    (j : Fin m) :
    (∀ t : ℝ, 0 ≤ t →
      (∑ k : Fin d, Wv t j k ^ 2) - a t j ^ 2 =
        Real.exp (-(2 * lam) * t) * ((∑ k : Fin d, Wv 0 j k ^ 2) - a 0 j ^ 2)) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s => (∑ k : Fin d, Wg s j k ^ 2) - ∑ k : Fin d, Wv s j k ^ 2)
        (-(2 * lam) * ((∑ k : Fin d, Wg t j k ^ 2) - ∑ k : Fin d, Wv t j k ^ 2) +
          2 * a t j * ∑ α : Fin N, u t α * vdot (Wv t j) (X α) *
            (vdot (Wg t j) (X α) ^ 2 * sigmoid (vdot (Wg t j) (X α)) *
              (1 - sigmoid (vdot (Wg t j) (X α))))) t)

theorem swiglu_multi_feature_specialization {k d : ℕ} (v : Fin k → Fin d → ℝ)
    (horth : ∀ r₁ r₂ : Fin k, vdot (v r₁) (v r₂) = if r₁ = r₂ then 1 else 0)
    (c a s : Fin k → ℝ) :
    (∀ x : Fin d → ℝ, pairedSwiGLU v a s x = ∑ r : Fin k, (a r * s r ^ 2) * vdot (v r) x ^ 2) ∧
    (∀ r₀ : Fin k, pairedSwiGLU v a s (v r₀) = a r₀ * s r₀ ^ 2) ∧
    (∀ r₀ : Fin k,
      HasDerivAt (fun ar => multiFeatureSwiGLULoss v c (Function.update a r₀ ar) s)
        (-(s r₀ ^ 2 * (c r₀ - a r₀ * s r₀ ^ 2))) (a r₀)) ∧
    (∀ r₀ : Fin k,
      HasDerivAt (fun sr => multiFeatureSwiGLULoss v c a (Function.update s r₀ sr))
        (-(2 * a r₀ * s r₀ * (c r₀ - a r₀ * s r₀ ^ 2))) (s r₀))

theorem swiglu_paired_feature_balance_decay {lam : ℝ} {a s R : ℝ → ℝ}
    (ha : ∀ t, 0 ≤ t → HasDerivAt a (-lam * a t + R t * s t ^ 2) t)
    (hs : ∀ t, 0 ≤ t → HasDerivAt s (-lam * s t + 2 * R t * a t * s t) t) :
    ∀ t : ℝ, 0 ≤ t →
      s t ^ 2 - 2 * a t ^ 2 = Real.exp (-(2 * lam) * t) * (s 0 ^ 2 - 2 * a 0 ^ 2)

theorem a38_swiglu_witness :
    (swiglu 2 3 + swiglu (-2) (-3) = 6) ∧
    (0 < 1 * siluDeriv 1 - silu 1) ∧
    ((5 / 2 : ℝ) < silu 5 ∧ silu 5 < 5 ∧ silu (-5) < 0 ∧ |silu (-5)| ≤ 5 * Real.exp (-5)) ∧
    (let v : Fin 2 → Fin 2 → ℝ := fun r i => if r = i then 1 else 0
     pairedSwiGLU v ![1, 2] ![1, 1] (v 0) = 1 ∧
     pairedSwiGLU v ![1, 2] ![1, 1] (v 1) = 2 ∧
     HasDerivAt (fun ar => multiFeatureSwiGLULoss v ![2, 3] (Function.update ![1, 1] 0 ar) ![1, 1]) (-1) 1 ∧
     HasDerivAt (fun sr => multiFeatureSwiGLULoss v ![2, 3] ![1, 1] (Function.update ![1, 1] 0 sr)) (-2) 1)

```

### `M31` — M31 (`M-2` | `M05 × E08`): — Dynamic Nonlinear NFA / AGOP Closure Control, Mixed Active+Dead ReLU Extinction & Nullspace Alignment
*File*: `TheoryLab/NNSubRiemannian/M31NonlinearNFAClosureControl.lean` (845 lines | 9 theorems, 8 lemmas, 0 defs)

```lean
theorem nfa_hadamard_frob_le {m d : ℕ} (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (E : Matrix (Fin m) (Fin m) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ j₁ j₂, |E j₁ j₂| ≤ ε) :
    frobNorm (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * E j₁ j₂) * W) ≤
      ε * (∑ j : Fin m, a j ^ 2) * frobNorm W ^ 2

theorem p_homog_wd_balance_exp_decay {m d N : ℕ} (σ : ℝ → ℝ) (p lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (hhom : ∀ z : ℝ, z * deriv σ z = p * σ z)
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    (j : Fin m) :
    ∀ t : ℝ, 0 ≤ t →
      (∑ k : Fin d, W t j k ^ 2) - p * a t j ^ 2 =
        Real.exp (-(2 * lam) * t) * ((∑ k : Fin d, W 0 j k ^ 2) - p * a 0 j ^ 2)

theorem active_cone_imbalance_wd_decay {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    {j₁ j₂ : Fin m}
    (hact₁ : ∀ t, 0 ≤ t → ∀ α, deriv σ (nlPreAct (W t) X j₁ α) = 1 ∧
      σ (nlPreAct (W t) X j₁ α) = nlPreAct (W t) X j₁ α)
    (hact₂ : ∀ t, 0 ≤ t → ∀ α, deriv σ (nlPreAct (W t) X j₂ α) = 1 ∧
      σ (nlPreAct (W t) X j₂ α) = nlPreAct (W t) X j₂ α) :
    ∀ t : ℝ, 0 ≤ t →
      nlImbalance (a t) (W t) j₁ j₂ =
        Real.exp (-(2 * lam) * t) * nlImbalance (a 0) (W 0) j₁ j₂

theorem dead_neuron_wd_extinction {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    {j : Fin m}
    (hdead : ∀ t, 0 ≤ t → ∀ α, deriv σ (nlPreAct (W t) X j α) = 0 ∧
      σ (nlPreAct (W t) X j α) = 0) :
    ∀ t : ℝ, 0 ≤ t →
      a t j = Real.exp (-lam * t) * a 0 j ∧
      ∀ k : Fin d, W t j k = Real.exp (-lam * t) * W 0 j k

theorem mixed_active_dead_nfa_exp_decay {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    {lam B : ℝ} (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (X : Matrix (Fin d) (Fin N) ℝ) (isActive : Fin m → Bool)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    (hact : ∀ j, isActive j = true → ∀ t, 0 ≤ t → ∀ α,
      deriv σ (nlPreAct (W t) X j α) = 1 ∧ σ (nlPreAct (W t) X j α) = nlPreAct (W t) X j α)
    (hdead : ∀ j, isActive j = false → ∀ t, 0 ≤ t → ∀ α,
      deriv σ (nlPreAct (W t) X j α) = 0 ∧ σ (nlPreAct (W t) X j α) = 0)
    (hbound : ∀ t, 0 ≤ t →
      frobNorm (Matrix.of fun j k => if isActive j then W t j k else 0) ≤ B) :
    let W_A : ℝ → Matrix (Fin m) (Fin d) ℝ :=
      fun t => Matrix.of fun j k => if isActive j then W t j k else 0
    let W_D0 : Matrix (Fin m) (Fin d) ℝ :=
      Matrix.of fun j k => if isActive j then 0 else W 0 j k
    let C_A0 : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun j₁ j₂ => if isActive j₁ && isActive j₂ then nlImbalance (a 0) (W 0) j₁ j₂ else 0
    let G_D0 : Matrix (Fin d) (Fin d) ℝ := featGram W_D0
    (∀ t, 0 ≤ t →
      featGram (W t) * featGram (W t) - nlAGOP σ (a t) (W t) X =
        Real.exp (-(2 * lam) * t) •
          ((W_A t)ᵀ * C_A0 * W_A t + featGram (W_A t) * G_D0 + G_D0 * featGram (W_A t) +
            Real.exp (-(2 * lam) * t) • (G_D0 * G_D0))) ∧
    (∀ t, 0 ≤ t →
      frobNorm (featGram (W t) * featGram (W t) - nlAGOP σ (a t) (W t) X) ≤
        Real.exp (-(2 * lam) * t) *
          (B ^ 2 * frobNorm C_A0 + 2 * B ^ 2 * frobNorm G_D0 + frobNorm G_D0 ^ 2))

theorem leaky_relu_nfa_frob_bound {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hlo : ∀ j α, γ ≤ deriv σ (nlPreAct W X j α))
    (hhi : ∀ j α, deriv σ (nlPreAct W X j α) ≤ 1) :
    frobNorm (featGram W * featGram W - nlAGOP σ a W X) ≤
      frobNorm W ^ 2 * (frobNorm (nlImbalance a W) + (1 - γ ^ 2) * ∑ j : Fin m, a j ^ 2)

theorem smooth_nfa_agop_frob_bound {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {L₁ L₂ Z_max : ℝ} (hZ : 0 ≤ Z_max)
    (hσ' : Differentiable ℝ (deriv σ))
    (h0 : deriv σ 0 = 1)
    (hb1 : ∀ ξ : ℝ, |deriv σ ξ| ≤ L₁)
    (hb2 : ∀ ξ : ℝ, |deriv (deriv σ) ξ| ≤ L₂)
    (hz : ∀ j α, |nlPreAct W X j α| ≤ Z_max) :
    frobNorm (featGram W * featGram W - nlAGOP σ a W X) ≤
      frobNorm W ^ 2 *
        (frobNorm (nlImbalance a W) + 2 * L₁ * L₂ * Z_max * ∑ j : Fin m, a j ^ 2)

theorem nonlinear_gram_nullspace_wd_decay {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (v : Fin d → ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (hnull : ∀ α : Fin N, ∑ k : Fin d, X k α * v k = 0)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t) :
    ∀ t : ℝ, 0 ≤ t →
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * featGram (W t) k₁ k₂ * v k₂) =
        Real.exp (-(2 * lam) * t) *
          (∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * featGram (W 0) k₁ k₂ * v k₂)

theorem m31_nfa_closure_control_witness :
    (∀ (a : ℝ → Fin 1 → ℝ) (W : ℝ → Matrix (Fin 1) (Fin 2) ℝ) (u : ℝ → Fin 1 → ℝ),
      a 0 0 = 1 → W 0 0 0 = 2 → W 0 0 1 = 0 →
      (∀ t, 0 ≤ t → HasDerivAt (fun s => a s 0)
        (-1 * a t 0 + ∑ α : Fin 1, u t α * (nlPreAct (W t) ![![1], ![0]] 0 α) ^ 2) t) →
      (∀ t, 0 ≤ t → ∀ k, HasDerivAt (fun s => W s 0 k)
        (-1 * W t 0 k + nlHorizW (fun z => z ^ 2) (a t) (W t) ![![1], ![0]] (u t) 0 k) t) →
      ∀ t, 0 ≤ t → (W t 0 0 ^ 2 + W t 0 1 ^ 2) - 2 * a t 0 ^ 2 = 2 * Real.exp (-2 * t)) ∧
    (let X : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
     let W₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![-1, 0]]
     let a₀ : Fin 2 → ℝ := ![1, 3]
     let isA : Fin 2 → Bool := ![true, false]
     let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => Real.exp (-t) • W₀
     let a : ℝ → Fin 2 → ℝ := fun t => Real.exp (-t) • a₀
     ∀ t, 0 ≤ t →
       (featGram (W t) * featGram (W t) - nlAGOP (fun z => max z 0) (a t) (W t) X) 0 0 =
         21 * Real.exp (-4 * t) ∧
       (∀ j, isA j = true → ∀ α, deriv (fun z => max z 0) (nlPreAct (W t) X j α) = 1) ∧
       (∀ j, isA j = false → ∀ α, deriv (fun z => max z 0) (nlPreAct (W t) X j α) = 0)) ∧
    (1 - (4 / 5 : ℝ) ^ 2 = 9 / 25) ∧
    (let X : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
     let v : Fin 2 → ℝ := ![0, 1]
     ∀ (σ : ℝ → ℝ) (a : ℝ → Fin 1 → ℝ) (W : ℝ → Matrix (Fin 1) (Fin 2) ℝ) (u : ℝ → Fin 1 → ℝ),
       W 0 0 1 = 3 →
       (∀ t, 0 ≤ t → ∀ j k, HasDerivAt (fun s => W s j k)
         (-1 * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t) →
       ∀ t, 0 ≤ t →
         (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, v k₁ * featGram (W t) k₁ k₂ * v k₂) =
           9 * Real.exp (-2 * t))

```
