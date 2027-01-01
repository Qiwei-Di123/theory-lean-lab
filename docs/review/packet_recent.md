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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `20537f3`, committed `2027-01-01 05:28:52 +0000`)
- **Generated**: `2027-01-01 05:35 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 328 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `328` Lean files (`348,053` lines), **`2371`** public `theorem` declarations, **`1752`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=49 (Architecture) | `O`=57 (Optimizers) | `D`=51 (Dynamics & Generalization) | `M`=45 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O53` — O53 (`O-3` | `O42 × O38`): — `ε = 0` SignGD Non-Commuting Absorbing Ball & Period-2 Cycle, — Reddi–Kale–Kumar (2018) Non-Delayed Adam Failure vs. `AMSGrad` Rescue, — and Global Non
*File*: `TheoryLab/NNSubRiemannian/O53StochasticAMSGradRKKAndSignGD.lean` (1524 lines | 8 theorems, 30 lemmas, 17 defs)

**Definitions**: `vdot`, `sqNorm`, `l1Norm`, `quadLoss`, `matL1`, `sgnR`, `signGDVecStep`, `signGDVecIter`, `H5`, `rkkSeq`, `adam1DNd`, `amsgrad1D`, `expFinNT`, `AMSState`, `amsPrec`, `amsStep`, `amsRun`

```lean
theorem signGD_noncommuting_absorbing_ball {d : ℕ} (hd : 0 < d)
    {H : Matrix (Fin d) (Fin d) ℝ} (hSym : Hᵀ = H)
    {μ L η : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) (hη : 0 < η)
    (hlo : ∀ x, μ * sqNorm x ≤ vdot x (H.mulVec x))
    (hhi : ∀ x, vdot x (H.mulVec x) ≤ L * sqNorm x)
    (x₀ : Fin d → ℝ) :
    let B := matL1 H
    let R := (L / (2 * μ ^ 2)) * η ^ 2 * B ^ 2 + (η ^ 2 / 2) * B
    (∀ x, quadLoss H x ≤ R → quadLoss H (signGDVecStep H η x) ≤ R) ∧
    (∃ T : ℕ, ∀ t ≥ T, quadLoss H (signGDVecIter H η x₀ t) ≤ R)

theorem signGD_noncommuting_period2_cycle {η : ℝ} (hη : 0 < η) :
    let x0 : Fin 2 → ℝ := ![η / 2, -(η / 2)]
    let x1 : Fin 2 → ℝ := ![-(η / 2), η / 2]
    H5ᵀ = H5 ∧
    (∀ k : ℕ, signGDVecIter H5 η x0 (2 * k) = x0 ∧
      signGDVecIter H5 η x0 (2 * k + 1) = x1) ∧
    (∀ t : ℕ, quadLoss H5 (signGDVecIter H5 η x0 t) = η ^ 2 / 4)

theorem rkk_adam_nondelayed_wrong_way_drift {ε η x₀ v₀ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hη : 0 < η) (hv1 : 1 ≤ v₀) (hv2 : v₀ ≤ 2) :
    let tr := adam1DNd rkkSeq (1 / 4) ε η x₀ v₀
    (∀ k : ℕ, 1 ≤ (tr (3 * k)).2 ∧ (tr (3 * k)).2 ≤ 2) ∧
    (∀ k : ℕ, η / 5 ≤ (tr (3 * (k + 1))).1 - (tr (3 * k)).1) ∧
    (∀ k : ℕ, x₀ + (η / 5) * (k : ℝ) ≤ (tr (3 * k)).1) ∧
    Tendsto (fun k : ℕ => (tr (3 * k)).1) atTop atTop

theorem rkk_adam_beta2_zero_all_C {C : ℕ} (hC : 3 ≤ C) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 ≤ ε) (hε_hi : ε < (C : ℝ) * ((C : ℝ) - 2)) :
    let net := ((C : ℝ) - 1) * (η * (1 / (1 + ε))) - η * ((C : ℝ) / ((C : ℝ) + ε))
    0 < net

theorem rkk_amsgrad_rescue {ε η x₀ v₀ : ℝ}
    (hε0 : 0 ≤ ε) (hη : 0 < η) (hv1 : 1 ≤ v₀) (hv2 : v₀ ≤ 2) :
    let tr := amsgrad1D rkkSeq (1 / 4) ε η x₀ v₀ v₀
    (∀ k : ℕ, 1 ≤ (tr (3 * k)).2.1 ∧ (tr (3 * k)).2.1 ≤ 2) ∧
    (∀ k : ℕ, (tr (3 * (k + 1))).1 - (tr (3 * k)).1 ≤ -(η / (3 + ε))) ∧
    (∀ k : ℕ, (tr (3 * k)).1 ≤ x₀ - (η / (3 + ε)) * (k : ℝ)) ∧
    Tendsto (fun k : ℕ => (tr (3 * k)).1) atTop atBot

theorem amsgrad_delayed_stochastic_nonconvex_conv {d n T : ℕ}
    (hn : 0 < n) (hT : 0 < T)
    (f : (Fin d → ℝ) → ℝ) (gradF : (Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    {fMin L G σ β₁ β₂ ε η : ℝ}
    (hL_nn : 0 ≤ L) (hG_nn : 0 ≤ G)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hε : 0 < ε) (hη : 0 < η)
    (hf_lo : ∀ x, fMin ≤ f x)
    (hL_desc : ∀ x y, f y ≤ f x + vdot (gradF x) (y - x) + (L / 2) * sqNorm (y - x))
    (hL_lip : ∀ x y, sqNorm (gradF y - gradF x) ≤ L ^ 2 * sqNorm (y - x))
    (hunbias : ∀ x i, ∑ j : Fin n, g j x i = (n : ℝ) * gradF x i)
    (hGb : ∀ j x i, |g j x i| ≤ G)
    (hvar : ∀ x, ∑ j : Fin n, sqNorm (g j x - gradF x) ≤ (n : ℝ) * σ ^ 2)
    (hη_L1 : L * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 8)
    (hη_L2 : L * (β₁ / (1 - β₁)) * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 2)
    (x₀ : Fin d → ℝ) :
    let pLo := 1 / (G + ε)
    let pHi := 1 / ε
    let α := β₁ / (1 - β₁)
    (1 / (T : ℝ)) * ∑ t : Fin T,
      expFinNT (fun ω : Fin T → Fin n => sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
      4 * (f x₀ - fMin) / (η * pLo * T) +
      4 * (d : ℝ) * (pHi - pLo) * (3 * α * G ^ 2 + L * α ^ 2 * η * pHi * G ^ 2) / (pLo * T) +
      4 * η * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * η * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2

theorem amsgrad_delayed_deterministic_conv {d T : ℕ} (hT : 0 < T)
    (f : (Fin d → ℝ) → ℝ) (gradF : (Fin d → ℝ) → (Fin d → ℝ))
    {fMin L G β₁ β₂ ε η : ℝ}
    (hL_nn : 0 ≤ L) (hG_nn : 0 ≤ G)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hε : 0 < ε) (hη : 0 < η)
    (hf_lo : ∀ x, fMin ≤ f x)
    (hL_desc : ∀ x y, f y ≤ f x + vdot (gradF x) (y - x) + (L / 2) * sqNorm (y - x))
    (hL_lip : ∀ x y, sqNorm (gradF y - gradF x) ≤ L ^ 2 * sqNorm (y - x))
    (hGb : ∀ x i, |gradF x i| ≤ G)
    (hη_L1 : L * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 8)
    (hη_L2 : L * (β₁ / (1 - β₁)) * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 2)
    (x₀ : Fin d → ℝ) :
    let pLo := 1 / (G + ε)
    let pHi := 1 / ε
    let α := β₁ / (1 - β₁)
    (1 / (T : ℝ)) * ∑ t : Fin T,
      sqNorm (gradF (amsRun (T

theorem o53_stoch_adam_rkk_signgd_witness :
    (∀ t : ℕ, quadLoss H5 (signGDVecIter H5 10 ![5, -5] t) = 25) ∧
    (∀ k : ℕ, (k : ℝ) / 5 ≤ (adam1DNd rkkSeq (1 / 4) (1 / 10) 1 0 1 (3 * k)).1) ∧
    (∀ k : ℕ, (amsgrad1D rkkSeq (1 / 4) (1 / 10) 1 0 1 1 (3 * k)).1 ≤ -(10 / 31 : ℝ) * k) ∧
    (0 < (3 - 1 : ℝ) * (1 * (1 / (1 + 1 / 10))) - 1 * (3 / (3 + 1 / 10))) ∧
    (∀ T : ℕ, 0 < T →
      let f : (Fin 2 → ℝ) → ℝ := fun x => 2 - Real.cos (x 0) - Real.cos (x 1)
      let gradF : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![Real.sin (x 0), Real.sin (x 1)]
      let g : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun j x =>
        ![Real.sin (x 0) + (if j = 0 then (1 / 2 : ℝ) else -1 / 2), Real.sin (x 1)]
      let x0 : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 2]
      f x0 = 2 ∧
      (1 / (T : ℝ)) * ∑ t : Fin T,
        expFinNT (fun ω : Fin T → Fin 2 => sqNorm (gradF (amsRun g (1 / 2) (1 / 2) 1 (1 / 50) x0 ω t.val).x)) ≤
        1082 / T + 1 / 10)

```

### `A49` — A49 (`A-4` | `A48`): — `SwiGLU` Conditional-Selection Sign-Asymmetry Dichotomy, — Phase-0 Escape from `s₀ = 0` (`∀ c₀ > 0, s₀ ≥ 0`), and Wrong-Sign `L > 1/8` Linear-Collapse Trap
*File*: `TheoryLab/NNSubRiemannian/A49SwiGLUSignDichotomyAndPhase0.lean` (729 lines | 7 theorems, 2 lemmas, 6 defs)

**Definitions**: `signedCondSelLoss`, `signedCondSelGradP`, `signedCondSelGradS`, `negCondSelLoss`, `negCondSelGradC`, `negCondSelGradS`

```lean
theorem signedCondSel_min_over_p (p : ℝ) {s : ℝ} (hs : s ≠ 0) :
    signedCondSelLoss p s ≥ (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) ∧
    (signedCondSelLoss p s = (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) ↔ p = condSelOptU s)

theorem signedCondSel_strict_gt_eighth_of_nonpos (p : ℝ) {s : ℝ} (hs : s ≤ 0) :
    1 / 8 < signedCondSelLoss p s

theorem signedCondSel_s_zero_grads (a t : ℝ) :
    signedCondSelLoss (a * t) 0 = 1 / 4 ∧
    signedCondSelGradP (a * t) 0 * t = 0 ∧
    signedCondSelGradP (a * t) 0 * a = 0 ∧
    signedCondSelGradS (a * t) 0 = -(a * t) / 4 ∧
    (a = 0 → t = 0 → ∀ s : ℝ,
      signedCondSelLoss (a * t) s = 1 / 4 ∧
      signedCondSelGradP (a * t) s * t = 0 ∧
      signedCondSelGradP (a * t) s * a = 0 ∧
      signedCondSelGradS (a * t) s = 0)

theorem swiglu_wrong_sign_trap_gf {c s : ℝ → ℝ}
    (hc0 : 0 < c 0) (hs0 : s 0 ≤ 0)
    (hc_ode : ∀ t, HasDerivAt c (-negCondSelGradC (c t) (s t)) t)
    (hs_ode : ∀ t, HasDerivAt s (-negCondSelGradS (c t) (s t)) t) :
    (∀ t ≥ 0, 0 < c t) ∧
    (∀ t > 0, s t < 0) ∧
    (∀ t ≥ 0, 1 / 8 < negCondSelLoss (c t) (s t))

theorem swiglu_right_sign_escape_and_global_conv {c s : ℝ → ℝ}
    (hc0 : 0 < c 0) (hs0 : 0 ≤ s 0)
    (hv0 : c 0 ^ 2 * silu (s 0) * (1 + Real.exp (-2 * s 0)) ≤ 1)
    (hc_ode : ∀ t, HasDerivAt c (-condSelGradC (c t) (s t)) t)
    (hs_ode : ∀ t, HasDerivAt s (-condSelGradS (c t) (s t)) t) :
    (∀ t ≥ 0, 0 < c t) ∧
    (∀ t > 0, 0 < s t) ∧
    AntitoneOn (fun t => condSelLoss (c t) (s t)) (Set.Ici 0) ∧
    Tendsto s atTop atTop ∧
    Tendsto (fun t => condSelLoss (c t) (s t)) atTop (nhds 0)

theorem swiglu_phase0_s_zero_global_conv {c s : ℝ → ℝ}
    (hc0 : 0 < c 0) (hs0 : s 0 = 0)
    (hc_ode : ∀ t, HasDerivAt c (-condSelGradC (c t) (s t)) t)
    (hs_ode : ∀ t, HasDerivAt s (-condSelGradS (c t) (s t)) t) :
    (∀ t ≥ 0, 0 < c t) ∧ (∀ t > 0, 0 < s t) ∧
    Tendsto s atTop atTop ∧
    Tendsto (fun t => condSelLoss (c t) (s t)) atTop (nhds 0)

theorem a49_swiglu_phase0_witness :
    signedCondSelLoss ((1 / 2 : ℝ) * (1 / 2)) 0 = 1 / 4 ∧
    signedCondSelGradS ((1 / 2 : ℝ) * (1 / 2)) 0 = -1 / 16 ∧
    signedCondSelGradS ((1 / 2 : ℝ) * (-(1 / 2))) 0 = 1 / 16 ∧
    (∀ s : ℝ, signedCondSelGradP (0 * 0) s * 0 = 0 ∧ signedCondSelGradS (0 * 0) s = 0) ∧
    (∀ p : ℝ, (1 / 5 : ℝ) < signedCondSelLoss p (-1))

```

### `D49` — D49 (`D-4` | `D47 × D48`): — Random-Design Gaussian Label-Noise Cross-Term Concentration, — End-to-End Noisy Ridge Regression Excess Risk & Exact Minimax `p / n` Variance
*File*: `TheoryLab/NNSubRiemannian/D49RandomDesignRidgeNoise.lean` (1051 lines | 6 theorems, 1 lemmas, 0 defs)

```lean
theorem stdGaussMeasure_chiSq_subset_upper_tail {n p : ℕ} (S : Finset (Fin n))
    (hcard : S.card ≤ p) {s : ℝ} (hs : 0 ≤ s) :
    stdGaussMeasure n {z : Fin n → ℝ |
      (p : ℝ) + 2 * Real.sqrt ((p : ℝ) * s) + 2 * s ≤ ∑ i ∈ S, z i ^ 2} ≤
      ENNReal.ofReal (Real.exp (-s))

theorem fixed_design_noise_tail {n p : ℕ} (hn : 1 ≤ n) (_hp : 1 ≤ p)
    (X : Matrix (Fin n) (Fin p) ℝ) {M s : ℝ} (hM : 0 ≤ M)
    (hOp : OpNormLe (sampleCov n p X) M) (hs : 0 ≤ s) :
    stdGaussMeasure n {ε : Fin n → ℝ |
      Real.sqrt (M * ((p : ℝ) + 2 * Real.sqrt ((p : ℝ) * s) + 2 * s) / (n : ℝ)) <
        euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)} ≤ ENNReal.ofReal (Real.exp (-s))

theorem ridge_random_noise_decomp {n p : ℕ}
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hPSD : IsMatrixPSD Sig)
    (X : Matrix (Fin n) (Fin p) ℝ)
    {L L_Δ lam σ : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hLΔ : 0 ≤ L_Δ)
    (hDiff : OpNormLe (sampleCov n p X - Sig) L_Δ) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (βStar βPop βHat : Fin p → ℝ) (ε : Fin n → ℝ)
    (hPop : (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar)
    (hHat : (sampleCov n p X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
      (n : ℝ)⁻¹ • Xᵀ.mulVec (X.mulVec βStar + σ • ε)) :
    euclNorm (βStar - βPop) ≤ euclNorm βStar ∧
    euclNorm (βHat - βPop) ≤
      lam⁻¹ * (L_Δ * euclNorm (βStar - βPop) + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)) ∧
    0 ≤ dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ∧
    dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ≤
      L * (lam⁻¹ * (L_Δ * euclNorm βStar + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε))) ^ 2

theorem random_design_ridge_full_hp {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lam σ sX sε : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hsX : 0 ≤ sX) (hsε : 0 ≤ sε) (βStar : Fin p → ℝ) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (p : ℝ) * Real.log 9 + sX
      let εX : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
      let ηX : ℝ := L * εX
      let δEps : ℝ := Real.sqrt (L * (1 + εX) * ((p : ℝ) + 2 * Real.sqrt ((p : ℝ) * sε) + 2 * sε) / (n : ℝ))
      let Xof : (Fin (n * p) → ℝ) → Matrix (Fin n) (Fin p) ℝ := fun z => matOfVec n p z * B
      let μ := (stdGaussMeasure (n * p)).prod (stdGaussMeasure n)
      ENNReal.ofReal (1 - 2 * Real.exp (-sX) - Real.exp (-sε)) ≤
        μ {pair : (Fin (n * p) → ℝ) × (Fin n → ℝ) |
          OpNormLe (sampleCov n p (Xof pair.1) - Sig) ηX ∧
          euclNorm ((n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2) ≤ δEps ∧
          (∃! βPop : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar) ∧
          (∃! βHat : Fin p → ℝ,
            (sampleCov n p (Xof pair.1) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
              (n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec βStar + σ • pair.2)) ∧
          (∀ βPop βHat : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar →
            (sampleCov n p (Xof pair.1) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
              (n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec βStar + σ • pair.2) →
            euclNorm (βHat - βPop) ≤ lam⁻¹ * (ηX * euclNorm βStar + σ * δEps) ∧
            0 ≤ dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ∧
            dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ≤
              L * (lam⁻¹ * (ηX * euclNorm βStar + σ * δEps)) ^ 2)}

theorem isotropic_cross_term_variance_exact {n p : ℕ} (hn : 1 ≤ n) (_hp : 1 ≤ p) :
    ∫ pair : (Fin (n * p) → ℝ) × (Fin n → ℝ),
      euclNormSq ((n : ℝ)⁻¹ • (matOfVec n p pair.1)ᵀ.mulVec pair.2)
      ∂((stdGaussMeasure (n * p)).prod (stdGaussMeasure n)) = (p : ℝ) / (n : ℝ)

theorem d49_random_design_ridge_witness :
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    (∫ pair : (Fin (1000 * 2) → ℝ) × (Fin 1000 → ℝ),
      euclNormSq ((1000 : ℝ)⁻¹ • (matOfVec 1000 2 pair.1)ᵀ.mulVec pair.2)
      ∂((stdGaussMeasure (1000 * 2)).prod (stdGaussMeasure 1000)) = 1 / 500) ∧
    (∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm ∧ B * B = Sig ∧
      let Xof : (Fin (1000 * 2) → ℝ) → Matrix (Fin 1000) (Fin 2) ℝ := fun z => matOfVec 1000 2 z * B
      ENNReal.ofReal (1 - 3 * Real.exp (-2)) ≤
        ((stdGaussMeasure (1000 * 2)).prod (stdGaussMeasure 1000)) {pair |
          euclNorm ((1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2) ≤ 1 / 4 ∧
          (∃! βPop : Fin 2 → ℝ,
            (Sig + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βPop = Sig.mulVec ![1, 0]) ∧
          (∃! βHat : Fin 2 → ℝ,
            (sampleCov 1000 2 (Xof pair.1) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βHat =
              (1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec ![1, 0] + (1 : ℝ) • pair.2)) ∧
          (∀ βPop βHat : Fin 2 → ℝ,
            (Sig + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βPop = Sig.mulVec ![1, 0] →
            (sampleCov 1000 2 (Xof pair.1) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βHat =
              (1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec ![1, 0] + (1 : ℝ) • pair.2) →
            euclNorm (βHat - βPop) ≤ 9 / 4)})

```

### `M41` — M41 (`M-1` | `D48 × M39-R`): — Random-Batch Gaussian Wishart Polar Shrinkage Concentration, — Unconditional High-Probability Exponent Localization & `O(1/N)` Asymptotic Law
*File*: `TheoryLab/NNSubRiemannian/M41RandomWishartPolarShrinkage.lean` (542 lines | 6 theorems, 1 lemmas, 0 defs)

```lean
theorem pairShrinkSlope_mvt_bounds {s₁ s₂ δ : ℝ}
    (hs₁ : 0 < s₁) (h12 : s₁ < s₂) (hδ : 0 < δ) :
    s₁ / (s₁ + δ) < pairShrinkSlope s₁ s₂ δ ∧
    pairShrinkSlope s₁ s₂ δ < s₂ / (s₂ + δ)

theorem pMin_pMax_in_band {n : ℕ} {s : Fin n → ℝ} {δ sLo sHi : ℝ}
    (hsLo : 0 < sLo) (hδ : 0 < δ) (hns : ∃ i j : Fin n, s i < s j)
    (hband : ∀ j : Fin n, sLo ≤ s j ∧ s j ≤ sHi) :
    sLo / (sLo + δ) < pMinEig s δ hns ∧
    pMaxEig s δ hns < sHi / (sHi + δ)

theorem eigs_in_band_and_nonscalar_of_opNorm {n : ℕ}
    {S Sig Q : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    {lamMin lamMax η : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hS : S = orthDiag Q s)
    (hOp : OpNormLe (S - Sig) η)
    (hRay : ∀ v : Fin n → ℝ, euclNormSq v = 1 →
      lamMin ≤ dotProduct v (Sig.mulVec v) ∧ dotProduct v (Sig.mulVec v) ≤ lamMax)
    (uMin uMax : Fin n → ℝ) (huMin : euclNormSq uMin = 1) (huMax : euclNormSq uMax = 1)
    (hAtMin : dotProduct uMin (Sig.mulVec uMin) = lamMin)
    (hAtMax : dotProduct uMax (Sig.mulVec uMax) = lamMax)
    (hη_pos : η < lamMin) (hη_gap : 2 * η < lamMax - lamMin) :
    (∀ j : Fin n, 0 < s j ∧ lamMin - η ≤ s j ∧ s j ≤ lamMax + η) ∧
    (∃ i j : Fin n, s i < s j)

theorem m41_random_wishart_tall_polar_hp {m n N : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hN : 1 ≤ N)
    {Sig : Matrix (Fin n) (Fin n) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lamMin lamMax s σ_w σ_ε : ℝ}
    (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hs : 0 ≤ s)
    (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (hRay : ∀ v : Fin n → ℝ, euclNormSq v = 1 →
      lamMin ≤ dotProduct v (Sig.mulVec v) ∧ dotProduct v (Sig.mulVec v) ≤ lamMax)
    (uMin uMax : Fin n → ℝ) (huMin : euclNormSq uMin = 1) (huMax : euclNormSq uMax = 1)
    (hAtMin : dotProduct uMin (Sig.mulVec uMin) = lamMin)
    (hAtMax : dotProduct uMax (Sig.mulVec uMax) = lamMax)
    (hsmall :
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      L * ε < lamMin ∧ 2 * (L * ε) < lamMax - lamMin)
    (b : ℝ) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      let η : ℝ := L * ε
      let δ : ℝ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
      let Xof : (Fin (N * n) → ℝ) → Matrix (Fin n) (Fin N) ℝ := fun z => (matOfVec N n z * B)ᵀ
      let Good : Set (Fin (N * n) → ℝ) := {z |
        ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (ev : Fin n → ℝ),
          Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
          (∀ j, 0 < ev j ∧ lamMin - η ≤ ev j ∧ ev j ≤ lamMax + η) ∧
          (∃ i j, ev i < ev j) ∧
          M39SampleBatchPolar.sampleCov (Xof z) = orthDiag Q ev ∧
          (∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
            (∀ a : ℝ,
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (tallPolarOp Q ev (aStar + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N)) ≤
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (tallPolarOp Q ev (a + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N))) →
            b + (lamMin - η) / (lamMin - η + δ) < aStar ∧
            aStar < b + (lamMax + η) / (lamMax + η + δ))}
      stdGaussMeasure (N * n) Goodᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s))

theorem m41_random_wishart_wide_polar_hp {m n N : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) (hN : 1 ≤ N)
    {Sig : Matrix (Fin n) (Fin n) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lamMin lamMax s σ_w σ_ε : ℝ}
    (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hs : 0 ≤ s)
    (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (hRay : ∀ v : Fin n → ℝ, euclNormSq v = 1 →
      lamMin ≤ dotProduct v (Sig.mulVec v) ∧ dotProduct v (Sig.mulVec v) ≤ lamMax)
    (uMin uMax : Fin n → ℝ) (huMin : euclNormSq uMin = 1) (huMax : euclNormSq uMax = 1)
    (hAtMin : dotProduct uMin (Sig.mulVec uMin) = lamMin)
    (hAtMax : dotProduct uMax (Sig.mulVec uMax) = lamMax)
    (hsmall :
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      L * ε < lamMin ∧ 2 * (L * ε) < lamMax - lamMin)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      let η : ℝ := L * ε
      let δ : ℝ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
      let Xof : (Fin (N * n) → ℝ) → Matrix (Fin n) (Fin N) ℝ := fun z => (matOfVec N n z * B)ᵀ
      let Good : Set (Fin (N * n) → ℝ) := {z |
        ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (ev : Fin n → ℝ),
          Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
          (∀ j, 0 < ev j ∧ lamMin - η ≤ ev j ∧ ev j ≤ lamMax + η) ∧
          (∃ i j, ev i < ev j) ∧
          M39SampleBatchPolar.sampleCov (Xof z) = orthDiag Q ev ∧
          (b = 0 → ∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
            (∀ a : ℝ,
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (widePolarOp Q ev (aStar + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N)) ≤
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (widePolarOp Q ev (a + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N))) →
            (lamMin - η) / (lamMin - η + δ) < aStar ∧
            aStar < (lamMax + η) / (lamMax + η + δ)) ∧
          (0 < b →
            (∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
              (∀ a : ℝ,
                ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                  h • (widePolarOp Q ev (aStar + 1 / 2)
                    (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                    orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N)) ≤
                ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                  h • (widePolarOp Q ev (a + 1 / 2)
                    (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                    orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N))) →
              aStar < b + (lamMax + η) / (lamMax + η + δ)) ∧
            (∀ aStar : ℝ,
              (∀ a : ℝ,
                (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) -
                  (1 / 2 : ℝ) * (sameBatchFWide (m

theorem m41_random_wishart_polar_witness :
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let x : ℝ := 2 * Real.log 9 + 2
    let ε : ℝ := 2 * (2 * Real.sqrt (x / 70000) + 2 * x / 70000)
    let η : ℝ := 4 * ε
    η < 1 / 2 ∧
    (∀ (s₁ s₂ : ℝ), 1 / 2 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 2 →
      (35000 / 35001 : ℝ) < pairShrinkSlope s₁ s₂ (1 / 70000) ∧
      pairShrinkSlope s₁ s₂ (1 / 70000) < 1) ∧
    (∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm ∧ B * B = Sig ∧
      let Xof : (Fin (70000 * 2) → ℝ) → Matrix (Fin 2) (Fin 70000) ℝ :=
        fun z => (matOfVec 70000 2 z * B)ᵀ
      stdGaussMeasure (70000 * 2) {z |
        ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (ev : Fin 2 → ℝ),
          Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
          (∀ j, 0 < ev j ∧ 1 - η ≤ ev j ∧ ev j ≤ 4 + η) ∧
          (∃ i j, ev i < ev j) ∧
          M39SampleBatchPolar.sampleCov (Xof z) = orthDiag Q ev ∧
          (∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
            (∀ a : ℝ,
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE (m

```

### `O52` — O52 (`O-2` | `O03 × O39 × O43`): — General Non-Cyclic `O(d)` Rotating-Eigenspace EoS Bounds, — Unconditional `z > 0` Super-EoS Self-Stabilization (`u = η S - 2 - 2 η² z r`), — and 
*File*: `TheoryLab/NNSubRiemannian/O52GeneralRotAndBilinearEoS.lean` (1207 lines | 12 theorems, 1 lemmas, 3 defs)

**Definitions**: `genMonoMat`, `denseSO3`, `bilinearEoSU`

```lean
theorem general_rot_eos_sufficient_of_max_lt_one {d : ℕ} {η ρ : ℝ} {lam : Fin d → ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hlam : ∀ i, |1 - η * lam i| ≤ ρ) :
    let M := genMonoMat η lam R
    (∀ k x₀, dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀) ≤
      ρ ^ (2 * k) * dotProduct x₀ x₀) ∧
    (∀ x₀, Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀))
      atTop (nhds 0))

theorem general_rot_eos_geom_mean_necessary {d : ℕ} (hd : 1 ≤ d) {η : ℝ} {lam : Fin d → ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) :
    let M := genMonoMat η lam R
    let μ := ∏ i : Fin d, |1 - η * lam i|
    (1 ≤ μ → ¬ (∀ x₀, Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀))
      atTop (nhds 0))) ∧
    (1 < μ → ∀ B : ℝ, 0 ≤ B → ∃ k : ℕ, ∃ i j : Fin d, B < |(M ^ k) i j|)

theorem frob_pow_lt_one_implies_tendsto_zero {d m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin d) (Fin d) ℝ)
    (hfrob : ∑ i : Fin d, ∑ j : Fin d, (M ^ m) i j ^ 2 < 1) (x₀ : Fin d → ℝ) :
    Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀)) atTop (nhds 0)

theorem blockDiag_rot_eos_iff {m : ℕ} (ω : Fin m → ℝ) (η : ℝ) (lam1 lam2 : Fin m → ℝ) :
    (∀ x₀ : Fin m → (Fin 2 → ℝ), ∀ j : Fin m,
      Tendsto (fun k => dotProduct (((monoMat (ω j) η (lam1 j) (lam2 j)) ^ k).mulVec (x₀ j))
        (((monoMat (ω j) η (lam1 j) (lam2 j)) ^ k).mulVec (x₀ j))) atTop (nhds 0)) ↔
    (∀ j : Fin m,
      |(1 - η * lam1 j) * (1 - η * lam2 j)| < 1 ∧
      |((1 - η * lam1 j) + (1 - η * lam2 j)) * Real.cos (ω j)| <
        1 + (1 - η * lam1 j) * (1 - η * lam2 j))

theorem noncyclic_so3_super_eos_witness :
    (∀ i j : Fin 3, denseSO3 i j ≠ 0) ∧
    (∀ i : Fin 3, 0 < (![(5 / 2 : ℝ), 3 / 4, 3 / 4] : Fin 3 → ℝ) i) ∧
    (∀ x₀ : Fin 3 → ℝ,
      Tendsto (fun k => dotProduct (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)
        (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)) atTop (nhds 0))

theorem noncyclic_geom_mean_not_sufficient_witness :
    let R : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]]
    let lam : Fin 3 → ℝ := ![5 / 2, 3 / 4, 3 / 4]
    let M := genMonoMat 1 lam R
    Rᵀ * R = 1 ∧ Matrix.det R = 1 ∧
    (∏ i : Fin 3, |1 - 1 * lam i|) = 3 / 32 ∧
    (∀ k : ℕ, dotProduct ((M ^ k).mulVec ![1, 0, 0]) ((M ^ k).mulVec ![1, 0, 0]) = (9 / 4 : ℝ) ^ k) ∧
    Tendsto (fun k => dotProduct ((M ^ k).mulVec ![1, 0, 0]) ((M ^ k).mulVec ![1, 0, 0]))
      atTop atTop

theorem bilinearVec_eos_u_exact_step {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) :
    let (a', b') := bilinearVecStep η z (a, b)
    let r := bilinearRes z a b
    let u := bilinearEoSU η z a b
    bilinearEoSU η z a' b' =
      (1 + 2 * η ^ 2 * z * r + η ^ 2 * r ^ 2) * u - 2 * (1 - η ^ 2 * z ^ 2) * (η ^ 2 * r ^ 2) ∧
    η * bilinearRes z a' b' = -(η * r) * (1 + u + η ^ 2 * z * r - η ^ 2 * r ^ 2) ∧
    1 + 2 * η ^ 2 * z * r + η ^ 2 * r ^ 2 = (η * r + η * z) ^ 2 + (1 - η ^ 2 * z ^ 2)

theorem bilinear_nonzero_target_u_nonpos_invariant {d : ℕ} {η z : ℝ}
    (hz_lt : |η * z| < 1) {a₀ b₀ : Fin d → ℝ}
    (hu₀ : bilinearEoSU η z a₀ b₀ ≤ 0) :
    ∀ t : ℕ, bilinearEoSU η z (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2 ≤ 0

theorem bilinear_nonzero_target_unconditional_eos_self_stab {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hηz : η * z ≤ 1 / 2)
    {a₀ b₀ : Fin d → ℝ}
    (hr₀ : |bilinearRes z a₀ b₀| ≤ z)
    (hu₀ : bilinearEoSU η z a₀ b₀ ≤ 0)
    (hS₀ : z ≤ bilinearSharp a₀ b₀) :
    let traj := bilinearVecIter η z a₀ b₀
    let r := fun t => bilinearRes z (traj t).1 (traj t).2
    let S := fun t => bilinearSharp (traj t).1 (traj t).2
    let C := fun t => bilinearImb (traj t).1 (traj t).2
    let P := fun t => bilinearAlpha (traj t).1 (traj t).2 * bilinearBeta (traj t).1 (traj t).2
    (∀ t, bilinearEoSU η z (traj t).1 (traj t).2 ≤ 0 ∧ |r t| ≤ z ∧ z ≤ S t ∧
      P (t + 1) ≤ P t ∧ |C (t + 1)| ≤ |C t|) ∧
    Tendsto r atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    (∃ P_inf : ℝ, 0 ≤ P_inf ∧ Tendsto P atTop (nhds P_inf) ∧
      Tendsto S atTop (nhds (2 * Real.sqrt (P_inf + z ^ 2))) ∧
      2 * Real.sqrt (P_inf + z ^ 2) ≤ 2 / η)

theorem bilinear_super_eos_no_nonzero_conv {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hsuper : 1 < η * z)
    {a₀ b₀ : Fin d → ℝ} :
    let traj := bilinearVecIter η z a₀ b₀
    let r := fun t => bilinearRes z (traj t).1 (traj t).2
    ¬ (Tendsto r atTop (nhds 0) ∧ ∃ T₀ : ℕ, ∀ t ≥ T₀, r t ≠ 0)

theorem bilinear_super_eos_exact_period2_cycle {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hsuper : 1 < η * z) (e : Fin d → ℝ) (he : dotProduct e e = 1) :
    let μ := η * z
    let Δ := Real.sqrt ((μ - 1) * (μ + 3))
    let u₁ := (μ + 1 + Δ) / 2
    let u₂ := (μ + 1 - Δ) / 2
    let a₁ := Real.sqrt (u₁ / η) • e
    let a₂ := Real.sqrt (u₂ / η) • e
    let g := fun u : ℝ => u * (1 + μ - u) ^ 2
    let gd := fun u : ℝ => (1 + μ - u) * (1 + μ - 3 * u)
    0 < u₂ ∧ u₂ < 1 ∧ 1 < u₁ ∧ μ < u₁ ∧ u₁ + u₂ = μ + 1 ∧ u₁ * u₂ = 1 ∧
    bilinearVecStep η z (a₁, a₁) = (a₂, a₂) ∧
    bilinearVecStep η z (a₂, a₂) = (a₁, a₁) ∧
    (∀ k, bilinearVecIter η z a₁ a₁ (2 * k) = (a₁, a₁) ∧
          bilinearVecIter η z a₁ a₁ (2 * k + 1) = (a₂, a₂)) ∧
    g u₁ = u₂ ∧ g u₂ = u₁ ∧
    gd u₁ * gd u₂ = 9 - 2 * (μ + 1) ^ 2 ∧
    (|gd u₁ * gd u₂| < 1 ↔ μ < Real.sqrt 5 - 1) ∧
    (μ < Real.sqrt 5 - 1 → (1 - (u₁ - μ) ^ 2) ^ 2 * (1 - (u₂ - μ) ^ 2) ^ 2 < 1)

theorem o52_general_rot_and_bilinear_eos_witness :
    (∀ x₀ : Fin 3 → ℝ,
      Tendsto (fun k => dotProduct (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)
        (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)) atTop (nhds 0)) ∧
    (∃ (R : Matrix (Fin 3) (Fin 3) ℝ), Rᵀ * R = 1 ∧ Matrix.det R = 1 ∧
      (∏ i : Fin 3, |1 - 1 * (![(5 / 2 : ℝ), 3 / 4, 3 / 4] : Fin 3 → ℝ) i|) = 3 / 32 ∧
      Tendsto (fun k => dotProduct (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] R) ^ k).mulVec ![1, 0, 0])
        (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] R) ^ k).mulVec ![1, 0, 0])) atTop atTop) ∧
    (bilinearSharp ![1, 1] ![1 / 2, 1 / 2] = 5 / 2 ∧
      bilinearImb ![1, 1] ![1 / 2, 1 / 2] = 3 / 2 ∧
      Tendsto (fun t => bilinearRes (1 / 2)
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).1
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).2) atTop (nhds 0) ∧
      ∃ P_inf ≥ 0, Tendsto (fun t => bilinearSharp
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).1
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).2)
        atTop (nhds (2 * Real.sqrt (P_inf + (1 / 2) ^ 2))) ∧
        2 * Real.sqrt (P_inf + (1 / 2) ^ 2) ≤ 2) ∧
    (bilinearVecStep 3 (13 / 36) (![2 / 3, 0], ![2 / 3, 0]) = (![1 / 2, 0], ![1 / 2, 0]) ∧
      bilinearVecStep 3 (13 / 36) (![1 / 2, 0], ![1 / 2, 0]) = (![2 / 3, 0], ![2 / 3, 0]) ∧
      9 - 2 * ((3 : ℝ) * (13 / 36) + 1) ^ 2 = 23 / 72 ∧
      (1 - ((4 / 3 : ℝ) - 13 / 12) ^ 2) ^ 2 * (1 - ((3 / 4 : ℝ) - 13 / 12) ^ 2) ^ 2 = 25 / 36)

```

### `A48` — A48 (`A-4` | `A38 × D-1 × O-2`): — Unpaired SwiGLU Conditional Feature Selection, Norm-vs-Leakage Separation, — Global Gradient-Flow Convergence & Late-Stage Curvature Growth (EoS)
*File*: `TheoryLab/NNSubRiemannian/A48SwiGLUGatedSelectionAndMultiFeature.lean` (1558 lines | 23 theorems, 24 lemmas, 12 defs)

**Definitions**: `swigluNet`, `swigluEmpLoss`, `bilinLoss`, `sgnR`, `condSelLoss`, `condSelGradC`, `condSelGradS`, `condSelOptU`, `condSelHessCC`, `multiCondSelTarget`, `multiCondSelPred`, `multiCondSelLoss`

```lean
theorem silu_neg_eq_neg_exp_mul_silu (s : ℝ) :
    silu (-s) = -Real.exp (-s) * silu s

theorem hasDerivAt_swigluEmpLoss_a {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) :
    HasDerivAt (fun t : ℝ => swigluEmpLoss lam x y (Function.update a j t) g v)
      ((1 / (N : ℝ)) * ∑ i : Fin N,
          (swigluNet a g v (x i) - y i) * swiglu (vdot (g j) (x i)) (vdot (v j) (x i)) +
        lam * a j) (a j)

theorem hasDerivAt_swigluEmpLoss_g {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) (k : Fin d) :
    HasDerivAt (fun t : ℝ => swigluEmpLoss lam x y a (Function.update g j (Function.update (g j) k t)) v)
      ((1 / (N : ℝ)) * ∑ i : Fin N,
          (swigluNet a g v (x i) - y i) * a j * siluDeriv (vdot (g j) (x i)) * vdot (v j) (x i) * x i k +
        lam * g j k) (g j k)

theorem hasDerivAt_swigluEmpLoss_v {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) (k : Fin d) :
    HasDerivAt (fun t : ℝ => swigluEmpLoss lam x y a g (Function.update v j (Function.update (v j) k t)))
      ((1 / (N : ℝ)) * ∑ i : Fin N,
          (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * x i k +
        lam * v j k) (v j k)

theorem swiglu_emp_readout_value_balance_identity {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) :
    let gA : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N,
      (swigluNet a g v (x i) - y i) * swiglu (vdot (g j) (x i)) (vdot (v j) (x i)) + lam * a j
    let gV : Fin d → ℝ := fun k => (1 / (N : ℝ)) * ∑ i : Fin N,
      (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * x i k + lam * v j k
    (∑ k : Fin d, v j k * gV k) - a j * gA =
      lam * ((∑ k : Fin d, v j k ^ 2) - a j ^ 2)

theorem swiglu_bilin_odd_even_decomp (s t x1 x2 : ℝ) (hx2 : x2 = 1 ∨ x2 = -1) :
    swiglu (s * x2) (t * x1) =
      (s * t / 2) * (x1 * x2) + s * t * (sigmoid s - 1 / 2) * x1

theorem swiglu_bilin_opt_floor (a s t : ℝ) :
    let α : ℝ := sigmoid s - 1 / 2
    2 * α ^ 2 / (1 + 4 * α ^ 2) ≤ bilinLoss a s t

theorem swiglu_bilin_wd_strict_pos_floor {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧
      ∀ a s t : ℝ, c ≤ bilinLoss a s t + (lam / 2) * (a ^ 2 + s ^ 2 + t ^ 2)

theorem a38_antipodal_zero_loss_norm_six :
    ∀ x1 x2 : ℝ,
      1 * swiglu (1 * x2) (1 * x1) + 1 * swiglu ((-1) * x2) ((-1) * x1) = x1 * x2 ∧
      (1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + (-1) ^ 2 + (-1) ^ 2 = 6

theorem linear_mse_ge_eighth_condSel {d : ℕ} (hd : 2 ≤ d) (b : ℝ) (w : Fin d → ℝ) :
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let mse := (1 / (2 : ℝ) ^ d) * ∑ x : Fin d → Bool,
      (1 / 2 : ℝ) * ((b + ∑ k : Fin d, w k * sgnR (x k)) -
        sgnR (x i0) * (if x i1 then 1 else 0)) ^ 2
    1 / 8 ≤ mse

theorem linear_raw_mse_ge_quarter_condSel {d : ℕ} (hd : 2 ≤ d) (b : ℝ) (w : Fin d → ℝ) :
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let rawMse := (1 / (2 : ℝ) ^ d) * ∑ x : Fin d → Bool,
      ((b + ∑ k : Fin d, w k * sgnR (x k)) - sgnR (x i0) * (if x i1 then 1 else 0)) ^ 2
    1 / 4 ≤ rawMse

theorem swiglu_condSel_nuisance_grad_zero {d : ℕ} (hd : 2 ≤ d) (a s t : ℝ) :
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let g : Fin d → ℝ := Pi.single i1 s
    let v : Fin d → ℝ := Pi.single i0 t
    let r : (Fin d → Bool) → ℝ := fun x =>
      a * swiglu (vdot g (fun k => sgnR (x k))) (vdot v (fun k => sgnR (x k))) -
        sgnR (x i0) * (if x i1 then 1 else 0)
    (∀ k : Fin d, k ≠ i1 →
      ∑ x : Fin d → Bool, r x * a * siluDeriv (vdot g (fun l => sgnR (x l))) *
        vdot v (fun l => sgnR (x l)) * sgnR (x k) = 0) ∧
    (∀ k : Fin d, k ≠ i0 →
      ∑ x : Fin d → Bool, r x * a * silu (vdot g (fun l => sgnR (x l))) * sgnR (x k) = 0) ∧
    ((a = 0 ∨ t = 0) →
      ∀ k : Fin d,
        ∑ x : Fin d → Bool, r x * a * siluDeriv (vdot g (fun l => sgnR (x l))) *
          vdot v (fun l => sgnR (x l)) * sgnR (x k) = 0)

theorem condSelLoss_ge_quarter_of_nonpos {c s : ℝ} (hs : s ≤ 0) :
    1 / 4 ≤ condSelLoss c s

theorem condSelLoss_lower_sigma (c s : ℝ) :
    (1 / 4 : ℝ) * sigmoid (-2 * s) ≤ condSelLoss c s

theorem condSelGradS_at_opt {c s : ℝ} (hs : 0 < s) (hc : c ^ 2 = condSelOptU s) :
    condSelGradS c s = -(1 / 2 : ℝ) * sigmoid (-2 * s) * sigmoid (2 * s)

theorem condSelGradS_neg_of_u_le_opt {c s : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hle : c ^ 2 ≤ condSelOptU s) :
    condSelGradS c s < 0

theorem condSel_no_critical_point {c s : ℝ} (hc : 0 < c) :
    ¬ (condSelGradC c s = 0 ∧ condSelGradS c s = 0)

theorem swiglu_condSel_gf_global_conv {c s : ℝ → ℝ}
    (hc0 : 0 < c 0) (hL0 : condSelLoss (c 0) (s 0) < 1 / 8)
    (hc_ode : ∀ t : ℝ, 0 ≤ t → HasDerivAt c (-condSelGradC (c t) (s t)) t)
    (hs_ode : ∀ t : ℝ, 0 ≤ t → HasDerivAt s (-condSelGradS (c t) (s t)) t) :
    (∀ t : ℝ, 0 ≤ t → condSelLoss (c t) (s t) ≤ condSelLoss (c 0) (s 0)) ∧
    (∀ t : ℝ, 0 ≤ t → 0 < c t ∧ 0 < s t) ∧
    Tendsto s atTop atTop ∧
    Tendsto (fun t => condSelLoss (c t) (s t)) atTop (nhds 0)

theorem condSel_eos_curvature_growth {s : ℝ} (hs : 2 ≤ s) :
    s ≤ condSelHessCC (Real.sqrt (condSelOptU s)) s

theorem multiCondSel_loss_eq_sum {k : ℕ} (w c s : Fin k → ℝ) :
    multiCondSelLoss w c s = ∑ r : Fin k, w r ^ 2 * condSelLoss (c r) (s r)

theorem multiCondSel_linear_floor {k : ℕ} (w : Fin k → ℝ) (b : ℝ) (u v : Fin k → ℝ) :
    (1 / 8 : ℝ) * ∑ r : Fin k, w r ^ 2 ≤
      (1 / (4 : ℝ) ^ k) * ∑ x : Fin k → Bool × Bool,
        (1 / 2 : ℝ) * ((b + ∑ r : Fin k, (u r * sgnR (x r).1 + v r * sgnR (x r).2)) -
          multiCondSelTarget w x) ^ 2

theorem multiCondSel_gf_global_conv {k : ℕ} {w : Fin k → ℝ} (hw : ∀ r, w r ≠ 0)
    {c s : Fin k → ℝ → ℝ}
    (hc0 : ∀ r, 0 < c r 0) (hL0 : ∀ r, condSelLoss (c r 0) (s r 0) < 1 / 8)
    (hc_ode : ∀ r t, 0 ≤ t → HasDerivAt (c r) (-(w r ^ 2 * condSelGradC (c r t) (s r t))) t)
    (hs_ode : ∀ r t, 0 ≤ t → HasDerivAt (s r) (-(w r ^ 2 * condSelGradS (c r t) (s r t))) t) :
    (∀ r, Tendsto (s r) atTop atTop) ∧
    Tendsto (fun t => multiCondSelLoss w (fun r => c r t) (fun r => s r t)) atTop (nhds 0)

theorem a48_swiglu_witness :
    (∀ b : ℝ, ∀ w : Fin 2 → ℝ,
      1 / 8 ≤ (1 / (2 : ℝ) ^ 2) * ∑ x : Fin 2 → Bool,
        (1 / 2 : ℝ) * ((b + ∑ k : Fin 2, w k * sgnR (x k)) -
          sgnR (x ⟨0, by norm_num⟩) * (if x ⟨1, by norm_num⟩ then 1 else 0)) ^ 2) ∧
    (∀ b : ℝ, ∀ w : Fin 2 → ℝ,
      1 / 4 ≤ (1 / (2 : ℝ) ^ 2) * ∑ x : Fin 2 → Bool,
        ((b + ∑ k : Fin 2, w k * sgnR (x k)) -
          sgnR (x ⟨0, by norm_num⟩) * (if x ⟨1, by norm_num⟩ then 1 else 0)) ^ 2) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ a s t : ℝ, c ≤ bilinLoss a s t + (1 / 2 : ℝ) * (a ^ 2 + s ^ 2 + t ^ 2)) ∧
    condSelLoss (Real.sqrt (condSelOptU 3)) 3 < 1 / 400 ∧
    4 ≤ condSelHessCC (Real.sqrt (condSelOptU 4)) 4 ∧
    (∀ c s : Fin 2 → ℝ, multiCondSelLoss ![2, 1] c s =
      4 * condSelLoss (c 0) (s 0) + condSelLoss (c 1) (s 1))

```
