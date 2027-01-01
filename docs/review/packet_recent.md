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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `2d4b2f9`, committed `2027-01-01 20:11:02 +0000`)
- **Generated**: `2027-01-01 20:17 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 356 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `356` Lean files (`376,977` lines), **`2611`** public `theorem` declarations, **`1909`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=56 (Architecture) | `O`=64 (Optimizers) | `D`=57 (Dynamics & Generalization) | `M`=53 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `A56` — A56 (`A-4` | `A48 × A53 × A54 × A55`): — Coupled 2D `SwiGLU` Period-2 Vieta Gate-Drift Reversal, Off-Diagonal Hessian EoS Shift, — and Strictly Attracting Coupled 2D Period-2 EoS L
*File*: `TheoryLab/NNSubRiemannian/A56SwiGLUCoupledEoSCycle.lean` (1618 lines | 9 theorems, 12 lemmas, 4 defs)

**Definitions**: `condSelAlphaDeriv`, `siluDeriv2`, `condSelHessCS`, `condSelHessSS`

```lean
theorem condSelAlphaDeriv_pos {s : ℝ} (hs : 0 < s) : 0 < condSelAlphaDeriv s

theorem condSelAlphaDeriv_div_gt_inv {s : ℝ} (hs : 1 ≤ s) :
    1 / s < condSelAlphaDeriv s / condSelAlpha s

theorem condSelGradS_eq_of_y (c s : ℝ) (hs : 0 < s) :
    let y := c ^ 2 * condSelAlpha s
    condSelGradS c s =
      (1 / 2 : ℝ) * (Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2 * ((y - 1) ^ 2 - 1) +
        1 / (1 + Real.exp (-2 * s)) * y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s))

theorem condSel_period2_vieta_and_gate_reversal {η s : ℝ}
    (hη : 0 < η) (hs : 0 < s) (hsuper : 1 < η * silu s) :
    let ζ := η * silu s
    let α := condSelAlpha s
    let Δ := Real.sqrt ((ζ - 1) * (ζ + 3))
    let c₁ := Real.sqrt (((ζ + 1 + Δ) / 2) / (ζ * α))
    let c₂ := Real.sqrt (((ζ + 1 - Δ) / 2) / (ζ * α))
    let y₁ := c₁ ^ 2 * α
    let y₂ := c₂ ^ 2 * α
    condSelReadoutStep η s c₁ = c₂ ∧
    condSelReadoutStep η s c₂ = c₁ ∧
    y₁ + y₂ = 1 + 1 / ζ ∧
    y₁ * y₂ = 1 / ζ ^ 2 ∧
    y₁ * (y₁ - 1) + y₂ * (y₂ - 1) = (ζ - 1) / ζ ^ 2 ∧
    0 < (ζ - 1) / ζ ^ 2 ∧
    (1 ≤ s → 2 * s * Real.exp (-2 * s) ≤ (ζ - 1) / ζ ^ 2 →
      0 < condSelGradS c₁ s + condSelGradS c₂ s)

theorem condSelHessCS_at_opt_eq {s : ℝ} (hs : 0 < s) :
    let cStar := Real.sqrt (condSelOptU s)
    condSelHessCS cStar s = cStar * silu s * (condSelAlphaDeriv s / condSelAlpha s) ∧
    0 < condSelHessCS cStar s

theorem condSel_2d_hess_max_gt_Hcc {s : ℝ} (hs : 0 < s) :
    let cStar := Real.sqrt (condSelOptU s)
    let a := condSelHessCC cStar s
    let b := condSelHessCS cStar s
    let d := condSelHessSS cStar s
    let lmax := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
    a = 2 * silu s ∧
    0 < b ∧
    a < lmax ∧
    (∃ v₁ v₂ : ℝ, v₁ ^ 2 + v₂ ^ 2 = 1 ∧
      a * v₁ ^ 2 + 2 * b * v₁ * v₂ + d * v₂ ^ 2 = lmax) ∧
    (∀ η : ℝ, 2 / lmax < η → η < 2 / a →
      |1 - η * a| < 1 ∧ 1 - η * lmax < -1)

theorem condSel_2d_hess_exceeds_1d_eos_s2 :
    let cStar := Real.sqrt (condSelOptU 2)
    let a := condSelHessCC cStar 2
    let b := condSelHessCS cStar 2
    let d := condSelHessSS cStar 2
    let lmax := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
    |1 - (11 / 20 : ℝ) * a| < 1 ∧ 1 - (11 / 20 : ℝ) * lmax < -1

theorem condSel_coupled_2d_period2_eos_attractor :
    let T := condSelGDStep (3 / 5)
    let pc : ℝ × ℝ := (63356 / 100000, 194455 / 100000)
    let B₀ : Set (ℝ × ℝ) := Metric.closedBall pc (1 / 500)
    ∃ pStar : ℝ × ℝ,
      pStar ∈ B₀ ∧
      T^[2] pStar = pStar ∧
      (∀ q ∈ B₀, T^[2] q = q → q = pStar) ∧
      let p₁ := T pStar
      pStar.1 < 7 / 10 ∧ 4 / 5 < p₁.1 ∧ pStar.2 < p₁.2 ∧
      1 < (3 / 5 : ℝ) * silu pStar.2 ∧ 1 < (3 / 5 : ℝ) * silu p₁.2 ∧
      1 / 100 < condSelLoss pStar.1 pStar.2 ∧ 1 / 100 < condSelLoss p₁.1 p₁.2 ∧
      (∀ p ∈ B₀,
        (∀ k : ℕ, dist (T^[2 * k] p) pStar ≤ (97 / 100 : ℝ) ^ k * dist p pStar) ∧
        Tendsto (fun k => T^[2 * k] p) atTop (nhds pStar) ∧
        Tendsto (fun k => T^[2 * k + 1] p) atTop (nhds p₁))

theorem a56_swiglu_coupled_eos_witness :
    (let cStar := Real.sqrt (condSelOptU 2)
     let a := condSelHessCC cStar 2
     let b := condSelHessCS cStar 2
     let d := condSelHessSS cStar 2
     let lmax := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
     |1 - (11 / 20 : ℝ) * a| < 1 ∧ 1 - (11 / 20 : ℝ) * lmax < -1) ∧
    (let ζ := (1 / 2 : ℝ) * silu 3
     let α := condSelAlpha 3
     let Δ := Real.sqrt ((ζ - 1) * (ζ + 3))
     let c₁ := Real.sqrt (((ζ + 1 + Δ) / 2) / (ζ * α))
     let c₂ := Real.sqrt (((ζ + 1 - Δ) / 2) / (ζ * α))
     1 < ζ ∧
     (c₁ ^ 2 * α) * (c₁ ^ 2 * α - 1) + (c₂ ^ 2 * α) * (c₂ ^ 2 * α - 1) = (ζ - 1) / ζ ^ 2 ∧
     0 < condSelGradS c₁ 3 + condSelGradS c₂ 3) ∧
    (∃ pStar ∈ Metric.closedBall ((63356 / 100000 : ℝ), (194455 / 100000 : ℝ)) (1 / 500),
      (condSelGDStep (3 / 5))^[2] pStar = pStar ∧
      1 < (3 / 5 : ℝ) * silu pStar.2 ∧
      1 / 100 < condSelLoss pStar.1 pStar.2)

```

### `O60` — O60 (`O-3` | `O53` upgrade): — Non-Delayed Bias-Corrected Stochastic `AMSGrad` Global Non-Convex Convergence, — `O(1/√T)` Tuned Rate, and Exact Bias-Corrected RKK 3-Cycle Separatio
*File*: `TheoryLab/NNSubRiemannian/O60BiasCorrectedAMSGrad.lean` (1246 lines | 5 theorems, 4 lemmas, 5 defs)

**Definitions**: `BCAmsState`, `bcAmsStep`, `bcAmsRun`, `bcAdam1D`, `bcAms1D`

```lean
theorem bc_amsgrad_stochastic_nonconvex_conv {d n T : ℕ}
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
      expFinNT (fun ω : Fin T → Fin n => sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
      4 * (f x₀ - fMin) / (η * pLo * T) +
      4 * (d : ℝ) * (pHi - pLo) * ((1 + α) * G ^ 2 + 3 * L * (1 + α ^ 2) * η * pHi * G ^ 2) / (pLo * T) +
      4 * (d : ℝ) * pHi * G ^ 2 * (α + 3 * L * η * pHi * α) / (pLo * T) +
      4 * η * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * η * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2

theorem bc_amsgrad_sqrt_T_rate {d n T : ℕ}
    (hn : 0 < n) (hT : 0 < T)
    (f : (Fin d → ℝ) → ℝ) (gradF : (Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    {fMin L G σ β₁ β₂ ε ηMax : ℝ}
    (hL_nn : 0 ≤ L) (hG_nn : 0 ≤ G)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hε : 0 < ε) (hηMax : 0 < ηMax)
    (hf_lo : ∀ x, fMin ≤ f x)
    (hL_desc : ∀ x y, f y ≤ f x + vdot (gradF x) (y - x) + (L / 2) * sqNorm (y - x))
    (hL_lip : ∀ x y, sqNorm (gradF y - gradF x) ≤ L ^ 2 * sqNorm (y - x))
    (hunbias : ∀ x i, ∑ j : Fin n, g j x i = (n : ℝ) * gradF x i)
    (hGb : ∀ j x i, |g j x i| ≤ G)
    (hvar : ∀ x, ∑ j : Fin n, sqNorm (g j x - gradF x) ≤ (n : ℝ) * σ ^ 2)
    (hη_L1 : L * ηMax * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 8)
    (hη_L2 : L * (β₁ / (1 - β₁)) * ηMax * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 2)
    (x₀ : Fin d → ℝ) :
    let pLo := 1 / (G + ε)
    let pHi := 1 / ε
    let α := β₁ / (1 - β₁)
    let η := min ηMax (1 / Real.sqrt (T : ℝ))
    (1 / (T : ℝ)) * ∑ t : Fin T,
      expFinNT (fun ω : Fin T → Fin n => sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
      (4 * (f x₀ - fMin) * max (1 / ηMax) 1 / pLo +
       4 * (d : ℝ) * (pHi - pLo) * ((1 + α) * G ^ 2 + 3 * L * (1 + α ^ 2) * ηMax * pHi * G ^ 2) / pLo +
       4 * (d : ℝ) * pHi * G ^ 2 * (α + 3 * L * ηMax * pHi * α) / pLo +
       4 * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * ηMax * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2) /
      Real.sqrt (T : ℝ)

theorem rkk_bc_adam_wrong_way_drift :
    ∀ k : ℕ, (k : ℝ) / 10 ≤ (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k)).1

theorem rkk_bc_amsgrad_rescue :
    (∀ t ≥ 1, (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 t).2.2 = 9) ∧
    (∀ k : ℕ, (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k)).1 = -(10 / 31 : ℝ) * k)

theorem o60_bc_amsgrad_witness :
    (∀ k : ℕ, (k : ℝ) / 10 ≤ (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k)).1) ∧
    (∀ t ≥ 1, (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 t).2.2 = 9) ∧
    (∀ k : ℕ, (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k)).1 = -(10 / 31 : ℝ) * k) ∧
    (∀ T : ℕ, 0 < T →
      let f : (Fin 2 → ℝ) → ℝ := fun x => 2 - Real.cos (x 0) - Real.cos (x 1)
      let gradF : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![Real.sin (x 0), Real.sin (x 1)]
      let g : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun j x =>
        ![Real.sin (x 0) + (if j = 0 then (1 / 2 : ℝ) else -1 / 2), Real.sin (x 1)]
      let x0 : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 2]
      f x0 = 2 ∧
      (1 / (T : ℝ)) * ∑ t : Fin T,
        expFinNT (fun ω : Fin T → Fin 2 =>
          sqNorm (gradF (bcAmsRun g (1 / 2) (1 / 2) 1 (1 / 50) x0 ω t.val).x)) ≤
        1120 / T + 1 / 10)

```

### `D55` — D55 (`D-1` | `D40 × D41 × D50 × D52 × D53`): — All-`K` Zero-Hypothesis Global Staircase Gradient-Flow Convergence, — Uniform Two-Sided Bounds, `K`-Independent Quadratic Lower Barri
*File*: `TheoryLab/NNSubRiemannian/D55AllKStaircaseGlobalGF.lean` (1035 lines | 6 theorems, 0 lemmas, 1 defs)

**Definitions**: `stairLowerTime`

```lean
theorem staircase_all_K_gf_uniform_upper {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    ∀ t ≥ 0, ∀ i : Fin K,
      0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))

theorem staircase_all_K_gf_uniform_lower {K : ℕ} (hK : 0 < K) {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    let B : ℝ := Real.sqrt (K : ℝ) * (1 + Real.sqrt (K : ℝ))
    let ε : ℝ := 1 / (2 * B ^ K)
    0 < ε ∧ 1 ≤ B ∧
    (∀ i : Fin K, ∀ t ≥ stairLowerTime ε i.val, ε ≤ w t i ∧ w t i ≤ B) ∧
    (∀ t ≥ stairLowerTime ε (K - 1), ∀ i : Fin K, ε ≤ w t i ∧ w t i ≤ B)

theorem staircase_all_K_gf_zero_hyp_global_conv {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    (∀ t ≥ 0, ∀ i : Fin K,
      0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))) ∧
    (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
      (∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
        staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72)))) ∧
    Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
    (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1))

theorem staircase_all_K_gf_quad_lower_barrier {K : ℕ} {w : ℝ → Fin K → ℝ} {T : ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) (hT : 0 ≤ T)
    (hw0_le1 : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ hK : 0 < K, w s ⟨0, hK⟩ ≤ 1) :
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∀ (i : Fin K) (hs : i.val + 1 < K), w s i ^ 2 / 3 ≤ w s ⟨i.val + 1, hs⟩) ∧
      (∀ (i : Fin K) (hK : 0 < K), 3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ i.val) ≤ w s i)

theorem staircase_all_K_gf_double_exp_upper {K : ℕ} (hK : 0 < K) {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / (K : ℝ)),
      w t ⟨0, hK⟩ ≤ 1 ∧
      (∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ ((K : ℝ) * t) ^ (2 ^ i.val) / (2 : ℝ) ^ i.val)

theorem d55_all_k_staircase_witness :
    (∀ {w : ℝ → Fin 4 → ℝ},
      (∀ t : ℝ, ∀ i : Fin 4, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 4, w 0 i = 0) →
      (∀ t ≥ 0, ∀ i : Fin 4, 0 ≤ w t i ∧ w t i ≤ 6) ∧
      (∀ t ≥ stairLowerTime (1 / 2592) 3, ∀ i : Fin 4, (1 / 2592 : ℝ) ≤ w t i ∧ w t i ≤ 6) ∧
      (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
        (∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
          staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72)))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin 4, Tendsto (fun t => w t i) atTop (𝓝 1)) ∧
      (∀ T ≥ 0, (∀ s ∈ Set.Icc (0 : ℝ) T, w s 0 ≤ 1) →
        ∀ s ∈ Set.Icc (0 : ℝ) T, 3 * (w s 0 / 3) ^ 8 ≤ w s 3)) ∧
    (∀ {w : ℝ → Fin 5 → ℝ},
      (∀ t : ℝ, ∀ i : Fin 5, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 5, w 0 i = 0) →
      w (1 / 10) 4 ≤ 1 / 1048576)

```

### `M48` — M48 (`M-5` | `M46 × M47 × D-17 × C01`): — Factored Induction-Head Sub-Threshold Attraction `iff`, Full 2-Branch Horseshoe & — All-Minimal-Period Chaos, and Strict `C01` Imbalance G
*File*: `TheoryLab/NNSubRiemannian/M48FactoredDupChaosAndDecay.lean` (490 lines | 7 theorems, 1 lemmas, 0 defs)

```lean
theorem factoredBalStep_odd (p r η x : ℝ) :
    factoredBalStep p r η (-x) = -factoredBalStep p r η x

theorem factoredBalStep_sub_threshold_attracting {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη : 0 < η) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let xs := Real.sqrt δs
    let ηc := 1 / (δs * (π * (1 - π)))
    let lam := 1 - 2 * η * δs * (π * (1 - π))
    let f := factoredBalStep p r η
    (|lam| < 1 ↔ η < ηc) ∧
    (lam = 0 ↔ η = 1 / (2 * δs * (π * (1 - π)))) ∧
    (∀ ρ : ℝ, |lam| < ρ → ρ < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - xs| < δ →
        (∀ t : ℕ, |f^[t] x - xs| ≤ ρ ^ t * |x - xs|) ∧
        Tendsto (fun t : ℕ => f^[t] x) atTop (𝓝 xs))

theorem factoredBalStep_horseshoe_of_endpoints {p r η x₀ x_hi : ℝ}
    (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < x_hi)
    (hpeak : x_hi < factoredBalStep p r η x₀)
    (hflip : factoredBalStep p r η x_hi < 0) :
    let f := factoredBalStep p r η
    ∃ a b c : ℝ,
      0 < a ∧ a < x₀ ∧ x₀ < b ∧ b < c ∧ c < x_hi ∧
      let I : Bool → ℝ × ℝ := fun s => if s then (b, c) else (0, a)
      (∀ σ : ℕ → Bool, ∃ x ∈ Set.Icc (0 : ℝ) x_hi,
        ∀ t : ℕ, f^[t] x ∈ Set.Icc (I (σ t)).1 (I (σ t)).2) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ x : ℝ, 0 < x ∧ x ≤ x_hi ∧ f^[k] x = x ∧
        ∀ d : ℕ, 1 ≤ d → d < k → f^[d] x ≠ x) ∧
      (∃ x : ℝ, 0 < x ∧ x ≤ x_hi ∧ f^[3] x = x ∧
        f x ≠ x ∧ f (f x) ≠ x ∧ f x ≠ f (f x)) ∧
      (∀ (σ : ℕ → Bool) (k : ℕ), ∃ x y : ℝ,
        x ∈ Set.Icc (0 : ℝ) x_hi ∧ y ∈ Set.Icc (0 : ℝ) x_hi ∧
        (∀ t < k, f^[t] x ∈ Set.Icc (I (σ t)).1 (I (σ t)).2 ∧
          f^[t] y ∈ Set.Icc (I (σ t)).1 (I (σ t)).2) ∧
        b - a ≤ |f^[k] x - f^[k] y|)

theorem factoredBalStep_large_eta_chaos {p r : ℝ} (hr : 0 < r) (hrp : r < p) :
    ∃ η_chaos : ℝ, 0 < η_chaos ∧ ∀ η : ℝ, η_chaos ≤ η →
      let f := factoredBalStep p r η
      (∃ x : ℝ, 0 < x ∧ f x < 0) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ x : ℝ, 0 < x ∧ f^[k] x = x ∧
        ∀ d : ℕ, 1 ≤ d → d < k → f^[d] x ≠ x) ∧
      (∃ x : ℝ, 0 < x ∧ f^[3] x = x ∧ f x ≠ x ∧ f (f x) ≠ x ∧ f x ≠ f (f x))

theorem factoredDup_imbalance_geometric_decay {p r η c ρ : ℝ} (st₀ : ℝ × ℝ)
    (hc : 0 < c) (hρ : ρ < 1)
    (hband : ∀ t : ℕ,
      let st := (factoredDupGDStep p r η)^[t] st₀
      c ≤ |η * (selSigmoid (st.1 * st.2) - p / (p + r))| ∧
      |η * (selSigmoid (st.1 * st.2) - p / (p + r))| ≤ ρ) :
    let imb := fun t => ((factoredDupGDStep p r η)^[t] st₀).1 ^ 2 -
      ((factoredDupGDStep p r η)^[t] st₀).2 ^ 2
    (∀ t : ℕ, |imb t| ≤ (1 - c ^ 2) ^ t * |imb 0|) ∧
    Tendsto (fun t : ℕ => |imb t|) atTop (𝓝 0)

theorem factoredDup_imbalance_supercrit_blowup {p r η α w : ℝ}
    (hne : α ^ 2 ≠ w ^ 2)
    (hgt : 2 < (η * (selSigmoid (α * w) - p / (p + r))) ^ 2) :
    let st' := factoredDupGDStep p r η (α, w)
    let imb := α ^ 2 - w ^ 2
    let imb' := st'.1 ^ 2 - st'.2 ^ 2
    imb' * imb < 0 ∧ |imb| < |imb'|

theorem m48_factored_chaos_and_decay_witness :
    (1 - 2 * (8 / (3 * Real.log 3)) * Real.log 3 * ((3 / 4 : ℝ) * (1 - 3 / 4)) = 0) ∧
    (2 < factoredBalStep 3 1 20 (1 / 2) ∧ factoredBalStep 3 1 20 2 < 0) ∧
    (∃ x : ℝ, 0 < x ∧ x ≤ 2 ∧ (factoredBalStep 3 1 20)^[3] x = x ∧
      factoredBalStep 3 1 20 x ≠ x ∧
      factoredBalStep 3 1 20 (factoredBalStep 3 1 20 x) ≠ x ∧
      factoredBalStep 3 1 20 x ≠ factoredBalStep 3 1 20 (factoredBalStep 3 1 20 x)) ∧
    (let st' := factoredDupGDStep 3 1 10 (2, 0);
      (st'.1 ^ 2 - st'.2 ^ 2) * ((2 : ℝ) ^ 2 - 0 ^ 2) < 0 ∧
      |(2 : ℝ) ^ 2 - 0 ^ 2| < |st'.1 ^ 2 - st'.2 ^ 2|)

```

### `A55` — A55 (`A-4` | `A48 × A49 × A53 × A54`): — Wrong-Sign `SwiGLU` Universal `1/8` Barrier, All-`η` Discrete `s = 0` Bounce Wall, — Sharp Jump Threshold, Small-`η` Trapping Region, and R
*File*: `TheoryLab/NNSubRiemannian/A55SwiGLUPostPhase0AndWrongSignWall.lean` (568 lines | 7 theorems, 6 lemmas, 0 defs)

```lean
theorem negCondSelLoss_ge_quarter_of_nonneg (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    1 / 4 ≤ negCondSelLoss c s ∧ (c ≠ 0 → 0 < s → 1 / 4 < negCondSelLoss c s)

theorem negCondSelLoss_gt_eighth_all (c s : ℝ) :
    1 / 8 < negCondSelLoss c s

theorem negCondSel_all_eta_overshoot_and_bounce {η : ℝ} (hη : 0 < η) :
    ∃ c₀ s₀ : ℝ,
      0 < c₀ ∧ s₀ < 0 ∧ c₀ ^ 2 = -condSelOptU s₀ ∧
      let p₁ := negCondSelGDStep η (c₀, s₀)
      let p₂ := negCondSelGDStep η p₁
      p₁.1 = c₀ ∧ 0 < p₁.2 ∧ 1 / 4 < negCondSelLoss p₁.1 p₁.2 ∧
      (η ≤ 8 → p₁.2 ≤ 1 ∧ 0 < negCondSelGradS p₁.1 p₁.2 ∧ p₂.2 < 0)

theorem negCondSel_jump_threshold_iff_2_m1 :
    let η_c := (-negCondSelGradS 2 (-1))⁻¹
    0 < η_c ∧ η_c < 1 / 2 ∧
    (∀ η : ℝ, 0 < (negCondSelGDStep η (2, -1)).2 ↔ η_c < η) ∧
    (negCondSelGDStep η_c (2, -1)).2 = 0 ∧
    (∀ η : ℝ, 0 < η → η < η_c → (negCondSelGDStep η (2, -1)).2 < 0)

theorem negCondSel_small_eta_stays_neg {δ B c s η : ℝ}
    (hδ : 0 < δ) (_hB : 0 ≤ B) (hc : |c| ≤ B) (hs : s ≤ -δ)
    (hη_pos : 0 < η) (hη_lt : η * (B ^ 2 * (B ^ 2 + 1) / δ + B ^ 4) < 1) :
    (negCondSelGDStep η (c, s)).2 < 0

theorem condSel_crosses_threshold_of_le_optU {η M c₀ s₀ : ℝ}
    (hη : 0 < η) (hM : 0 < M) (hc₀ : 0 < c₀) (hs₀ : 0 < s₀)
    (hopt : ∀ t : ℕ, ((condSelGDStep η)^[t] (c₀, s₀)).1 ^ 2 ≤
      condSelOptU (((condSelGDStep η)^[t] (c₀, s₀)).2)) :
    ∃ T : ℕ, M < silu (((condSelGDStep η)^[T] (c₀, s₀)).2)

theorem a55_swiglu_wall_and_crossing_witness :
    (∀ c s : ℝ, 1 / 8 < negCondSelLoss c s) ∧
    (∀ c : ℝ, 1 / 4 ≤ negCondSelLoss c 0) ∧
    (∃ c₀ s₀ : ℝ, 0 < c₀ ∧ s₀ < 0 ∧ c₀ ^ 2 = -condSelOptU s₀ ∧
      0 < (negCondSelGDStep (1 / 100) (c₀, s₀)).2 ∧
      (negCondSelGDStep (1 / 100) (c₀, s₀)).2 ≤ 1 ∧
      1 / 4 < negCondSelLoss (negCondSelGDStep (1 / 100) (c₀, s₀)).1
        (negCondSelGDStep (1 / 100) (c₀, s₀)).2 ∧
      (negCondSelGDStep (1 / 100) (negCondSelGDStep (1 / 100) (c₀, s₀))).2 < 0) ∧
    (let η_c := (-negCondSelGradS 2 (-1))⁻¹;
      0 < η_c ∧ η_c < 1 / 2 ∧
      (negCondSelGDStep η_c (2, -1)).2 = 0 ∧
      (negCondSelGDStep (η_c / 2) (2, -1)).2 < 0 ∧
      0 < (negCondSelGDStep (1 / 2) (2, -1)).2) ∧
    ((∀ t : ℕ, ((condSelGDStep (1 / 2))^[t] (1, 1 / 8)).1 ^ 2 ≤
        condSelOptU (((condSelGDStep (1 / 2))^[t] (1, 1 / 8)).2)) →
      (∃ T : ℕ, 2 < silu (((condSelGDStep (1 / 2))^[T] (1, 1 / 8)).2)) ∧
      (∃ T' : ℕ, 4 < silu (((condSelGDStep (1 / 2))^[T'] (1, 1 / 8)).2)))

```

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
