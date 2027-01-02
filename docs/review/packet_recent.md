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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `e97cfcd`, committed `2027-01-02 06:38:57 +0000`)
- **Generated**: `2027-01-02 06:44 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 370 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `370` Lean files (`400,056` lines), **`2732`** public `theorem` declarations, **`1996`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=59 (Architecture) | `O`=68 (Optimizers) | `D`=61 (Dynamics & Generalization) | `M`=56 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `D59` — D59 (`D-1` | `D38 × D41 × D50 × D58`): — Exact All-`K` Closed-Form `K`-Staircase Hessian Eigensystem (`H(1) = Jᵀ J`), — `κ = Θ(K²)` Spectral Law, Sharp Refutation of `K`-Independen
*File*: `TheoryLab/NNSubRiemannian/D59StaircaseHessianSpectrumAndStepBound.lean` (1767 lines | 18 theorems, 11 lemmas, 8 defs)

**Definitions**: `stairJ`, `stairJInv`, `stairHess1`, `stairLap1`, `stairTheta`, `stairEigVec`, `stairEigVal`, `stairGNStep`

```lean
theorem stairJ_mul_stairJInv (K : ℕ) : stairJ K * stairJInv K = 1

theorem stairJInv_mul_stairJ (K : ℕ) : stairJInv K * stairJ K = 1

theorem stairHess1_mul_stairLap1 (K : ℕ) : stairHess1 K * stairLap1 K = 1

theorem stairLap1_mul_stairHess1 (K : ℕ) : stairLap1 K * stairHess1 K = 1

theorem stairHess1_apply (K : ℕ) (i j : Fin K) :
    stairHess1 K i j = ((K - max i.val j.val : ℕ) : ℝ)

theorem hasDerivAt_prefixProdW_at_one {K : ℕ} (δ : Fin K → ℝ) (m : Fin K) :
    HasDerivAt (fun t : ℝ => prefixProdW (fun i => 1 + t * δ i) m.val)
      ((stairJ K).mulVec δ m) 0

theorem hasDerivAt_stairNegGrad_at_one {K : ℕ} (δ : Fin K → ℝ) (i : Fin K) :
    HasDerivAt (fun t : ℝ => stairNegGrad (fun _ => 1) (fun j => 1 + t * δ j) i)
      (- (stairHess1 K).mulVec δ i) 0

theorem stairLap1_mulVec_eigVec {K : ℕ} (j : Fin K) :
    (stairLap1 K).mulVec (stairEigVec K j) =
      (4 * Real.sin (stairTheta K j / 2) ^ 2) • stairEigVec K j

theorem stairHess1_mulVec_eigVec {K : ℕ} (j : Fin K) :
    (stairHess1 K).mulVec (stairEigVec K j) = stairEigVal K j • stairEigVec K j

theorem stairEigVec_orth {K : ℕ} (j j' : Fin K) :
    ∑ i : Fin K, stairEigVec K j i * stairEigVec K j' i =
      if j = j' then (2 * (K : ℝ) + 1) / 4 else 0

theorem stairHess1_rayleigh_bounds {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) :
    stairEigVal K ⟨K - 1, by omega⟩ * ∑ i : Fin K, v i ^ 2 ≤
      dotProduct v ((stairHess1 K).mulVec v) ∧
    dotProduct v ((stairHess1 K).mulVec v) ≤
      stairEigVal K ⟨0, hK⟩ * ∑ i : Fin K, v i ^ 2

theorem stairHess1_spectral_sandwich {K : ℕ} (hK : 0 < K) :
    let lamMin := stairEigVal K ⟨K - 1, by omega⟩
    let lamMax := stairEigVal K ⟨0, hK⟩
    lamMin = (4 * Real.cos (Real.pi / (2 * (K : ℝ) + 1)) ^ 2)⁻¹ ∧
    lamMax = (4 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2)⁻¹ ∧
    1 / 4 < lamMin ∧ lamMin ≤ 1 ∧
    (2 * (K : ℝ) + 1) ^ 2 / Real.pi ^ 2 ≤ lamMax ∧
    ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 ≤ lamMax ∧
    lamMax ≤ (K : ℝ) * ((K : ℝ) + 1) / 2 ∧
    ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 ≤ lamMax / lamMin

theorem staircase_gd_step_increase_of_gt_crit {K : ℕ} (hK : 0 < K) {η : ℝ}
    (hη : 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 < η) :
    let u0 := stairEigVec K ⟨0, hK⟩
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let w₀ : Fin K → ℝ := fun i => 1 + ε * u0 i
      let w₁ : Fin K → ℝ := stairGDStep (fun _ => 1) η w₀
      (∀ i : Fin K, 0 < w₀ i) ∧
      staircaseLoss (fun _ => 1) w₀ < staircaseLoss (fun _ => 1) w₁ ∧
      ∑ i : Fin K, (w₀ i - 1) ^ 2 < ∑ i : Fin K, (w₁ i - 1) ^ 2

theorem staircase_d58_rate_is_O_inv_K_sq {K : ℕ} (hK : 0 < K) {η₀ : ℝ}
    (hdec : ∃ r : ℝ, 0 < r ∧ ∀ w : Fin K → ℝ,
      (∀ i : Fin K, |w i - 1| ≤ r) →
      staircaseLoss (fun _ => 1) (stairGDStep (fun _ => 1) η₀ w) ≤ staircaseLoss (fun _ => 1) w) :
    η₀ ≤ 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 ∧
    8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 ≤ 2 * Real.pi ^ 2 / (2 * (K : ℝ) + 1) ^ 2 ∧
    1 - Real.pi ^ 2 / (72 * (2 * (K : ℝ) + 1) ^ 2) ≤ 1 - η₀ / 144

theorem staircase_no_K_indep_eta_uniform {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 < η ∧
      ¬ (∃ r : ℝ, 0 < r ∧ ∀ w : Fin K → ℝ, (∀ i : Fin K, |w i - 1| ≤ r) →
        staircaseLoss (fun _ => 1) (stairGDStep (fun _ => 1) η w) ≤
          staircaseLoss (fun _ => 1) w)

theorem staircase_unit_explicit_local_gd_conv {K : ℕ} (hK : 0 < K)
    {w₀ : Fin K → ℝ} (hw₀ : staircaseLoss (fun _ => 1) w₀ ≤ 1 / (128 * (K : ℝ) ^ 2))
    {η : ℝ} (hη0 : 0 < η) (hη_hi : η ≤ 1 / (5 * (K : ℝ) ^ 2)) :
    let wn := fun n : ℕ => (stairGDStep (fun _ => 1) η)^[n] w₀
    (∀ n : ℕ, staircaseLoss (fun _ => 1) (wn n) ≤ 1 / (128 * (K : ℝ) ^ 2)) ∧
    (∀ n : ℕ, staircaseLoss (fun _ => 1) (wn n) ≤ (1 - η / 10) ^ n * staircaseLoss (fun _ => 1) w₀) ∧
    (∀ n : ℕ, ∑ i : Fin K, (wn n i - 1) ^ 2 ≤ 12 * (1 - η / 10) ^ n * staircaseLoss (fun _ => 1) w₀)

theorem stairGNStep_linear_exact (K : ℕ) (η : ℝ) (δ : Fin K → ℝ) :
    (∀ i : Fin K,
      HasDerivAt (fun ε : ℝ => stairGNStep K η (fun j => 1 + ε * δ j) i) ((1 - η) * δ i) 0) ∧
    (∀ δ : Fin K → ℝ, δ - η • (stairLap1 K).mulVec ((stairHess1 K).mulVec δ) = (1 - η) • δ)

theorem d59_staircase_spectral_witness :
    (stairEigVal 1 ⟨0, by omega⟩ = 1) ∧
    (stairHess1 2 = ![![(2 : ℝ), 1], ![1, 1]]) ∧
    (8 * Real.sin (Real.pi / 10) ^ 2 < (4 / 5 : ℝ) ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        staircaseLoss (fun _ => 1) (fun i => 1 + ε * stairEigVec 2 ⟨0, by omega⟩ i) <
          staircaseLoss (fun _ => 1)
            (stairGDStep (fun _ => 1) (4 / 5) (fun i => 1 + ε * stairEigVec 2 ⟨0, by omega⟩ i))) ∧
    (28 < stairEigVal 4 ⟨0, by omega⟩ / stairEigVal 4 ⟨3, by omega⟩ ∧
      8 * Real.sin (Real.pi / 18) ^ 2 < (1 / 4 : ℝ)) ∧
    (44 < stairEigVal 10 ⟨0, by omega⟩ ∧
      170 < stairEigVal 10 ⟨0, by omega⟩ / stairEigVal 10 ⟨9, by omega⟩ ∧
      8 * Real.sin (Real.pi / 42) ^ 2 < 1 / 19)

```

### `M52` — M52 (`M-5` | `M46 × M49 × M50 × M51 × O-2`): — Complete Global Convergence & Exact `p / r = √2` Off-Manifold Collapse Dichotomy — for Factored Induction Heads Across ALL `0 < η ≤ √
*File*: `TheoryLab/NNSubRiemannian/M52FactoredGlobalSqrt2DivPi.lean` (1466 lines | 7 theorems, 0 lemmas, 0 defs)

```lean
theorem factoredDup_sqrt2_div_pi_bounded {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) :
    let uv := fun t : ℕ => (factoredUVStep p r η)^[t] (toUV st₀)
    let ds := Real.log (p / r)
    let c0 := |st₀.1 ^ 2 - st₀.2 ^ 2|
    let M1 := max (Real.sqrt (4 * ds + c0) + 1) (2 * Real.sqrt (c0 + 1))
    let B := max (max |(toUV st₀).1| |(toUV st₀).2|) ((1 + Real.sqrt 2) * M1)
    ∀ t : ℕ, max |(uv t).1| |(uv t).2| ≤ B

theorem factoredDup_balanced_mono_lt {p r η d v : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (hd0 : 0 ≤ d) (hd_lt : d < Real.log (p / r)) (hv2 : v ^ 2 ≤ 1 / 25) :
    let g := selSigmoid d - p / (p + r)
    let d' := (1 - η * g) ^ 2 * d - η * g * v ^ 2
    d ≤ d' ∧ (0 < d ∨ v ≠ 0 → d < d') ∧ d' < Real.log (p / r)

theorem factoredDup_sqrt2_div_pi_pos_c_conv {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ)
    (hc_pos : 0 < ⨅ t : ℕ, |((factoredDupGDStep p r η)^[t] st₀).1 ^ 2 -
        ((factoredDupGDStep p r η)^[t] st₀).2 ^ 2|) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let π := p / (p + r)
    let cInf := ⨅ t : ℕ, |(st t).1 ^ 2 - (st t).2 ^ 2|
    ∃ stInf : ℝ × ℝ,
      stInf.1 * stInf.2 = Real.log (p / r) ∧
      |stInf.1 ^ 2 - stInf.2 ^ 2| = cInf ∧
      Tendsto st atTop (𝓝 stInf) ∧
      Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop (𝓝 (Real.log (p / r))) ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π))

theorem factoredDup_sqrt2_div_pi_global_dichotomy {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let π := p / (p + r)
    (∃ t₀ : ℕ, (toUV (st t₀)).1 = 0) ∧
      Tendsto st atTop (𝓝 (0, 0)) ∧
      binEntropy π < dupLogitCE p r 0 ∨
    (∀ t : ℕ, (toUV (st t)).1 ≠ 0) ∧
      ∃ stInf : ℝ × ℝ,
        stInf.1 * stInf.2 = Real.log (p / r) ∧
        Tendsto st atTop (𝓝 stInf) ∧
        Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop (𝓝 (Real.log (p / r))) ∧
        Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π))

theorem factoredDup_sqrt2_div_pi_p_ge_sqrt2_global_conv {p r η : ℝ}
    (hr : 0 < r) (hrp : Real.sqrt 2 * r ≤ p)
    (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) (hu₀ : st₀.1 + st₀.2 ≠ 0) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let π := p / (p + r)
    ∃ stInf : ℝ × ℝ,
      stInf.1 * stInf.2 = Real.log (p / r) ∧
      Tendsto st atTop (𝓝 stInf) ∧
      Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop (𝓝 (Real.log (p / r))) ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π))

theorem factoredDup_sqrt2_div_pi_off_manifold_collapse_counterexample {p r : ℝ}
    (hr : 0 < r) (hrp : r < p) (hplt : p < Real.sqrt 2 * r) :
    let π := p / (p + r)
    let η := Real.sqrt 2 / π
    ∃ st₀ : ℝ × ℝ,
      st₀.1 + st₀.2 ≠ 0 ∧
      st₀.1 - st₀.2 ≠ 0 ∧
      let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
      (toUV (st 1)).1 = 0 ∧
      Tendsto st atTop (𝓝 (0, 0)) ∧
      (∀ t : ℕ, 1 ≤ t → dupLogitCE p r 0 ≤ dupLogitCE p r ((st t).1 * (st t).2)) ∧
      binEntropy π < dupLogitCE p r 0

theorem m52_sqrt2_div_pi_global_and_collapse_witness :
    (∀ st₀ : ℝ × ℝ, st₀.1 + st₀.2 ≠ 0 →
      Tendsto (fun t : ℕ => ((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).1 *
        ((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).2) atTop (𝓝 (Real.log 3)) ∧
      Tendsto (fun t : ℕ => dupLogitCE 3 1
        (((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).1 *
          ((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).2)) atTop (𝓝 (binEntropy (3 / 4)))) ∧
    (∃ st₀ : ℝ × ℝ,
      st₀.1 + st₀.2 ≠ 0 ∧ st₀.1 - st₀.2 ≠ 0 ∧
      (toUV ((factoredDupGDStep 6 5 (11 * Real.sqrt 2 / 6))^[1] st₀)).1 = 0 ∧
      Tendsto (fun t : ℕ => (factoredDupGDStep 6 5 (11 * Real.sqrt 2 / 6))^[t] st₀) atTop (𝓝 (0, 0)) ∧
      binEntropy (6 / 11) < dupLogitCE 6 5 0)

```

### `A59` — A59 (`A-4` | `A48 × A53 × A56 × A58`): — True 2D `SwiGLU` `Θ(1 / s³)` Sub-`1` EoS Ceiling & Strictly Attracting — Both-Sub-`1` Period-2 Limit Cycle (`η = 3/10`)
*File*: `TheoryLab/NNSubRiemannian/A59SwiGLUSub1EoSCycleAndCeiling.lean` (1353 lines | 3 theorems, 4 lemmas, 4 defs)

**Definitions**: `expPoly9Lo`, `expPoly9Hi`, `toU`, `fromU`

```lean
theorem condSel_hessian_eos_two_sided_bound {s : ℝ} (hs : 2 ≤ s) :
    let cStar := Real.sqrt (condSelOptU s)
    let a := condSelHessCC cStar s
    let b := condSelHessCS cStar s
    let d := condSelHessSS cStar s
    let lmax := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
    0 < d ∧
    1 - 1 / s ^ 3 < (2 / lmax) * silu s ∧
    (2 / lmax) * silu s < 1 - 1 / (5 * s ^ 3)

theorem condSel_sub1_period2_eos_attractor :
    let T := condSelGDStep (3 / 10)
    let pc : ℝ × ℝ := (524222572 / 1000000000, 3435343679 / 1000000000)
    let Bu : Set (ℝ × ℝ) := Metric.closedBall (toU pc) (1 / 200000)
    let B₀ : Set (ℝ × ℝ) := fromU '' Bu
    ∃ pStar : ℝ × ℝ,
      pStar ∈ B₀ ∧
      T^[2] pStar = pStar ∧
      (∀ q ∈ B₀, T^[2] q = q → q = pStar) ∧
      let p₁ := T pStar
      pStar.1 < 11 / 20 ∧ 11 / 20 < p₁.1 ∧ pStar.2 < p₁.2 ∧
      (3 / 10 : ℝ) * silu pStar.2 < 1 ∧ (3 / 10 : ℝ) * silu p₁.2 < 1 ∧
      1 / 1000 < condSelLoss pStar.1 pStar.2 ∧ 1 / 1000 < condSelLoss p₁.1 p₁.2 ∧
      (∀ p ∈ B₀,
        (∀ k : ℕ, dist (toU (T^[2 * k] p)) (toU pStar) ≤ (99 / 100 : ℝ) ^ k * dist (toU p) (toU pStar)) ∧
        Tendsto (fun k => T^[2 * k] p) atTop (nhds pStar) ∧
        Tendsto (fun k => T^[2 * k + 1] p) atTop (nhds p₁))

theorem a59_swiglu_sub1_vs_super1_dichotomy_witness :
    (let c2 := Real.sqrt (condSelOptU 2)
     let lm2 := (condSelHessCC c2 2 + condSelHessSS c2 2 +
       Real.sqrt ((condSelHessCC c2 2 - condSelHessSS c2 2) ^ 2 + 4 * condSelHessCS c2 2 ^ 2)) / 2
     7 / 8 < (2 / lm2) * silu 2 ∧ (2 / lm2) * silu 2 < 39 / 40) ∧
    (let c4 := Real.sqrt (condSelOptU 4)
     let lm4 := (condSelHessCC c4 4 + condSelHessSS c4 4 +
       Real.sqrt ((condSelHessCC c4 4 - condSelHessSS c4 4) ^ 2 + 4 * condSelHessCS c4 4 ^ 2)) / 2
     63 / 64 < (2 / lm4) * silu 4 ∧ (2 / lm4) * silu 4 < 319 / 320) ∧
    (∃ pStar : ℝ × ℝ,
      (condSelGDStep (3 / 10))^[2] pStar = pStar ∧
      (3 / 10 : ℝ) * silu pStar.2 < 1 ∧
      (3 / 10 : ℝ) * silu (condSelGDStep (3 / 10) pStar).2 < 1 ∧
      1 / 1000 < condSelLoss pStar.1 pStar.2) ∧
    (∃ qStar : ℝ × ℝ,
      (condSelGDStep (3 / 5))^[2] qStar = qStar ∧
      1 < (3 / 5 : ℝ) * silu qStar.2 ∧
      1 < (3 / 5 : ℝ) * silu (condSelGDStep (3 / 5) qStar).2 ∧
      1 / 100 < condSelLoss qStar.1 qStar.2)

```

### `O63` — O63 (`O-5` × `O-3` | `O46 × O62`): — Last-Iterate Linear Convergence of Kingma–Ba Bias-Corrected Stateful `AdamW`: — `(ε_a λ)`-Strong Convexity of `Ψ_{λ,ε_a}`, Box-Local `μ`-PL & S
*File*: `TheoryLab/NNSubRiemannian/O63BiasCorrectedAdamWLastIterate.lean` (1281 lines | 6 theorems, 1 lemmas, 0 defs)

```lean
theorem adamwPsiDeriv_sub_linear_mono {lam εa x y : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) (hy : |y| < 1 / lam) (hxy : x ≤ y) :
    εa * lam * (y - x) ≤ adamwPsiDeriv lam εa y - adamwPsiDeriv lam εa x

theorem adamwPsi_strongly_convex_lower {lam εa x y : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) (hy : |y| < 1 / lam) :
    adamwPsi lam εa x + adamwPsiDeriv lam εa x * (y - x) + (εa * lam / 2) * (y - x) ^ 2 ≤
      adamwPsi lam εa y

theorem adamwObj_pl_and_qg_of_strongly_convex {d : ℕ}
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {lam εa μ : ℝ} {wStar : Fin d → ℝ}
    (hμ : 0 < μ)
    (hsc : ∀ w w', (∀ i, |w i| < 1 / lam) → (∀ i, |w' i| < 1 / lam) →
      adamwObj L lam εa w + vecDot (adamwObjGrad g lam εa w) (w' - w) +
        (μ / 2) * vecNormSq (w' - w) ≤ adamwObj L lam εa w')
    (hwStar : ∀ i, |wStar i| < 1 / lam)
    (hstat : adamwObjGrad g lam εa wStar = 0) :
    (∀ w, (∀ i, |w i| < 1 / lam) → adamwObj L lam εa wStar ≤ adamwObj L lam εa w) ∧
    (∀ w, (∀ i, |w i| < 1 / lam) →
      (μ / 2) * vecNormSq (w - wStar) ≤ adamwObj L lam εa w - adamwObj L lam εa wStar) ∧
    (∀ w, (∀ i, |w i| < 1 / lam) →
      2 * μ * (adamwObj L lam εa w - adamwObj L lam εa wStar) ≤
        vecNormSq (adamwObjGrad g lam εa w))

theorem bcAdamW_last_iterate_linear_conv {d : ℕ}
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {β₁ β₂ lam εa G Lg μ ΦStar η : ℝ} {w₀ : Fin d → ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hlam : 0 < lam) (hεa : 0 < εa) (hG : 0 ≤ G) (hLg : 0 ≤ Lg) (hμ : 0 < μ)
    (hL_nn : ∀ w, (∀ i, |w i| < 1 / lam) → 0 ≤ L w)
    (hΦ_ge : ∀ w, (∀ i, |w i| < 1 / lam) → ΦStar ≤ adamwObj L lam εa w)
    (hw₀ : ∀ i, |w₀ i| < 1 / lam)
    (hη_pos : 0 < η) :
    let Ecap := adamwObj L lam εa w₀ + 1
    let R := adamwBarrierRadius lam εa Ecap
    let R' := (R + 1 / lam) / 2
    let LPhi := Lg + εa * lam / (1 - lam * R') ^ 2
    let Bpsi := εa * lam * R / (1 - lam * R)
    let Gmax := max G Bpsi
    let cpsi := εa / (Gmax + εa) ^ 2
    let cs := εa ^ 3 / (Gmax + εa) ^ 2
    let Kδ := 1 / cpsi + 1
    let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
               48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
    let α := min ((1 - β₁) / 3) (min ((1 - β₂) / 3) 1)
    let ρ := max (1 - η * μ * cpsi / 2) (1 / (1 + α))
    (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
      L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w)) →
    (∀ w, (∀ i, |w i| ≤ R') → ∀ i, |g w i| ≤ G) →
    (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
      vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w)) →
    (∀ w, (∀ i, |w i| < R) →
      2 * μ * (adamwObj L lam εa w - ΦStar) ≤ vecNormSq (adamwObjGrad g lam εa w)) →
    η * (1 + G / εa) ≤ R' - R →
    η * LPhi ≤ min 1 (cs / 4) →
    4 * Cq * η ^ 2 ≤ min (cs / 4) Kδ →
    η * μ * cpsi ≤ 2 →
    let tr := bcAdamWTraj β₁ β₂ η lam εa g w₀
    let Am := 6 * η * Kδ / (εa ^ 2 * (1 - β₁))
    let Av := 6 * η * Kδ / (εa ^ 4 * (1 - β₂))
    0 < ρ ∧ ρ < 1 ∧
    (∀ t i, |(tr t).w i| < R) ∧
    (∀ t, adamwObj L lam εa (tr t).w - ΦStar ≤ ρ ^ t * (adamwObj L lam εa w₀ - ΦStar)) ∧
    (∀ t, vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w) ≤
      (1 / ((1 + α) * Am)) * ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar)) ∧
    (∀ t, vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w)) ≤
      (1 / ((1 + α) * Av)) * ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar)) ∧
    Tendsto (fun t => adamwObj L lam εa (tr t).w) atTop (𝓝 ΦStar)

theorem bcAdamW_non_pl_saddle_counterexample {β₁ β₂ η : ℝ} :
    let L : (Fin 1 → ℝ) → ℝ := fun w => 1 + Real.cos (w 0)
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => -Real.sin (w 0)
    let tr := bcAdamWTraj β₁ β₂ η (1 / 10) 1 g 0
    (∀ w, 0 ≤ L w) ∧
    (∀ t, (tr t).w = 0 ∧ adamwObj L (1 / 10) 1 (tr t).w = 2) ∧
    adamwObj L (1 / 10) 1 (fun _ => (2 : ℝ)) < 3 / 2

theorem o63_last_iterate_linear_witness :
    (let L : (Fin 2 → ℝ) → ℝ := fun w =>
        (1 / 2 : ℝ) * ((2 * w 0 + w 1 - 3) ^ 2 + (w 0 + w 1 - 1) ^ 2)
      let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w =>
        ![5 * w 0 + 3 * w 1 - 7, 3 * w 0 + 2 * w 1 - 4]
      ∃ (wStar : Fin 2 → ℝ) (η ρ : ℝ),
        (∀ i, |wStar i| < 2) ∧ adamwObjGrad g (1 / 2) 1 wStar = 0 ∧
        0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
        let tr := bcAdamWTraj (1 / 2) (3 / 4) η (1 / 2) 1 g 0
        (∀ t i, |(tr t).w i| < 2) ∧
        (∀ t, vecNormSq ((tr t).w - wStar) ≤
          4 * ρ ^ t * (adamwObj L (1 / 2) 1 0 - adamwObj L (1 / 2) 1 wStar)) ∧
        Tendsto (fun t => (tr t).w) atTop (𝓝 wStar)) ∧
    (let L : (Fin 1 → ℝ) → ℝ := fun w => 1 + (1 / 2 : ℝ) * w 0 ^ 2 + (1 / 2 : ℝ) * Real.sin (2 * w 0)
      let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => w 0 + Real.cos (2 * w 0)
      (deriv (fun z => z + Real.cos (2 * z)) (Real.pi / 4) = -1) ∧
      ∃ (wStar : Fin 1 → ℝ) (η ρ : ℝ),
        (∀ i, |wStar i| < 1) ∧ adamwObjGrad g 1 2 wStar = 0 ∧
        0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
        let tr := bcAdamWTraj (1 / 2) (3 / 4) η 1 2 g 0
        (∀ t, vecNormSq ((tr t).w - wStar) ≤
          2 * ρ ^ t * (adamwObj L 1 2 0 - adamwObj L 1 2 wStar)) ∧
        Tendsto (fun t => (tr t).w) atTop (𝓝 wStar)) ∧
    (∀ t, (bcAdamWTraj (1 / 2) (3 / 4) (1 / 10) (1 / 10) 1
        (fun w (_ : Fin 1) => -Real.sin (w 0)) 0 t).w = 0 ∧
      adamwObj (fun w : Fin 1 → ℝ => 1 + Real.cos (w 0)) (1 / 10) 1 (fun _ => (2 : ℝ)) < 3 / 2)

```

### `D58` — D58 (`D-1` | `D38 × D40 × D41 × D50 × D52 × D56 × D57`): — Unconditional All-`K`, All-`α > 0`, All-`w₀ ≥ 0` Discrete Fixed-Step Gradient Descent: — Euler–Grönwall Shadowing, `D41` 
*File*: `TheoryLab/NNSubRiemannian/D58StaircaseAllKDiscreteGlobal.lean` (1311 lines | 11 theorems, 9 lemmas, 3 defs)

**Definitions**: `stairGDStep`, `minAlpha`, `maxTargetW`

```lean
theorem hasDerivAt_staircaseLoss_line {K : ℕ} (α w d : Fin K → ℝ) (s : ℝ) :
    HasDerivAt (fun τ => staircaseLoss α (w + τ • d))
      (-(∑ i : Fin K, stairNegGrad α (w + s • d) i * d i)) s

theorem staircaseLoss_gd_descent {K : ℕ} {α w : Fin K → ℝ} {R η : ℝ}
    (hR : 1 ≤ R) (hη : 0 ≤ η)
    (hw : w ∈ closedBall (0 : Fin K → ℝ) R)
    (hstep : stairGDStep α η w ∈ closedBall (0 : Fin K → ℝ) R)
    (hηL : η * (K : ℝ) * stairFieldALip α R ≤ 1) :
    staircaseLoss α (stairGDStep α η w) ≤
      staircaseLoss α w - (η / 2) * ∑ i : Fin K, stairNegGrad α w i ^ 2

theorem staircase_sublevel_bounds {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ i : Fin K, 0 < α i)
    (hL : staircaseLoss α w ≤ minAlpha α ^ 2 / 8) :
    (∀ i : Fin K, α i / 2 ≤ prefixProdW w i.val ∧ prefixProdW w i.val ≤ (3 / 2) * α i) ∧
    (∀ i : Fin K, targetW α i / 3 ≤ w i ∧ w i ≤ 3 * targetW α i)

theorem staircase_arb_alpha_balance_pl {K : ℕ} {α w : Fin K → ℝ} {c B : ℝ}
    (hc : 0 < c) (hB : 0 < B)
    (hp : ∀ i : Fin K, c ≤ prefixProdW w i.val)
    (hw : ∀ i : Fin K, |w i| ≤ B) :
    (c ^ 2 / (2 * B ^ 2)) * staircaseLoss α w ≤ ∑ i : Fin K, stairNegGrad α w i ^ 2

theorem staircase_sublevel_gd_geometric {K : ℕ} {α w₀ : Fin K → ℝ} {η : ℝ}
    (hα : ∀ i : Fin K, 0 < α i)
    (hL₀ : staircaseLoss α w₀ ≤ minAlpha α ^ 2 / 8)
    (hη0 : 0 < η) :
    let c := minAlpha α / 2
    let B := max 1 (3 * maxTargetW α)
    let R := B + max 1 (maxTargetW α)
    let μ := c ^ 2 / (2 * B ^ 2)
    η * stairFieldABound α R ≤ max 1 (maxTargetW α) →
    η * (K : ℝ) * stairFieldALip α R ≤ 1 →
    η * μ < 2 →
    let wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
    (∀ n : ℕ, ∀ i : Fin K, targetW α i / 3 ≤ wn n i ∧ wn n i ≤ 3 * targetW α i) ∧
    (∀ n : ℕ, staircaseLoss α (wn n) ≤ (1 - η * μ / 2) ^ n * staircaseLoss α w₀) ∧
    Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) ∧
    (∀ i : Fin K, Tendsto (fun n => wn n i) atTop (𝓝 (targetW α i)))

theorem staircase_euler_shadowing {K : ℕ} {α : Fin K → ℝ} {wGF : ℝ → Fin K → ℝ}
    {B T η : ℝ} (hB : 1 ≤ B) (hT : 0 ≤ T) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hfd : ∀ t ≥ 0, HasDerivWithinAt wGF (stairNegGrad α (wGF t)) (Ici 0) t)
    (hbd : ∀ t ≥ 0, wGF t ∈ closedBall (0 : Fin K → ℝ) B) :
    let R := B + 1
    let M := stairFieldABound α R
    let L := stairFieldALip α R
    (Real.exp (L * (T + 1)) - 1) * M * η ≤ 1 →
    let N := Nat.ceil (T / η)
    ∀ n ≤ N,
      (stairGDStep α η)^[n] (wGF 0) ∈ closedBall (0 : Fin K → ℝ) R ∧
      ‖(stairGDStep α η)^[n] (wGF 0) - wGF ((n : ℝ) * η)‖ ≤
        (Real.exp (L * ((n : ℝ) * η)) - 1) * M * η

theorem staircase_all_K_arb_alpha_gd_global_conv {K : ℕ}
    {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i)
    {w₀ : Fin K → ℝ} (hw₀ : ∀ i : Fin K, 0 ≤ w₀ i) :
    let c := minAlpha α / 2
    let Bsub := max 1 (3 * maxTargetW α)
    let μ := c ^ 2 / (2 * Bsub ^ 2)
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
      (∀ n : ℕ, ∀ i : Fin K, 0 ≤ wn n i) ∧
      (∃ N₁ : ℕ,
        (∀ n ≥ N₁, ∀ i : Fin K, targetW α i / 3 ≤ wn n i ∧ wn n i ≤ 3 * targetW α i) ∧
        (∀ n ≥ N₁, staircaseLoss α (wn n) ≤
          (1 - η * μ / 2) ^ (n - N₁) * staircaseLoss α (wn N₁))) ∧
      Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun n => wn n i) atTop (𝓝 (targetW α i)))

theorem staircase_unit_gd_K_indep_rate {K : ℕ}
    {w₀ : Fin K → ℝ} (hw₀ : ∀ i : Fin K, 0 ≤ w₀ i) :
    let α : Fin K → ℝ := fun _ => 1
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
      (∀ n : ℕ, ∀ i : Fin K, 0 ≤ wn n i) ∧
      (∃ N₁ : ℕ, ∀ n ≥ N₁, staircaseLoss α (wn n) ≤
        (1 - η / 144) ^ (n - N₁) * staircaseLoss α (wn N₁)) ∧
      Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun n => wn n i) atTop (𝓝 1))

theorem staircase_k1_gd_period2_and_blowup_counterexample :
    let α : Fin 1 → ℝ := fun _ => 1
    let w₀ : Fin 1 → ℝ := fun _ => 0
    (∀ n : ℕ, (stairGDStep α 2)^[n] w₀ 0 = (if Even n then 0 else 2) ∧
      staircaseLoss α ((stairGDStep α 2)^[n] w₀) = 1 / 2) ∧
    (∀ n : ℕ, (stairGDStep α 3)^[n] w₀ 0 = 1 - (-2 : ℝ) ^ n) ∧
    Tendsto (fun n : ℕ => staircaseLoss α ((stairGDStep α 3)^[n] w₀)) atTop atTop

theorem staircase_k2_neg_saddle_gd_counterexample (η : ℝ) :
    let α : Fin 2 → ℝ := fun _ => 1
    let w₀ : Fin 2 → ℝ := ![0, -1]
    (∀ n : ℕ, (stairGDStep α η)^[n] w₀ = w₀) ∧
    (∀ n : ℕ, staircaseLoss α ((stairGDStep α η)^[n] w₀) = 1)

theorem d58_all_k_discrete_gd_witness :
    (∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let wn := fun n : ℕ => (stairGDStep (fun _ : Fin 4 => (1 : ℝ)) η)^[n] 0
      (∀ n : ℕ, ∀ i : Fin 4, 0 ≤ wn n i) ∧
      (∃ N₁ : ℕ, ∀ n ≥ N₁, staircaseLoss (fun _ : Fin 4 => (1 : ℝ)) (wn n) ≤
        (1 - η / 144) ^ (n - N₁) * staircaseLoss (fun _ : Fin 4 => (1 : ℝ)) (wn N₁)) ∧
      Tendsto (fun n => staircaseLoss (fun _ : Fin 4 => (1 : ℝ)) (wn n)) atTop (𝓝 0) ∧
      (∀ i : Fin 4, Tendsto (fun n => wn n i) atTop (𝓝 1))) ∧
    (∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let α : Fin 5 → ℝ := ![2, 1, 3, 3 / 2, 1]
      let w₀ : Fin 5 → ℝ := ![0, 4, 0, 2, 0]
      let wn := fun n : ℕ => (stairGDStep α η)^[n] w₀
      (∀ n : ℕ, ∀ i : Fin 5, 0 ≤ wn n i) ∧
      Tendsto (fun n => staircaseLoss α (wn n)) atTop (𝓝 0) ∧
      (∀ i : Fin 5, Tendsto (fun n => wn n i) atTop (𝓝 ((![2, 1 / 2, 3, 1 / 2, 2 / 3] : Fin 5 → ℝ) i)))) ∧
    (∀ n : ℕ, staircaseLoss (fun _ : Fin 1 => (1 : ℝ))
      ((stairGDStep (fun _ : Fin 1 => (1 : ℝ)) 2)^[n] 0) = 1 / 2) ∧
    Tendsto (fun n : ℕ => staircaseLoss (fun _ : Fin 1 => (1 : ℝ))
      ((stairGDStep (fun _ : Fin 1 => (1 : ℝ)) 3)^[n] 0)) atTop atTop ∧
    (∀ η : ℝ, ∀ n : ℕ, staircaseLoss (fun _ : Fin 2 => (1 : ℝ))
      ((stairGDStep (fun _ : Fin 2 => (1 : ℝ)) η)^[n] ![0, -1]) = 1)

```

### `M51` — M51 (`M-5` | `M46 × M49 × M50 × O-2`): — Sharp `η = √2 / π` Imbalance-Decay Boundary, General Period-`(k+1)` `(-)(+)^k` Blowup Family, — Anti-Balanced `2 / π` Sharp Dichotomy, and 
*File*: `TheoryLab/NNSubRiemannian/M51FactoredSharpBlowupAndTrichotomy.lean` (1251 lines | 6 theorems, 0 lemmas, 0 defs)

```lean
theorem factoredDup_sqrt2_div_pi_imbalance_decay {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let c := fun t : ℕ => (st t).1 ^ 2 - (st t).2 ^ 2
    (∀ t : ℕ, |c (t + 1)| ≤ |c t|) ∧
    (∀ t : ℕ, |c t| ≤ |c 0|) ∧
    (∀ t : ℕ, c t ≠ 0 → (st t).1 * (st t).2 ≠ Real.log (p / r) → |c (t + 1)| < |c t|)

theorem factoredDup_anti_balanced_dichotomy {p r η : ℝ} (hr : 0 < r) (hrp : r < p) :
    let π := p / (p + r)
    (0 < η → η ≤ 2 / π → ∀ α₀ : ℝ,
      Tendsto (fun t : ℕ => (factoredDupGDStep p r η)^[t] (α₀, -α₀)) atTop (𝓝 (0, 0))) ∧
    (2 / π < η → ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ α₀ : ℝ, A₀ ≤ |α₀| →
      let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] (α₀, -α₀)
      (∀ t : ℕ, A₀ * (η * π / 2) ^ t ≤ |(st t).1|) ∧
      Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop atBot ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop atTop)

theorem factoredDup_period_kp1_balance_algebra {k : ℕ} {x y : ℝ}
    (hx : 1 < x) (hy0 : 0 < y) (hy1 : y < 1)
    (hbal : (x + 1) / (x - 1) = ((1 + y) / (1 - y)) ^ k) :
    let η := x + y
    let π := x / (x + y)
    let μ := (1 + x) * (1 - y) ^ k
    1 / 2 < π ∧ π < 1 ∧
    η * π = x ∧ η * (1 - π) = y ∧
    (x - 1) * (1 + y) ^ k = μ ∧
    μ ^ 2 = (x ^ 2 - 1) * (1 - y ^ 2) ^ k

theorem factoredDup_asymp_sqrt2_div_pi_blowup_exists {x : ℝ} (hx : Real.sqrt 2 < x) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      let c := Real.log ((x + 1) / (x - 1))
      let y := Real.tanh (c / (2 * k))
      let η := x + y
      let π := x / (x + y)
      0 < y ∧ y < 1 ∧
      (x + 1) / (x - 1) = ((1 + y) / (1 - y)) ^ k ∧
      1 < (1 + x) * (1 - y) ^ k ∧
      Real.sqrt 2 / π < η ∧
      (x < 2 → η < 2 / π ∧ 2 / π < 1 / Real.sqrt (π * (1 - π)))

theorem factoredDup_period_kp1_blowup {k : ℕ} (hk : 1 ≤ k) {p r η ra rb : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη : 0 < η)
    (hx_gt1 : 1 < η * (p / (p + r))) (hy_lt1 : η * (1 - p / (p + r)) < 1)
    (hbal : (1 + η * (p / (p + r))) * (1 - η * (1 - p / (p + r))) ^ k =
      (η * (p / (p + r)) - 1) * (1 + η * (1 - p / (p + r))) ^ k)
    (hμ_gt1 : 1 < (1 + η * (p / (p + r))) * (1 - η * (1 - p / (p + r))) ^ k)
    (hra : (1 - η * (1 - p / (p + r))) / (1 + η * (1 - p / (p + r))) < ra)
    (hrab : ra ≤ rb) (hrb : rb < 1) :
    let π := p / (p + r)
    let μ := (1 + η * π) * (1 - η * (1 - π)) ^ k
    let μlo := (1 + μ) / 2
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ u₀ v₀ : ℝ, U₀ ≤ |u₀| → ra * |v₀| ≤ |u₀| → |u₀| ≤ rb * |v₀| →
      let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] (fromUV (u₀, v₀))
      let uv := fun t : ℕ => (factoredUVStep p r η)^[t] (u₀, v₀)
      (∀ t : ℕ, U₀ * μlo ^ t ≤ |(uv ((k + 1) * t)).1|) ∧
      (∀ t : ℕ, ra * |(uv ((k + 1) * t)).2| ≤ |(uv ((k + 1) * t)).1| ∧
        |(uv ((k + 1) * t)).1| ≤ ((rb + 1) / 2) * |(uv ((k + 1) * t)).2|) ∧
      Tendsto (fun t : ℕ => |(st ((k + 1) * t)).1 ^ 2 - (st ((k + 1) * t)).2 ^ 2|) atTop atTop ∧
      Tendsto (fun t : ℕ => (st ((k + 1) * t)).1 * (st ((k + 1) * t)).2) atTop atBot ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st ((k + 1) * t)).1 * (st ((k + 1) * t)).2)) atTop atTop

theorem m51_sub_etastar_trichotomy_witness :
    let π := (5 : ℝ) / (5 + 1)
    let η := (2 : ℝ)
    let ηs := 1 / Real.sqrt (π * (1 - π))
    let ηc0 := 1 / (Real.log (5 / 1) * (π * (1 - π)))
    1 / π < Real.sqrt 2 / π ∧
    Real.sqrt 2 / π < η ∧
    η < 2 / π ∧
    2 / π < ηs ∧
    ηs < ηc0 ∧
    (Tendsto (fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)) atTop
      (𝓝 (Real.sqrt (Real.log 5), Real.sqrt (Real.log 5))) ∧
     Tendsto (fun t : ℕ => dupLogitCE 5 1
      (((factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)).1 *
       ((factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)).2)) atTop (𝓝 (binEntropy π))) ∧
    Tendsto (fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (10, -10)) atTop (𝓝 (0, 0)) ∧
    (∃ U₀ : ℝ, 0 < U₀ ∧ ∀ u₀ v₀ : ℝ, U₀ ≤ |u₀| → (3 / 5 : ℝ) * |v₀| ≤ |u₀| → |u₀| ≤ (4 / 5 : ℝ) * |v₀| →
      let st := fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (fromUV (u₀, v₀))
      let uv := fun t : ℕ => (factoredUVStep 5 1 η)^[t] (u₀, v₀)
      (∀ t : ℕ, U₀ * (59 / 54 : ℝ) ^ t ≤ |(uv (3 * t)).1|) ∧
      Tendsto (fun t : ℕ => |(st (3 * t)).1 ^ 2 - (st (3 * t)).2 ^ 2|) atTop atTop ∧
      Tendsto (fun t : ℕ => (st (3 * t)).1 * (st (3 * t)).2) atTop atBot ∧
      Tendsto (fun t : ℕ => dupLogitCE 5 1 ((st (3 * t)).1 * (st (3 * t)).2)) atTop atTop)

```
