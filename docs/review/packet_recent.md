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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `59ebf0f`, committed `2027-01-02 03:37:48 +0000`)
- **Generated**: `2027-01-02 03:43 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 365 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `365` Lean files (`392,833` lines), **`2692`** public `theorem` declarations, **`1976`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=58 (Architecture) | `O`=66 (Optimizers) | `D`=60 (Dynamics & Generalization) | `M`=55 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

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

### `A58` — A58 (`A-4` | `A48 × A49 × A53 × A56 × A57`): — End-to-End Unconditional Coupled 2D `SwiGLU` Phase-0 (`s₀ = 0`) → Ridge-Tube Capture → — `1 - 1 / s_T³ < η * silu s_T` Near-EoS Sharp
*File*: `TheoryLab/NNSubRiemannian/A58SwiGLUPhase0ToEoS.lean` (2924 lines | 7 theorems, 12 lemmas, 2 defs)

**Definitions**: `condSelRStar`, `condSelCLin`

```lean
theorem condSel_phase0_reaches_two_thirds {η c₀ : ℝ}
    (hη : 0 < η) (hη_hi : η ≤ 1 / 8) (hc₀ : 0 < c₀) (hc₀_hi : c₀ ≤ 1 / 2) :
    ∃ T : ℕ,
      let pT := (condSelGDStep η)^[T] (c₀, 0)
      2 / 3 ≤ pT.2 ∧ pT.2 ≤ 23 / 30 ∧ c₀ ≤ pT.1 ∧
      pT.1 ^ 2 * condSelAlpha pT.2 ≤ 1 + condSelTubeRadius pT.2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, 0)
        c₀ ≤ pt.1 ∧ 0 ≤ pt.2 ∧ pt.2 < 2 / 3 ∧
        pt.1 ^ 2 * condSelAlpha pt.2 < 1 ∧
        condSelGradS pt.1 pt.2 < 0)

theorem condSel_phase1_enters_s4_tube {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hη_hi : η ≤ 1 / 8) (hc₀ : 0 < c₀) (hs₀ : 2 / 3 ≤ s₀) (hs₀_one : s₀ ≤ 1)
    (hy₀ : c₀ ^ 2 * condSelAlpha s₀ ≤ 1 + condSelTubeRadius s₀) :
    ∃ T : ℕ,
      let pT := (condSelGDStep η)^[T] (c₀, s₀)
      0 < pT.1 ∧ 4 ≤ pT.2 ∧
      1 ≤ pT.1 ^ 2 * condSelAlpha pT.2 ∧
      pT.1 ^ 2 * condSelAlpha pT.2 ≤ 1 + condSelTubeRadius pT.2 ∧
      |pT.1 ^ 2 * condSelAlpha pT.2 - 1| ≤ condSelTubeRadius pT.2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, s₀)
        0 < pt.1 ∧ 2 / 3 ≤ pt.2 ∧ pt.2 < 4 ∧
        pt.1 ^ 2 * condSelAlpha pt.2 ≤ 1 + condSelTubeRadius pt.2 ∧
        condSelGradS pt.1 pt.2 < 0)

theorem condSelRStar_tube_step {η c s : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hs : 4 ≤ s) (hz_hi : η * silu s ≤ 1 - 1 / s ^ 3)
    (htube : |c ^ 2 * condSelAlpha s - 1 - condSelRStar s| ≤ condSelTubeRadius s) :
    let p₁ := condSelGDStep η (c, s)
    let q := 1 / (1 + Real.exp (2 * s))
    0 < p₁.1 ∧
    s < p₁.2 ∧
    condSelGradS c s ≤ -q / 8 ∧
    η * q / 8 ≤ p₁.2 - s ∧
    p₁.2 - s ≤ (3 / 4 : ℝ) * η * q ∧
    |p₁.1 ^ 2 * condSelAlpha p₁.2 - 1 - condSelRStar p₁.2| ≤ condSelTubeRadius p₁.2

theorem condSelRStar_tube_invariant {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hc₀ : 0 < c₀) (hs₀ : 4 ≤ s₀)
    (htube₀ : |c₀ ^ 2 * condSelAlpha s₀ - 1 - condSelRStar s₀| ≤ condSelTubeRadius s₀) :
    ∀ t : ℕ,
      (∀ j < t,
        let pj := (condSelGDStep η)^[j] (c₀, s₀)
        η * silu pj.2 ≤ 1 - 1 / pj.2 ^ 3) →
      let pt := (condSelGDStep η)^[t] (c₀, s₀)
      0 < pt.1 ∧ s₀ ≤ pt.2 ∧
      |pt.1 ^ 2 * condSelAlpha pt.2 - 1 - condSelRStar pt.2| ≤ condSelTubeRadius pt.2

theorem condSel_uncond_crosses_one_sub_inv_cube {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hc₀ : 0 < c₀) (hs₀ : 4 ≤ s₀)
    (htube₀ : |c₀ ^ 2 * condSelAlpha s₀ - 1 - condSelRStar s₀| ≤ condSelTubeRadius s₀) :
    let sHi := max s₀ (50 / (49 * η))
    let TMax := Nat.ceil ((sHi - s₀) * 8 * (1 + Real.exp (2 * sHi)) / η) + 1
    ∃ T ≤ TMax,
      let pT := (condSelGDStep η)^[T] (c₀, s₀)
      1 - 1 / pT.2 ^ 3 < η * silu pT.2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, s₀)
        0 < pt.1 ∧ s₀ ≤ pt.2 ∧
        |pt.1 ^ 2 * condSelAlpha pt.2 - 1 - condSelRStar pt.2| ≤ condSelTubeRadius pt.2 ∧
        condSelGradS pt.1 pt.2 ≤ -1 / (8 * (1 + Real.exp (2 * pt.2))))

theorem condSel_phase0_to_near_eos_main {η c₀ : ℝ}
    (hη : 0 < η) (hη_hi : η ≤ 1 / 8) (hc₀ : 0 < c₀) (hc₀_hi : c₀ ≤ 1 / 2) :
    ∃ T_e T₁ T : ℕ,
      T_e ≤ T₁ ∧ T₁ ≤ T ∧
      let pE := (condSelGDStep η)^[T_e] (c₀, 0)
      let p1 := (condSelGDStep η)^[T₁] (c₀, 0)
      let pT := (condSelGDStep η)^[T] (c₀, 0)
      4 ≤ pE.2 ∧
      |pE.1 ^ 2 * condSelAlpha pE.2 - 1| ≤ condSelTubeRadius pE.2 ∧
      (3 / 4 : ℝ) < η * silu p1.2 ∧
      1 - 1 / pT.2 ^ 3 < η * silu pT.2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, 0)
        0 < pt.1 ∧ condSelGradS pt.1 pt.2 < 0)

theorem a58_swiglu_phase0_to_eos_witness :
    (∀ η : ℝ, 0 < η → η ≤ 1 / 8 →
      ∃ T_e T : ℕ, T_e ≤ T ∧
        4 ≤ ((condSelGDStep η)^[T_e] (1 / 2, 0)).2 ∧
        |((condSelGDStep η)^[T_e] (1 / 2, 0)).1 ^ 2 *
            condSelAlpha ((condSelGDStep η)^[T_e] (1 / 2, 0)).2 - 1| ≤
          condSelTubeRadius ((condSelGDStep η)^[T_e] (1 / 2, 0)).2 ∧
        (63 / 64 : ℝ) < η * silu ((condSelGDStep η)^[T] (1 / 2, 0)).2 ∧
        (∀ t < T, condSelGradS ((condSelGDStep η)^[t] (1 / 2, 0)).1
            ((condSelGDStep η)^[t] (1 / 2, 0)).2 < 0)) ∧
    (∃ T : ℕ,
      (63 / 64 : ℝ) < (1 / 8 : ℝ) * silu ((condSelGDStep (1 / 8))^[T] (1 / 100, 0)).2 ∧
      (∀ t < T, condSelGradS ((condSelGDStep (1 / 8))^[t] (1 / 100, 0)).1
          ((condSelGDStep (1 / 8))^[t] (1 / 100, 0)).2 < 0))

```

### `O62` — O62 (`O-5` × `O-3` | `O46 × O60`): — Kingma–Ba Bias-Corrected Stateful `AdamW`: Zero-Init-Bias Global Convergence on `RMSNorm_ε`, — `β₁ = β₂` Dimension-Free `(-1/λ, 1/λ)` Invarianc
*File*: `TheoryLab/NNSubRiemannian/O62BiasCorrectedAdamW.lean` (1015 lines | 8 theorems, 7 lemmas, 6 defs)

**Definitions**: `bcGamma`, `bcAdamWStepAt`, `bcAdamWExecDirAt`, `bcAdamWTraj`, `bcMHat`, `bcVHat`

```lean
theorem bcAdamW_zero_initial_bias {d : ℕ} {β₁ β₂ η lam εa : ℝ}
    (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1)
    (g : (Fin d → ℝ) → Fin d → ℝ) (w₀ : Fin d → ℝ) :
    let tr := bcAdamWTraj β₁ β₂ η lam εa g w₀
    bcMHat β₁ tr 1 = g w₀ ∧ bcVHat β₂ tr 1 = vecSq (g w₀)

theorem bcAdamW_mHat_vHat_recurrence {d : ℕ} {β₁ β₂ η lam εa : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (g : (Fin d → ℝ) → Fin d → ℝ) (w₀ : Fin d → ℝ) (t : ℕ) (i : Fin d) :
    let tr := bcAdamWTraj β₁ β₂ η lam εa g w₀
    bcMHat β₁ tr (t + 1) i =
      bcGamma β₁ t * bcMHat β₁ tr t i + (1 - bcGamma β₁ t) * g (tr t).w i ∧
    bcVHat β₂ tr (t + 1) i =
      bcGamma β₂ t * bcVHat β₂ tr t i + (1 - bcGamma β₂ t) * (g (tr t).w i) ^ 2

theorem bcAdamW_nonlinear_global_convergence {d : ℕ}
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {β₁ β₂ lam εa G Lg η : ℝ} {w₀ : Fin d → ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hlam : 0 < lam) (hεa : 0 < εa) (hG : 0 ≤ G) (hLg : 0 ≤ Lg)
    (hL_nn : ∀ w, 0 ≤ L w)
    (hL_smooth : ∀ w w', L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w))
    (hg_bound : ∀ w i, |g w i| ≤ G)
    (hg_lip : ∀ w w', vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w))
    (hw₀ : ∀ i, |w₀ i| < 1 / lam)
    (hη_pos : 0 < η)
    (hη_step :
      let Ecap := adamwObj L lam εa w₀ + 1
      let R := adamwBarrierRadius lam εa Ecap
      let R' := (R + 1 / lam) / 2
      η * (1 + G / εa) ≤ R' - R)
    (hη_smooth :
      let Ecap := adamwObj L lam εa w₀ + 1
      let R := adamwBarrierRadius lam εa Ecap
      let R' := (R + 1 / lam) / 2
      let LPhi := Lg + εa * lam / (1 - lam * R') ^ 2
      let Bpsi := εa * lam * R / (1 - lam * R)
      let Gmax := max G Bpsi
      let cs := εa ^ 3 / (Gmax + εa) ^ 2
      η * LPhi ≤ min 1 (cs / 4))
    (hη_ema :
      let Ecap := adamwObj L lam εa w₀ + 1
      let R := adamwBarrierRadius lam εa Ecap
      let Bpsi := εa * lam * R / (1 - lam * R)
      let Gmax := max G Bpsi
      let cpsi := εa / (Gmax + εa) ^ 2
      let cs := εa ^ 3 / (Gmax + εa) ^ 2
      let Kδ := 1 / cpsi + 1
      let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
                 48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
      2 * Cq * η ^ 2 ≤ min (cs / 4) Kδ) :
    let Ecap := adamwObj L lam εa w₀ + 1
    let R := adamwBarrierRadius lam εa Ecap
    let Bpsi := εa * lam * R / (1 - lam * R)
    let Gmax := max G Bpsi
    let cpsi := εa / (Gmax + εa) ^ 2
    let Kδ := 1 / cpsi + 1
    let tr := bcAdamWTraj β₁ β₂ η lam εa g w₀
    (∀ t i, |((tr t).w) i| < R) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (adamwObjGrad g lam εa (tr t).w) ≤
      4 * Ecap / (η * cpsi)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)) ≤
      4 * Ecap / (η * cpsi * εa ^ 2)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w) ≤
      εa ^ 2 * Ecap / (2 * η * Kδ)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w)) ≤
      εa ^ 4 * Ecap / (2 * η * Kδ)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (bcAdamWExecDirAt β₁ β₂ lam εa t (tr t) (g (tr t).w)) ≤
      (8 / (η * cpsi * εa ^ 2) + 4 / (η * Kδ)) * Ecap)

theorem bcAdamW_equal_beta_unit_step {d : ℕ} {β η lam εa : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hεa : 0 < εa)
    (g : (Fin d → ℝ) → Fin d → ℝ) (w₀ : Fin d → ℝ) :
    let tr := bcAdamWTraj β β η lam εa g w₀
    ∀ t i, (bcMHat β tr t i) ^ 2 ≤ bcVHat β tr t i ∧
      |bcMHat β tr t i| ≤ Real.sqrt (bcVHat β tr t i) ∧
      |bcMHat β tr t i / (Real.sqrt (bcVHat β tr t i) + εa)| < 1

theorem bcAdamW_equal_beta_box_invariant {d : ℕ} {β η lam εa : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hεa : 0 < εa)
    (hη_pos : 0 < η) (hη_lam : η * lam ≤ 1)
    (g : (Fin d → ℝ) → Fin d → ℝ) {w₀ : Fin d → ℝ} (hw₀ : ∀ i, |w₀ i| < 1 / lam) :
    ∀ t i, |((bcAdamWTraj β β η lam εa g w₀ t).w) i| < 1 / lam

theorem bcAdamW_unequal_beta_spike_and_escape_counterexample :
    let β₁ : ℝ := 1 / 10
    let β₂ : ℝ := 99 / 100
    let εa : ℝ := 1 / 100
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => if (1 / 4 : ℝ) ≤ w 0 then 0 else -1
    let w₀ : Fin 1 → ℝ := fun _ => 1 / 2
    let tr := bcAdamWTraj β₁ β₂ 1 1 εa g w₀
    (∀ i : Fin 1, |w₀ i| < 1 / (1 : ℝ)) ∧
    (1 : ℝ) * 1 ≤ 1 ∧
    (5 / 4 : ℝ) < |bcMHat β₁ tr 2 0| / Real.sqrt (bcVHat β₂ tr 2 0) ∧
    (6 / 5 : ℝ) < |bcMHat β₁ tr 2 0 / (Real.sqrt (bcVHat β₂ tr 2 0) + εa)| ∧
    1 / (1 : ℝ) < (tr 2).w 0

theorem bcAdamW_rmsnormEps_exact_global_conv {d : ℕ} {εn εa lam β₁ β₂ η : ℝ}
    {yStar w₀ : Fin d → ℝ}
    (hd : 0 < d) (hεn : 0 < εn) (hεa : 0 < εa) (hlam : 0 < lam)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hw₀ : ∀ i, |w₀ i| < 1 / lam)
    (hη_pos : 0 < η)
    (hη_step :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa w₀ + 1
      let R := adamwBarrierRadius lam εa Ecap
      let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
      η * (1 + G / εa) ≤ (R + 1 / lam) / 2 - R)
    (hη_smooth :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa w₀ + 1
      let R := adamwBarrierRadius lam εa Ecap
      let R' := (R + 1 / lam) / 2
      let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
      let Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (d : ℝ)) / εn
      let Gmax := max G (εa * lam * R / (1 - lam * R))
      η * (Lg + εa * lam / (1 - lam * R') ^ 2) ≤ min 1 ((εa ^ 3 / (Gmax + εa) ^ 2) / 4))
    (hη_ema :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa w₀ + 1
      let R := adamwBarrierRadius lam εa Ecap
      let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
      let Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (d : ℝ)) / εn
      let Gmax := max G (εa * lam * R / (1 - lam * R))
      let cpsi := εa / (Gmax + εa) ^ 2
      let cs := εa ^ 3 / (Gmax + εa) ^ 2
      let Kδ := 1 / cpsi + 1
      let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
                 48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
      2 * Cq * η ^ 2 ≤ min (cs / 4) Kδ) :
    let Ecap := adamwObj (rmsLoss εn yStar) lam εa w₀ + 1
    let R := adamwBarrierRadius lam εa Ecap
    let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
    let Gmax := max G (εa * lam * R / (1 - lam * R))
    let cpsi := εa / (Gmax + εa) ^ 2
    let tr := bcAdamWTraj β₁ β₂ η lam εa (rmsGrad εn yStar) w₀
    (∀ t i, |((tr t).w) i| < R) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (rmsGrad εn yStar (tr t).w i)) ≤
      4 * Ecap / (η * cpsi * εa ^ 2)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (bcAdamWExecDirAt β₁ β₂ lam εa t (tr t) (rmsGrad εn yStar (tr t).w)) ≤
      (8 / (η * cpsi * εa ^ 2) + 4 / (η * (1 / cpsi + 1))) * Ecap)

theorem o62_bc_adamw_witness :
    let yStar : Fin 2 → ℝ := ![2, 1]
    (∃ η : ℝ, 0 < η ∧
      let Ecap := adamwObj (rmsLoss 1 yStar) (1 / 2) 1 0 + 1
      let R := adamwBarrierRadius (1 / 2) 1 Ecap
      let tr := bcAdamWTraj (1 / 2) (3 / 4) η (1 / 2) 1 (rmsGrad 1 yStar) 0
      R < 2 ∧
      (∀ t i, |((tr t).w) i| < R) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ T : ℕ,
        ∑ t ∈ Finset.range T,
          vecNormSq (fun i => (1 / 2 : ℝ) * (tr t).w i + adamwShrink 1 (rmsGrad 1 yStar (tr t).w i)) ≤ C)) ∧
    (∀ εa : ℝ, 0 < εa → ∀ η : ℝ, 0 < η → η ≤ 2 → ∀ t i,
      |((bcAdamWTraj (1 / 2) (1 / 2) η (1 / 2) εa (rmsGrad 1 yStar) 0 t).w) i| < 2) ∧
    (∃ (g : (Fin 1 → ℝ) → Fin 1 → ℝ) (w₀ : Fin 1 → ℝ),
      (∀ i : Fin 1, |w₀ i| < 1) ∧
      1 < ((bcAdamWTraj (1 / 10) (99 / 100) 1 1 (1 / 100) g w₀ 2).w) 0)

```

### `D57` — D57 (`D-1` | `D38 × D40 × D41 × D50 × D53 × D55 × D56`): — Exact Hessian/Mirror-Descent Bregman Entropy Lyapunov for Arbitrary-Target `K`-Staircase Networks, — Unconditional Global
*File*: `TheoryLab/NNSubRiemannian/D57StaircaseBregmanLyapunovGlobal.lean` (2027 lines | 14 theorems, 17 lemmas, 7 defs)

**Definitions**: `targetW`, `stairBregmanPhi`, `stairBregman`, `stairBregmanDiss`, `alphaEnv`, `stairFieldABound`, `stairFieldALip`

```lean
theorem prefixProdW_targetW {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i) (i : Fin K) :
    prefixProdW (targetW α) i.val = α i

theorem hasDerivAt_stairBregmanPhi {u : ℝ} (hu : 0 < u) (x : ℝ) :
    HasDerivAt (stairBregmanPhi u) (x * Real.log (x / u)) x

theorem stairBregman_coercive {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i)
    (w : Fin K → ℝ) :
    ∑ i : Fin K, w i ^ 2 ≤
      4 * stairBregman α w + Real.exp 2 * ∑ i : Fin K, targetW α i ^ 2

theorem stairBregman_eq_mirror_bregman_log {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ i : Fin K, 0 < α i) (hw : ∀ i : Fin K, 0 < w i) :
    let ψ : (Fin K → ℝ) → ℝ := fun v => (1 / 4 : ℝ) * ∑ i : Fin K, Real.exp (2 * v i)
    let gradψ : (Fin K → ℝ) → Fin K → ℝ := fun v i => (1 / 2 : ℝ) * Real.exp (2 * v i)
    let vStar : Fin K → ℝ := fun i => Real.log (targetW α i)
    let v : Fin K → ℝ := fun i => Real.log (w i)
    stairBregman α w = ψ vStar - ψ v - ∑ i : Fin K, gradψ v i * (vStar i - v i)

theorem stairBregmanDiss_ge_loss_of_ge_half {K : ℕ} {w : Fin K → ℝ}
    (hhalf : ∀ m : Fin K, 1 / 2 ≤ prefixProdW w m.val) :
    staircaseLoss (fun _ => 1) w ≤ stairBregmanDiss (fun _ => 1) w

theorem hasDerivAt_stairBregman_comp {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i)
    {w : ℝ → Fin K → ℝ} {t : ℝ}
    (hw : ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad α (w t) i) t) :
    HasDerivAt (fun τ => stairBregman α (w τ)) (-stairBregmanDiss α (w t)) t

theorem stairFieldA_norm_le_closedBall {K : ℕ} (α : Fin K → ℝ) {R : ℝ} (hR : 1 ≤ R)
    {w : Fin K → ℝ} (hw : w ∈ closedBall (0 : Fin K → ℝ) R) :
    ‖stairNegGrad α w‖ ≤ stairFieldABound α R

theorem stairFieldA_lipschitzOnWith_closedBall {K : ℕ} (α : Fin K → ℝ) {R : ℝ} (hR : 1 ≤ R) :
    LipschitzOnWith ⟨stairFieldALip α R, by
      have

theorem staircase_arb_alpha_unique_nonneg_crit {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ m : Fin K, 0 < α m) (hw_nn : ∀ j : Fin K, 0 ≤ w j)
    (hcrit : ∀ i : Fin K, stairNegGrad α w i = 0) :
    w = targetW α

theorem staircase_all_K_arb_alpha_well_posed_and_global_conv {K : ℕ}
    {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i)
    {w₀ : Fin K → ℝ} (hw₀ : ∀ i : Fin K, 0 ≤ w₀ i) :
    let Bsq : ℝ := 4 * stairBregman α w₀ + Real.exp 2 * ∑ i : Fin K, targetW α i ^ 2
    let B : ℝ := Real.sqrt Bsq
    ∃ w : ℝ → Fin K → ℝ,
      w 0 = w₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairNegGrad α (w t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt w (stairNegGrad α (w t)) t) ∧
      (∀ u : ℝ → Fin K → ℝ, u 0 = w₀ →
        (∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => u τ i) (stairNegGrad α (u t) i) (Ici 0) t) →
        ∀ t ≥ 0, u t = w t) ∧
      (∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ B) ∧
      (∀ t > 0, ∀ i : Fin K, 0 < w t i ∧ 0 < prefixProdW (w t) i.val) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → stairBregman α (w t) ≤ stairBregman α (w s)) ∧
      (∀ t ≥ 0, ∑ i : Fin K, w t i ^ 2 ≤ Bsq) ∧
      (∀ t ≥ 0, ∫ τ in (0 : ℝ)..t, stairBregmanDiss α (w τ) =
        stairBregman α w₀ - stairBregman α (w t)) ∧
      Tendsto (fun t => stairBregman α (w t)) atTop (𝓝 0) ∧
      Tendsto (fun t => staircaseLoss α (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 (targetW α i))) ∧
      ((∀ i : Fin K, α i = 1) → ∃ T₀ ≥ 0, staircaseLoss α (w T₀) ≤ 1 / 8 ∧
        ∀ t ≥ T₀, staircaseLoss α (w t) ≤ staircaseLoss α (w T₀) * Real.exp (-((t - T₀) / 72)))

theorem staircase_all_K_gf_quad_upper_barrier {K : ℕ} {w : ℝ → Fin K → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hode : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin K,
      HasDerivWithinAt (fun τ => w τ j) (stairNegGrad (fun _ => 1) (w t) j) (Icc 0 T) t)
    (hw0 : ∀ j : Fin K, w 0 j = 0)
    (hnn : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin K, 0 ≤ w t j)
    (i : Fin K) (hnext : i.val + 1 < K)
    (hpi_half : ∀ s ∈ Icc (0 : ℝ) T, prefixProdW (w s) i.val ≤ 1 / 2)
    (hpm_le1 : ∀ s ∈ Icc (0 : ℝ) T, ∀ m : Fin K, i.val < m.val → prefixProdW (w s) m.val ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, w t ⟨i.val + 1, hnext⟩ ≤ w t i ^ 2

theorem staircase_all_K_gf_doubly_exp_w0_upper {K : ℕ} (hK : 0 < K)
    {w : ℝ → Fin K → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hode : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin K,
      HasDerivWithinAt (fun τ => w τ j) (stairNegGrad (fun _ => 1) (w t) j) (Icc 0 T) t)
    (hw0 : ∀ j : Fin K, w 0 j = 0)
    (hnn : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin K, 0 ≤ w t j)
    (hw0_half : ∀ s ∈ Icc (0 : ℝ) T, w s ⟨0, hK⟩ ≤ 1 / 2) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin K, w t i ≤ w t ⟨0, hK⟩ ^ (2 ^ i.val)

theorem staircase_neg_boundary_saddle_counterexample :
    let α : Fin 2 → ℝ := ![1, 1]
    let w₀ : Fin 2 → ℝ := ![0, -1]
    (∀ i : Fin 2, stairNegGrad α w₀ i = 0) ∧
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => w₀) (stairNegGrad α w₀) t) ∧
    staircaseLoss α w₀ = 1

theorem d57_bregman_global_witness :
    (let α : Fin 4 → ℝ := ![2, 1, 3, 3 / 2]
     let w₀ : Fin 4 → ℝ := ![0, 5, 0, 3]
     ∃ w : ℝ → Fin 4 → ℝ,
       w 0 = w₀ ∧
       (∀ t > 0, HasDerivAt w (stairNegGrad α (w t)) t) ∧
       (∀ t > 0, ∀ i : Fin 4, 0 < w t i ∧ 0 < prefixProdW (w t) i.val) ∧
       (∀ t ≥ 0, ∫ τ in (0 : ℝ)..t, stairBregmanDiss α (w τ) =
         stairBregman α w₀ - stairBregman α (w t)) ∧
       Tendsto (fun t => staircaseLoss α (w t)) atTop (𝓝 0) ∧
       Tendsto (fun t => w t 0) atTop (𝓝 2) ∧
       Tendsto (fun t => w t 1) atTop (𝓝 (1 / 2)) ∧
       Tendsto (fun t => w t 2) atTop (𝓝 3) ∧
       Tendsto (fun t => w t 3) atTop (𝓝 (1 / 2))) ∧
    (∃ w : ℝ → Fin 5 → ℝ,
       w 0 = 0 ∧
       (∀ t > 0, HasDerivAt w (stairNegGrad (fun _ => 1) (w t)) t) ∧
       (∀ t ≥ 0, ∑ i : Fin 5, w t i ^ 2 ≤ 5 * (1 + Real.exp 2)) ∧
       (∀ t ≥ 0, ∫ τ in (0 : ℝ)..t, stairBregmanDiss (fun _ => 1) (w τ) ≤ 5 / 4) ∧
       (∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, w s 0 ≤ 1 / 2) →
         ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 5, w t i ≤ w t 0 ^ (2 ^ i.val)) ∧
       (∃ T₀ ≥ 0, staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
         ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
           staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72)))) ∧
    (∃ w₀ : Fin 2 → ℝ, (∀ i : Fin 2, stairNegGrad (fun _ => 1) w₀ i = 0) ∧
      staircaseLoss (fun _ => 1) w₀ = 1)

```

### `M50` — M50 (`M-5` | `M46 × M49 × C01 × O-2`): — Unconditional Global 2D Self-Balancing Convergence (`0 < η ≤ 1 / π`), — Dynamic EoS Imbalance Erasing, and Exact Critical Imbalance Blowup 
*File*: `TheoryLab/NNSubRiemannian/M50FactoredGlobalSelfBalancingAndBlowup.lean` (2475 lines | 10 theorems, 0 lemmas, 0 defs)

```lean
theorem factoredDup_macro_identities (p r η : ℝ) (st : ℝ × ℝ) :
    let st' := factoredDupGDStep p r η st
    let δ := st.1 * st.2
    let S := st.1 ^ 2 + st.2 ^ 2
    let c := st.1 ^ 2 - st.2 ^ 2
    let g := selSigmoid δ - p / (p + r)
    let δ' := st'.1 * st'.2
    let S' := st'.1 ^ 2 + st'.2 ^ 2
    let c' := st'.1 ^ 2 - st'.2 ^ 2
    S ^ 2 = c ^ 2 + 4 * δ ^ 2 ∧
    c' = (1 - (η * g) ^ 2) * c ∧
    S' = (1 + (η * g) ^ 2) * S - 4 * η * g * δ ∧
    δ' - δ = -(η * g) * (S - η * g * δ)

theorem factoredDup_zero_logit_escape {p r η : ℝ} {st : ℝ × ℝ}
    (hr : 0 < r) (hrp : r < p) (hη : 0 < η)
    (hδ0 : st.1 * st.2 = 0) (hu0 : st.1 + st.2 ≠ 0) :
    let π := p / (p + r)
    let st' := factoredDupGDStep p r η st
    st'.1 * st'.2 = η * (π - 1 / 2) * (st.1 + st.2) ^ 2 ∧
    0 < st'.1 * st'.2

theorem factoredDup_step_thresholds_lt_eos {p r : ℝ} (hr : 0 < r) (hrp : r < p) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    1 / π < 1 / Real.sqrt (π * (1 - π)) ∧
    1 / Real.sqrt (π * (1 - π)) < 1 / (δs * (π * (1 - π))) ∧
    1 / π < Real.sqrt 2 / π ∧
    Real.sqrt 2 / π < 1 / (δs * (π * (1 - π)))

theorem factoredDup_global_invariant_bounds {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / (p / (p + r))) (st₀ : ℝ × ℝ) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let uv := fun t : ℕ => (factoredUVStep p r η)^[t] (toUV st₀)
    let c := fun t : ℕ => (st t).1 ^ 2 - (st t).2 ^ 2
    let u₀ := st₀.1 + st₀.2
    let v₀ := st₀.1 - st₀.2
    let Bu := max |u₀| (2 * Real.sqrt (4 * δs + |c 0|))
    let Bv := max |v₀| ((1 + η * (1 - π)) * Bu)
    let umin := min |u₀| ((1 - η * (1 - π)) * Real.sqrt (4 * δs))
    (∀ t : ℕ, |η * (selSigmoid ((st t).1 * (st t).2) - π)| < 1) ∧
    (∀ t : ℕ, |c (t + 1)| ≤ |c t|) ∧
    ((∀ t : ℕ, 0 ≤ c t) ∨ (∀ t : ℕ, c t ≤ 0)) ∧
    (∀ t : ℕ, |(uv t).1| ≤ Bu ∧ |(uv t).2| ≤ Bv) ∧
    (u₀ ≠ 0 → 0 < umin ∧ ∀ t : ℕ, umin ≤ |(uv t).1|)

theorem factoredDup_global_self_balancing_conv {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / (p / (p + r))) (st₀ : ℝ × ℝ)
    (hu₀ : st₀.1 + st₀.2 ≠ 0) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let c₀ := st₀.1 ^ 2 - st₀.2 ^ 2
    ∃ αs ws : ℝ,
      αs * ws = δs ∧
      |αs ^ 2 - ws ^ 2| ≤ |c₀| ∧
      0 ≤ (αs ^ 2 - ws ^ 2) * c₀ ∧
      Tendsto st atTop (𝓝 (αs, ws)) ∧
      Tendsto (fun t => (st t).1 * (st t).2) atTop (𝓝 δs) ∧
      Tendsto (fun t => (st t).1 ^ 2 - (st t).2 ^ 2) atTop (𝓝 (αs ^ 2 - ws ^ 2)) ∧
      Tendsto (fun t => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π))

theorem factoredDup_self_balancing_eos_cap {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / (p / (p + r))) (st₀ : ℝ × ℝ)
    (hu₀ : st₀.1 + st₀.2 ≠ 0)
    (hnever : ∀ t : ℕ, ((factoredDupGDStep p r η)^[t] st₀).1 *
      ((factoredDupGDStep p r η)^[t] st₀).2 ≠ Real.log (p / r)) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    ∃ cStar : ℝ,
      Tendsto (fun t => (st t).1 ^ 2 - (st t).2 ^ 2) atTop (𝓝 cStar) ∧
      η ≤ 2 / (Real.sqrt (cStar ^ 2 + 4 * δs ^ 2) * (π * (1 - π))) ∧
      cStar ^ 2 ≤ (2 / (η * (π * (1 - π)))) ^ 2 - 4 * δs ^ 2

theorem factoredDup_critical_imbalance_algebra {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) :
    let ηs := 1 / Real.sqrt (π * (1 - π))
    let γ := ηs * (2 * π - 1)
    ηs ^ 2 * (π * (1 - π)) = 1 ∧
    (1 + ηs * π) * (1 - ηs * (1 - π)) = γ ∧
    (ηs * π - 1) * (1 + ηs * (1 - π)) = γ ∧
    ((1 / 2 : ℝ) < π → 1 < ηs * π ∧ ηs * (1 - π) < 1) ∧
    ((5 + Real.sqrt 5) / 10 < π → 1 < γ)

theorem factoredDup_critical_imbalance_blowup {p r ra rb : ℝ}
    (hr : 0 < r) (hrp : r < p) (hπ_hi : (5 + Real.sqrt 5) / 10 < p / (p + r))
    (hra : 1 < ra) (hrab : ra ≤ rb)
    (hrb : rb < (1 + (1 / Real.sqrt ((p / (p + r)) * (1 - p / (p + r)))) * (p / (p + r))) /
      ((1 / Real.sqrt ((p / (p + r)) * (1 - p / (p + r)))) * (p / (p + r)) - 1)) :
    let π := p / (p + r)
    let ηs := 1 / Real.sqrt (π * (1 - π))
    let γ := ηs * (2 * π - 1)
    let γlo := (1 + γ) / 2
    1 < γ ∧
    ηs < 1 / (Real.log (p / r) * (π * (1 - π))) ∧
    ∃ U₀ : ℝ, 0 < U₀ ∧
      ∀ u₀ v₀ : ℝ, U₀ ≤ |u₀| → ra * |u₀| ≤ |v₀| → |v₀| ≤ rb * |u₀| →
        let st := fun t : ℕ => (factoredDupGDStep p r ηs)^[t] (fromUV (u₀, v₀))
        let uv := fun t : ℕ => (factoredUVStep p r ηs)^[t] (u₀, v₀)
        (∀ k : ℕ, U₀ * γlo ^ k ≤ |(uv (2 * k)).1|) ∧
        (∀ k : ℕ, (1 + ra) / 2 * |(uv (2 * k)).1| ≤ |(uv (2 * k)).2| ∧
          |(uv (2 * k)).2| ≤ rb * |(uv (2 * k)).1|) ∧
        Tendsto (fun k : ℕ => |(st (2 * k)).1 ^ 2 - (st (2 * k)).2 ^ 2|) atTop atTop ∧
        Tendsto (fun k : ℕ => (st (2 * k)).1 * (st (2 * k)).2) atTop atBot ∧
        Tendsto (fun k : ℕ => (st (2 * k + 1)).1 * (st (2 * k + 1)).2) atTop atTop ∧
        Tendsto (fun k : ℕ => dupLogitCE p r ((st (2 * k)).1 * (st (2 * k)).2)) atTop atTop

theorem m50_self_balancing_vs_blowup_witness :
    let δs := Real.log 3
    let ηs := 4 / Real.sqrt 3
    let ηc := fun imb : ℝ => 2 / (Real.sqrt (imb ^ 2 + 4 * δs ^ 2) * ((3 / 4 : ℝ) * (1 / 4 : ℝ)))
    let stA := fun t : ℕ => (factoredDupGDStep 3 1 1)^[t] (1000, 1)
    let stBal := fun t : ℕ => (factoredDupGDStep 3 1 ηs)^[t] (1, 1)
    let stUnb := fun t : ℕ => (factoredDupGDStep 3 1 ηs)^[t] (25, -5)
    let uvUnb := fun t : ℕ => (factoredUVStep 3 1 ηs)^[t] (20, 30)
    ηc (1000 ^ 2 - 1 ^ 2) < 1 / 1000 ∧
    (∃ αs ws : ℝ,
      αs * ws = δs ∧
      Tendsto stA atTop (𝓝 (αs, ws)) ∧
      Tendsto (fun t => dupLogitCE 3 1 ((stA t).1 * (stA t).2)) atTop (𝓝 (binEntropy (3 / 4))) ∧
      ((∀ t : ℕ, (stA t).1 * (stA t).2 ≠ δs) →
        |αs ^ 2 - ws ^ 2| ≤ 11 ∧ 1 ≤ ηc (αs ^ 2 - ws ^ 2))) ∧
    ηs < 8 / 3 ∧
    ηs < ηc 0 ∧
    Tendsto stBal atTop (𝓝 (Real.sqrt δs, Real.sqrt δs)) ∧
    Tendsto (fun t => dupLogitCE 3 1 ((stBal t).1 * (stBal t).2)) atTop (𝓝 (binEntropy (3 / 4))) ∧
    (∀ k : ℕ, 20 * (11 / 10 : ℝ) ^ k ≤ |(uvUnb (2 * k)).1| ∧
      28 * (11 / 10 : ℝ) ^ k ≤ |(uvUnb (2 * k)).2|) ∧
    Tendsto (fun k : ℕ => |(stUnb (2 * k)).1 ^ 2 - (stUnb (2 * k)).2 ^ 2|) atTop atTop ∧
    Tendsto (fun k : ℕ => (stUnb (2 * k)).1 * (stUnb (2 * k)).2) atTop atBot ∧
    Tendsto (fun k : ℕ => (stUnb (2 * k + 1)).1 * (stUnb (2 * k + 1)).2) atTop atTop ∧
    Tendsto (fun k : ℕ => dupLogitCE 3 1 ((stUnb (2 * k)).1 * (stUnb (2 * k)).2)) atTop atTop

theorem m50_exact_hyperbola_counterexample :
    let δs := Real.log 3
    let st₀ : ℝ × ℝ := (1000, δs / 1000)
    let c₀ := st₀.1 ^ 2 - st₀.2 ^ 2
    let ηc := 2 / (Real.sqrt (c₀ ^ 2 + 4 * δs ^ 2) * ((3 / 4 : ℝ) * (1 / 4 : ℝ)))
    (∀ t : ℕ, (factoredDupGDStep 3 1 1)^[t] st₀ = st₀) ∧
    (10 : ℝ) ^ 5 < c₀ ∧
    ηc < 1

```
