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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `9491eed`, committed `2027-01-02 01:10:27 +0000`)
- **Generated**: `2027-01-02 01:16 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 362 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `362` Lean files (`387,347` lines), **`2668`** public `theorem` declarations, **`1955`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=57 (Architecture) | `O`=66 (Optimizers) | `D`=59 (Dynamics & Generalization) | `M`=54 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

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

### `A57` — A57 (`A-4` | `A53 × A54 × A55 × A56`): — Unconditional Coupled 2D `SwiGLU` Ridge-Tube Invariance & Finite-Time Progressive Sharpening — Past `3 / 4 < η * silu s_T` (Discharging `A5
*File*: `TheoryLab/NNSubRiemannian/A57SwiGLUUncondEoSCrossing.lean` (703 lines | 7 theorems, 3 lemmas, 1 defs)

**Definitions**: `condSelTubeRadius`

```lean
theorem condSelAlphaDeriv_div_eq {s : ℝ} (hs : 0 < s) :
    condSelAlphaDeriv s / condSelAlpha s =
      1 / s + Real.exp (-s) / (1 + Real.exp (-s)) -
        2 * Real.exp (-2 * s) / (1 + Real.exp (-2 * s))

theorem condSelAlphaDeriv_div_le {s : ℝ} (hs : 0 < s) :
    condSelAlphaDeriv s / condSelAlpha s ≤ 3 / (2 * s)

theorem condSelAlpha_ratio_le {s s' : ℝ} (hs : 1 ≤ s) (hss : s ≤ s') :
    condSelAlpha s' / condSelAlpha s ≤ Real.exp (3 * (s' - s) / (2 * s)) ∧
    (3 * (s' - s) ≤ s → condSelAlpha s' / condSelAlpha s ≤ 1 + 3 * (s' - s) / s)

theorem condSelTube_step {η c s : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hs : 3 ≤ s) (hz_hi : η * silu s ≤ 3 / 4)
    (htube : |c ^ 2 * condSelAlpha s - 1| ≤ condSelTubeRadius s) :
    let p₁ := condSelGDStep η (c, s)
    let q := 1 / (1 + Real.exp (2 * s))
    0 < p₁.1 ∧
    s < p₁.2 ∧
    condSelGradS c s ≤ -q / 8 ∧
    η * q / 8 ≤ p₁.2 - s ∧
    p₁.2 - s ≤ (3 / 4 : ℝ) * η * q ∧
    |p₁.1 ^ 2 * condSelAlpha p₁.2 - 1| ≤ condSelTubeRadius p₁.2

theorem condSelTube_invariant {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hc₀ : 0 < c₀) (hs₀ : 3 ≤ s₀)
    (htube₀ : |c₀ ^ 2 * condSelAlpha s₀ - 1| ≤ condSelTubeRadius s₀) :
    ∀ t : ℕ,
      (∀ j < t, η * silu ((condSelGDStep η)^[j] (c₀, s₀)).2 ≤ 3 / 4) →
      let pt := (condSelGDStep η)^[t] (c₀, s₀)
      0 < pt.1 ∧ s₀ ≤ pt.2 ∧ |pt.1 ^ 2 * condSelAlpha pt.2 - 1| ≤ condSelTubeRadius pt.2

theorem condSel_uncond_crosses_three_quarters_eos {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hc₀ : 0 < c₀) (hs₀ : 3 ≤ s₀)
    (htube₀ : |c₀ ^ 2 * condSelAlpha s₀ - 1| ≤ condSelTubeRadius s₀) :
    let sHi := max s₀ (1 / η)
    let TMax := Nat.ceil ((sHi - s₀) * 8 * (1 + Real.exp (2 * sHi)) / η) + 1
    ∃ T ≤ TMax,
      (3 / 4 : ℝ) < η * silu ((condSelGDStep η)^[T] (c₀, s₀)).2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, s₀)
        0 < pt.1 ∧ s₀ ≤ pt.2 ∧
        |pt.1 ^ 2 * condSelAlpha pt.2 - 1| ≤ condSelTubeRadius pt.2 ∧
        condSelGradS pt.1 pt.2 ≤ -1 / (8 * (1 + Real.exp (2 * pt.2))))

theorem a57_swiglu_uncond_eos_witness :
    let c₀ := Real.sqrt (condSelOptU 3)
    (∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      η * silu 3 < 3 / 4 ∧
      ∃ T : ℕ,
        (3 / 4 : ℝ) < η * silu ((condSelGDStep η)^[T] (c₀, 3)).2 ∧
        (∀ t < T,
          let pt := (condSelGDStep η)^[t] (c₀, 3)
          |pt.1 ^ 2 * condSelAlpha pt.2 - 1| ≤ condSelTubeRadius pt.2 ∧
          condSelGradS pt.1 pt.2 < 0))

```

### `O61` — O61 (`O-1` | `O44 × O51` upgrade): — Stochastic & Deterministic Momentum Finite-`NS_k` Non-Convex `Muon` Convergence (`O(T^{-1/4})`) — and Sharp `β = 0` Persistent-Bias Non-Converg
*File*: `TheoryLab/NNSubRiemannian/O61MomentumFiniteNSMuon.lean` (1870 lines | 11 theorems, 19 lemmas, 8 defs)

**Definitions**: `prodProb`, `expProd`, `MomNSState`, `momNSStep`, `detMomNSRun`, `stochMomNSRun`, `asymNoiseProb`, `asymNoiseMat`

```lean
theorem detMomNS_stationarity_rate {m n k T : ℕ} (hT : 0 < T)
    {a b c α γ β η L_s L_F Δ fStar : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ)
    (hband : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      α * s ≤ (nsScalar a b c)^[k] s ∧ (nsScalar a b c)^[k] s ≤ γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη : 0 < η) (hLs : 0 ≤ L_s) (hLF : 0 ≤ L_F)
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (W₀ M₀ : Matrix (Fin m) (Fin n) ℝ)
    (hΔ_ge : f W₀ - fStar ≤ Δ) (hf_lo : ∀ W, fStar ≤ f W)
    (hsmooth : ∀ W X, SpecLe X γ →
      f (W - η • X) ≤ f W - η * frobInner (grad W) X + (L_s / 2) * (η * γ) ^ 2)
    (hlip : ∀ W₁ W₂, frobNorm (grad W₁ - grad W₂) ≤ L_F * frobNorm (W₁ - W₂)) :
    let run := detMomNSRun grad a b c k β η W₀ M₀
    let sr := Real.sqrt (min m n : ℝ)
    let errB := (β / (1 - β)) * (L_F * γ * sr * η + frobNorm (M₀ - grad W₀) / (T : ℝ))
    let momB := Δ / (α * η * (T : ℝ)) + (L_s * γ ^ 2 / (2 * α)) * η + (γ * sr / α) * errB
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, frobNorm (run (t + 1)).M ≤ momB) ∧
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, frobNorm (grad (run t).W) ≤ momB + errB) ∧
    (∃ t < T, frobNorm (grad (run t).W) ≤ momB + errB)

theorem detMomNS_sqrtT_rate {m n k T : ℕ} (hT : 0 < T)
    {a b c α γ β L_s L_F Δ fStar : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ)
    (hband : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      α * s ≤ (nsScalar a b c)^[k] s ∧ (nsScalar a b c)^[k] s ≤ γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hLs : 0 ≤ L_s) (hLF : 0 ≤ L_F)
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (W₀ M₀ : Matrix (Fin m) (Fin n) ℝ)
    (hΔ_ge : f W₀ - fStar ≤ Δ) (hf_lo : ∀ W, fStar ≤ f W)
    (hsmooth : ∀ W X, SpecLe X γ →
      f (W - (Real.sqrt (T : ℝ))⁻¹ • X) ≤
        f W - (Real.sqrt (T : ℝ))⁻¹ * frobInner (grad W) X +
          (L_s / 2) * ((Real.sqrt (T : ℝ))⁻¹ * γ) ^ 2)
    (hlip : ∀ W₁ W₂, frobNorm (grad W₁ - grad W₂) ≤ L_F * frobNorm (W₁ - W₂)) :
    let run := detMomNSRun grad a b c k β (Real.sqrt (T : ℝ))⁻¹ W₀ M₀
    let sr := Real.sqrt (min m n : ℝ)
    let C := Δ / α + L_s * γ ^ 2 / (2 * α) +
      (1 + γ * sr / α) * (β / (1 - β)) * (L_F * γ * sr + frobNorm (M₀ - grad W₀))
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, frobNorm (grad (run t).W) ≤ C / Real.sqrt (T : ℝ)) ∧
    (∃ t < T, frobNorm (grad (run t).W) ≤ C / Real.sqrt (T : ℝ))

theorem stochMomNS_stationarity_rate {m n k T : ℕ} {Ω : Type*} [Fintype Ω] (hT : 0 < T)
    {p : Ω → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1)
    {a b c α γ β η L_s L_F σ Δ fStar : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ)
    (hband : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      α * s ≤ (nsScalar a b c)^[k] s ∧ (nsScalar a b c)^[k] s ≤ γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη : 0 < η)
    (hLs : 0 ≤ L_s) (hLF : 0 ≤ L_F) (hσ : 0 ≤ σ)
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (ξ : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (W₀ M₀ : Matrix (Fin m) (Fin n) ℝ)
    (hΔ_ge : f W₀ - fStar ≤ Δ) (hf_lo : ∀ W, fStar ≤ f W)
    (hsmooth : ∀ W X, SpecLe X γ →
      f (W - η • X) ≤ f W - η * frobInner (grad W) X + (L_s / 2) * (η * γ) ^ 2)
    (hlip : ∀ W₁ W₂, frobNorm (grad W₁ - grad W₂) ≤ L_F * frobNorm (W₁ - W₂))
    (hξ_zero : ∀ t < T, ∀ W, ∑ j : Ω, p j • ξ t W j = 0)
    (hξ_var : ∀ t < T, ∀ W, ∑ j : Ω, p j * frobNormSq (ξ t W j) ≤ σ ^ 2) :
    let run := stochMomNSRun (T := T) grad ξ a b c k β η W₀ M₀
    let sr := Real.sqrt (min m n : ℝ)
    let errB := β * frobNorm (M₀ - grad W₀) / Real.sqrt ((1 - β) * (T : ℝ)) +
      Real.sqrt (1 - β) * σ + (β / (1 - β)) * L_F * γ * sr * η
    let momB := Δ / (α * η * (T : ℝ)) + (L_s * γ ^ 2 / (2 * α)) * η + (γ * sr / α) * errB
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (run ω (t + 1)).M) ≤ momB) ∧
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤
      momB + errB) ∧
    (∃ t < T, expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤ momB + errB)

theorem stochMomNS_tuned_rate {m n k T : ℕ} {Ω : Type*} [Fintype Ω] (hT : 0 < T)
    {p : Ω → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1)
    {a b c α γ L_s L_F σ Δ fStar : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ)
    (hband : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      α * s ≤ (nsScalar a b c)^[k] s ∧ (nsScalar a b c)^[k] s ≤ γ)
    (hLs : 0 ≤ L_s) (hLF : 0 ≤ L_F) (hσ : 0 ≤ σ)
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (ξ : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (W₀ M₀ : Matrix (Fin m) (Fin n) ℝ)
    (hΔ_ge : f W₀ - fStar ≤ Δ) (hf_lo : ∀ W, fStar ≤ f W)
    (hsmooth : ∀ W X, SpecLe X γ →
      f (W - ((Real.sqrt (Real.sqrt (T : ℝ))) ^ 3)⁻¹ • X) ≤
        f W - ((Real.sqrt (Real.sqrt (T : ℝ))) ^ 3)⁻¹ * frobInner (grad W) X +
          (L_s / 2) * (((Real.sqrt (Real.sqrt (T : ℝ))) ^ 3)⁻¹ * γ) ^ 2)
    (hlip : ∀ W₁ W₂, frobNorm (grad W₁ - grad W₂) ≤ L_F * frobNorm (W₁ - W₂))
    (hξ_zero : ∀ t < T, ∀ W, ∑ j : Ω, p j • ξ t W j = 0)
    (hξ_var : ∀ t < T, ∀ W, ∑ j : Ω, p j * frobNormSq (ξ t W j) ≤ σ ^ 2) :
    let s := Real.sqrt (Real.sqrt (T : ℝ))
    let β := 1 - (s ^ 2)⁻¹
    let η := (s ^ 3)⁻¹
    let run := stochMomNSRun (T := T) grad ξ a b c k β η W₀ M₀
    let sr := Real.sqrt (min m n : ℝ)
    let C := Δ / α + L_s * γ ^ 2 / (2 * α) +
      (1 + γ * sr / α) * (L_F * γ * sr + frobNorm (M₀ - grad W₀) + σ)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤
      C / (T : ℝ) ^ ((1 : ℝ) / 4)) ∧
    (∃ t < T, expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤
      C / (T : ℝ) ^ ((1 : ℝ) / 4))

theorem stochMomNS_cubic_tuned_rate {m n k T : ℕ} {Ω : Type*} [Fintype Ω] (hT : 0 < T)
    {p : Ω → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1)
    {L_s L_F σ Δ fStar : ℝ} (hLs : 0 ≤ L_s) (hLF : 0 ≤ L_F) (hσ : 0 ≤ σ)
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (ξ : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (W₀ M₀ : Matrix (Fin m) (Fin n) ℝ)
    (hΔ_ge : f W₀ - fStar ≤ Δ) (hf_lo : ∀ W, fStar ≤ f W)
    (hsmooth : ∀ W X, SpecLe X 1 →
      f (W - ((Real.sqrt (Real.sqrt (T : ℝ))) ^ 3)⁻¹ • X) ≤
        f W - ((Real.sqrt (Real.sqrt (T : ℝ))) ^ 3)⁻¹ * frobInner (grad W) X +
          (L_s / 2) * ((Real.sqrt (Real.sqrt (T : ℝ))) ^ 3)⁻¹ ^ 2)
    (hlip : ∀ W₁ W₂, frobNorm (grad W₁ - grad W₂) ≤ L_F * frobNorm (W₁ - W₂))
    (hξ_zero : ∀ t < T, ∀ W, ∑ j : Ω, p j • ξ t W j = 0)
    (hξ_var : ∀ t < T, ∀ W, ∑ j : Ω, p j * frobNormSq (ξ t W j) ≤ σ ^ 2) :
    let s := Real.sqrt (Real.sqrt (T : ℝ))
    let run := stochMomNSRun (T := T) grad ξ (3 / 2) (-1 / 2) 0 k (1 - (s ^ 2)⁻¹) (s ^ 3)⁻¹ W₀ M₀
    let sr := Real.sqrt (min m n : ℝ)
    let C := Δ + L_s / 2 + (1 + sr) * (L_F * sr + frobNorm (M₀ - grad W₀) + σ)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤
      C / (T : ℝ) ^ ((1 : ℝ) / 4)) ∧
    (∃ t < T, expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤
      C / (T : ℝ) ^ ((1 : ℝ) / 4))

theorem stochMomNS_jordan_tuned_rate {m n k T : ℕ} {Ω : Type*} [Fintype Ω] (hT : 0 < T)
    {p : Ω → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1)
    {L_s L_F σ Δ fStar : ℝ} (hLs : 0 ≤ L_s) (hLF : 0 ≤ L_F) (hσ : 0 ≤ σ)
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (ξ : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (W₀ M₀ : Matrix (Fin m) (Fin n) ℝ)
    (hΔ_ge : f W₀ - fStar ≤ Δ) (hf_lo : ∀ W, fStar ≤ f W)
    (hsmooth : ∀ W X, SpecLe X (121 / 100) →
      f (W - ((Real.sqrt (Real.sqrt (T : ℝ))) ^ 3)⁻¹ • X) ≤
        f W - ((Real.sqrt (Real.sqrt (T : ℝ))) ^ 3)⁻¹ * frobInner (grad W) X +
          (L_s / 2) * (((Real.sqrt (Real.sqrt (T : ℝ))) ^ 3)⁻¹ * (121 / 100)) ^ 2)
    (hlip : ∀ W₁ W₂, frobNorm (grad W₁ - grad W₂) ≤ L_F * frobNorm (W₁ - W₂))
    (hξ_zero : ∀ t < T, ∀ W, ∑ j : Ω, p j • ξ t W j = 0)
    (hξ_var : ∀ t < T, ∀ W, ∑ j : Ω, p j * frobNormSq (ξ t W j) ≤ σ ^ 2) :
    let s := Real.sqrt (Real.sqrt (T : ℝ))
    let run := stochMomNSRun (T := T) grad ξ (6889 / 2000) (-191 / 40) (4063 / 2000) k
      (1 - (s ^ 2)⁻¹) (s ^ 3)⁻¹ W₀ M₀
    let sr := Real.sqrt (min m n : ℝ)
    let C := Δ / (17 / 25) + L_s * (121 / 100) ^ 2 / (2 * (17 / 25)) +
      (1 + (121 / 100) * sr / (17 / 25)) * (L_F * (121 / 100) * sr + frobNorm (M₀ - grad W₀) + σ)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤
      C / (T : ℝ) ^ ((1 : ℝ) / 4)) ∧
    (∃ t < T, expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤
      C / (T : ℝ) ^ ((1 : ℝ) / 4))

theorem stochMomNS_of_frobSmooth_tuned_rate {m n k T : ℕ} {Ω : Type*} [Fintype Ω] (hT : 0 < T)
    {p : Ω → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1)
    {a b c α γ L_F σ Δ fStar : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ)
    (hband : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      α * s ≤ (nsScalar a b c)^[k] s ∧ (nsScalar a b c)^[k] s ≤ γ)
    (hLF : 0 ≤ L_F) (hσ : 0 ≤ σ)
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (ξ : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (W₀ M₀ : Matrix (Fin m) (Fin n) ℝ)
    (hΔ_ge : f W₀ - fStar ≤ Δ) (hf_lo : ∀ W, fStar ≤ f W)
    (hfrob_smooth : ∀ W δ, f (W + δ) ≤ f W + frobInner (grad W) δ + (L_F / 2) * frobNormSq δ)
    (hlip : ∀ W₁ W₂, frobNorm (grad W₁ - grad W₂) ≤ L_F * frobNorm (W₁ - W₂))
    (hξ_zero : ∀ t < T, ∀ W, ∑ j : Ω, p j • ξ t W j = 0)
    (hξ_var : ∀ t < T, ∀ W, ∑ j : Ω, p j * frobNormSq (ξ t W j) ≤ σ ^ 2) :
    let s := Real.sqrt (Real.sqrt (T : ℝ))
    let run := stochMomNSRun (T := T) grad ξ a b c k (1 - (s ^ 2)⁻¹) (s ^ 3)⁻¹ W₀ M₀
    let sr := Real.sqrt (min m n : ℝ)
    let C := Δ / α + (L_F * (min m n : ℝ)) * γ ^ 2 / (2 * α) +
      (1 + γ * sr / α) * (L_F * γ * sr + frobNorm (M₀ - grad W₀) + σ)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤
      C / (T : ℝ) ^ ((1 : ℝ) / 4)) ∧
    (∃ t < T, expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤
      C / (T : ℝ) ^ ((1 : ℝ) / 4))

theorem zeroMom_ns_lyapunov_bound {T : ℕ} {a b c : ℝ} {k : ℕ} {η x₀ : ℝ}
    (hck : 0 < (nsScalar a b c)^[k] 1) (hη : 0 < η) :
    let ηe := (nsScalar a b c)^[k] 1 * η
    let run := stochMomNSRun (T := T) (fun W : Matrix (Fin 1) (Fin 1) ℝ => W) asymNoiseMat
      a b c k 0 η (fun _ _ => x₀) 0
    ∀ t ≤ T,
      expProd asymNoiseProb (fun ω => (2 : ℝ) ^ (((run ω t).W 0 0 + 1) / ηe)) ≤
        (7 / 8 : ℝ) ^ t * (2 : ℝ) ^ ((x₀ + 1) / ηe) + 16

theorem zeroMom_ns_persistent_bias {T t : ℕ} {a b c : ℝ} {k : ℕ} {η : ℝ}
    (hck : 0 < (nsScalar a b c)^[k] 1) (hη : 0 < η)
    (hη_small : (nsScalar a b c)^[k] 1 * η ≤ 1 / 16)
    (ht_lo : 8 / ((nsScalar a b c)^[k] 1 * η) ≤ (t : ℝ)) (ht_hi : t ≤ T) :
    let run := stochMomNSRun (T := T) (fun W : Matrix (Fin 1) (Fin 1) ℝ => W) asymNoiseMat
      a b c k 0 η 0 0
    ((7 : ℝ) / 16 ≤ expProd asymNoiseProb (fun ω => frobNorm (run ω t).W)) ∧
    ((7 : ℝ) / 64 ≤ expProd asymNoiseProb (fun ω => (1 / 2 : ℝ) * frobNormSq (run ω t).W))

theorem o61_momentum_vs_zeroMom_separation_witness (k : ℕ) :
    let f : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun W => (1 / 2 : ℝ) * frobNormSq W
    let grad : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun W => W
    let T1 : ℕ := 1048576
    let T2 : ℕ := 16777216
    let runC_m := stochMomNSRun (T := T1) grad asymNoiseMat (3 / 2) (-1 / 2) 0 k
      (1 - (1024 : ℝ)⁻¹) (32768 : ℝ)⁻¹ 0 0
    let runC_0 := stochMomNSRun (T := T1) grad asymNoiseMat (3 / 2) (-1 / 2) 0 k
      0 (32768 : ℝ)⁻¹ 0 0
    let runJ_m := stochMomNSRun (T := T2) grad asymNoiseMat (6889 / 2000) (-191 / 40) (4063 / 2000) 5
      (1 - (4096 : ℝ)⁻¹) (262144 : ℝ)⁻¹ 0 0
    let runJ_0 := stochMomNSRun (T := T2) grad asymNoiseMat (6889 / 2000) (-191 / 40) (4063 / 2000) 5
      0 (262144 : ℝ)⁻¹ 0 0
    ((T1 : ℝ)⁻¹ * ∑ t ∈ Finset.range T1, expProd asymNoiseProb (fun ω => frobNorm (grad (runC_m ω t).W)) ≤
      3 / 16) ∧
    ((21 : ℝ) / 64 ≤
      (T1 : ℝ)⁻¹ * ∑ t ∈ Finset.range T1, expProd asymNoiseProb (fun ω => frobNorm (grad (runC_0 ω t).W))) ∧
    ((T2 : ℝ)⁻¹ * ∑ t ∈ Finset.range T2, expProd asymNoiseProb (fun ω => frobNorm (grad (runJ_m ω t).W)) ≤
      5 / 32) ∧
    ((21 : ℝ) / 64 ≤
      (T2 : ℝ)⁻¹ * ∑ t ∈ Finset.range T2, expProd asymNoiseProb (fun ω => frobNorm (grad (runJ_0 ω t).W)))

theorem o61_det_2x2_jordan_witness {T : ℕ} (hT : 0 < T) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![4, 0], ![0, 1]]
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
    let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun W => (1 / 2 : ℝ) * frobInner W (W * A)
    let grad : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun W => W * A
    let run := detMomNSRun grad (6889 / 2000) (-191 / 40) (4063 / 2000) 5 (1 / 2)
      (Real.sqrt (T : ℝ))⁻¹ W₀ 0
    (W₀ * A ≠ A * W₀) ∧
    (∃ t < T, frobNorm (grad (run t).W) ≤ 100 / Real.sqrt (T : ℝ))

```

### `D56` — D56 (`D-1` | `D40 × D41 × D50 × D53 × D55`): — Unconditional All-`K` Staircase Global Forward-Time Picard–Lindelöf Well-Posedness, — `FULL_TARGET` Global Convergence from Zero, and
*File*: `TheoryLab/NNSubRiemannian/D56AllKStaircaseGlobalWellPosed.lean` (2182 lines | 7 theorems, 0 lemmas, 3 defs)

**Definitions**: `stairField`, `stairFieldBound`, `stairFieldLip`

```lean
theorem stairField_norm_le_closedBall {K : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {w : Fin K → ℝ} (hw : w ∈ closedBall (0 : Fin K → ℝ) R) :
    ‖stairField K w‖ ≤ stairFieldBound K R

theorem stairField_lipschitzOnWith_closedBall {K : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    LipschitzOnWith ⟨stairFieldLip K R, by unfold stairFieldLip; positivity⟩
      (stairField K) (closedBall (0 : Fin K → ℝ) R)

theorem staircase_k1_global_twosided_exists :
    ∃ w : ℝ → Fin 1 → ℝ,
      (∀ i : Fin 1, w 0 i = 0) ∧
      (∀ t : ℝ, ∀ i : Fin 1, HasDerivAt (fun τ => w τ i) (stairField 1 (w t) i) t)

theorem staircase_all_K_ge2_no_global_twosided_ode_from_zero {K : ℕ} (hK : 2 ≤ K) :
    ¬ ∃ w : ℝ → Fin K → ℝ,
      (∀ i : Fin K, w 0 i = 0) ∧
      (∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairField K (w t) i) t)

theorem staircase_all_K_gf_exists_unique_forward (K : ℕ) :
    ∃ w : ℝ → Fin K → ℝ,
      (∀ i : Fin K, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField K (w t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt w (stairField K (w t)) t) ∧
      (∀ t ≥ 0, ∀ i : Fin K,
        0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))) ∧
      (∀ u : ℝ → Fin K → ℝ, (∀ i : Fin K, u 0 i = 0) →
        (∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => u τ i) (stairField K (u t) i) (Ici 0) t) →
        ∀ t ≥ 0, u t = w t)

theorem staircase_all_K_gf_full_target (K : ℕ) :
    let B : ℝ := Real.sqrt (K : ℝ) * (1 + Real.sqrt (K : ℝ))
    let ε : ℝ := 1 / (2 * B ^ K)
    ∃ w : ℝ → Fin K → ℝ,
      (∀ i : Fin K, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField K (w t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt w (stairField K (w t)) t) ∧
      (∀ u : ℝ → Fin K → ℝ, (∀ i : Fin K, u 0 i = 0) →
        (∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => u τ i) (stairField K (u t) i) (Ici 0) t) →
        ∀ t ≥ 0, u t = w t) ∧
      (∀ t ≥ 0, ∀ i : Fin K,
        0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))) ∧
      (∀ (_ : 0 < K), 0 < ε ∧ 1 ≤ B ∧
        ∀ t ≥ stairLowerTime ε (K - 1), ∀ i : Fin K, ε ≤ w t i ∧ w t i ≤ B) ∧
      (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
        ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
          staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1)) ∧
      (∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, ∀ hK : 0 < K, w s ⟨0, hK⟩ ≤ 1) →
        ∀ s ∈ Icc (0 : ℝ) T,
          (∀ (i : Fin K) (hs : i.val + 1 < K), w s i ^ 2 / 3 ≤ w s ⟨i.val + 1, hs⟩) ∧
          (∀ (i : Fin K) (hK : 0 < K), 3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ i.val) ≤ w s i)) ∧
      (∀ hK : 0 < K, ∀ t ∈ Icc (0 : ℝ) (1 / (K : ℝ)),
        w t ⟨0, hK⟩ ≤ 1 ∧
        ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ ((K : ℝ) * t) ^ (2 ^ i.val) / (2 : ℝ) ^ i.val)

theorem d56_all_k_staircase_full_target_witness :
    (∃ w : ℝ → Fin 1 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 1 (w t) i) t) ∧
    (¬ ∃ w : ℝ → Fin 2 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 2 (w t) i) t) ∧
    (¬ ∃ w : ℝ → Fin 3 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 3 (w t) i) t) ∧
    (¬ ∃ w : ℝ → Fin 4 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 4 (w t) i) t) ∧
    (∃ w : ℝ → Fin 4 → ℝ,
      (∀ i, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField 4 (w t)) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ i : Fin 4, 0 ≤ w t i ∧ w t i ≤ 6) ∧
      (∀ t ≥ stairLowerTime (1 / 2592) 3, ∀ i : Fin 4, (1 / 2592 : ℝ) ≤ w t i ∧ w t i ≤ 6) ∧
      (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
        ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
          staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin 4, Tendsto (fun t => w t i) atTop (𝓝 1)) ∧
      (∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, w s 0 ≤ 1) →
        ∀ s ∈ Icc (0 : ℝ) T, 3 * (w s 0 / 3) ^ 8 ≤ w s 3)) ∧
    (∃ w : ℝ → Fin 5 → ℝ,
      (∀ i, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField 5 (w t)) (Ici 0) t) ∧
      w (1 / 10) 4 ≤ 1 / 1048576)

```
