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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `edf0108`, committed `2026-12-30 19:29:47 +0000`)
- **Generated**: `2026-12-30 19:36 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 290 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `290` Lean files (`286,293` lines), **`2016`** public `theorem` declarations, **`1285`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=43 (Architecture) | `O`=45 (Optimizers) | `D`=42 (Dynamics & Generalization) | `M`=36 (Macro Effective Theory) | Base=93

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O45` — O45 (`O-5` | `O40 × O42 × E04`): — Exact `AdamW` Implicit Regularizer, Global Nonlinear Stateful `(w_t, m_t, v_t)` Convergence — & Rotational Symmetry Breaking on Real `ε_n > 0` `R
*File*: `TheoryLab/NNSubRiemannian/O45AdamWRmsNormEpsNonlinear.lean` (2455 lines | 16 theorems, 26 lemmas, 17 defs)

**Definitions**: `vecNormSq`, `vecDot`, `vecSq`, `toEuc`, `ofEuc`, `adamwPsi`, `adamwPsiDeriv`, `adamwShrink`, `adamwObj`, `adamwObjGrad`, `adamwBarrierRadius`, `AdamWState`, `adamwStateStep`, `adamwExecDir`, `adamwTraj`, `rmsLoss`, `rmsGrad`

```lean
theorem hasDerivAt_adamwPsi {lam εa x : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) :
    HasDerivAt (adamwPsi lam εa) (adamwPsiDeriv lam εa x) x

theorem adamwPsiDeriv_lipschitz {lam εa R x y : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hR0 : 0 ≤ R) (hR : R < 1 / lam) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |adamwPsiDeriv lam εa x - adamwPsiDeriv lam εa y| ≤
      (εa * lam / (1 - lam * R) ^ 2) * |x - y|

theorem adamwShrink_eq_neg_iff {lam εa x g : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) :
    lam * x + adamwShrink εa g = 0 ↔ g + adamwPsiDeriv lam εa x = 0

theorem adamwShrink_lip_and_coercive {εa Gmax a b : ℝ} (hεa : 0 < εa)
    (ha : |a| ≤ Gmax) (hb : |b| ≤ Gmax) :
    |adamwShrink εa a - adamwShrink εa b| ≤ (1 / εa) * |a - b| ∧
    (εa / (Gmax + εa) ^ 2) * (a - b) ^ 2 ≤ (adamwShrink εa a - adamwShrink εa b) * (a - b)

theorem adamw_step_tracking_diff_sq {d : ℕ} {εa : ℝ} (hεa : 0 < εa)
    {m v g : Fin d → ℝ} (hv : ∀ i, 0 ≤ v i) :
    vecNormSq (fun i => m i / (Real.sqrt (v i) + εa) - adamwShrink εa (g i)) ≤
      (2 / εa ^ 2) * vecNormSq (m - g) + (2 / εa ^ 4) * vecNormSq (v - vecSq g)

theorem adamw_nonlinear_global_convergence {d : ℕ}
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {β₁ β₂ lam εa G Lg η : ℝ} {st₀ : AdamWState d}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hlam : 0 < lam) (hεa : 0 < εa) (hG : 0 ≤ G) (hLg : 0 ≤ Lg)
    (hL_nn : ∀ w, 0 ≤ L w)
    (hL_smooth : ∀ w w', L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w))
    (hg_bound : ∀ w i, |g w i| ≤ G)
    (hg_lip : ∀ w w', vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w))
    (hw₀ : ∀ i, |st₀.w i| < 1 / lam)
    (hm₀ : ∀ i, |st₀.m i| ≤ G)
    (hv₀ : ∀ i, 0 ≤ st₀.v i)
    (hη_pos : 0 < η)
    (hη_one : η ≤ 1)
    (hη_init :
      let Ecap := adamwObj L lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let Bpsi := εa * lam * R / (1 - lam * R)
      let Gmax := max G Bpsi
      let cpsi := εa / (Gmax + εa) ^ 2
      let Kδ := 1 / cpsi + 1
      η * ((6 * Kδ / (εa ^ 2 * (1 - β₁))) * vecNormSq (st₀.m - g st₀.w) +
           (6 * Kδ / (εa ^ 4 * (1 - β₂))) * vecNormSq (st₀.v - vecSq (g st₀.w))) ≤ 1)
    (hη_step :
      let Ecap := adamwObj L lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let R' := (R + 1 / lam) / 2
      η * (1 + G / εa) ≤ R' - R)
    (hη_smooth :
      let Ecap := adamwObj L lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let R' := (R + 1 / lam) / 2
      let LPhi := Lg + εa * lam / (1 - lam * R') ^ 2
      let Bpsi := εa * lam * R / (1 - lam * R)
      let Gmax := max G Bpsi
      let cs := εa ^ 3 / (Gmax + εa) ^ 2
      η * LPhi ≤ min 1 (cs / 4))
    (hη_ema :
      let Ecap := adamwObj L lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let Bpsi := εa * lam * R / (1 - lam * R)
      let Gmax := max G Bpsi
      let cpsi := εa / (Gmax + εa) ^ 2
      let cs := εa ^ 3 / (Gmax + εa) ^ 2
      let Kδ := 1 / cpsi + 1
      let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
                 48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
      2 * Cq * η ^ 2 ≤ min (cs / 4) Kδ) :
    let Ecap := adamwObj L lam εa st₀.w + 1
    let R := adamwBarrierRadius lam εa Ecap
    let Bpsi := εa * lam * R / (1 - lam * R)
    let Gmax := max G Bpsi
    let cpsi := εa / (Gmax + εa) ^ 2
    let Kδ := 1 / cpsi + 1
    let tr := adamwTraj β₁ β₂ η lam εa g st₀
    (∀ t i, |((tr t).w) i| < R) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (adamwObjGrad g lam εa (tr t).w) ≤
      4 * Ecap / (η * cpsi)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)) ≤
      4 * Ecap / (η * cpsi * εa ^ 2)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq ((tr (t + 1)).m - g (tr t).w) ≤
      εa ^ 2 * Ecap / (2 * η * Kδ)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w)) ≤
      εa ^ 4 * Ecap / (2 * η * Kδ)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (adamwExecDir β₁ β₂ lam εa (tr t) (g (tr t).w)) ≤
      (8 / (η * cpsi * εa ^ 2) + 2 / (η * Kδ)) * Ecap)

theorem norm_rmsNormEps_sub_le_global {d : ℕ} {εn : ℝ} (hd : 0 < d) (hεn : 0 < εn)
    (v v' : EuclideanSpace ℝ (Fin d)) :
    ‖TheoryLab.NNSubRiemannian.rmsNormEps εn v' -
      TheoryLab.NNSubRiemannian.rmsNormEps εn v‖ ≤ (2 / Real.sqrt εn) * ‖v' - v‖

theorem rmsGrad_global_bound_and_lip {d : ℕ} {εn : ℝ} (hd : 0 < d) (hεn : 0 < εn)
    (yStar : Fin d → ℝ) :
    let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
    let Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (d : ℝ)) / εn
    0 ≤ G ∧ 0 ≤ Lg ∧
    (∀ w i, |rmsGrad εn yStar w i| ≤ G) ∧
    (∀ w w', vecNormSq (rmsGrad εn yStar w' - rmsGrad εn yStar w) ≤
      Lg ^ 2 * vecNormSq (w' - w))

theorem hasDerivAt_rmsLoss_line {d : ℕ} {εn : ℝ} (hd : 0 < d) (hεn : 0 < εn)
    (yStar w u : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => rmsLoss εn yStar (w + t • u))
      (vecDot (rmsGrad εn yStar (w + s • u)) u) s

theorem rmsLoss_smooth_global {d : ℕ} {εn : ℝ} (hd : 0 < d) (hεn : 0 < εn)
    (yStar w w' : Fin d → ℝ) :
    let Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (d : ℝ)) / εn
    rmsLoss εn yStar w' ≤ rmsLoss εn yStar w +
      vecDot (rmsGrad εn yStar w) (w' - w) + (Lg / 2) * vecNormSq (w' - w)

theorem adamw_rmsnormEps_exact_global_conv {d : ℕ} {εn εa lam β₁ β₂ η : ℝ}
    {yStar : Fin d → ℝ} {st₀ : AdamWState d}
    (hd : 0 < d) (hεn : 0 < εn) (hεa : 0 < εa) (hlam : 0 < lam)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hw₀ : ∀ i, |st₀.w i| < 1 / lam)
    (hm₀ : ∀ i, |st₀.m i| ≤ (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn)
    (hv₀ : ∀ i, 0 ≤ st₀.v i)
    (hη_pos : 0 < η) (hη_one : η ≤ 1)
    (hη_init :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
      let Gmax := max G (εa * lam * R / (1 - lam * R))
      let Kδ := 1 / (εa / (Gmax + εa) ^ 2) + 1
      η * ((6 * Kδ / (εa ^ 2 * (1 - β₁))) * vecNormSq (st₀.m - rmsGrad εn yStar st₀.w) +
           (6 * Kδ / (εa ^ 4 * (1 - β₂))) * vecNormSq (st₀.v - vecSq (rmsGrad εn yStar st₀.w))) ≤ 1)
    (hη_step :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
      η * (1 + G / εa) ≤ (R + 1 / lam) / 2 - R)
    (hη_smooth :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let R' := (R + 1 / lam) / 2
      let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
      let Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (d : ℝ)) / εn
      let Gmax := max G (εa * lam * R / (1 - lam * R))
      η * (Lg + εa * lam / (1 - lam * R') ^ 2) ≤ min 1 ((εa ^ 3 / (Gmax + εa) ^ 2) / 4))
    (hη_ema :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa st₀.w + 1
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
    let Ecap := adamwObj (rmsLoss εn yStar) lam εa st₀.w + 1
    let R := adamwBarrierRadius lam εa Ecap
    let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
    let Gmax := max G (εa * lam * R / (1 - lam * R))
    let cpsi := εa / (Gmax + εa) ^ 2
    let tr := adamwTraj β₁ β₂ η lam εa (rmsGrad εn yStar) st₀
    (∀ t i, |((tr t).w) i| < R) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (rmsGrad εn yStar (tr t).w i)) ≤
      4 * Ecap / (η * cpsi * εa ^ 2)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (adamwExecDir β₁ β₂ lam εa (tr t) (rmsGrad εn yStar (tr t).w)) ≤
      (8 / (η * cpsi * εa ^ 2) + 2 / (η * (1 / cpsi + 1))) * Ecap)

theorem rmsGrad_cross_det {d : ℕ} {εn : ℝ} (yStar w : Fin d → ℝ) (i j : Fin d) :
    rmsGrad εn yStar w j * w i - rmsGrad εn yStar w i * w j =
      (Real.sqrt (d : ℝ) / Real.sqrt (inner ℝ (toEuc w) (toEuc w) + (d : ℝ) * εn)) *
        (yStar i * w j - yStar j * w i)

theorem adamw_rmsnormEps_fixed_point_exists {d : ℕ} {εn εa lam : ℝ}
    (hd : 0 < d) (hεn : 0 < εn) (hεa : 0 < εa) (hlam : 0 < lam)
    (yStar : Fin d → ℝ) :
    ∃ w : Fin d → ℝ,
      (∀ i, |w i| < 1 / lam) ∧
      (∀ u, (∀ i, |u i| < 1 / lam) → adamwObj (rmsLoss εn yStar) lam εa w ≤ adamwObj (rmsLoss εn yStar) lam εa u) ∧
      (∀ i, adamwObjGrad (rmsGrad εn yStar) lam εa w i = 0) ∧
      (∀ β₁ β₂ η : ℝ,
        adamwStateStep β₁ β₂ η lam εa ⟨w, rmsGrad εn yStar w, vecSq (rmsGrad εn yStar w)⟩
          (rmsGrad εn yStar w) = ⟨w, rmsGrad εn yStar w, vecSq (rmsGrad εn yStar w)⟩)

theorem adamw_vs_l2_rotational_symmetry_breaking {εn εa lam y₀ y₁ : ℝ}
    (hεn : 0 < εn) (hεa : 0 < εa) (hlam : 0 < lam) (hy₁ : 0 < y₁) (hy : y₁ < y₀) :
    let yStar : Fin 2 → ℝ := ![y₀, y₁]
    (∃ w : Fin 2 → ℝ,
      0 < w 1 ∧ w 1 < w 0 ∧ w 0 < 1 / lam ∧
      w 0 * y₁ < w 1 * y₀ ∧
      (∀ β₁ β₂ η : ℝ,
        adamwStateStep β₁ β₂ η lam εa ⟨w, rmsGrad εn yStar w, vecSq (rmsGrad εn yStar w)⟩
          (rmsGrad εn yStar w) = ⟨w, rmsGrad εn yStar w, vecSq (rmsGrad εn yStar w)⟩)) ∧
    (∀ wL2 : Fin 2 → ℝ,
      (∀ i, rmsGrad εn yStar wL2 i + lam * wL2 i = 0) →
      wL2 0 * y₁ = wL2 1 * y₀)

theorem zero_wd_rmsnormEps_no_aligned_fixed_point {εn c : ℝ} (hεn : 0 < εn) (hc : 0 < c) :
    let yStar : Fin 2 → ℝ := ![1, 1]
    let w : Fin 2 → ℝ := ![c, c]
    vecDot w (rmsGrad εn yStar w) < 0

theorem o45_adamw_rmsnorm_eps_witness :
    let yStar : Fin 2 → ℝ := ![2, 1]
    (∃ η : ℝ, 0 < η ∧
      let Ecap := adamwObj (rmsLoss 1 yStar) (1 / 2) 1 0 + 1
      let R := adamwBarrierRadius (1 / 2) 1 Ecap
      let tr := adamwTraj (1 / 2) (3 / 4) η (1 / 2) 1 (rmsGrad 1 yStar) ⟨0, 0, 0⟩
      R < 2 ∧
      (∀ t i, |((tr t).w) i| < R) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ T : ℕ,
        ∑ t ∈ Finset.range T,
          vecNormSq (fun i => (1 / 2 : ℝ) * (tr t).w i + adamwShrink 1 (rmsGrad 1 yStar (tr t).w i)) ≤ C)) ∧
    (∃ w : Fin 2 → ℝ,
      0 < w 1 ∧ w 1 < w 0 ∧ w 0 < 2 ∧ w 0 < 2 * w 1 ∧
      (∀ β₁ β₂ η : ℝ,
        adamwStateStep β₁ β₂ η (1 / 2) 1 ⟨w, rmsGrad 1 yStar w, vecSq (rmsGrad 1 yStar w)⟩
          (rmsGrad 1 yStar w) = ⟨w, rmsGrad 1 yStar w, vecSq (rmsGrad 1 yStar w)⟩)) ∧
    (∀ wL2 : Fin 2 → ℝ,
      (∀ i, rmsGrad 1 yStar wL2 i + (1 / 2 : ℝ) * wL2 i = 0) →
      wL2 0 = 2 * wL2 1) ∧
    (∀ c : ℝ, 0 < c → vecDot (![c, c] : Fin 2 → ℝ) (rmsGrad 1 (![1, 1] : Fin 2 → ℝ) ![c, c]) < 0)

```

### `A43` — A43 (`A-3` | `A39 × A41`): — Multi-Token Self-Attention Transformer Pre-Norm vs. Post-Norm `RMSNorm_ε` Conditioning & PL Theory
*File*: `TheoryLab/NNSubRiemannian/A43MultiTokenAttnPrePostNorm.lean` (1330 lines | 11 theorems, 11 lemmas, 12 defs)

**Definitions**: `smProb`, `tokMax`, `tokNormSq`, `tokL1`, `attnLogits`, `attnProb`, `attnAvg`, `attnOut`, `rnSeq`, `orthTokens`, `preNormAttnState`, `preNormAttnLoss`

```lean
theorem smProb_l1_sub_le {T : ℕ} (hT : 0 < T) (s s' : Fin T → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hdiff : ∀ j : Fin T, |s' j - s j| ≤ M) :
    ∑ j : Fin T, |smProb s' j - smProb s j| ≤ 2 * M

theorem attnOut_tokMax_le {T d : ℕ} (hT : 0 < T) (B W : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) :
    tokMax hT (attnOut B W Z) ≤ frobNorm W * tokMax hT Z

theorem attnAvg_tokMax_lip {T d : ℕ} (hT : 0 < T) (B : Matrix (Fin d) (Fin d) ℝ)
    (Z Z' : Fin T → Euc d) {R_Z : ℝ} (hRZ : 0 ≤ R_Z)
    (hZ : tokMax hT Z ≤ R_Z) (hZ' : tokMax hT Z' ≤ R_Z) :
    ∀ i : Fin T,
      ‖attnAvg B Z' i - attnAvg B Z i‖ ≤
        (1 + 4 * R_Z ^ 2 * frobNorm B) * tokMax hT (fun j => Z' j - Z j)

theorem attnOut_tokMax_lip {T d : ℕ} (hT : 0 < T) (B W : Matrix (Fin d) (Fin d) ℝ)
    (Z Z' : Fin T → Euc d) {R_Z : ℝ} (hRZ : 0 ≤ R_Z)
    (hZ : tokMax hT Z ≤ R_Z) (hZ' : tokMax hT Z' ≤ R_Z) :
    tokMax hT (fun i => attnOut B W Z' i - attnOut B W Z i) ≤
      frobNorm W * (1 + 4 * R_Z ^ 2 * frobNorm B) * tokMax hT (fun j => Z' j - Z j)

theorem attnOut_param_lipschitz {T d : ℕ} (hT : 0 < T) (B B' W W' : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) {R_Z : ℝ} (hRZ : 0 ≤ R_Z) (hZ : tokMax hT Z ≤ R_Z) :
    tokMax hT (fun i => attnOut B W' Z i - attnOut B W Z i) ≤ frobNorm (W' - W) * R_Z ∧
    tokMax hT (fun i => attnOut B' W Z i - attnOut B W Z i) ≤
      2 * R_Z ^ 3 * frobNorm W * frobNorm (B' - B)

theorem postNorm_attn_jacobian_exp_vanishing {T d L : ℕ} {ε α b_s L_F : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hb : 0 < b_s) (hLF : 0 ≤ L_F)
    (Z_pre : ℕ → Fin T → Euc d)
    (DF : ℕ → (Fin T → Euc d) → (Fin T → Euc d))
    (hnorm_lo : ∀ k < L, ∀ i : Fin T, b_s ^ 2 * (d : ℝ) ≤ ‖Z_pre (k + 1) i‖ ^ 2)
    (hDF_le : ∀ k < L, ∀ v : Fin T → Euc d, tokMax hT (DF k v) ≤ L_F * tokMax hT v) :
    let q : ℝ := (1 + α * L_F) / Real.sqrt (b_s ^ 2 + ε)
    ∀ (ℓ m : ℕ) (v : Fin T → Euc d), ℓ + m ≤ L →
      let recJ : ℕ → (Fin T → Euc d) :=
        Nat.rec v fun j vj =>
          fun i => rmsNormEpsDerivCLM ε (Z_pre (ℓ + j + 1) i) (vj i + α • DF (ℓ + j) vj i)
      tokMax hT (recJ m) ≤ q ^ m * tokMax hT v

theorem postNorm_attn_tanh_saturated_contraction {T : ℕ} (hT : 0 < T)
    (W : Matrix (Fin 2) (Fin 2) ℝ)
    (hW : frobNorm (W - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2)
    (X : Fin T → Euc 2)
    (hX : ∀ i : Fin T, ∀ k : Fin 2, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) :
    let avg : Euc 2 := (T : ℝ)⁻¹ • ∑ j : Fin T, X j
    let post : Fin T → Euc 2 := fun i => X i + matCLM W (tanhVec avg)
    (∀ i : Fin T, ∀ k : Fin 2,
      (4 / 5 : ℝ) ≤ rmsNormEps (1 / 4) (post i) k ∧
      rmsNormEps (1 / 4) (post i) k ≤ 6 / 5) ∧
    (∀ i : Fin T, (133 / 10 : ℝ) ^ 2 * 2 ≤ ‖post i‖ ^ 2) ∧
    (∀ v : Fin T → Euc 2,
      tokMax hT (fun _ => matCLM W (tanhVecDeriv avg ((T : ℝ)⁻¹ • ∑ j : Fin T, v j))) ≤
        (1158 / 100 : ℝ) * tokMax hT v) ∧
    (1 + (1158 / 100 : ℝ)) / Real.sqrt ((133 / 10 : ℝ) ^ 2 + 1 / 4) ≤ 19 / 20

theorem symSoftmax_gram_lower {T : ℕ} (hT : 0 < T) {s : ℝ} (hs : 0 < s) (v : Fin T → ℝ) :
    let a : ℝ := Real.exp s / (Real.exp s + ((T : ℝ) - 1))
    let b : ℝ := 1 / (Real.exp s + ((T : ℝ) - 1))
    let Pv : Fin T → ℝ := fun i => a * v i + b * ∑ j : Fin T, (if j = i then 0 else v j)
    0 < a - b ∧
    (a - b) ^ 2 * (∑ i : Fin T, v i ^ 2) ≤ ∑ i : Fin T, Pv i ^ 2

theorem preNorm_attn_ball_conditioning {T d L : ℕ} {ε R_W M_B : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B)
    (hγ_lt : 2 * R_W * (1 + 4 * (d : ℝ) * M_B) / Real.sqrt ((1 - R_W) ^ 2 + ε) < 1)
    (X₀ : Fin T → Euc d) (hX₀_lo : ∀ i : Fin T, Real.sqrt (d : ℝ) ≤ ‖X₀ i‖)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W) :
    let γ₂ : ℝ := 2 * R_W * (1 + 4 * (d : ℝ) * M_B) / Real.sqrt ((1 - R_W) ^ 2 + ε)
    let X := preNormAttnState ε (1 / (L : ℝ)) B W X₀
    (∀ ℓ ≤ L, ∀ i : Fin T,
      (1 - R_W) * Real.sqrt (d : ℝ) ≤ ‖X ℓ i‖ ∧ ‖X ℓ i‖ ≤ tokMax hT X₀ + R_W * Real.sqrt (d : ℝ)) ∧
    (∀ (ℓ m : ℕ) (X' : Fin T → Euc d), ℓ + m ≤ L →
      let step := fun (Y : Fin T → Euc d) (k : ℕ) =>
        if hk : k < L then fun i => Y i + (1 / (L : ℝ)) • attnOut (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε Y) i
        else Y
      let flow : ℕ → (Fin T → Euc d) → (Fin T → Euc d) := fun r Y =>
        Nat.rec Y (fun j Yj => step Yj (ℓ + j)) r
      (∀ j < m, ∀ i : Fin T, (1 - R_W) * Real.sqrt (d : ℝ) ≤ ‖flow j X' i‖) →
      (1 - γ₂) * tokMax hT (fun i => X' i - X ℓ i) ≤
        tokMax hT (fun i => flow m X' i - flow m (X ℓ) i) ∧
      tokMax hT (fun i => flow m X' i - flow m (X ℓ) i) ≤
        Real.exp γ₂ * tokMax hT (fun i => X' i - X ℓ i))

theorem preNorm_attn_orth_pl_lower {T d L : ℕ} {ε β R_W : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hTd : T ≤ d)
    (hε : 0 < ε) (hβ : 0 < β) (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1)
    (YStar : Fin T → Euc d)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W)
    (hpert :
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let Lφ := 2 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let δZ := (1 + 4 * (d : ℝ) * (β * Real.sqrt (d : ℝ))) * Lφ * R_W * Real.sqrt (d : ℝ)
      Real.sqrt (T : ℝ) * δZ ≤ s₀ * gap / 2) :
    let X₀ := orthTokens hTd
    let B : Fin L → Matrix (Fin d) (Fin d) ℝ := fun _ => β • (1 : Matrix (Fin d) (Fin d) ℝ)
    let X := preNormAttnState ε (1 / (L : ℝ)) B W X₀
    let r : Fin T → Euc d := fun i => X L i - YStar i
    let G : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ =>
      (1 / (L : ℝ)) • ∑ i : Fin T, outerVec (r i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i)
    let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
    let s := β * ((d : ℝ) / (1 + ε))
    let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
    let μ₀ := (s₀ * gap) ^ 2 / 4
    0 < μ₀ ∧
    (2 * μ₀ / (L : ℝ)) * preNormAttnLoss ε B W X₀ YStar ≤ ∑ ℓ : Fin L, frobNorm (G ℓ) ^ 2

theorem a43_multitoken_attn_pre_post_witness :
    (∀ (T : ℕ) (hT : 0 < T),
      (1 + (1158 / 100 : ℝ)) / Real.sqrt ((133 / 10 : ℝ) ^ 2 + 1 / 4) ≤ 19 / 20 ∧
      ∀ (X : Fin T → Euc 2),
        (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
        ∀ i k, (4 / 5 : ℝ) ≤ rmsNormEps (1 / 4) (X i + matCLM ((20 : ℝ) • 1)
          (tanhVec ((T : ℝ)⁻¹ • ∑ j : Fin T, X j))) k ∧
          rmsNormEps (1 / 4) (X i + matCLM ((20 : ℝ) • 1)
          (tanhVec ((T : ℝ)⁻¹ • ∑ j : Fin T, X j))) k ≤ 6 / 5) ∧
    (∀ (L : ℕ) (hL : 0 < L) (YStar : Fin 2 → Euc 2) (W : Fin L → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ ℓ : Fin L, frobNorm (W ℓ) ≤ 1 / 1000) →
      let X₀ := orthTokens (le_refl 2)
      let B : Fin L → Matrix (Fin 2) (Fin 2) ℝ := fun _ => (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let s₀ := Real.sqrt ((2 : ℝ) / (1 + 1 / 4))
      let s := (1 : ℝ) * ((2 : ℝ) / (1 + 1 / 4))
      let gap := (Real.exp s - 1) / (Real.exp s + ((2 : ℝ) - 1))
      let μ₀ := (s₀ * gap) ^ 2 / 4
      0 < μ₀ ∧
      (2 * μ₀ / (L : ℝ)) * preNormAttnLoss (1 / 4) B W X₀ YStar ≤
        ∑ ℓ : Fin L, frobNorm ((1 / (L : ℝ)) • ∑ i : Fin 2,
          outerVec (preNormAttnState (1 / 4) (1 / (L : ℝ)) B W X₀ L i - YStar i)
            (attnAvg (B ℓ) (rnSeq (1 / 4) (preNormAttnState (1 / 4) (1 / (L : ℝ)) B W X₀ ℓ.val)) i)) ^ 2)

```

### `M36` — M36 (`M-2` | `M05 × M31`): — Coercive Regularized-MSE Energy Bounds, ReLU Kink-Crossing Trajectories & Post-Crossing NFA Decay
*File*: `TheoryLab/NNSubRiemannian/M36ReLUKinkAndCoerciveNFA.lean` (1656 lines | 12 theorems, 11 lemmas, 8 defs)

**Definitions**: `relu`, `nlHorizWG`, `regMSE`, `kinkR`, `kinkX`, `kinkY`, `kinkA`, `kinkW`

```lean
theorem regMSE_hasDerivAt_dissipation_subgrad {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : Fin m → Fin N → ℝ} {t : ℝ}
    (ha : ∀ j, HasDerivAt (fun s => a s j)
      (-lam * a t j + ∑ α : Fin N, (y α - nlEval σ (a t) (W t) X α) *
        σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ j k, HasDerivAt (fun s => W s j k)
      (-lam * W t j k +
        nlHorizWG (a t) X g (fun α => y α - nlEval σ (a t) (W t) X α) j k) t)
    (hσz : ∀ j α, HasDerivAt (fun s => σ (nlPreAct (W s) X j α))
      (g j α * ∑ k : Fin d,
        (-lam * W t j k +
          nlHorizWG (a t) X g (fun β => y β - nlEval σ (a t) (W t) X β) j k) * X k α) t) :
    let u : Fin N → ℝ := fun α => y α - nlEval σ (a t) (W t) X α
    let adot : Fin m → ℝ := fun j =>
      -lam * a t j + ∑ α : Fin N, u α * σ (nlPreAct (W t) X j α)
    let Wdot : Matrix (Fin m) (Fin d) ℝ :=
      Matrix.of fun j k => -lam * W t j k + nlHorizWG (a t) X g u j k
    HasDerivAt (fun s => regMSE σ lam X y (a s) (W s))
      (-(∑ j : Fin m, adot j ^ 2) - frobNorm Wdot ^ 2) t

theorem regMSE_piecewise_nonincreasing {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : ℝ → Fin m → Fin N → ℝ} {S : Finset ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁)
    (hσ_cont : Continuous σ)
    (ha_cont : ∀ j, ContinuousOn (fun s => a s j) (Set.Icc t₀ t₁))
    (hW_cont : ∀ j k, ContinuousOn (fun s => W s j k) (Set.Icc t₀ t₁))
    (ha : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, (y α - nlEval σ (a t) (W t) X α) *
          σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ j k,
      HasDerivAt (fun s => W s j k)
        (-lam * W t j k +
          nlHorizWG (a t) X (g t) (fun α => y α - nlEval σ (a t) (W t) X α) j k) t)
    (hσz : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ j α,
      HasDerivAt (fun s => σ (nlPreAct (W s) X j α))
        (g t j α * ∑ k : Fin d,
          (-lam * W t j k +
            nlHorizWG (a t) X (g t) (fun β => y β - nlEval σ (a t) (W t) X β) j k) * X k α) t) :
    regMSE σ lam X y (a t₁) (W t₁) ≤ regMSE σ lam X y (a t₀) (W t₀)

theorem regMSE_coercive_weight_bounds {m d N : ℕ} (σ : ℝ → ℝ) {lam E₀ : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (hE : regMSE σ lam X y a W ≤ E₀) :
    let B : ℝ := Real.sqrt (2 * E₀ / lam)
    (∑ j : Fin m, a j ^ 2) ≤ 2 * E₀ / lam ∧
    frobNorm W ^ 2 ≤ 2 * E₀ / lam ∧
    (∀ mask : Fin m → Bool,
      frobNorm (Matrix.of fun j k => if mask j then W j k else 0) ≤ B) ∧
    (∀ j α, |nlPreAct W X j α| ≤ B * Real.sqrt (∑ k : Fin d, X k α ^ 2))

theorem coercive_smooth_nfa_agop_frob_bound {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    {lam E₀ L₁ L₂ X_max : ℝ} (hlam : 0 < lam) (hX : 0 ≤ X_max)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (hE : regMSE σ lam X y a W ≤ E₀)
    (hσ' : Differentiable ℝ (deriv σ))
    (h0 : deriv σ 0 = 1)
    (hb1 : ∀ ξ : ℝ, |deriv σ ξ| ≤ L₁)
    (hb2 : ∀ ξ : ℝ, |deriv (deriv σ) ξ| ≤ L₂)
    (hXmax : ∀ α : Fin N, Real.sqrt (∑ k : Fin d, X k α ^ 2) ≤ X_max) :
    let B2 : ℝ := 2 * E₀ / lam
    frobNorm (featGram W * featGram W - nlAGOP σ a W X) ≤
      B2 * (frobNorm (nlImbalance a W) + 2 * L₁ * L₂ * (Real.sqrt B2 * X_max) * B2)

theorem imbalance_cross_pattern_hasDerivAt {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : Fin m → Fin N → ℝ} {u : Fin N → ℝ} {t : ℝ} {j₁ j₂ : Fin m}
    (hhom₁ : ∀ α : Fin N, σ (nlPreAct (W t) X j₁ α) = nlPreAct (W t) X j₁ α * g j₁ α)
    (hhom₂ : ∀ α : Fin N, σ (nlPreAct (W t) X j₂ α) = nlPreAct (W t) X j₂ α * g j₂ α)
    (ha₁ : HasDerivAt (fun s => a s j₁)
      (-lam * a t j₁ + ∑ α : Fin N, u α * σ (nlPreAct (W t) X j₁ α)) t)
    (ha₂ : HasDerivAt (fun s => a s j₂)
      (-lam * a t j₂ + ∑ α : Fin N, u α * σ (nlPreAct (W t) X j₂ α)) t)
    (hW₁ : ∀ k, HasDerivAt (fun s => W s j₁ k)
      (-lam * W t j₁ k + nlHorizWG (a t) X g u j₁ k) t)
    (hW₂ : ∀ k, HasDerivAt (fun s => W s j₂ k)
      (-lam * W t j₂ k + nlHorizWG (a t) X g u j₂ k) t) :
    HasDerivAt (fun s => nlImbalance (a s) (W s) j₁ j₂)
      (-(2 * lam) * nlImbalance (a t) (W t) j₁ j₂ +
        ∑ α : Fin N, u α * (g j₁ α - g j₂ α) *
          (a t j₁ * nlPreAct (W t) X j₂ α - a t j₂ * nlPreAct (W t) X j₁ α)) t

theorem shared_pattern_imbalance_wd_decay_Icc {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : ℝ → Fin m → Fin N → ℝ} {u : ℝ → Fin N → ℝ} {S : Finset ℝ} {t₀ t₁ : ℝ}
    {j₁ j₂ : Fin m} (ht : t₀ ≤ t₁)
    (ha_cont : ∀ j, ContinuousOn (fun s => a s j) (Set.Icc t₀ t₁))
    (hW_cont : ∀ j k, ContinuousOn (fun s => W s j k) (Set.Icc t₀ t₁))
    (hhom₁ : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ α,
      σ (nlPreAct (W t) X j₁ α) = nlPreAct (W t) X j₁ α * g t j₁ α)
    (hhom₂ : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ α,
      σ (nlPreAct (W t) X j₂ α) = nlPreAct (W t) X j₂ α * g t j₂ α)
    (hshare : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ α, g t j₁ α = g t j₂ α)
    (ha : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizWG (a t) X (g t) (u t) j k) t) :
    nlImbalance (a t₁) (W t₁) j₁ j₂ =
      Real.exp (-(2 * lam) * (t₁ - t₀)) * nlImbalance (a t₀) (W t₀) j₁ j₂

theorem relu_diagonal_balance_decay_across_kinks {m d N : ℕ} (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : ℝ → Fin m → Fin N → ℝ} {u : ℝ → Fin N → ℝ} {S : Finset ℝ} {t₀ t₁ : ℝ}
    {j : Fin m} (ht : t₀ ≤ t₁)
    (ha_cont : ContinuousOn (fun s => a s j) (Set.Icc t₀ t₁))
    (hW_cont : ∀ k, ContinuousOn (fun s => W s j k) (Set.Icc t₀ t₁))
    (hrelu_g : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ α,
      relu (nlPreAct (W t) X j α) = nlPreAct (W t) X j α * g t j α)
    (ha : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S →
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * relu (nlPreAct (W t) X j α)) t)
    (hW : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizWG (a t) X (g t) (u t) j k) t) :
    nlImbalance (a t₁) (W t₁) j j =
      Real.exp (-(2 * lam) * (t₁ - t₀)) * nlImbalance (a t₀) (W t₀) j j

theorem dead_neuron_trapping_relu {m d N : ℕ} (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : ℝ → Fin m → Fin N → ℝ} {u : ℝ → Fin N → ℝ} {S : Finset ℝ} {t₀ t₁ : ℝ}
    {j : Fin m} (_ht : t₀ ≤ t₁)
    (hinit : ∀ α : Fin N, nlPreAct (W t₀) X j α < 0)
    (ha_cont : ContinuousOn (fun s => a s j) (Set.Icc t₀ t₁))
    (hW_cont : ∀ k, ContinuousOn (fun s => W s j k) (Set.Icc t₀ t₁))
    (hg_neg : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ α,
      nlPreAct (W t) X j α < 0 → g t j α = 0)
    (ha : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S →
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * relu (nlPreAct (W t) X j α)) t)
    (hW : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizWG (a t) X (g t) (u t) j k) t) :
    ∀ t ∈ Set.Icc t₀ t₁,
      (∀ α : Fin N, nlPreAct (W t) X j α < 0) ∧
      a t j = Real.exp (-lam * (t - t₀)) * a t₀ j ∧
      (∀ k : Fin d, W t j k = Real.exp (-lam * (t - t₀)) * W t₀ j k)

theorem coercive_post_crossing_mixed_nfa_decay {m d N : ℕ} (hN : 0 < N)
    {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ) (isActive : Fin m → Bool)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : ℝ → Fin m → Fin N → ℝ} {S : Finset ℝ} {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ t₁)
    (ha_cont : ∀ j, ContinuousOn (fun s => a s j) (Set.Icc 0 t₁))
    (hW_cont : ∀ j k, ContinuousOn (fun s => W s j k) (Set.Icc 0 t₁))
    (hg_pos : ∀ t ∈ Set.Ioo 0 t₁, t ∉ S → ∀ j α,
      0 < nlPreAct (W t) X j α → g t j α = 1)
    (hg_neg : ∀ t ∈ Set.Ioo 0 t₁, t ∉ S → ∀ j α,
      nlPreAct (W t) X j α < 0 → g t j α = 0)
    (ha : ∀ t ∈ Set.Ioo 0 t₁, t ∉ S → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, (y α - nlEval relu (a t) (W t) X α) *
          relu (nlPreAct (W t) X j α)) t)
    (hW : ∀ t ∈ Set.Ioo 0 t₁, t ∉ S → ∀ j k,
      HasDerivAt (fun s => W s j k)
        (-lam * W t j k +
          nlHorizWG (a t) X (g t) (fun α => y α - nlEval relu (a t) (W t) X α) j k) t)
    (hσz : ∀ t ∈ Set.Ioo 0 t₁, t ∉ S → ∀ j α,
      HasDerivAt (fun s => relu (nlPreAct (W s) X j α))
        (g t j α * ∑ k : Fin d,
          (-lam * W t j k +
            nlHorizWG (a t) X (g t) (fun β => y β - nlEval relu (a t) (W t) X β) j k) * X k α) t)
    (hact : ∀ j, isActive j = true → ∀ t ∈ Set.Icc t₀ t₁, ∀ α, 0 < nlPreAct (W t) X j α)
    (hdead_init : ∀ j, isActive j = false → ∀ α, nlPreAct (W t₀) X j α < 0) :
    let B2 : ℝ := 2 * regMSE relu lam X y (a 0) (W 0) / lam
    let W_A : ℝ → Matrix (Fin m) (Fin d) ℝ :=
      fun t => Matrix.of fun j k => if isActive j then W t j k else 0
    let W_D0 : Matrix (Fin m) (Fin d) ℝ :=
      Matrix.of fun j k => if isActive j then 0 else W t₀ j k
    let C_A0 : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun j₁ j₂ =>
        if isActive j₁ && isActive j₂ then nlImbalance (a t₀) (W t₀) j₁ j₂ else 0
    let G_D0 : Matrix (Fin d) (Fin d) ℝ := featGram W_D0
    (∀ t ∈ Set.Icc t₀ t₁,
      featGram (W t) * featGram (W t) - nlAGOP relu (a t) (W t) X =
        Real.exp (-(2 * lam) * (t - t₀)) •
          ((W_A t)ᵀ * C_A0 * W_A t + featGram (W_A t) * G_D0 + G_D0 * featGram (W_A t) +
            Real.exp (-(2 * lam) * (t - t₀)) • (G_D0 * G_D0))) ∧
    (∀ t ∈ Set.Icc t₀ t₁,
      frobNorm (featGram (W t) * featGram (W t) - nlAGOP relu (a t) (W t) X) ≤
        Real.exp (-(2 * lam) * (t - t₀)) *
          (B2 * frobNorm C_A0 + 2 * B2 * frobNorm G_D0 + frobNorm G_D0 ^ 2))

theorem relu_autonomous_kink_crossing_exact :
    ∃ tstar : ℝ,
      tstar ∈ Set.Ioo 0 (Real.log (3 / 2)) ∧
      nlPreAct (kinkW tstar) kinkX 0 1 = 0 ∧
      (∀ t : ℝ, 0 < nlPreAct (kinkW t) kinkX 0 0) ∧
      (∀ t ∈ Set.Ico 0 tstar, nlPreAct (kinkW t) kinkX 0 1 < 0) ∧
      (∀ t, tstar < t → 0 < nlPreAct (kinkW t) kinkX 0 1) ∧
      (∀ t ∈ Set.Ico 0 tstar,
        HasDerivAt (fun s => kinkA s 0)
          (-1 * kinkA t 0 + ∑ α : Fin 2, (kinkY α - nlEval relu (kinkA t) (kinkW t) kinkX α) *
            relu (nlPreAct (kinkW t) kinkX 0 α)) t ∧
        ∀ k : Fin 2, HasDerivAt (fun s => kinkW s 0 k)
          (-1 * kinkW t 0 k + nlHorizW relu (kinkA t) (kinkW t) kinkX
            (fun α => kinkY α - nlEval relu (kinkA t) (kinkW t) kinkX α) 0 k) t) ∧
      (∀ t : ℝ, nlImbalance (kinkA t) (kinkW t) 0 0 = (9 / 4 : ℝ) * Real.exp (-2 * t)) ∧
      regMSE relu 1 kinkX kinkY (kinkA 0) (kinkW 0) = 181 / 8 ∧
      regMSE relu 1 kinkX kinkY (kinkA tstar) (kinkW tstar) <
        regMSE relu 1 kinkX kinkY (kinkA 0) (kinkW 0)

theorem relu_post_crossing_positive_cone_invariance {tstar t₁ : ℝ}
    (ht : tstar < t₁)
    (hE_star : regMSE relu 1 kinkX kinkY (kinkA tstar) (kinkW tstar) ≤ 181 / 8)
    {a : ℝ → Fin 1 → ℝ} {W : ℝ → Matrix (Fin 1) (Fin 2) ℝ}
    (ha_init : a tstar = kinkA tstar)
    (hW_init : W tstar = kinkW tstar)
    (ha_cont : ContinuousOn (fun s => a s 0) (Set.Icc tstar t₁))
    (hW_cont : ∀ k : Fin 2, ContinuousOn (fun s => W s 0 k) (Set.Icc tstar t₁))
    (hlaunch : ∃ δ : ℝ, 0 < δ ∧ tstar + δ ≤ t₁ ∧
      ∀ s ∈ Set.Ioo tstar (tstar + δ),
        0 < a s 0 ∧ 0 < nlPreAct (W s) kinkX 0 0 ∧ 0 < nlPreAct (W s) kinkX 0 1)
    (ha_ode : ∀ s ∈ Set.Ioo tstar t₁,
      0 < nlPreAct (W s) kinkX 0 0 → 0 < nlPreAct (W s) kinkX 0 1 →
      HasDerivAt (fun τ => a τ 0)
        (-1 * a s 0 + ∑ α : Fin 2, (kinkY α - nlEval relu (a s) (W s) kinkX α) *
          relu (nlPreAct (W s) kinkX 0 α)) s)
    (hW_ode : ∀ s ∈ Set.Ioo tstar t₁,
      0 < nlPreAct (W s) kinkX 0 0 → 0 < nlPreAct (W s) kinkX 0 1 →
      ∀ k : Fin 2, HasDerivAt (fun τ => W τ 0 k)
        (-1 * W s 0 k + nlHorizW relu (a s) (W s) kinkX
          (fun α => kinkY α - nlEval relu (a s) (W s) kinkX α) 0 k) s) :
    ∀ t ∈ Set.Ioc tstar t₁,
      (0 < a t 0 ∧ 0 < nlPreAct (W t) kinkX 0 0 ∧ 0 < nlPreAct (W t) kinkX 0 1) ∧
      featGram (W t) * featGram (W t) - nlAGOP relu (a t) (W t) kinkX =
        Real.exp (-2 * (t - tstar)) • ((W t)ᵀ * nlImbalance (a tstar) (W tstar) * W t) ∧
      frobNorm (featGram (W t) * featGram (W t) - nlAGOP relu (a t) (W t) kinkX) ≤
        (181 / 4) * (9 / 4) * Real.exp (-2 * t)

theorem relu_kink_offdiag_imbalance_generation_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
    let a₀ : Fin 2 → ℝ := ![1, -2]
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -3 / 2], ![-1 / 2, 1]]
    let u₀ : Fin 2 → ℝ := ![2, 2]
    nlImbalance a₀ W₀ 0 1 = 0 ∧
    (0 < nlPreAct W₀ X 0 0 ∧ nlPreAct W₀ X 0 1 < 0) ∧
    (nlPreAct W₀ X 1 0 < 0 ∧ 0 < nlPreAct W₀ X 1 1) ∧
    ∀ (a : ℝ → Fin 2 → ℝ) (W : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      a 0 = a₀ → W 0 = W₀ →
      (∀ j, HasDerivAt (fun s => a s j)
        (-1 * a 0 j + ∑ α : Fin 2, u₀ α * relu (nlPreAct (W 0) X j α)) 0) →
      (∀ j k, HasDerivAt (fun s => W s j k)
        (-1 * W 0 j k + nlHorizW relu (a 0) (W 0) X u₀ j k) 0) →
      HasDerivAt (fun s => nlImbalance (a s) (W s) 0 1) 4 0

```

### `D42` — D42 (`D-4` | `D39 × M16 × D09`): — Anisotropic `Σ ≠ I_p` High-Dimensional Ridge & Ridgeless Double Descent — via the Silverstein Fixed-Point Equation & Spiked-Tail Benign Overfitti
*File*: `TheoryLab/NNSubRiemannian/D42AnisotropicDoubleDescent.lean` (886 lines | 13 theorems, 4 lemmas, 6 defs)

**Definitions**: `silvF`, `silvG`, `silvD`, `anisoBias`, `anisoVar`, `anisoRisk`

```lean
theorem silvD_gt_mul_silvF {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    v * silvF s γ v < silvD s γ v

theorem silvF_eq_unique {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ lam v1 v2 : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hv1 : 0 < v1) (hv2 : 0 < v2)
    (h1 : silvF s γ v1 = lam) (h2 : silvF s γ v2 = lam) :
    v1 = v2

theorem silvF_exists_unique {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    ∃! v : ℝ, 0 < v ∧ silvF s γ v = lam

theorem silv_eq_d39_of_iso {p : ℕ} (hp : 0 < p) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    silvF (fun _ : Fin p => (1 : ℝ)) γ (D39DoubleDescent.mpCompNeg γ lam) = lam ∧
    silvD (fun _ : Fin p => (1 : ℝ)) γ (D39DoubleDescent.mpCompNeg γ lam) =
      D39DoubleDescent.mpDenom γ (D39DoubleDescent.mpCompNeg γ lam) /
        (1 + D39DoubleDescent.mpCompNeg γ lam) ^ 2

theorem silvV_strictAnti_lam {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ lam1 lam2 v1 v2 : ℝ} (hγ : 0 < γ) (hlam1 : 0 ≤ lam1) (hlt : lam1 < lam2)
    (hv1 : 0 < v1) (hv2 : 0 < v2)
    (h1 : silvF s γ v1 = lam1) (h2 : silvF s γ v2 = lam2) :
    v2 < v1

theorem aniso_eq_d39_of_iso {p : ℕ} (hp : 0 < p) (β : Fin p → ℝ) {γ σ r lam : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hr : ∑ k : Fin p, β k ^ 2 = r ^ 2) :
    let v := D39DoubleDescent.mpCompNeg γ lam
    anisoBias (fun _ : Fin p => (1 : ℝ)) β γ v = D39DoubleDescent.hdRidgeBias γ lam r ∧
    anisoVar (fun _ : Fin p => (1 : ℝ)) γ σ v = D39DoubleDescent.hdRidgeVar γ lam σ

theorem anisoRisk_exact_decomp {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ σ r lam v : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hv : 0 < v) (hFv : silvF s γ v = lam) :
    anisoRisk s (fun _ => r / Real.sqrt (p : ℝ)) γ σ v =
      r ^ 2 / (γ * v) - σ ^ 2 + (σ ^ 2 - r ^ 2 * lam / γ) * (silvD s γ v)⁻¹

theorem anisoRisk_unique_opt_sigma_indep {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ σ r lam v lamStar vStar : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hr : 0 < r)
    (hlam : 0 < lam) (hv : 0 < v) (hFv : silvF s γ v = lam)
    (hlamStar : lamStar = γ * σ ^ 2 / r ^ 2)
    (hvStar : 0 < vStar) (hFvStar : silvF s γ vStar = lamStar) :
    let R := fun _ w => anisoRisk s (fun _ => r / Real.sqrt (p : ℝ)) γ σ w
    R lamStar vStar = r ^ 2 / (γ * vStar) - σ ^ 2 ∧
    (lam ≠ lamStar → R lamStar vStar < R lam v)

theorem aniso_underparam_var_universal {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun v => silvD s γ v) atTop (𝓝 (1 - γ)) ∧
    Tendsto (fun v => anisoVar s γ σ v) atTop (𝓝 (σ ^ 2 * γ / (1 - γ)))

theorem aniso_pole_at_gamma_one {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun v => silvD s 1 v) atTop (𝓝[>] 0) ∧
    Tendsto (fun v => anisoVar s 1 σ v) atTop atTop

theorem aniso_overparam_root_exists_unique {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ : ℝ} (hγ : 1 < γ) :
    ∃! v₀ : ℝ, 0 < v₀ ∧ silvF s γ v₀ = 0 ∧ 0 < silvD s γ v₀

theorem bartlett_spiked_tail_benign_overfitting (n : ℕ) (hn : 5 ≤ n)
    {r σ : ℝ} (hr : 0 < r) (_hσ : 0 < σ) :
    let p : ℕ := 1 + n ^ 2
    let γ : ℝ := (p : ℝ) / (n : ℝ)
    let s : Fin p → ℝ := fun k => if k.val = 0 then 1 else ((n : ℝ) ^ 2)⁻¹
    let β : Fin p → ℝ := fun k => if k.val = 0 then r else 0
    ∃ v₀ : ℝ,
      0 < v₀ ∧ silvF s γ v₀ = 0 ∧ 0 < silvD s γ v₀ ∧
      anisoBias s β γ v₀ ≤ 2 * r ^ 2 / (n : ℝ) ^ 2 ∧
      anisoVar s γ σ v₀ ≤ 5 * σ ^ 2 / (n : ℝ) ∧
      anisoRisk s β γ σ v₀ ≤ 2 * r ^ 2 / (n : ℝ) ^ 2 + 5 * σ ^ 2 / (n : ℝ) ∧
      r ^ 2 * (1 - 1 / (n : ℝ)) ≤ r ^ 2 * (1 - 1 / γ)

theorem d42_anisotropic_double_descent_witness :
    (∀ lam v lamStar vStar : ℝ,
      let s : Fin 2 → ℝ := ![1, 4]
      0 < lam → 0 < v → silvF s 1 v = lam →
      lamStar = 1 → 0 < vStar → silvF s 1 vStar = lamStar →
      lam ≠ lamStar →
      anisoRisk s (fun _ => 1 / Real.sqrt 2) 1 1 vStar <
        anisoRisk s (fun _ => 1 / Real.sqrt 2) 1 1 v) ∧
    (∃ v₀ : ℝ,
      let p : ℕ := 1 + 16 ^ 2
      let γ : ℝ := (p : ℝ) / 16
      let s : Fin p → ℝ := fun k => if k.val = 0 then 1 else ((16 : ℝ) ^ 2)⁻¹
      let β : Fin p → ℝ := fun k => if k.val = 0 then 1 else 0
      0 < v₀ ∧ silvF s γ v₀ = 0 ∧
      anisoRisk s β γ 1 v₀ ≤ 41 / 128 ∧
      (15 / 16 : ℝ) ≤ D39DoubleDescent.ridgelessRisk γ 1 1)

```

### `O44` — O44 (`O-1` | `O07 × E08 × O41`): — Momentum-`Muon` Non-Convex Stationarity, Non-Aligned `[A, R₀] ≠ 0` Global Convergence — & Exact `2×2` Polar Stall-Cone / Symmetry-Breaking Phase 
*File*: `TheoryLab/NNSubRiemannian/O44NonAlignedAndMomentumMuon.lean` (1226 lines | 9 theorems, 14 lemmas, 12 defs)

**Definitions**: `frobNormSq`, `sgnR`, `matQuadLoss`, `u2`, `v2`, `p2`, `q2`, `rotPart`, `refPart`, `rPlus`, `rMinus`, `muon2Step`

```lean
theorem momentum_muon_stationarity_rate {m n T : ℕ} (hT : 0 < T)
    {β η L_spec Δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη : 0 < η) (hL : 0 < L_spec) (hΔ : 0 < Δ)
    (G M P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (S SG : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (PG : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (fVal : ℕ → ℝ) (fStar : ℝ)
    (hΔ_ge : fVal 0 - fStar ≤ Δ) (hf_lo : fStar ≤ fVal T)
    (hM_rec : ∀ t < T, M (t + 1) = β • M t + G t)
    (hpolM : ∀ t ≤ T, IsRectPolar (M t) (P t) (S t))
    (hpolG : ∀ t < T, IsRectPolar (G t) (PG t) (SG t))
    (hsmooth : ∀ t < T,
      fVal (t + 1) ≤ fVal t - η * frobInner (G t) (P (t + 1)) + (L_spec / 2) * η ^ 2) :
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Matrix.trace (S (t + 1)) ≤
      (1 - β)⁻¹ * (Δ / (η * (T : ℝ)) + (L_spec / 2) * η + β * Matrix.trace (S 0) / (T : ℝ))) ∧
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Matrix.trace (SG t) ≤
      ((1 + β) / (1 - β)) * (Δ / (η * (T : ℝ)) + (L_spec / 2) * η) +
        (2 * β / ((1 - β) * (T : ℝ))) * Matrix.trace (S 0)) ∧
    (M 0 = 0 → η = Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) →
      ∃ t < T, Matrix.trace (SG t) ≤
        ((1 + β) / (1 - β)) * Real.sqrt (2 * L_spec * Δ / (T : ℝ)))

theorem momentum_muon_orth_equivariant {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1)
    (β η : ℝ)
    (W G M P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (W' M' P' : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hW0 : W' 0 = U * W 0 * Vᵀ) (hM0 : M' 0 = U * M 0 * Vᵀ)
    (hM_rec : ∀ t, M (t + 1) = β • M t + G t)
    (hM'_rec : ∀ t, M' (t + 1) = β • M' t + U * G t * Vᵀ)
    (hW_rec : ∀ t, W (t + 1) = W t - η • P (t + 1))
    (hW'_rec : ∀ t, W' (t + 1) = W' t - η • P' (t + 1))
    (hpol : ∀ t, IsRectPolar (M (t + 1)) (P (t + 1)) (S (t + 1)))
    (hP'_eq : ∀ t, P' (t + 1) = U * P (t + 1) * Vᵀ) :
    ∀ t : ℕ,
      M' t = U * M t * Vᵀ ∧ W' t = U * W t * Vᵀ ∧
      IsRectPolar (M' (t + 1)) (P' (t + 1)) (V * S (t + 1) * Vᵀ) ∧
      Matrix.trace (V * S (t + 1) * Vᵀ) = Matrix.trace (S (t + 1))

theorem momentum_muon_aniso_kappa_free {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (η : ℕ → ℝ) (r0 : ℝ) (t : ℕ) :
    let step (c : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
      let m' := β * p.2 + c * p.1
      (p.1 - η k * sgnR m', m')
    let run (c : ℝ) : ℕ → ℝ × ℝ := Nat.rec (r0, 0) (fun k p => step c k p)
    (run a t).1 = (run b t).1 ∧ b * (run a t).2 = a * (run b t).2

theorem muon_nonaligned_quad_global_exp_conv {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Matrix (Fin m) (Fin m) ℝ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hAsym : Aᵀ = A)
    (hA_lo : ∀ v : Fin m → ℝ, μ * dotProduct v v ≤ dotProduct v (A.mulVec v))
    (hA_hi : ∀ v : Fin m → ℝ, dotProduct v (A.mulVec v) ≤ L * dotProduct v v)
    (R : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hpol : ∀ t, IsRectPolar (A * R t) (P t) (S t))
    (hstep : ∀ t,
      let rMin : ℝ := (min m n : ℝ)
      let q : ℝ := Real.sqrt (max (1 - 3 * μ / (4 * L * rMin)) (1 / 4))
      let η : ℝ := (Real.sqrt (2 * μ) / (2 * L * rMin)) * Real.sqrt (matQuadLoss A (R 0)) * q ^ t
      R (t + 1) = R t - η • P t) :
    let rMin : ℝ := (min m n : ℝ)
    let q : ℝ := Real.sqrt (max (1 - 3 * μ / (4 * L * rMin)) (1 / 4))
    q < 1 ∧ ∀ t : ℕ,
      matQuadLoss A (R t) ≤ q ^ (2 * t) * matQuadLoss A (R 0) ∧
      frobNorm (R t) ≤ Real.sqrt (2 / μ) * q ^ t * Real.sqrt (matQuadLoss A (R 0))

theorem mat2_polar_of_det_pos (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0) :
    let P := (rPlus M)⁻¹ • rotPart M
    IsRectPolar M P (Pᵀ * M) ∧ Pᵀ * P = 1 ∧ P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1

theorem mat2_polar_of_det_neg (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 < 0) :
    let P := (rMinus M)⁻¹ • refPart M
    IsRectPolar M P (Pᵀ * M) ∧ Pᵀ * P = 1 ∧ P 0 0 * P 1 1 - P 0 1 * P 1 0 = -1

theorem muon_2x2_breaks_symmetry_from_symm {a b η : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b < a)
    (hη : 0 < η) (R0 : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : R0ᵀ = R0) (hdet : 0 < R0 0 0 * R0 1 1 - R0 0 1 * R0 1 0) (hoff : R0 0 1 ≠ 0) :
    let R1 := muon2Step a b η R0
    R1ᵀ ≠ R1 ∧ v2 R1 ≠ 0

theorem muon_2x2_det_pos_freezes_anisotropy_and_hits_zero {a b η : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : b < a)
    (R0 : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet0 : 0 < R0 0 0 * R0 1 1 - R0 0 1 * R0 1 0)
    (hrm0 : 0 < rMinus R0)
    (hη_pos : 0 < η) (hη_ub : η ≤ 2 * b * rMinus R0 / (a + b)) :
    let c := (a + b) / 2
    let s := (a - b) / 2
    let uStar := -(s / c) * p2 R0
    let vStar := (s / c) * q2 R0
    let d := fun R : Matrix (Fin 2) (Fin 2) ℝ =>
      Real.sqrt ((u2 R - uStar) ^ 2 + (v2 R - vStar) ^ 2)
    let R := fun t : ℕ => (muon2Step a b η)^[t] R0
    (∀ t : ℕ, (∀ k ≤ t, 0 < (R k) 0 0 * (R k) 1 1 - (R k) 0 1 * (R k) 1 0) →
      p2 (R t) = p2 R0 ∧ q2 (R t) = q2 R0 ∧ d (R t) = d R0 - (t : ℝ) * η) ∧
    (∃ t ≤ Nat.ceil (d R0 / η), (R t) 0 0 * (R t) 1 1 - (R t) 0 1 * (R t) 1 0 ≤ 0)

theorem o44_nonaligned_and_momentum_muon_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let R0 : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
    let G0 : Matrix (Fin 2) (Fin 2) ℝ := A * R0
    let P0 : Matrix (Fin 2) (Fin 2) ℝ := (rPlus G0)⁻¹ • rotPart G0
    (A * R0 ≠ R0 * A) ∧
    (R0ᵀ = R0) ∧
    (IsRectPolar G0 P0 (P0ᵀ * G0) ∧ P0 0 0 * P0 1 1 - P0 0 1 * P0 1 0 = 1) ∧
    ((muon2Step 4 1 (2 / 5) R0)ᵀ ≠ muon2Step 4 1 (2 / 5) R0) ∧
    (p2 (muon2Step 4 1 (2 / 5) R0) = 0 ∧ q2 (muon2Step 4 1 (2 / 5) R0) = 1) ∧
    (∃ t ≤ Nat.ceil (Real.sqrt ((2 : ℝ) ^ 2 + (-3 / 5 : ℝ) ^ 2) / (2 / 5)),
      let Rt := (muon2Step 4 1 (2 / 5))^[t] R0
      Rt 0 0 * Rt 1 1 - Rt 0 1 * Rt 1 0 ≤ 0) ∧
    (∀ t : ℕ,
      let run (c : ℝ) : ℕ → ℝ × ℝ :=
        Nat.rec (1, 0) (fun _ p => let m' := (9 / 10 : ℝ) * p.2 + c * p.1; (p.1 - (1 / 4) * sgnR m', m'))
      (run 100 t).1 = (run 1 t).1)

```

### `A42` — A42 (`A-5` | `A07 × A40`): Multi-Token Input-Dependent Soft-Mixture MoE — & Data-Dependent Selective-SSM (Mamba) Copy-With-Distractors Training Trajectories
*File*: `TheoryLab/NNSubRiemannian/A42MultiTokenMoEAndSelectiveSSM.lean` (1374 lines | 16 theorems, 7 lemmas, 15 defs)

**Definitions**: `mtMoeProb`, `mtMoePred`, `mtMoeAvgLoad`, `mtMoeTaskLoss`, `mtMoeBatchAuxLoss`, `switchX`, `switchY`, `moe2Step`, `ltiState`, `ltiCopyLoss`, `selSigmoid`, `selState`, `selCopyLoss`, `selCopyGrad`, `selStep`

```lean
theorem mtMoeBatchAuxLoss_bounds {N E d : ℕ} (hN : 0 < N) (hE : 0 < E)
    (R : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) :
    1 ≤ mtMoeBatchAuxLoss R x ∧ mtMoeBatchAuxLoss R x ≤ (E : ℝ)

theorem hasDerivAt_mtMoeTaskLoss_expert {N E d : ℕ}
    (R W : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => mtMoeTaskLoss R (Function.update W e₀ (Function.update (W e₀) k₀ t)) x y)
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ * x i k₀)
      (W e₀ k₀)

theorem hasDerivAt_mtMoeTaskLoss_router {N E d : ℕ} (hE : 0 < E)
    (R W : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => mtMoeTaskLoss (Function.update R e₀ (Function.update (R e₀) k₀ t)) W x y)
      ((N : ℝ)⁻¹ * ∑ i : Fin N,
        (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ *
          (dotProduct (W e₀) (x i) - mtMoePred R W x i) * x i k₀)
      (R e₀ k₀)

theorem hasDerivAt_mtMoeBatchAuxLoss_router {N E d : ℕ} (hE : 0 < E)
    (R : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => (2 : ℝ)⁻¹ *
        mtMoeBatchAuxLoss (Function.update R e₀ (Function.update (R e₀) k₀ t)) x)
      (((E : ℝ) / (N : ℝ)) * ∑ i : Fin N,
        mtMoeProb R x i e₀ *
          (mtMoeAvgLoad R x e₀ - ∑ a : Fin E, mtMoeAvgLoad R x a * mtMoeProb R x i a) * x i k₀)
      (R e₀ k₀)

theorem dense_linear_task_switch_lower (ws wc b : ℝ) :
    (2 * (4 : ℝ))⁻¹ * ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2 =
      (2 : ℝ)⁻¹ * (ws ^ 2 + wc ^ 2 + b ^ 2 + 1) ∧
    (2 : ℝ)⁻¹ ≤ (2 * (4 : ℝ))⁻¹ *
      ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2

theorem moe2_task_switch_exact (β w : ℝ) :
    let R : Fin 2 → Fin 2 → ℝ := ![![0, β], ![0, -β]]
    let W : Fin 2 → Fin 2 → ℝ := ![![w, 0], ![-w, 0]]
    (∀ e : Fin 2, mtMoeAvgLoad R switchX e = (1 / 2 : ℝ)) ∧
    mtMoeBatchAuxLoss R switchX = 1 ∧
    mtMoeTaskLoss R W switchX switchY = (2 : ℝ)⁻¹ * (Real.tanh β * w - 1) ^ 2

theorem moe2_zero_wd_global_exp_conv {η β₀ w₀ : ℝ}
    (hβ₀ : 0 < β₀) (hw₀ : 0 ≤ w₀) (hr₀ : Real.tanh β₀ * w₀ ≤ 1)
    (hη_pos : 0 < η) (hη_ub : η * ((Real.tanh β₀)⁻¹ + 1) ^ 2 ≤ 1) (t : ℕ) :
    let p := (moe2Step η 0)^[t] (β₀, w₀)
    let τ₀ := Real.tanh β₀
    β₀ ≤ p.1 ∧ w₀ ≤ p.2 ∧ 0 ≤ 1 - Real.tanh p.1 * p.2 ∧
    1 - Real.tanh p.1 * p.2 ≤ (1 - η * τ₀ ^ 2) ^ t * (1 - τ₀ * w₀) ∧
    (2 : ℝ)⁻¹ * (Real.tanh p.1 * p.2 - 1) ^ 2 ≤
      (1 - η * τ₀ ^ 2) ^ (2 * t) * ((2 : ℝ)⁻¹ * (τ₀ * w₀ - 1) ^ 2)

theorem moe2_with_wd_hard_routing_emergence {η lamW β₀ w₀ : ℝ}
    (hβ₀ : 1 ≤ β₀) (hlam0 : 0 < lamW) (hlam1 : lamW ≤ 1 / 4)
    (hw₀ : 1 / 2 ≤ w₀) (hr₀ : lamW / 4 ≤ 1 - Real.tanh β₀ * w₀)
    (hη_pos : 0 < η) (hη_ub : η ≤ lamW / 16) (t : ℕ) :
    let p := (moe2Step η lamW)^[t] (β₀, w₀)
    1 ≤ p.1 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 4 / 3 ∧
    lamW / 4 ≤ 1 - Real.tanh p.1 * p.2 ∧
    Real.exp (2 * β₀) + (η * lamW / 4) * (t : ℝ) ≤ Real.exp (2 * p.1) ∧
    1 - (Real.exp (2 * β₀) + (η * lamW / 4) * (t : ℝ))⁻¹ ≤ moeRouter ![p.1, -p.1] 0

theorem ltiCopyLoss_exact (T : ℕ) (a b : ℝ) :
    ltiCopyLoss T a b = (b * a ^ T - 1) ^ 2 + b ^ 2 * ∑ k : Fin T, a ^ (2 * k.val)

theorem lti_stable_copy_loss_lower (T : ℕ) (a b : ℝ) (ha : |a| ≤ 1) :
    (T : ℝ) / ((T : ℝ) + 1) ≤ ltiCopyLoss T a b

theorem lti_unstable_sensitivity_blowup (T : ℕ) {a b : ℝ} (hb : b * a ^ T = 1) (s : ℝ) :
    |ltiState (2 * T) a b s (fun _ => 0) - ltiState (2 * T) a b (-s) (fun _ => 0)| =
      2 * |a| ^ T * |s|

theorem selState_bibo_stable (T : ℕ) (α s : ℝ) (d : Fin T → ℝ)
    (hs : |s| ≤ 1) (hd : ∀ k : Fin T, |d k| ≤ 1) :
    |selState T α s d| ≤ 1

theorem selCopyLoss_exact (T : ℕ) (α : ℝ) :
    let p := selSigmoid α
    selCopyLoss T α = (1 - p ^ (T + 1)) ^ 2 + ((1 - p) / (1 + p)) * (1 - p ^ (2 * T))

theorem hasDerivAt_selCopyLoss (T : ℕ) (hT : 1 ≤ T) (α : ℝ) :
    HasDerivAt (selCopyLoss T) (selCopyGrad T α) α ∧ selCopyGrad T α < 0

theorem sel_ssm_gd_global_convergence (T : ℕ) (hT : 1 ≤ T) {η α₀ : ℝ}
    (hη : 0 < η) (hα₀ : 0 ≤ α₀) (t : ℕ) :
    let α := (selStep T η)^[t] α₀
    α₀ ≤ α ∧
    Real.exp (2 * α₀) + (η / 8) * (t : ℝ) ≤ Real.exp (2 * α) ∧
    1 - selSigmoid α ≤ (Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ)))⁻¹ ∧
    selCopyLoss T α ≤ (((T : ℝ) + 1) ^ 2 + 1) /
      Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ))

theorem a42_mtmoe_and_selssm_witness :
    (∀ ws wc b : ℝ, (2 : ℝ)⁻¹ ≤ (2 * (4 : ℝ))⁻¹ *
      ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2) ∧
    (∀ t : ℕ,
      let p := (moe2Step (1 / 16) 0)^[t] (1, 1 / 2)
      mtMoeBatchAuxLoss ![![0, p.1], ![0, -p.1]] switchX = 1 ∧
      (2 : ℝ)⁻¹ * (Real.tanh p.1 * p.2 - 1) ^ 2 ≤
        (1 - (9 / 256 : ℝ)) ^ (2 * t) * ((2 : ℝ)⁻¹ * (Real.tanh 1 * (1 / 2) - 1) ^ 2)) ∧
    (∀ t : ℕ,
      let p := (moe2Step (1 / 64) (1 / 4))^[t] (1, 1 / 2)
      1 - (Real.exp 2 + (t : ℝ) / 1024)⁻¹ ≤ moeRouter ![p.1, -p.1] 0) ∧
    (∀ a b : ℝ, |a| ≤ 1 → (10 / 11 : ℝ) ≤ ltiCopyLoss 10 a b) ∧
    (∀ t : ℕ,
      let α := (selStep 10 1)^[t] 0
      (∀ s d, |s| ≤ 1 → (∀ k : Fin 10, |d k| ≤ 1) → |selState 10 α s d| ≤ 1) ∧
      selCopyLoss 10 α ≤ (122 : ℝ) / Real.sqrt (1 + (t : ℝ) / 8)) ∧
    (∃ t : ℕ, selCopyLoss 10 ((selStep 10 1)^[t] 0) < (1 / 2 : ℝ))

```
