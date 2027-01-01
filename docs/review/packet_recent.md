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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `499ea1d`, committed `2027-01-01 13:30:54 +0000`)
- **Generated**: `2027-01-01 13:36 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 342 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `342` Lean files (`361,821` lines), **`2483`** public `theorem` declarations, **`1838`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=52 (Architecture) | `O`=61 (Optimizers) | `D`=54 (Dynamics & Generalization) | `M`=49 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O57` — O57 (`O-2` | `O52 × O54 × O55`): — Unbalanced Bilinear EoS Sharp Phase Diagram: — Universal `S_∞ ≤ 2 / η` Ceiling, Critical `η z = 1` Spontaneous Balancing, — Self-Stabilizing `p`-
*File*: `TheoryLab/NNSubRiemannian/O57BilinearUnbalancedPhaseDiagram.lean` (1257 lines | 11 theorems, 3 lemmas, 0 defs)

```lean
theorem bilinearR_exact_step {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) :
    let A := bilinA η a b
    let B := bilinB η a b
    let R := η * bilinearRes z a b
    let p' := bilinearVecStep η z (a, b)
    η * bilinearRes z p'.1 p'.2 = R * (1 - 2 * (A + B) + R * (A - B))

theorem zero_loss_manifold_linear_stability_iff {μ B : ℝ} (hpos : 0 < μ + 2 * B) :
    let mult := 1 - 2 * (μ + 2 * B)
    (|mult| < 1 ↔ B < (1 - μ) / 2) ∧
    (mult = -1 ↔ B = (1 - μ) / 2) ∧
    (mult < -1 ↔ (1 - μ) / 2 < B)

theorem bilinear_eos_ceiling_necessary {d : ℕ} {η z A_inf B_inf : ℝ} (hη : 0 < η)
    (a₀ b₀ : Fin d → ℝ)
    (hA : Tendsto (fun t => bilinA η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds A_inf))
    (hB : Tendsto (fun t => bilinB η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds B_inf))
    (hR : Tendsto (fun t => bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0))
    (hRne : ∀ T : ℕ, ∃ t ≥ T, bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2 ≠ 0) :
    A_inf = η * z + B_inf ∧
    B_inf ≤ (1 - η * z) / 2 ∧
    Tendsto (fun t => bilinearSharp (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds (2 * (A_inf + B_inf) / η)) ∧
    2 * (A_inf + B_inf) / η ≤ 2 / η

theorem bilinear_critical_forced_balancing {d : ℕ} {η z A_inf B_inf : ℝ}
    (hη : 0 < η) (hcrit : η * z = 1) (a₀ b₀ : Fin d → ℝ)
    (hA : Tendsto (fun t => bilinA η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds A_inf))
    (hB : Tendsto (fun t => bilinB η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds B_inf))
    (hR : Tendsto (fun t => bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0))
    (hRne : ∀ T : ℕ, ∃ t ≥ T, bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2 ≠ 0) :
    B_inf = 0 ∧ A_inf = 1 ∧
    Tendsto (fun t => dotProduct ((bilinearVecIter η z a₀ b₀ t).1 - (bilinearVecIter η z a₀ b₀ t).2)
      ((bilinearVecIter η z a₀ b₀ t).1 - (bilinearVecIter η z a₀ b₀ t).2)) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearImb (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearSharp (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds (2 / η))

theorem bilinear_supercritical_no_zero_loss_conv {d : ℕ} {η z A_inf B_inf : ℝ}
    (hη : 0 < η) (hsuper : 1 < η * z) (a₀ b₀ : Fin d → ℝ)
    (hA : Tendsto (fun t => bilinA η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds A_inf))
    (hB : Tendsto (fun t => bilinB η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds B_inf))
    (hR : Tendsto (fun t => bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0))
    (hRne : ∀ T : ℕ, ∃ t ≥ T, bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2 ≠ 0) : False

theorem perturbed_balG_tendsto_mu {μ a_lo a_hi : ℝ} {A B : ℕ → ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (ha_lo_pos : 0 < a_lo) (ha_hi_lt : a_hi < 1 + μ)
    (hA_lo : ∀ t, a_lo ≤ A t) (hA_hi : ∀ t, A t ≤ a_hi)
    (hB_nn : ∀ t, 0 ≤ B t) (hB_lim : Tendsto B atTop (nhds 0))
    (hstep : ∀ t, A (t + 1) = (1 + μ + B t - A t) ^ 2 * A t) :
    Tendsto A atTop (nhds μ)

theorem bilinear_unbalanced_pbox_conv {d : ℕ} {η z a_lo a_hi a_sp p : ℝ}
    (hη : 0 < η) (hμ0 : 0 < η * z) (hμ1 : η * z ≤ 1)
    (ha_lo_pos : 0 < a_lo) (hsp_lo : a_lo ≤ a_sp) (hsp_hi : a_sp ≤ a_hi)
    (ha_hi_lt : a_hi < 1 + η * z) (hp_nn : 0 ≤ p)
    (hhi1 : (if a_sp ≥ (1 + η * z + p / a_lo) / 3
      then (4 / 27) * (1 + η * z + p / a_lo) ^ 3
      else (1 + η * z + p / a_lo - a_sp) ^ 2 * a_sp) ≤ a_hi)
    (hhi2 : (4 / 27) * (1 + η * z + p / a_sp) ^ 3 ≤ a_hi)
    (hg_lo : a_lo ≤ balG (η * z) a_lo)
    (hg_hi : a_lo ≤ balG (η * z) a_hi)
    (hr_lo1 : -1 < a_lo - p / a_lo - η * z)
    (hr_lo2 : -1 < a_sp - p / a_sp - η * z)
    (hr_hi : a_hi - η * z < 1)
    (a₀ b₀ : Fin d → ℝ)
    (hA0_lo : a_lo ≤ bilinA η a₀ b₀) (hA0_hi : bilinA η a₀ b₀ ≤ a_hi)
    (hB0_nn : 0 ≤ bilinB η a₀ b₀) (hP0 : bilinA η a₀ b₀ * bilinB η a₀ b₀ ≤ p) :
    let At := fun t => bilinA η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2
    let Bt := fun t => bilinB η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2
    let rt := fun t => bilinearRes z (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2
    (∀ t, a_lo ≤ At t ∧ At t ≤ a_hi ∧ 0 ≤ Bt t ∧ At t * Bt t ≤ p ∧ |η * rt t| < 1) ∧
    Tendsto rt atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0) ∧
    ∃ B_inf : ℝ, 0 ≤ B_inf ∧ Tendsto Bt atTop (nhds B_inf) ∧
      Tendsto At atTop (nhds (η * z + B_inf)) ∧
      Tendsto (fun t => bilinearSharp (bilinearVecIter η z a₀ b₀ t).1
        (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds (2 * (η * z + 2 * B_inf) / η)) ∧
      ((∀ T : ℕ, ∃ t ≥ T, rt t ≠ 0) →
        B_inf ≤ (1 - η * z) / 2 ∧ 2 * (η * z + 2 * B_inf) / η ≤ 2 / η)

theorem bilinear_unbalanced_below_eos_of_finite_drop {d : ℕ} {η z B_inf : ℝ} (hη : 0 < η)
    (a₀ b₀ : Fin d → ℝ)
    (hR_lt : ∀ t, |η * bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2| ≤ 1)
    (hA_lim : Tendsto (fun t => bilinA η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds (η * z + B_inf)))
    (hB_lim : Tendsto (fun t => bilinB η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds B_inf))
    (_hB_nn : 0 ≤ B_inf)
    (T : ℕ) (hdrop : bilinA η (bilinearVecIter η z a₀ b₀ T).1 (bilinearVecIter η z a₀ b₀ T).2 *
      bilinB η (bilinearVecIter η z a₀ b₀ T).1 (bilinearVecIter η z a₀ b₀ T).2 <
      (1 - (η * z) ^ 2) / 4) :
    B_inf < (1 - η * z) / 2 ∧ 2 * (η * z + 2 * B_inf) / η < 2 / η

theorem bilinear_period2_doubling_and_transverse_B {μ : ℝ} (hμ1 : 1 < μ) :
    let Δ := Real.sqrt ((μ - 1) * (μ + 3))
    let u₁ := (μ + 1 + Δ) / 2
    let u₂ := (μ + 1 - Δ) / 2
    let gd := fun u : ℝ => (1 + μ - u) * (1 + μ - 3 * u)
    (1 + (u₁ - μ)) ^ 2 * (1 + (u₂ - μ)) ^ 2 = (3 - 2 * μ) ^ 2 ∧
    ((1 + (u₁ - μ)) ^ 2 * (1 + (u₂ - μ)) ^ 2 < 1 ↔ μ < 2) ∧
    (μ = 3 / 2 → (1 + (u₁ - μ)) ^ 2 * (1 + (u₂ - μ)) ^ 2 = 0) ∧
    (Real.sqrt 5 - 1 < μ → gd u₁ * gd u₂ < -1) ∧
    (μ = Real.sqrt 5 - 1 → gd u₁ * gd u₂ = -1)

theorem bilinear_antibalanced_runaway {d : ℕ} {η z : ℝ} (hη : 0 < η) (_hμ_nn : 0 ≤ η * z)
    (a₀ : Fin d → ℝ) (hB0_pos : 0 < bilinB η a₀ (-a₀)) (hB0 : 2 - η * z < bilinB η a₀ (-a₀)) :
    let Bt := fun t => bilinB η (bilinearVecIter η z a₀ (-a₀) t).1
      (bilinearVecIter η z a₀ (-a₀) t).2
    (∀ t, bilinA η (bilinearVecIter η z a₀ (-a₀) t).1 (bilinearVecIter η z a₀ (-a₀) t).2 = 0) ∧
    (∀ t, Bt (t + 1) = (1 - Bt t - η * z) ^ 2 * Bt t) ∧
    Tendsto Bt atTop atTop ∧
    Tendsto (fun t => bilinearVecLoss z (bilinearVecIter η z a₀ (-a₀) t).1
      (bilinearVecIter η z a₀ (-a₀) t).2) atTop atTop ∧
    Tendsto (fun t => bilinearSharp (bilinearVecIter η z a₀ (-a₀) t).1
      (bilinearVecIter η z a₀ (-a₀) t).2) atTop atTop

theorem o57_bilinear_unbalanced_phase_witness :
    (∃ a₀ b₀ : Fin 2 → ℝ,
      bilinA 1 a₀ b₀ = 53 / 50 ∧ bilinB 1 a₀ b₀ = 1 / 20 ∧
      bilinearSharp a₀ b₀ = 111 / 50 ∧ 0 < bilinearImb a₀ b₀ ∧
      (∀ t, bilinearRes 1 (bilinearVecIter 1 1 a₀ b₀ t).1
        (bilinearVecIter 1 1 a₀ b₀ t).2 ≠ 0) ∧
      Tendsto (fun t => bilinB 1 (bilinearVecIter 1 1 a₀ b₀ t).1
        (bilinearVecIter 1 1 a₀ b₀ t).2) atTop (nhds 0) ∧
      Tendsto (fun t => bilinA 1 (bilinearVecIter 1 1 a₀ b₀ t).1
        (bilinearVecIter 1 1 a₀ b₀ t).2) atTop (nhds 1) ∧
      Tendsto (fun t => bilinearImb (bilinearVecIter 1 1 a₀ b₀ t).1
        (bilinearVecIter 1 1 a₀ b₀ t).2) atTop (nhds 0) ∧
      Tendsto (fun t => bilinearSharp (bilinearVecIter 1 1 a₀ b₀ t).1
        (bilinearVecIter 1 1 a₀ b₀ t).2) atTop (nhds 2)) ∧
    (∃ a₀ b₀ : Fin 2 → ℝ,
      bilinA 1 a₀ b₀ = 6 / 5 ∧ bilinB 1 a₀ b₀ = 7 / 100 ∧
      bilinearSharp a₀ b₀ = 127 / 50 ∧ 0 < bilinearImb a₀ b₀ ∧
      ∃ B_inf : ℝ, 0 ≤ B_inf ∧ B_inf < 1 / 20 ∧
        Tendsto (fun t => bilinB 1 (bilinearVecIter 1 (9 / 10) a₀ b₀ t).1
          (bilinearVecIter 1 (9 / 10) a₀ b₀ t).2) atTop (nhds B_inf) ∧
        Tendsto (fun t => bilinearSharp (bilinearVecIter 1 (9 / 10) a₀ b₀ t).1
          (bilinearVecIter 1 (9 / 10) a₀ b₀ t).2) atTop (nhds (2 * (9 / 10 + 2 * B_inf))) ∧
        2 * (9 / 10 + 2 * B_inf) < 2) ∧
    ((3 - 2 * ((5 : ℝ) / 4)) ^ 2 = 1 / 4 ∧
     9 - 2 * ((5 : ℝ) / 4 + 1) ^ 2 = -9 / 8 ∧
     (3 - 2 * ((3 : ℝ) / 2)) ^ 2 = 0 ∧
     (3 - 2 * ((5 : ℝ) / 2)) ^ 2 = 4) ∧
    (∃ a₀ : Fin 2 → ℝ, bilinB 1 a₀ (-a₀) = 2 ∧
      Tendsto (fun t => bilinearVecLoss (1 / 2) (bilinearVecIter 1 (1 / 2) a₀ (-a₀) t).1
        (bilinearVecIter 1 (1 / 2) a₀ (-a₀) t).2) atTop atTop ∧
      Tendsto (fun t => bilinearSharp (bilinearVecIter 1 (1 / 2) a₀ (-a₀) t).1
        (bilinearVecIter 1 (1 / 2) a₀ (-a₀) t).2) atTop atTop)

```

### `D52` — D52 (`D-1` | `D38 × D40 × D41 × D50`): — All-`K` Exact Sequential-Unlocking Discrete GD, Sharp `w₀ ≤ (1 + √K)/2` Ceiling, — and Complete Zero-Hypothesis `K = 2` Discharge of `D50` 
*File*: `TheoryLab/NNSubRiemannian/D52AllKStaircaseDiscreteAndOvershoot.lean` (543 lines | 4 theorems, 5 lemmas, 0 defs)

```lean
theorem staircase_all_K_discrete_sequential_unlock {K : ℕ} (hK : 1 ≤ K) {η : ℝ}
    (hη0 : 0 < η) (hηK : η < 1 / ((K : ℝ) ^ 2)) :
    let w : ℕ → Fin K → ℝ := fun t => (stairGDStep (fun _ => 1) η)^[t] (fun _ => 0)
    ∀ t : ℕ, t ≤ K →
      (∀ k : Fin K, t ≤ k.val → w t k = 0) ∧
      (∀ k : Fin K, k.val < t → 0 < w t k ∧ w t k ≤ (t : ℝ) * (η * (K : ℝ)) ∧ w t k < 1)

theorem staircase_all_K_gf_w0_ceiling {K : ℕ} (hK : 0 < K)
    {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) (t : ℝ) (ht : 0 ≤ t) :
    w t ⟨0, hK⟩ ≤ (1 + Real.sqrt (K : ℝ)) / 2

theorem staircase_k2_gf_discharges_d50 {w : ℝ → Fin 2 → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin 2, w 0 i = 0)
    (hnn : ∀ t ≥ 0, ∀ i : Fin 2, 0 ≤ w t i) :
    let L : ℝ → ℝ := fun t => staircaseLoss (fun _ => 1) (w t)
    (∀ t ≥ 0, w t 0 ≤ 5 / 4 ∧ w t 1 ≤ 5 / 4 ∧ prefixProdW (w t) 1 ≤ 1) ∧
    (∃ T : ℝ, 0 ≤ T ∧ T ≤ 100 ∧ L T ≤ 1 / 8 ∧
      (∀ t ≥ T, L t ≤ (1 / 8 : ℝ) * Real.exp (-((2 * (t - T)) / 25))) ∧
      Tendsto L atTop (𝓝 0) ∧
      (∀ i : Fin 2, Tendsto (fun t => w t i) atTop (𝓝 1)))

theorem d52_staircase_witness :
    (let w : ℕ → Fin 4 → ℝ := fun t => (stairGDStep (fun _ => 1) (1 / 32))^[t] (fun _ => 0)
     w 1 1 = 0 ∧ w 1 2 = 0 ∧ w 1 3 = 0 ∧ 0 < w 1 0 ∧ w 1 0 < 1 ∧
     w 2 2 = 0 ∧ w 2 3 = 0 ∧ 0 < w 2 1 ∧ w 2 1 < 1 ∧
     w 3 3 = 0 ∧ 0 < w 3 2 ∧ w 3 2 < 1 ∧
     0 < w 4 3 ∧ w 4 3 < 1) ∧
    (1 + Real.sqrt (4 : ℝ)) / 2 = 3 / 2 ∧
    (∀ w : ℝ → Fin 2 → ℝ,
      (∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 2, w 0 i = 0) →
      (∀ t ≥ 0, ∀ i : Fin 2, 0 ≤ w t i) →
      ∃ T : ℝ, 0 ≤ T ∧ T ≤ 100 ∧ staircaseLoss (fun _ => 1) (w T) ≤ 1 / 8 ∧
        ∀ t ≥ T, staircaseLoss (fun _ => 1) (w t) ≤ (1 / 8 : ℝ) * Real.exp (-((2 * (t - T)) / 25)))

```

### `M45` — M45 (`M-5` | `M44 × M40 × O03`): — Coupled 2-Variable `(a₁, a₂)` Asymmetric (`p ≠ r`) Distractor-Bearing Duplicate-Token GD, — Exact `O(1/t)` Excess-Risk Decay (`O(1/t²)` Margin KL
*File*: `TheoryLab/NNSubRiemannian/M45CoupledDistractorAndAsymEoS.lean` (789 lines | 6 theorems, 5 lemmas, 4 defs)

**Definitions**: `distQ1`, `distQ2`, `distQM`, `dupDist2DStep`

```lean
theorem hasDerivAt_dupDistractorCE {p r M : ℝ} (hp : 0 < p) (hr : 0 < r) (hM : 0 ≤ M) (a₁ a₂ : ℝ) :
    let π := p / (p + r)
    HasDerivAt (fun x => dupDistractorCE p r M x a₂) (distQ1 M a₁ a₂ - π) a₁ ∧
    HasDerivAt (fun y => dupDistractorCE p r M a₁ y) (distQ2 M a₁ a₂ - (1 - π)) a₂

theorem dupDistractorCE_smooth_step {p r M η : ℝ} (hp : 0 < p) (hr : 0 < r) (hM : 0 ≤ M)
    (hη0 : 0 < η) (hη2 : η ≤ 2) (a₁ a₂ : ℝ) :
    let π := p / (p + r)
    let g₁ := distQ1 M a₁ a₂ - π
    let g₂ := distQ2 M a₁ a₂ - (1 - π)
    dupDistractorCE p r M (a₁ - η * g₁) (a₂ - η * g₂) ≤
      dupDistractorCE p r M a₁ a₂ - (η / 2) * (g₁ ^ 2 + g₂ ^ 2)

theorem dupDistractor2D_gd_global_conv_and_rate {p r M η : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hM : 0 < M) (hη0 : 0 < η) (hη2 : η ≤ 2) (a₁₀ a₂₀ : ℝ) :
    let π := p / (p + r)
    let st := fun t : ℕ => (dupDist2DStep p r M η)^[t] (a₁₀, a₂₀)
    let s := fun t => (st t).1 + (st t).2
    let δ := fun t => (st t).1 - (st t).2
    let L := fun t => dupDistractorCE p r M (st t).1 (st t).2
    (∀ t : ℕ, L (t + 1) ≤ L t) ∧
    (∀ t : ℕ, s t < s (t + 1)) ∧
    Tendsto s atTop atTop ∧
    Tendsto (fun t => distQM M (st t).1 (st t).2) atTop (𝓝 0) ∧
    Tendsto δ atTop (𝓝 (Real.log (p / r))) ∧
    Tendsto (fun t => distQ1 M (st t).1 (st t).2) atTop (𝓝 π) ∧
    Tendsto (fun t => distQ2 M (st t).1 (st t).2) atTop (𝓝 (1 - π)) ∧
    Tendsto L atTop (𝓝 (binEntropy π)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      |δ t - Real.log (p / r)| ≤ C / ((t : ℝ) + 1) ∧ L t - binEntropy π ≤ C / ((t : ℝ) + 1)) ∧
    (r < p → ∃ T : ℕ, ∀ t ≥ T, (st t).2 < (st t).1)

theorem dupLogitCE_asym_eos_instability {p r η : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hη : 2 / ((p / (p + r)) * (1 - p / (p + r))) < η) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let g := fun δ => δ - η * (selSigmoid δ - π)
    g δs = δs ∧
    HasDerivAt g (1 - η * (π * (1 - π))) δs ∧
    1 - η * (π * (1 - π)) < -1

theorem factoredDup_zero_init_saddle {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (η : ℝ) :
    let gα := fun α w => w * (selSigmoid (w * α) - p / (p + r))
    let gw := fun α w => α * (selSigmoid (w * α) - p / (p + r))
    (0 - η * gα 0 0, 0 - η * gw 0 0) = (0, 0) ∧
    dupLogitCE p r (0 * 0) = Real.log 2

theorem m45_coupled_distractor_witness :
    (let st := fun t : ℕ => (dupDist2DStep 3 1 2 1)^[t] (-2, 0)
     let L := fun t => dupDistractorCE 3 1 2 (st t).1 (st t).2
     Tendsto (fun t => (st t).1 + (st t).2) atTop atTop ∧
     Tendsto (fun t => (st t).1 - (st t).2) atTop (𝓝 (Real.log 3)) ∧
     Tendsto L atTop (𝓝 (binEntropy (3 / 4))) ∧
     (∃ T : ℕ, ∀ t ≥ T, (st t).2 < (st t).1) ∧
     (∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, L t - binEntropy (3 / 4) ≤ C / ((t : ℝ) + 1))) ∧
    (let g := fun δ => δ - 11 * (selSigmoid δ - 3 / 4)
     g (Real.log 3) = Real.log 3 ∧
     HasDerivAt g (-(17 / 16 : ℝ)) (Real.log 3) ∧
     -(17 / 16 : ℝ) < -1) ∧
    dupLogitCE 3 1 (0 * 0) = Real.log 2

```

### `A52` — A52 (`A-5` | `A51`): — Off-Manifold Asymmetric Coupled Soft-Gate MoE (`r₀ ∈ ℝ, w₀ + w₁ ≠ 0`): — Global Discrete-GD Convergence, Exact Two-Sided `Θ(1/k)` Rate, and Role-Swap Counter
*File*: `TheoryLab/NNSubRiemannian/A52OffManifoldSoftGateMoE.lean` (899 lines | 5 theorems, 10 lemmas, 0 defs)

```lean
theorem softMoeGDStep_uv (η r β w0 w1 : ℝ) :
    let st' := softMoeGDStep η (r, β, w0, w1)
    let u := r + β; let v := r - β
    let s := (w0 + w1) / 2; let d := (w0 - w1) / 2
    st'.1 + st'.2.1 = u + (η / 2) * d * (1 - s) * (1 - gateT u ^ 2) ∧
    st'.1 - st'.2.1 = v - (η / 2) * d * (1 + s) * (1 - gateT v ^ 2) ∧
    st'.2.2.1 = (1 - (η / 2) * (selSigmoid u + selSigmoid v)) * w0 +
      (η / 2) * (selSigmoid u - selSigmoid v) ∧
    st'.2.2.2 = (1 - (η / 2) * (2 - selSigmoid u - selSigmoid v)) * w1 -
      (η / 2) * (selSigmoid u - selSigmoid v)

theorem softMoeGDStep_box_invariant {η r β w0 w1 : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hβ : 0 < β)
    (hw0_lo : 0 ≤ w0) (hw0_hi : w0 ≤ 1) (hw1_lo : -1 ≤ w1) (hw1_hi : w1 ≤ 0) :
    let st' := softMoeGDStep η (r, β, w0, w1)
    0 < st'.2.2.1 ∧ st'.2.2.1 < 1 ∧ -1 < st'.2.2.2 ∧ st'.2.2.2 < 0 ∧
    β ≤ st'.2.1 ∧ r + β ≤ st'.1 + st'.2.1 ∧ st'.1 - st'.2.1 ≤ r - β ∧
    (w1 < w0 → β < st'.2.1 ∧ r + β < st'.1 + st'.2.1 ∧ st'.1 - st'.2.1 < r - β)

theorem softMoe_off_manifold_global_conv {η r0 β0 w0 w1 : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hβ0 : 0 < β0)
    (hw0_lo : 0 ≤ w0) (hw0_hi : w0 ≤ 1) (hw1_lo : -1 ≤ w1) (hw1_hi : w1 ≤ 0) :
    let st := softMoeGDIter η (r0, β0, w0, w1)
    let u := fun k => (st k).1 + (st k).2.1
    let v := fun k => (st k).1 - (st k).2.1
    let W0 := fun k => (st k).2.2.1
    let W1 := fun k => (st k).2.2.2
    let L := fun k => softMoeSwitchLoss (st k).1 (st k).2.1 (W0 k) (W1 k)
    (∀ k : ℕ, 0 ≤ W0 k ∧ W0 k ≤ 1 ∧ -1 ≤ W1 k ∧ W1 k ≤ 0 ∧ 0 < (st k).2.1 ∧
      u k ≤ u (k + 1) ∧ v (k + 1) ≤ v k) ∧
    Tendsto u atTop atTop ∧ Tendsto v atTop atBot ∧
    Tendsto (fun k => (st k).2.1) atTop atTop ∧
    Tendsto (fun k => (st k).2.1 - |(st k).1|) atTop atTop ∧
    Tendsto W0 atTop (𝓝 1) ∧ Tendsto W1 atTop (𝓝 (-1)) ∧
    Tendsto L atTop (𝓝 0)

theorem softMoe_off_manifold_two_sided_inv_k_rate {η r0 β0 w0 w1 : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hβ0 : 0 < β0)
    (hw0_lo : 0 ≤ w0) (hw0_hi : w0 ≤ 1) (hw1_lo : -1 ≤ w1) (hw1_hi : w1 ≤ 0) :
    let st := softMoeGDIter η (r0, β0, w0, w1)
    let L := fun k => softMoeSwitchLoss (st k).1 (st k).2.1 (st k).2.2.1 (st k).2.2.2
    (∀ k : ℕ, 1 / (4 * (1 + Real.exp (r0 + β0) + 8 * η * (k : ℝ))) ≤ L k) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, L k ≤ C / ((k : ℝ) + 1))

theorem a52_role_swap_and_witness :
    (∀ η : ℝ, 0 < η →
      let st1 := softMoeGDStep η (10, 1, 1, 1)
      st1.2.2.1 < st1.2.2.2) ∧
    (let st := softMoeGDIter (1 / 4) (100, 1, 1 / 2, 0)
     let L := fun k => softMoeSwitchLoss (st k).1 (st k).2.1 (st k).2.2.1 (st k).2.2.2
     Tendsto (fun k => (st k).2.1 - |(st k).1|) atTop atTop ∧
     Tendsto (fun k => (st k).2.2.1) atTop (𝓝 1) ∧
     Tendsto (fun k => (st k).2.2.2) atTop (𝓝 (-1)) ∧
     Tendsto L atTop (𝓝 0) ∧
     (∀ k : ℕ, 1 / (4 * (1 + Real.exp 101 + 2 * (k : ℝ))) ≤ L k) ∧
     (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, L k ≤ C / ((k : ℝ) + 1)))

```

### `O56` — O56 (`O-4` | `O49 × O50`): — Optimal Importance Sampling & Non-Convex `μ`-PL `SVRG` Global Linear Convergence — (Exact Finite-Sum Variance Minimization, Zero Noise Floor & `O(n + n
*File*: `TheoryLab/NNSubRiemannian/O56ImportanceSamplingSVRG.lean` (1136 lines | 13 theorems, 21 lemmas, 16 defs)

**Definitions**: `IsProbVec`, `wExpect`, `wExpectVec`, `unifProb`, `optProb`, `leffSq`, `leff`, `IsGradLip`, `svrgGrad`, `svrgStep`, `svrgInnerExp`, `svrgInnerSumExp`, `svrgMultiEpochSumExp`, `svrgMultiEpochEndExp`, `svrgRestartExp`, `svrgLyapC`

```lean
theorem importance_estimator_unbiased {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, p i ≠ 0) (g : Fin n → E) :
    wExpectVec p (fun i => ((n : ℝ) * p i)⁻¹ • g i) = empMean g

theorem importance_var_exact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (g : Fin n → E) :
    wExpect p (fun i => ‖((n : ℝ) * p i)⁻¹ • g i - empMean g‖ ^ 2) =
      (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, ‖g i‖ ^ 2 / p i) - ‖empMean g‖ ^ 2

theorem importance_sampling_cauchy_schwarz_opt {n : ℕ} (w p : Fin n → ℝ)
    (hp : IsProbVec p) :
    let S := ∑ i : Fin n, w i
    S ^ 2 ≤ (∑ i : Fin n, w i ^ 2 / p i) ∧
    ((∑ i : Fin n, w i ^ 2 / p i) = S ^ 2 ↔ ∀ i : Fin n, p i * S = w i)

theorem optimal_smoothness_importance_prob {n : ℕ} (hn : 1 ≤ n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 < L i) :
    let Lbar := (n : ℝ)⁻¹ * ∑ i : Fin n, L i
    IsProbVec (optProb L) ∧
    leffSq n (optProb L) L = Lbar ^ 2 ∧
    leff n (optProb L) L = Lbar ∧
    (∀ p : Fin n → ℝ, IsProbVec p →
      Lbar ^ 2 ≤ leffSq n p L ∧ (leffSq n p L = Lbar ^ 2 ↔ p = optProb L)) ∧
    leffSq n (optProb L) L ≤ leffSq n (unifProb n) L ∧
    ((∃ i j : Fin n, L i ≠ L j) → leffSq n (optProb L) L < leffSq n (unifProb n) L)

theorem optimal_grad_norm_importance_prob {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) (g : Fin n → E) (hg : ∀ i, g i ≠ 0) :
    let w : Fin n → ℝ := fun i => ‖g i‖
    IsProbVec (optProb w) ∧
    ∀ p : Fin n → ℝ, IsProbVec p →
      wExpect (optProb w) (fun i => ‖((n : ℝ) * optProb w i)⁻¹ • g i - empMean g‖ ^ 2) ≤
      wExpect p (fun i => ‖((n : ℝ) * p i)⁻¹ • g i - empMean g‖ ^ 2) ∧
      (wExpect p (fun i => ‖((n : ℝ) * p i)⁻¹ • g i - empMean g‖ ^ 2) =
       wExpect (optProb w) (fun i => ‖((n : ℝ) * optProb w i)⁻¹ • g i - empMean g‖ ^ 2) ↔
       p = optProb w)

theorem svrgGrad_unbiased {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    (grad : Fin n → E → E) (x xTilde : E) :
    wExpectVec p (svrgGrad p grad x xTilde) = empMean (fun j => grad j x)

theorem svrgGrad_var_le {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    (grad : Fin n → E → E) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hLip : ∀ i, IsGradLip (L i) (grad i)) (x xTilde : E) :
    wExpect p (fun i => ‖svrgGrad p grad x xTilde i - empMean (fun j => grad j x)‖ ^ 2) ≤
      leffSq n p L * ‖x - xTilde‖ ^ 2

theorem svrgGrad_second_moment_le {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    (grad : Fin n → E → E) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hLip : ∀ i, IsGradLip (L i) (grad i)) (x xTilde : E) :
    wExpect p (fun i => ‖svrgGrad p grad x xTilde i‖ ^ 2) ≤
      ‖empMean (fun j => grad j x)‖ ^ 2 + leffSq n p L * ‖x - xTilde‖ ^ 2

theorem svrg_inner_lyapunov_ind {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f fStar η β γ : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun j => grad j x)))
    (hη : 0 ≤ η) (hβ : 0 < β) :
    ∀ r : ℕ,
      (∀ t < r, γ ≤ η - L_f * η ^ 2 / 2 - svrgLyapC L_f (leffSq n p L) η β t * (η / β + η ^ 2)) →
      ∀ x xTilde : E,
        γ * svrgInnerSumExp p (svrgStep η p grad) xTilde r (fun y => ‖empMean (fun j => grad j y)‖ ^ 2) x +
          svrgInnerExp p (svrgStep η p grad) xTilde r (fun y => f y - fStar) x ≤
        (f x - fStar) + svrgLyapC L_f (leffSq n p L) η β r * ‖x - xTilde‖ ^ 2
  | 0, _, x, _ => by simp [svrgInnerSumExp, svrgInnerExp, svrgLyapC]
  | r + 1, hγ, x, xTilde => by
      have hγ_sub : ∀ t < r, γ ≤ η - L_f * η ^ 2 / 2 -
          svrgLyapC L_f (leffSq n p L) η β t * (η / β + η ^ 2)

theorem svrg_nonconvex_stationary_rate {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f fStar : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun j => grad j x)))
    (hlb : ∀ x : E, fStar ≤ f x)
    (hLeff_pos : 0 < leff n p L) (hLf_le : L_f ≤ leff n p L)
    {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K) :
    let Leff := leff n p L
    let η := 1 / (8 * Leff * (k : ℝ) ^ 2)
    let m := k ^ 3
    ∀ x0 : E,
      ((K * m : ℕ) : ℝ)⁻¹ *
        svrgMultiEpochSumExp p (svrgStep η p grad) m K
          (fun y => ‖empMean (fun j => grad j y)‖ ^ 2) x0 ≤
        16 * Leff * (f x0 - fStar) / ((K : ℝ) * (k : ℝ))

theorem svrg_nonconvex_pl_super_epoch_contraction {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f μ fStar : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun j => grad j x)))
    (hPL : IsMuPL μ fStar f (fun x => empMean (fun j => grad j x)))
    (hμ : 0 < μ) (hLeff_pos : 0 < leff n p L) (hLf_le : L_f ≤ leff n p L)
    {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hK_ge : 16 * leff n p L / (μ * (k : ℝ)) ≤ (K : ℝ)) (x0 : E) :
    let Leff := leff n p L
    let η := 1 / (8 * Leff * (k : ℝ) ^ 2)
    let m := k ^ 3
    ((K * m : ℕ) : ℝ)⁻¹ *
      svrgMultiEpochSumExp p (svrgStep η p grad) m K (fun y => f y - fStar) x0 ≤
      (1 / 2 : ℝ) * (f x0 - fStar)

theorem svrg_nonconvex_pl_global_linear_conv {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f μ fStar : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun j => grad j x)))
    (hPL : IsMuPL μ fStar f (fun x => empMean (fun j => grad j x)))
    (hμ : 0 < μ) (hLeff_pos : 0 < leff n p L) (hLf_le : L_f ≤ leff n p L)
    {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hK_ge : 16 * leff n p L / (μ * (k : ℝ)) ≤ (K : ℝ)) (x0 : E) :
    let Leff := leff n p L
    let η := 1 / (8 * Leff * (k : ℝ) ^ 2)
    let m := k ^ 3
    (∀ R : ℕ,
      svrgRestartExp p (svrgStep η p grad) m K R (fun y => f y - fStar) x0 ≤
        (1 / 2 : ℝ) ^ R * (f x0 - fStar)) ∧
    Tendsto (fun R : ℕ =>
      svrgRestartExp p (svrgStep η p grad) m K R (fun y => f y - fStar) x0) atTop (𝓝 0)

theorem o56_importance_svrg_witness :
    let Lsep : Fin 2 → ℝ := ![100, 1]
    let pInv : Fin 2 → ℝ := ![1 / 101, 100 / 101]
    IsProbVec (optProb Lsep) ∧ IsProbVec pInv ∧
    leffSq 2 (optProb Lsep) Lsep = 10201 / 4 ∧
    leffSq 2 (unifProb 2) Lsep = 10001 / 2 ∧
    leffSq 2 pInv Lsep = 101000101 / 400 ∧
    leffSq 2 (optProb Lsep) Lsep < leffSq 2 (unifProb 2) Lsep ∧
    99 * leffSq 2 (optProb Lsep) Lsep < leffSq 2 pInv Lsep ∧
    let f : ℝ → ℝ := fun x => 5 * nonconvexPLObj x
    let gComp : Fin 2 → ℝ → ℝ := ![fun x => 9 * nonconvexPLGrad x + 1, fun x => nonconvexPLGrad x - 1]
    let Lnc : Fin 2 → ℝ := ![27, 3]
    let pOpt : Fin 2 → ℝ := optProb Lnc
    deriv (deriv f) (Real.pi / 2) = -5 ∧
    empVar (fun i => gComp i 0) = 1 ∧
    leff 2 pOpt Lnc = 15 ∧
    leffSq 2 pOpt Lnc < leffSq 2 (unifProb 2) Lnc ∧
    (∀ x0 : ℝ,
      (∀ R : ℕ, svrgRestartExp pOpt (svrgStep (1 / 120) pOpt gComp) 1 1296 R f x0 ≤
        (1 / 2 : ℝ) ^ R * f x0) ∧
      Tendsto (fun R : ℕ => svrgRestartExp pOpt (svrgStep (1 / 120) pOpt gComp) 1 1296 R f x0)
        atTop (𝓝 0))

```

### `D51` — D51 (`D-4` | `D47 × D48 × D49`): — Finite-Sample Bartlett–Long–Lugosi–Tsigler (2020) `λ = 0` Benign Overfitting — on Genuine Product Gaussian Laws
*File*: `TheoryLab/NNSubRiemannian/D51FiniteSampleBenignOverfitting.lean` (2079 lines | 11 theorems, 0 lemmas, 0 defs)

```lean
theorem lintegral_exp_weighted_chiSq {q : ℕ} (w : Fin q → ℝ) {t : ℝ}
    (ht : ∀ j : Fin q, t * w j < 1 / 2) :
    ∫⁻ z : Fin q → ℝ, ENNReal.ofReal (Real.exp (t * ∑ j : Fin q, w j * z j ^ 2)) ∂stdGaussMeasure q =
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * t * w j)))

theorem stdGaussMeasure_weighted_chiSq_upper_tail {q : ℕ} (w : Fin q → ℝ) {L x : ℝ}
    (hL : 0 ≤ L) (hw0 : ∀ j, 0 ≤ w j) (hwL : ∀ j, w j ≤ L) (hx : 0 ≤ x) :
    let S := ∑ j : Fin q, w j
    let Q := ∑ j : Fin q, w j ^ 2
    stdGaussMeasure q {z : Fin q → ℝ |
      2 * Real.sqrt (Q * x) + 2 * L * x < (∑ j : Fin q, w j * z j ^ 2) - S} ≤
      ENNReal.ofReal (Real.exp (-x))

theorem stdGaussMeasure_weighted_chiSq_lower_tail {q : ℕ} (w : Fin q → ℝ) {x : ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hx : 0 ≤ x) :
    let S := ∑ j : Fin q, w j
    let Q := ∑ j : Fin q, w j ^ 2
    stdGaussMeasure q {z : Fin q → ℝ |
      (∑ j : Fin q, w j * z j ^ 2) - S < -2 * Real.sqrt (Q * x)} ≤
      ENNReal.ofReal (Real.exp (-x))

theorem psd_quadForm_upper_tail {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_symm : B.IsSymm) (hB_psd : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (B.mulVec v))
    {s : ℝ} (hs : 0 ≤ s) :
    stdGaussMeasure n {ε : Fin n → ℝ |
      (1 + 2 * Real.sqrt s + 2 * s) * Matrix.trace B < dotProduct ε (B.mulVec ε)} ≤
      ENNReal.ofReal (Real.exp (-s))

theorem weighted_wishart_row_gram_conc {n q : ℕ} (hn : 1 ≤ n)
    (s₂ : Fin q → ℝ) {L₂ s : ℝ} (hL₂ : 0 ≤ L₂) (hs0 : ∀ j, 0 ≤ s₂ j) (hsL : ∀ j, s₂ j ≤ L₂)
    (hs : 0 ≤ s) :
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let x := (n : ℝ) * Real.log 9 + s
    let ε := 2 * (2 * Real.sqrt (Q_k * x) + 2 * L₂ * x)
    stdGaussMeasure (n * q) {z : Fin (n * q) → ℝ |
      let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
      ¬ OpNormLe (X₂ * X₂ᵀ - S_k • (1 : Matrix (Fin n) (Fin n) ℝ)) ε} ≤
      ENNReal.ofReal (2 * Real.exp (-s))

theorem weighted_wishart_row_gram_sandwich {n q : ℕ} (hn : 1 ≤ n)
    (s₂ : Fin q → ℝ) {L₂ s : ℝ} (hL₂ : 0 ≤ L₂) (hs0 : ∀ j, 0 ≤ s₂ j) (hsL : ∀ j, s₂ j ≤ L₂)
    (hs : 0 ≤ s) (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s) ≤ ∑ j : Fin q, s₂ j) :
    let S_k := ∑ j : Fin q, s₂ j
    stdGaussMeasure (n * q) {z : Fin (n * q) → ℝ |
      let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
      ¬ (∀ v : Fin n → ℝ,
          (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
          dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)} ≤
      ENNReal.ofReal (2 * Real.exp (-s))

theorem min_norm_interpolator_exists_unique {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {c : ℝ} (hc : 0 < c)
    (hpd : ∀ v : Fin n → ℝ, c * euclNormSq v ≤ dotProduct v ((X * Xᵀ).mulVec v)) :
    let βhat := Xᵀ.mulVec ((X * Xᵀ)⁻¹.mulVec y)
    X.mulVec βhat = y ∧
    ∀ β' : Fin p → ℝ, X.mulVec β' = y →
      euclNormSq βhat ≤ euclNormSq β' ∧ (euclNormSq β' = euclNormSq βhat → β' = βhat)

theorem woodbury_energy_bound {k : ℕ} (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    {G : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hc : 0 < c)
    (hG : ∀ v : Fin k → ℝ, c * euclNormSq v ≤ dotProduct v (G.mulVec v))
    (y w : Fin k → ℝ)
    (heq : let D := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
           (1 + D * G * D).mulVec y = w) :
    ∑ j : Fin k, s₁ j * y j ^ 2 ≤ c⁻¹ ^ 2 * ∑ j : Fin k, (s₁ j)⁻¹ * w j ^ 2

theorem blt_deterministic_excess_risk {n k q : ℕ}
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (Z₁ : Matrix (Fin n) (Fin k) ℝ) (Z₂ : Matrix (Fin n) (Fin q) ℝ)
    (β₁ : Fin k → ℝ) (ε : Fin n → ℝ) {σ s₂t sε : ℝ}
    (hσ : 0 ≤ σ) (hs₂t : 0 ≤ s₂t) (hsε : 0 ≤ sε)
    (hn : 1 ≤ n)
    (hZ₁_lo : ∀ v : Fin k → ℝ, ((n : ℝ) / 2) * euclNormSq v ≤ dotProduct v ((Z₁ᵀ * Z₁).mulVec v))
    (hZ₁_hi : ∀ v : Fin k → ℝ, dotProduct v ((Z₁ᵀ * Z₁).mulVec v) ≤ (3 * (n : ℝ) / 2) * euclNormSq v)
    (hX₂_sw : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
              let S_k := ∑ j : Fin q, s₂ j
              ∀ v : Fin n → ℝ,
                (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
                dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j)
    (hspike_noise : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
                    let A₂ := X₂ * X₂ᵀ
                    euclNormSq (Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) ≤
                      (6 * (n : ℝ) / (∑ j : Fin q, s₂ j) ^ 2) *
                        ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε))
    (htail_tr : ∑ i : Fin n, ∑ j : Fin q, s₂ j ^ 2 * (Z₂ i j) ^ 2 ≤
                  2 * (n : ℝ) * (∑ j : Fin q, s₂ j ^ 2) + 3 * L₂ ^ 2 * s₂t)
    (htail_noise : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
                   let A := X₂ * X₂ᵀ + (Z₁ * Matrix.diagonal (fun j => Real.sqrt (s₁ j))) *
                              (Z₁ * Matrix.diagonal (fun j => Real.sqrt (s₁ j)))ᵀ
                   let B := A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹
                   dotProduct ε (B.mulVec ε) ≤ (1 + 2 * Real.sqrt sε + 2 * sε) * Matrix.trace B) :
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    let X₁ := Z₁ * D₁
    let X₂ := Z₂ * D₂
    let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    let y := X₁.mulVec β₁ + σ • ε
    let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁
    let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
    X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
    (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤
      20 * (S_k ^ 2 / (n : ℝ) ^ 2) * (∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
      σ ^ 2 * (108 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) +
        8 * (1 + 2 * Real.sqrt sε + 2 * sε) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2)

theorem blt_finite_sample_benign_overfitting {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (β₁ : Fin k → ℝ) {σ s₁t s₂t sε : ℝ}
    (hσ : 0 ≤ σ) (hs₁t : 0 ≤ s₁t) (hs₂t : 0 ≤ s₂t) (hsε : 0 ≤ sε)
    (hn_spikes : 256 * ((k : ℝ) * Real.log 9 + s₁t) ≤ (n : ℝ))
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j) :
    let μ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    μ {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
      let Z₁ := matOfVec n k ω.1
      let Z₂ := matOfVec n q ω.2.1
      let ε := ω.2.2
      let X₁ := Z₁ * D₁
      let X₂ := Z₂ * D₂
      let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + σ • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁
      let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤
        20 * (S_k ^ 2 / (n : ℝ) ^ 2) * (∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
        σ ^ 2 * (108 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) +
          8 * (1 + 2 * Real.sqrt sε + 2 * sε) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2)} ≥
      1 - ENNReal.ofReal (2 * Real.exp (-s₁t) + 3 * Real.exp (-s₂t) + 2 * Real.exp (-sε))

theorem d51_benign_overfitting_witness :
    let n : ℕ := 2000
    let k : ℕ := 1
    let q : ℕ := 2000000
    let s₁ : Fin k → ℝ := fun _ => 1
    let s₂ : Fin q → ℝ := fun _ => (1 : ℝ) / 2000000
    let β₁ : Fin k → ℝ := fun _ => 1
    let μ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    (0 : ℝ) < 1 - 7 * Real.exp (-2) ∧
    μ {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
      let Z₁ := matOfVec n k ω.1; let Z₂ := matOfVec n q ω.2.1; let ε := ω.2.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + (1 : ℝ) • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁; let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤ 1} ≥
      ENNReal.ofReal (1 - 7 * Real.exp (-2))

```
