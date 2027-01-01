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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `2c1f653`, committed `2027-01-01 15:31:33 +0000`)
- **Generated**: `2027-01-01 15:36 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 347 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `347` Lean files (`366,929` lines), **`2545`** public `theorem` declarations, **`1855`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=54 (Architecture) | `O`=62 (Optimizers) | `D`=55 (Dynamics & Generalization) | `M`=50 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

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

### `M46` — M46 (`M-5` | `M44 × M45 × C01 × E12 × O-2`): — Factored Conflicting-Target Induction-Head Dynamics (`C01` Hyperbola, `E12` Arcsinh ODE, — `Θ(log(1/r₀))` Balanced Saddle Delay vs. `
*File*: `TheoryLab/NNSubRiemannian/M46FactoredInductionDynamicsAndAsymEoS.lean` (1303 lines | 12 theorems, 1 lemmas, 2 defs)

**Definitions**: `factoredDupGDStep`, `factoredBalStep`

```lean
theorem dupLogitCE_sub_entropy_le_sq {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (δ : ℝ) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    dupLogitCE p r δ - binEntropy π ≤ (1 / 8 : ℝ) * (δ - δs) ^ 2

theorem dupDistractor2D_gd_margin_kl_inv_t_sq {p r M η : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hM : 0 < M) (hη0 : 0 < η) (hη2 : η ≤ 2) (a₁₀ a₂₀ : ℝ) :
    let π := p / (p + r)
    let st := fun t : ℕ => (dupDist2DStep p r M η)^[t] (a₁₀, a₂₀)
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      dupLogitCE p r ((st t).1 - (st t).2) - binEntropy π ≤ C / ((t : ℝ) + 1) ^ 2

theorem dupLogitCE_asym_period2_iff {p r η : ℝ} (hp : 0 < p) (hr : 0 < r) (hη : 0 < η) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let g := dupLogitGDStep p r η
    ((∃ δ₁ δ₂ : ℝ, δ₁ ≠ δ₂ ∧ g δ₁ = δ₂ ∧ g δ₂ = δ₁) ↔ 2 / (π * (1 - π)) < η) ∧
    (2 / (π * (1 - π)) < η → ∃ δ₁ δ₂ : ℝ, δ₁ < δs ∧ δs < δ₂ ∧ g δ₁ = δ₂ ∧ g δ₂ = δ₁ ∧
      binEntropy π < dupLogitCE p r δ₁ ∧ binEntropy π < dupLogitCE p r δ₂)

theorem dupLogitCE_no_period2_two_step_toward_star {p r η : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hη0 : 0 < η) (hη_le : η ≤ 2 / ((p / (p + r)) * (1 - p / (p + r)))) :
    let δs := Real.log (p / r)
    let g := dupLogitGDStep p r η
    (∀ δ : ℝ, δs < δ → g (g δ) < δ) ∧ (∀ δ : ℝ, δ < δs → δ < g (g δ))

theorem factoredDup_delta_ode {p r : ℝ} (α w : ℝ → ℝ)
    (hα : ∀ t : ℝ, HasDerivAt α (-(w t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hw : ∀ t : ℝ, HasDerivAt w (-(α t * (selSigmoid (α t * w t) - p / (p + r)))) t) :
    let c := α 0 ^ 2 - w 0 ^ 2
    let δ := fun t => α t * w t
    (∀ t : ℝ, α t ^ 2 - w t ^ 2 = c) ∧
    (∀ t : ℝ, α t ^ 2 + w t ^ 2 = Real.sqrt (c ^ 2 + 4 * δ t ^ 2)) ∧
    (∀ t : ℝ, HasDerivAt δ (-(Real.sqrt (c ^ 2 + 4 * δ t ^ 2) * (selSigmoid (δ t) - p / (p + r)))) t)

theorem factoredDup_gf_global_conv {p r : ℝ} (hr : 0 < r) (hrp : r < p) (α w : ℝ → ℝ)
    (hα : ∀ t : ℝ, HasDerivAt α (-(w t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hw : ∀ t : ℝ, HasDerivAt w (-(α t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hα0 : 0 ≤ α 0) (hw0 : 0 ≤ w 0) (hnz : α 0 ≠ 0 ∨ w 0 ≠ 0) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let c := α 0 ^ 2 - w 0 ^ 2
    let δ := fun t => α t * w t
    let κ := Real.sqrt (c ^ 2 + 4 * (min (δ 0) δs) ^ 2)
    let B := max (δ 0) δs
    let mB := selSigmoid B * (1 - selSigmoid B)
    let αs := Real.sqrt ((Real.sqrt (c ^ 2 + 4 * δs ^ 2) + c) / 2)
    let ws := Real.sqrt ((Real.sqrt (c ^ 2 + 4 * δs ^ 2) - c) / 2)
    0 < κ ∧ 0 < mB ∧
    (∀ t ≥ 0, 0 ≤ α t ∧ 0 ≤ w t) ∧
    (∀ t ≥ 0, (δ t - δs) ^ 2 ≤ (δ 0 - δs) ^ 2 * Real.exp (-(2 * κ * mB * t))) ∧
    Tendsto δ atTop (𝓝 δs) ∧
    Tendsto α atTop (𝓝 αs) ∧
    Tendsto w atTop (𝓝 ws) ∧
    Tendsto (fun t => dupLogitCE p r (δ t)) atTop (𝓝 (binEntropy π))

theorem factoredDup_balanced_log_escape {p r r₀ : ℝ} (hr : 0 < r) (hrp : r < p)
    (hr₀ : 0 < r₀) (hsmall : r₀ ^ 2 < Real.log (p / r) / 2) (α w : ℝ → ℝ)
    (hα : ∀ t : ℝ, HasDerivAt α (-(w t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hw : ∀ t : ℝ, HasDerivAt w (-(α t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hα0 : α 0 = r₀) (hw0 : w 0 = r₀) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let δ := fun t => α t * w t
    let T_hi := (1 / (2 * π * (1 - π) * δs)) * Real.log ((δs - r₀ ^ 2) / r₀ ^ 2)
    (∀ t ≥ 0, δs / 2 ≤ δ t → (2 / δs) * Real.log ((δs - r₀ ^ 2) / r₀ ^ 2) ≤ t) ∧
    (0 < T_hi ∧ δs / 2 ≤ δ T_hi)

theorem factoredDup_unbalanced_const_escape {p r : ℝ} (hr : 0 < r) (hrp : r < p) (α w : ℝ → ℝ)
    (hα : ∀ t : ℝ, HasDerivAt α (-(w t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hw : ∀ t : ℝ, HasDerivAt w (-(α t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hα0 : 0 ≤ α 0) (hw0 : 0 ≤ w 0) (hc_ne : α 0 ^ 2 - w 0 ^ 2 ≠ 0)
    (hsmall : α 0 * w 0 < Real.log (p / r) / 2) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let c := α 0 ^ 2 - w 0 ^ 2
    let δ := fun t => α t * w t
    let T_esc := δs / (2 * |c| * (π - selSigmoid (δs / 2)))
    0 < T_esc ∧
    δs / 2 ≤ δ T_esc ∧
    (∀ t ≥ 0, δs - δ t ≤ (δs - δ 0) * Real.exp (-(|c| * π * (1 - π) * t)))

theorem factoredDup_discrete_imbalance_step (p r η α w : ℝ) :
    let st' := factoredDupGDStep p r η (α, w)
    let g := selSigmoid (α * w) - p / (p + r)
    st'.1 ^ 2 - st'.2 ^ 2 = (1 - (η * g) ^ 2) * (α ^ 2 - w ^ 2) ∧
    (α = w → st'.1 = st'.2) ∧
    (α ^ 2 ≠ w ^ 2 → 0 < |η * g| → |η * g| < 1 →
      |st'.1 ^ 2 - st'.2 ^ 2| < |α ^ 2 - w ^ 2|)

theorem factoredDup_balanced_eos_instability {p r η : ℝ} (hr : 0 < r) (hrp : r < p) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let xs := Real.sqrt δs
    let ηc_fact := 1 / (δs * (π * (1 - π)))
    let ηc_unfact := 2 / (π * (1 - π))
    factoredBalStep p r η xs = xs ∧
    HasDerivAt (factoredBalStep p r η) (1 - 2 * η * δs * (π * (1 - π))) xs ∧
    (1 - 2 * η * δs * (π * (1 - π)) < -1 ↔ ηc_fact < η) ∧
    ηc_fact / ηc_unfact = 1 / (2 * δs)

theorem factoredDup_balanced_gd_global_conv {p r η r₀ : ℝ} (hr : 0 < r) (hrp : r < p)
    (hr₀ : 0 < r₀) (hη0 : 0 < η) (hη_hi : η ≤ 1 / (1 + max (Real.log (p / r)) (r₀ ^ 2) / 2)) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let xs := Real.sqrt δs
    let seq := fun t : ℕ => (factoredBalStep p r η)^[t] r₀
    Tendsto seq atTop (𝓝 xs) ∧
    Tendsto (fun t => (seq t) ^ 2) atTop (𝓝 δs) ∧
    Tendsto (fun t => dupLogitCE p r ((seq t) ^ 2)) atTop (𝓝 (binEntropy π))

theorem m46_factored_induction_and_asym_eos_witness :
    (let st := fun t : ℕ => (dupDist2DStep 3 1 2 1)^[t] (-2, 0)
     ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
       dupLogitCE 3 1 ((st t).1 - (st t).2) - binEntropy (3 / 4) ≤ C / ((t : ℝ) + 1) ^ 2) ∧
    (∃ δ₁ δ₂ : ℝ, δ₁ < Real.log 3 ∧ Real.log 3 < δ₂ ∧
      dupLogitGDStep 3 1 11 δ₁ = δ₂ ∧ dupLogitGDStep 3 1 11 δ₂ = δ₁ ∧
      binEntropy (3 / 4) < dupLogitCE 3 1 δ₁ ∧ binEntropy (3 / 4) < dupLogitCE 3 1 δ₂) ∧
    (¬ ∃ δ₁ δ₂ : ℝ, δ₁ ≠ δ₂ ∧
      dupLogitGDStep 3 1 10 δ₁ = δ₂ ∧ dupLogitGDStep 3 1 10 δ₂ = δ₁) ∧
    (Tendsto (fun t : ℕ => (factoredBalStep 3 1 (1 / 4))^[t] (1 / 2)) atTop (𝓝 (Real.sqrt (Real.log 3))) ∧
     Tendsto (fun t : ℕ => dupLogitCE 3 1 (((factoredBalStep 3 1 (1 / 4))^[t] (1 / 2)) ^ 2))
       atTop (𝓝 (binEntropy (3 / 4)))) ∧
    (1 - 2 * (6 : ℝ) * Real.log 3 * ((3 / 4) * (1 - 3 / 4)) < -1 ∧ (6 : ℝ) < 32 / 3) ∧
    (|(factoredDupGDStep 3 1 1 (2, 1)).1 ^ 2 - (factoredDupGDStep 3 1 1 (2, 1)).2 ^ 2| < 3)

```

### `A53` — A53 (`A-4` | `A48 × A49 × O52 × O55`): — Discrete-GD `SwiGLU` Exact `balG` Isomorphism, Exact `1 / η` Edge-of-Stability Threshold & — Loss Floors, Closed-Form Readout Period-2 EoS 
*File*: `TheoryLab/NNSubRiemannian/A53SwiGLUDiscreteGDAndEoS.lean` (620 lines | 13 theorems, 3 lemmas, 4 defs)

**Definitions**: `condSelAlpha`, `condSelGDStep`, `condSelReadoutStep`, `negCondSelGDStep`

```lean
theorem condSelGradC_exact_factor (c s : ℝ) :
    condSelGradC c s = c * silu s * (c ^ 2 * condSelAlpha s - 1)

theorem condSelLoss_eq_opt_add_sq (c s : ℝ) :
    condSelLoss c s =
      (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) +
      (1 / 4 : ℝ) / (1 + Real.exp (-2 * s)) * (c ^ 2 * condSelAlpha s - 1) ^ 2

theorem condSelHessCC_at_opt_eq {s : ℝ} (hs : 0 < s) :
    condSelHessCC (Real.sqrt (condSelOptU s)) s = 2 * silu s

theorem condSel_fixed_s_eq_balG (η s c : ℝ) :
    let ζ := η * silu s
    let α := condSelAlpha s
    ζ * α * (condSelReadoutStep η s c) ^ 2 = balG ζ (ζ * α * c ^ 2)

theorem condSel_eos_exact_threshold_iff {η s : ℝ} (hη : 0 < η) (hs : 0 < s) :
    let mult := 1 - η * condSelHessCC (Real.sqrt (condSelOptU s)) s
    (|mult| < 1 ↔ silu s < 1 / η) ∧
    (mult = -1 ↔ silu s = 1 / η) ∧
    (mult < -1 ↔ 1 / η < silu s)

theorem condSel_eos_exceeded_of_large_s {η s : ℝ} (hη : 0 < η) (hs : max 2 (2 / η) ≤ s) :
    1 - η * condSelHessCC (Real.sqrt (condSelOptU s)) s < -1

theorem condSel_eos_loss_floor {η c s : ℝ} (hη : 0 < η) (hs0 : 0 ≤ s) (hle : silu s ≤ 1 / η) :
    (s ≤ 2 / η ∧ (1 / 4 : ℝ) / (1 + Real.exp (4 / η)) ≤ condSelLoss c s) ∧
    (2 ≤ s → s ≤ 5 / (4 * η) ∧ (1 / 4 : ℝ) / (1 + Real.exp (5 / (2 * η))) ≤ condSelLoss c s)

theorem condSel_fixed_s_subcrit_global_conv {η s c₀ : ℝ}
    (hη : 0 < η) (hs : 0 < s) (hlo : 1 / 2 < η * silu s) (hhi : η * silu s ≤ 1)
    (hc0_pos : 0 < c₀) (hc0_hi : η * silu s * condSelAlpha s * c₀ ^ 2 < 1 + η * silu s) :
    let ct := fun t => (condSelReadoutStep η s)^[t] c₀
    Tendsto (fun t => ct t ^ 2) atTop (nhds (condSelOptU s)) ∧
    Tendsto (fun t => condSelLoss (ct t) s) atTop (nhds ((1 / 4 : ℝ) / (1 + Real.exp (2 * s))))

theorem condSel_fixed_s_no_opt_conv {η s c₀ : ℝ}
    (hη : 0 < η) (hs : 0 < s) (hsuper : 1 / η < silu s)
    (hne : ∀ T : ℕ, ∃ t ≥ T, ((condSelReadoutStep η s)^[t] c₀) ^ 2 * condSelAlpha s ≠ 1) :
    ¬ Tendsto (fun t => condSelLoss ((condSelReadoutStep η s)^[t] c₀) s) atTop
        (nhds ((1 / 4 : ℝ) / (1 + Real.exp (2 * s))))

theorem condSel_fixed_s_exact_period2_eos {η s : ℝ}
    (_hη : 0 < η) (hs : 0 < s) (hsuper : 1 < η * silu s) :
    let ζ := η * silu s
    let α := condSelAlpha s
    let Δ := Real.sqrt ((ζ - 1) * (ζ + 3))
    let u₁ := (ζ + 1 + Δ) / 2
    let u₂ := (ζ + 1 - Δ) / 2
    let c₁ := Real.sqrt (u₁ / (ζ * α))
    let c₂ := Real.sqrt (u₂ / (ζ * α))
    0 < c₂ ∧ c₂ < c₁ ∧
    condSelReadoutStep η s c₁ = c₂ ∧
    condSelReadoutStep η s c₂ = c₁ ∧
    (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) < condSelLoss c₁ s ∧
    (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) < condSelLoss c₂ s

theorem swiglu_discrete_phase0_escape_one_step {η c₀ : ℝ} (hη : 0 < η) (hc0 : 0 < c₀) :
    let p₁ := condSelGDStep η (c₀, 0)
    condSelLoss c₀ 0 = 1 / 4 ∧
    p₁.1 = c₀ ∧ p₁.2 = η * c₀ ^ 2 / 4 ∧ 0 < p₁.2 ∧
    (c₀ ^ 2 * condSelAlpha p₁.2 < 2 → condSelLoss p₁.1 p₁.2 < 1 / 4)

theorem swiglu_discrete_wrong_sign_one_step {η c₀ : ℝ} (hη : 0 < η) (hc0 : 0 < c₀) :
    let p₁ := negCondSelGDStep η (c₀, 0)
    negCondSelLoss c₀ 0 = 1 / 4 ∧
    p₁.1 = c₀ ∧ p₁.2 = -(η * c₀ ^ 2 / 4) ∧ p₁.2 < 0 ∧
    1 / 8 < negCondSelLoss p₁.1 p₁.2

theorem a53_swiglu_discrete_eos_witness :
    (1 / 2 < (1 / 2 : ℝ) * silu 2 ∧ (1 / 2 : ℝ) * silu 2 ≤ 1) ∧
    (1 < (3 / 5 : ℝ) * silu 2 ∧
      ∃ c₁ c₂ : ℝ, 0 < c₂ ∧ c₂ < c₁ ∧
        condSelReadoutStep (3 / 5) 2 c₁ = c₂ ∧
        condSelReadoutStep (3 / 5) 2 c₂ = c₁ ∧
        (1 / 4 : ℝ) / (1 + Real.exp 4) < condSelLoss c₁ 2 ∧
        (1 / 4 : ℝ) / (1 + Real.exp 4) < condSelLoss c₂ 2) ∧
    (1 - (1 / 2 : ℝ) * condSelHessCC (Real.sqrt (condSelOptU 3)) 3 < -1 ∧
      ∀ c : ℝ, (1 / 4 : ℝ) / (1 + Real.exp (5 / (2 * (1 / 2 : ℝ)))) ≤ condSelLoss c 2 ∨
        1 / (1 / 2 : ℝ) < silu 2) ∧
    ((condSelGDStep (1 / 2) (1, 0)).2 = 1 / 8 ∧
      condSelLoss (condSelGDStep (1 / 2) (1, 0)).1 (condSelGDStep (1 / 2) (1, 0)).2 < 1 / 4 ∧
      (negCondSelGDStep (1 / 2) (1, 0)).2 = -1 / 8 ∧
      1 / 8 < negCondSelLoss (negCondSelGDStep (1 / 2) (1, 0)).1
        (negCondSelGDStep (1 / 2) (1, 0)).2)

```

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
