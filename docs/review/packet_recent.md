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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `1f1a628`, committed `2026-12-28 02:43:48 +0000`)
- **Generated**: `2026-12-28 02:50 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 217 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `217` Lean files (`156,391` lines), **`1382`** public `theorem` declarations, **`494`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=46 (Architecture) | `O`=46 (Optimizers) | `D`=46 (Dynamics & Generalization) | `M`=46 (Macro Effective Theory) | Base=2

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `D46` — D46 (`D-12` | NEW Level-2 Frontier: Statistical-Physics Phase Transitions, Curie–Weiss Mean-Field Ising, Landau Critical Exponents & Glauber Critical Slowing Down)
*File*: `TheoryLab/NNSubRiemannian/D46CurieWeissIsingLandauAndCriticalSlowing.lean` (1359 lines | 4 theorems, 19 lemmas, 5 defs)

**Definitions**: `cwTanh`, `cwArtanh`, `binaryEntropyTerm`, `curieWeissFreeEnergy`, `curieWeissZ`

```lean
theorem curie_weiss_free_energy_and_self_consistency {β J h : ℝ} (hβ : 0 < β) :
    (∀ m ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (curieWeissFreeEnergy β J h) (-J * m - h + β⁻¹ * cwArtanh m) m ∧
      HasDerivAt (fun x => -J * x - h + β⁻¹ * cwArtanh x) (-J + β⁻¹ / (1 - m ^ 2)) m ∧
      (-J * m - h + β⁻¹ * cwArtanh m = 0 ↔ m = cwTanh (β * (J * m + h)))) ∧
    (∀ {N : ℕ}, 0 < N →
      ∀ fMin : ℝ,
      (∀ k ∈ Finset.range (N + 1),
        fMin ≤ curieWeissFreeEnergy β J h ((2 * (k : ℝ) - (N : ℝ)) / (N : ℝ))) →
      curieWeissZ N β J h ≤ ((N + 1 : ℕ) : ℝ) * Real.exp (-β * (N : ℝ) * fMin)) ∧
    (∀ {N : ℕ}, 0 < N →
      ∀ k ∈ Finset.range (N + 1),
        ((N + 1 : ℕ) : ℝ)⁻¹ *
          Real.exp (-β * (N : ℝ) * curieWeissFreeEnergy β J h ((2 * (k : ℝ) - (N : ℝ)) / (N : ℝ))) ≤
        curieWeissZ N β J h)

theorem curie_weiss_phase_transition_and_landau_exponents {β J : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) :
    (β * J ≤ 1 →
      (∀ m ∈ Set.Ioo (-1 : ℝ) 1, m ≠ 0 →
        curieWeissFreeEnergy β J 0 0 < curieWeissFreeEnergy β J 0 m) ∧
      (∀ m : ℝ, m = cwTanh (β * J * m) → m = 0)) ∧
    (1 < β * J →
      ∃ m_star ∈ Set.Ioo (0 : ℝ) 1,
        m_star = cwTanh (β * J * m_star) ∧
        (∀ m ∈ Set.Ioo (0 : ℝ) 1, m = cwTanh (β * J * m) → m = m_star) ∧
        (∀ m ∈ Set.Ioo (-1 : ℝ) 1, curieWeissFreeEnergy β J 0 m_star ≤ curieWeissFreeEnergy β J 0 m) ∧
        curieWeissFreeEnergy β J 0 (-m_star) = curieWeissFreeEnergy β J 0 m_star ∧
        curieWeissFreeEnergy β J 0 m_star < curieWeissFreeEnergy β J 0 0 ∧
        m_star ^ 2 ≤ 3 * (β * J - 1) ∧
        (β * J - 1 ≤ 1 / 4 →
          3 * (β * J - 1) / (1 + 36 * (β * J - 1) / 5) ≤ m_star ^ 2)) ∧
    (β * J = 1 →
      let f' : ℝ → ℝ := fun m => -J * m + β⁻¹ * cwArtanh m
      let f'' : ℝ → ℝ := fun m => -J + β⁻¹ / (1 - m ^ 2)
      let f''' : ℝ → ℝ := fun m => 2 * β⁻¹ * m / (1 - m ^ 2) ^ 2
      (f' 0 = 0 ∧ f'' 0 = 0 ∧ f''' 0 = 0 ∧
        HasDerivAt f''' (2 * β⁻¹) 0) ∧
      (∀ m ∈ Set.Ico (0 : ℝ) 1,
        (β⁻¹ / 3) * m ^ 3 ≤ β⁻¹ * cwArtanh m - J * m ∧
        β⁻¹ * cwArtanh m - J * m ≤ (β⁻¹ / 3) * m ^ 3 + β⁻¹ * m ^ 5 / (5 * (1 - m ^ 2)))) ∧
    (β * J < 1 →
      ∀ (mFn : ℝ → ℝ) (χ : ℝ),
        mFn 0 = 0 → HasDerivAt mFn χ 0 →
        (∀ᶠ h in nhds (0 : ℝ), mFn h = cwTanh (β * (J * mFn h + h))) →
        χ = β / (1 - β * J) ∧ χ = 1 / (β⁻¹ - J)) ∧
    (1 < β * J →
      let m_sp : ℝ := Real.sqrt (1 - (β * J)⁻¹)
      let h_sp : ℝ := J * m_sp - β⁻¹ * cwArtanh m_sp
      m_sp ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < h_sp ∧
      (∀ h : ℝ, |h| < h_sp →
        ∃ m_neg ∈ Set.Ioo (-1 : ℝ) (-m_sp), ∃ m_pos ∈ Set.Ioo m_sp 1,
          (-J * m_neg - h + β⁻¹ * cwArtanh m_neg = 0 ∧
            0 < -J + β⁻¹ / (1 - m_neg ^ 2)) ∧
          (-J * m_pos - h + β⁻¹ * cwArtanh m_pos = 0 ∧
            0 < -J + β⁻¹ / (1 - m_pos ^ 2))) ∧
      (∀ h : ℝ, h_sp < |h| →
        ∀ m₁ ∈ Set.Ioo (-1 : ℝ) 1, ∀ m₂ ∈ Set.Ioo (-1 : ℝ) 1,
          -J * m₁ - h + β⁻¹ * cwArtanh m₁ = 0 →
          -J * m₂ - h + β⁻¹ * cwArtanh m₂ = 0 → m₁ = m₂))

theorem glauber_critical_slowing_down_trichotomy :
    (∀ {κ : ℝ}, 0 ≤ κ → κ < 1 → ∀ (m : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt m (-m t + cwTanh (κ * m t)) t) →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ m t) →
      ∀ t : ℝ, 0 ≤ t → m t ≤ m 0 * Real.exp (-(1 - κ) * t)) ∧
    (∀ (m : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt m (-m t + cwTanh (m t)) t) →
      (∀ t : ℝ, 0 ≤ t → 0 < m t ∧ m t ≤ 1) →
      ∀ t : ℝ, 0 ≤ t →
        1 / Real.sqrt ((m 0)⁻¹ ^ 2 + (2 / 3) * t) ≤ m t ∧
        m t ≤ 1 / Real.sqrt ((m 0)⁻¹ ^ 2 + (2 / 7) * t)) ∧
    (∀ {κ m_star : ℝ}, 1 < κ → m_star ∈ Set.Ioo (0 : ℝ) 1 → m_star = cwTanh (κ * m_star) →
      (κ * (1 - m_star ^ 2) - 1 < 0) ∧
      (∀ (m : ℝ → ℝ) (t : ℝ), 0 ≤ t →
        (∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt m (-m s + cwTanh (κ * m s)) s) →
        (∀ s ∈ Set.Icc (0 : ℝ) t, 0 < m s ∧ m s ≤ m_star / 2) →
        let c : ℝ := cwTanh (κ * (m_star / 2)) / (m_star / 2) - 1
        0 < c ∧ m 0 * Real.exp (c * t) ≤ m t))

theorem curie_weiss_d46_witness :
    (HasDerivAt (fun m : ℝ => 2 * (1 : ℝ)⁻¹ * m / (1 - m ^ 2) ^ 2) 2 0 ∧
      (1 / 24 : ℝ) ≤ (1 : ℝ)⁻¹ * cwArtanh (1 / 2) - 1 * (1 / 2) ∧
      (1 : ℝ)⁻¹ * cwArtanh (1 / 2) - 1 * (1 / 2) ≤ 1 / 24 + 1 / 120) ∧
    (0 < (1 : ℝ) * Real.sqrt (1 - ((2 : ℝ) * 1)⁻¹) -
      (2 : ℝ)⁻¹ * cwArtanh (Real.sqrt (1 - ((2 : ℝ) * 1)⁻¹)) ∧
      ∃ m_star ∈ Set.Ioo (0 : ℝ) 1,
        m_star = cwTanh (2 * m_star) ∧
        curieWeissFreeEnergy 2 1 0 m_star < curieWeissFreeEnergy 2 1 0 0) ∧
    (Real.exp (-(1 / 2 : ℝ) * 20) < 1 / 1000 ∧
      (1 / 4 : ℝ) < 1 / Real.sqrt ((1 : ℝ)⁻¹ ^ 2 + (2 / 3) * 20)) ∧
    (curieWeissZ 2 1 1 0 = 2 + 2 * Real.exp 1 ∧
      (3 : ℝ)⁻¹ * Real.exp (-2 * curieWeissFreeEnergy 1 1 0 0) ≤ curieWeissZ 2 1 1 0)

```

### `A46` — A46 (`A-12` | NEW Level-2 Frontier: Modern Hopfield Networks, Dense Associative Memory & Attention Equivalence)
*File*: `TheoryLab/NNSubRiemannian/A46ModernHopfieldAndAssociativeMemory.lean` (1454 lines | 6 theorems, 11 lemmas, 11 defs)

**Definitions**: `hopfieldZ`, `hopfieldLSE`, `hopfieldAttnWeights`, `hopfieldUpdate`, `hopfieldEnergy`, `signBool`, `cubeUnitVec`, `isBinaryState`, `classicalHopfieldEnergy`, `localField`, `hebbianWeights`

```lean
theorem hasFDerivAt_hopfieldEnergy {M : ℕ} (hM : 0 < M) {β : ℝ} (hβ : 0 < β)
    (X : Fin M → E) (ξ : E) :
    HasFDerivAt (hopfieldEnergy β X) (innerSL ℝ (ξ - hopfieldUpdate β X ξ)) ξ

theorem modern_hopfield_attention_and_cccp {M : ℕ} (hM : 0 < M) {β R : ℝ}
    (hβ : 0 < β) (_hR : 0 ≤ R) (X : Fin M → E) (hX : ∀ i : Fin M, ‖X i‖ ≤ R) :
    (∀ ξ : E,
      HasFDerivAt (hopfieldEnergy β X) (innerSL ℝ (ξ - hopfieldUpdate β X ξ)) ξ) ∧
    (∀ ξ : E, innerSL ℝ (ξ - hopfieldUpdate β X ξ) = 0 ↔ ξ = hopfieldUpdate β X ξ) ∧
    ConvexOn ℝ Set.univ (hopfieldLSE β X) ∧
    (∀ ξ : E, ‖hopfieldUpdate β X ξ‖ ≤ R) ∧
    (∀ ξ : E,
      (1 / 2) * (‖ξ‖ - R) ^ 2 ≤
        hopfieldEnergy β X ξ + β⁻¹ * Real.log M + (1 / 2) * R ^ 2 ∧
      hopfieldEnergy β X ξ + β⁻¹ * Real.log M + (1 / 2) * R ^ 2 ≤
        (1 / 2) * (‖ξ‖ + R) ^ 2) ∧
    (∀ ξ : E,
      hopfieldEnergy β X (hopfieldUpdate β X ξ) ≤
        hopfieldEnergy β X ξ - (1 / 2) * ‖hopfieldUpdate β X ξ - ξ‖ ^ 2) ∧
    (∀ (ξ₀ : E) (K : ℕ),
      let seq : ℕ → E := fun t => (hopfieldUpdate β X)^[t] ξ₀
      ∑ t ∈ Finset.range K, ‖seq (t + 1) - seq t‖ ^ 2 ≤
        2 * (hopfieldEnergy β X ξ₀ + β⁻¹ * Real.log M + (1 / 2) * R ^ 2))

theorem hypercube_exponential_packing {d M : ℕ} (hd : 0 < d) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hcap : ((M - 1 : ℕ) : ℝ) < Real.exp ((d : ℝ) * ρ ^ 2 / 2)) :
    ∃ X : Fin M → EuclideanSpace ℝ (Fin d),
      (∀ i : Fin M, ‖X i‖ = 1) ∧
      (∀ i j : Fin M, i ≠ j → ⟪X i, X j⟫ ≤ ρ)

theorem hopfield_metastable_contraction_and_capacity [CompleteSpace E] {M : ℕ} (hM : 0 < M)
    {β R Δ r : ℝ} (hβ : 0 < β) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (X : Fin M → E) (hX : ∀ j : Fin M, ‖X j‖ ≤ R) (i : Fin M)
    (hsep0 : ∀ j : Fin M, j ≠ i → Δ ≤ ⟪X i, X i⟫ - ⟪X j, X i⟫)
    (hself : 2 * R * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * (Δ - 2 * R * r)) ≤ r)
    (hcontr : 4 * β * R ^ 2 * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * (Δ - 2 * R * r)) < 1) :
    let Δ' : ℝ := Δ - 2 * R * r
    let L : ℝ := 4 * β * R ^ 2 * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * Δ')
    (∃! ξ_star : E, ξ_star ∈ Metric.closedBall (X i) r ∧ hopfieldUpdate β X ξ_star = ξ_star) ∧
    (∀ ξ_star ∈ Metric.closedBall (X i) r, hopfieldUpdate β X ξ_star = ξ_star →
      ‖ξ_star - X i‖ ≤ 2 * R * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * Δ') ∧
      ∀ ξ₀ ∈ Metric.closedBall (X i) r, ∀ t : ℕ,
        ‖(hopfieldUpdate β X)^[t] ξ₀ - ξ_star‖ ≤ L ^ t * ‖ξ₀ - ξ_star‖) ∧
    (∀ {d K : ℕ}, 0 < d → ∀ {ρ : ℝ}, 0 < ρ →
      ((K - 1 : ℕ) : ℝ) < Real.exp ((d : ℝ) * ρ ^ 2 / 2) →
      ∃ Y : Fin K → EuclideanSpace ℝ (Fin d),
        (∀ a, ‖Y a‖ = 1) ∧ (∀ a b, a ≠ b → 1 - ρ ≤ ⟪Y a, Y a⟫ - ⟪Y b, Y a⟫)) ∧
    (∀ {d K : ℕ} (Y : Fin K → EuclideanSpace ℝ (Fin d)),
      (∀ a, Y a ≠ 0) → (∀ a b, a ≠ b → ⟪Y a, Y b⟫ = 0) → K ≤ d)

theorem classical_hopfield_lyapunov_and_spurious_states {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (hW_sym : ∀ i j : Fin n, W i j = W j i) (hW_diag : ∀ i : Fin n, W i i = 0) :
    (∀ (s : Fin n → ℝ) (k : Fin n),
      classicalHopfieldEnergy W (Function.update s k (-s k)) -
        classicalHopfieldEnergy W s = 2 * s k * localField W s k) ∧
    (∀ s : Fin n → ℝ, isBinaryState s →
      ∃ s_star : Fin n → ℝ, isBinaryState s_star ∧
        classicalHopfieldEnergy W s_star ≤ classicalHopfieldEnergy W s ∧
        ∀ i : Fin n, 0 ≤ s_star i * localField W s_star i) ∧
    (∀ s : Fin n → ℝ,
      classicalHopfieldEnergy W (-s) = classicalHopfieldEnergy W s ∧
      ((∀ i : Fin n, 0 ≤ s i * localField W s i) ↔
        (∀ i : Fin n, 0 ≤ (-s) i * localField W (-s) i))) ∧
    (∀ {p : ℕ} (ξ : Fin p → (Fin n → ℝ)), 0 < n →
      (∀ μ i, ξ μ i ^ 2 = 1) →
      (∀ μ ν, μ ≠ ν → ∑ j : Fin n, ξ μ j * ξ ν j = 0) →
      (∀ i j : Fin n, hebbianWeights ξ i j = hebbianWeights ξ j i) ∧
      (∀ i : Fin n, hebbianWeights ξ i i = 0) ∧
      (∀ (ν : Fin p) (i : Fin n),
        localField (hebbianWeights ξ) (ξ ν) i = (((n : ℝ) - (p : ℝ)) / (n : ℝ)) * ξ ν i))

theorem hopfield_memory_a46_witness :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let t0 : ℝ := (Real.exp (1 / 2) - Real.exp (-(1 / 2))) /
      (Real.exp (1 / 2) + Real.exp (-(1 / 2)))
    let ξ2 : Fin 2 → (Fin 4 → ℝ) := ![fun _ => 1, ![1, 1, -1, -1]]
    let W := hebbianWeights ξ2
    let sBad : Fin 4 → ℝ := ![1, 1, 1, -1]
    let ξ4 : Fin 4 → (Fin 4 → ℝ) :=
      ![fun _ => 1, ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]
    (hopfieldUpdate 1 X ξ = WithLp.toLp 2 ![t0, 0] ∧
      hopfieldEnergy 1 X (hopfieldUpdate 1 X ξ) ≤ hopfieldEnergy 1 X ξ - 1 / 8 ∧
      ‖hopfieldUpdate 1 X (X 0) - X 0‖ ≤ 2 * Real.exp (-2)) ∧
    ((64 : ℝ) < Real.exp ((64 : ℝ) * (1 / 2 : ℝ) ^ 2 / 2) ∧
      ∃ Y : Fin 65 → EuclideanSpace ℝ (Fin 64),
        (∀ i, ‖Y i‖ = 1) ∧ (∀ i j, i ≠ j → ⟪Y i, Y j⟫ ≤ 1 / 2)) ∧
    ((∀ (ν : Fin 2) (i : Fin 4), ξ2 ν i * localField W (ξ2 ν) i = 1 / 2) ∧
      classicalHopfieldEnergy W (-ξ2 0) = classicalHopfieldEnergy W (ξ2 0) ∧
      classicalHopfieldEnergy W (ξ2 0) = -1 ∧
      classicalHopfieldEnergy W (ξ2 0) - classicalHopfieldEnergy W sBad = -1 ∧
      (∀ i : Fin 4, localField (hebbianWeights ξ4) (ξ4 0) i = 0))

```

### `M46` — M46 (`M-12` | NEW Level-2 Frontier: Causal Inference, Structural Equations, Instrumental Variables & Invariant Prediction)
*File*: `TheoryLab/NNSubRiemannian/M46CausalSCMIVAndIRM.lean` (587 lines | 4 theorems, 1 lemmas, 3 defs)

**Definitions**: `wExp`, `irmRisk`, `irmScaleStationary`

```lean
theorem discrete_scm_backdoor_frontdoor_and_simpson :
    (∀ {Z X Y : Type*} [Fintype Z] [Fintype X] [Fintype Y]
      (pZ : Z → ℝ) (pX : X → Z → ℝ) (pY : Y → X → Z → ℝ),
      (∑ z : Z, pZ z = 1) →
      (∀ z : Z, ∑ x : X, pX x z = 1) →
      (∀ x : X, ∀ z : Z, ∑ y : Y, pY y x z = 1) →
      (∀ z : Z, 0 < pZ z) →
      (∀ x : X, ∀ z : Z, 0 < pX x z) →
      let p : Z → X → Y → ℝ := fun z x y => pZ z * pX x z * pY y x z
      let pDo : X → Y → ℝ := fun x y => ∑ z : Z, pZ z * pY y x z
      (∀ x : X, ∑ y : Y, pDo x y = 1) ∧
      (∀ x : X, ∀ y : Y,
        ∑ z : Z, (∑ x' : X, ∑ y' : Y, p z x' y') * (p z x y / ∑ y' : Y, p z x y') = pDo x y)) ∧
    (∀ {Z Y : Type*} [Fintype Z] [Fintype Y] [Nonempty Z]
      (pZ : Z → ℝ) (pX : Bool → Z → ℝ) (pY : Y → Bool → Z → ℝ) (r : Y → ℝ),
      (∑ z : Z, pZ z = 1) →
      (∀ x : Bool, ∀ z : Z, ∑ y : Y, pY y x z = 1) →
      (∀ z : Z, 0 < pZ z) →
      (∀ x : Bool, ∀ z : Z, 0 < pX x z) →
      let p : Z → Bool → Y → ℝ := fun z x y => pZ z * pX x z * pY y x z
      let μ : Bool → Z → ℝ := fun x z => ∑ y : Y, pY y x z * r y
      let ace : ℝ := ∑ z : Z, pZ z * (μ true z - μ false z)
      let eCond : Bool → ℝ := fun x =>
        (∑ z : Z, ∑ y : Y, p z x y * r y) / (∑ z : Z, ∑ y : Y, p z x y)
      ((∀ x : Bool, ∀ z₁ z₂ : Z, pX x z₁ = pX x z₂) → eCond true - eCond false = ace) ∧
      ((∀ z : Z, μ false z < μ true z) → eCond true < eCond false →
        ¬ (∀ x : Bool, ∀ z₁ z₂ : Z, pX x z₁ = pX x z₂))) ∧
    (∀ {U X M Y : Type*} [Fintype U] [Fintype X] [Fintype M] [Fintype Y]
      (pU : U → ℝ) (pX : X → U → ℝ) (pM : M → X → ℝ) (pY : Y → M → U → ℝ),
      (∀ u : U, ∑ x : X, pX x u = 1) →
      (∀ x : X, ∑ m : M, pM m x = 1) →
      (∀ m : M, ∀ u : U, ∑ y : Y, pY y m u = 1) →
      (∀ x : X, 0 < ∑ u : U, pU u * pX x u) →
      (∀ m : M, ∀ x : X, 0 < pM m x) →
      let p : U → X → M → Y → ℝ := fun u x m y => pU u * pX x u * pM m x * pY y m u
      let pX_m : X → ℝ := fun x => ∑ u : U, ∑ m : M, ∑ y : Y, p u x m y
      let pM_g_X : M → X → ℝ := fun m x => (∑ u : U, ∑ y : Y, p u x m y) / pX_m x
      let pY_g_MX : Y → M → X → ℝ := fun y m x =>
        (∑ u : U, p u x m y) / (∑ u : U, ∑ y' : Y, p u x m y')
      let pDoFD : X → Y → ℝ := fun x y => ∑ u : U, pU u * ∑ m : M, pM m x * pY y m u
      ∀ x : X, ∀ y : Y,
        ∑ m : M, pM_g_X m x * ∑ x' : X, pY_g_MX y m x' * pX_m x' = pDoFD x y)

theorem linear_sem_ols_bias_iv_and_2sls :
    (∀ {Ω : Type*} [Fintype Ω] (p X U ε : Ω → ℝ) (β γ : ℝ),
      let Y : Ω → ℝ := fun ω => β * X ω + γ * U ω + ε ω
      wExp p (fun ω => X ω * ε ω) = 0 →
      0 < wExp p (fun ω => X ω * X ω) →
      let β_ols : ℝ := wExp p (fun ω => X ω * Y ω) / wExp p (fun ω => X ω * X ω)
      β_ols = β + γ * (wExp p (fun ω => X ω * U ω) / wExp p (fun ω => X ω * X ω)) ∧
      (β_ols = β ↔ γ = 0 ∨ wExp p (fun ω => X ω * U ω) = 0)) ∧
    (∀ {Ω : Type*} [Fintype Ω] (p Z X U ε η : Ω → ℝ) (β γ π : ℝ),
      let Y : Ω → ℝ := fun ω => β * X ω + γ * U ω + ε ω
      (∀ ω : Ω, X ω = π * Z ω + η ω) →
      wExp p (fun ω => Z ω * η ω) = 0 →
      wExp p (fun ω => Z ω * ε ω) = 0 →
      π ≠ 0 →
      0 < wExp p (fun ω => Z ω * Z ω) →
      let β_iv : ℝ := wExp p (fun ω => Z ω * Y ω) / wExp p (fun ω => Z ω * X ω)
      wExp p (fun ω => Z ω * X ω) = π * wExp p (fun ω => Z ω * Z ω) ∧
      β_iv = β + γ * wExp p (fun ω => Z ω * U ω) / (π * wExp p (fun ω => Z ω * Z ω)) ∧
      (wExp p (fun ω => Z ω * U ω) = 0 → β_iv = β)) ∧
    (∀ (σ VarX VarZ π : ℝ), 0 < σ → 0 < VarX → 0 < VarZ → π ≠ 0 → π ^ 2 * VarZ ≤ VarX →
      let R2 : ℝ := π ^ 2 * VarZ / VarX
      0 < R2 ∧ R2 ≤ 1 ∧
      σ ^ 2 / VarX = R2 * (σ ^ 2 / (π ^ 2 * VarZ)) ∧
      σ ^ 2 / VarX ≤ σ ^ 2 / (π ^ 2 * VarZ)) ∧
    (∀ {n d : ℕ} (X Z : Matrix (Fin n) (Fin d) ℝ) (β : Fin d → ℝ) (e : Fin n → ℝ),
      IsUnit (Zᵀ * X) → Zᵀ.mulVec e = 0 →
      (Zᵀ * X)⁻¹.mulVec (Zᵀ.mulVec (X.mulVec β + e)) = β) ∧
    (∀ {n d m : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Z : Matrix (Fin n) (Fin m) ℝ)
      (β : Fin d → ℝ) (e : Fin n → ℝ),
      let PZ : Matrix (Fin n) (Fin n) ℝ := Z * (Zᵀ * Z)⁻¹ * Zᵀ
      IsUnit (Xᵀ * PZ * X) →
      (Xᵀ * PZ * X)⁻¹.mulVec (Xᵀ.mulVec (PZ.mulVec (X.mulVec β + e))) =
        β + (Xᵀ * PZ * X)⁻¹.mulVec (Xᵀ.mulVec (PZ.mulVec e)) ∧
      (Zᵀ.mulVec e = 0 →
        (Xᵀ * PZ * X)⁻¹.mulVec (Xᵀ.mulVec (PZ.mulVec (X.mulVec β + e))) = β))

theorem irm_environment_invariance_and_causal_recovery {β v_c σ_ε σ_η : ℝ}
    (hβ : β ≠ 0) (hv : 0 < v_c) (hε : 0 < σ_ε) (hη : 0 < σ_η) :
    (∀ α : ℝ, irmRisk β v_c σ_ε σ_η α β 0 = σ_ε) ∧
    (∀ α : ℝ, α ≠ 0 →
      let w_s_opt : ℝ := α * σ_ε / (α ^ 2 * σ_ε + σ_η)
      let w_c_opt : ℝ := β * (1 - α * w_s_opt)
      w_s_opt ≠ 0 ∧
      irmRisk β v_c σ_ε σ_η α w_c_opt w_s_opt = σ_ε * σ_η / (α ^ 2 * σ_ε + σ_η) ∧
      irmRisk β v_c σ_ε σ_η α w_c_opt w_s_opt < irmRisk β v_c σ_ε σ_η α β 0) ∧
    (∀ {E : ℕ} (p α : Fin E → ℝ),
      (∀ e : Fin E, 0 ≤ p e) → (∑ e : Fin E, p e * α e) ≠ 0 →
      ∃ w_s : ℝ, w_s ≠ 0 ∧
        ∑ e : Fin E, p e * irmRisk β v_c σ_ε σ_η (α e) β w_s <
        ∑ e : Fin E, p e * irmRisk β v_c σ_ε σ_η (α e) β 0) ∧
    (∀ w_c w_s : ℝ, w_s ≠ 0 → ∀ M : ℝ, ∃ α : ℝ, M < irmRisk β v_c σ_ε σ_η α w_c w_s) ∧
    (∀ α₀ α₁ α₂ w_c w_s : ℝ, α₀ ≠ α₁ → α₀ ≠ α₂ → α₁ ≠ α₂ →
      ((irmScaleStationary β v_c σ_ε σ_η α₀ w_c w_s ∧
        irmScaleStationary β v_c σ_ε σ_η α₁ w_c w_s ∧
        irmScaleStationary β v_c σ_ε σ_η α₂ w_c w_s) ↔
       ((w_c = 0 ∧ w_s = 0) ∨ (w_c = β ∧ w_s = 0))))

theorem causal_scm_iv_irm_m46_witness (w_c w_s : ℝ) :
    let pZ : Bool → ℝ := fun _ => 1 / 2
    let pX : Bool → Bool → ℝ := fun x z =>
      match x, z with
      | true, false => 1 / 5 | false, false => 4 / 5
      | true, true => 4 / 5 | false, true => 1 / 5
    let pY : Bool → Bool → Bool → ℝ := fun y x z =>
      let prob := match x, z with
        | true, false => (4 / 5 : ℝ) | false, false => 3 / 5
        | true, true => 2 / 5 | false, true => 1 / 5
      if y then prob else 1 - prob
    let p : Bool → Bool → Bool → ℝ := fun z x y => pZ z * pX x z * pY y x z
    let pDo : Bool → Bool → ℝ := fun x y => ∑ z : Bool, pZ z * pY y x z
    let eCond : Bool → ℝ := fun x =>
      (∑ z : Bool, ∑ y : Bool, p z x y * (if y then 1 else 0)) / (∑ z : Bool, ∑ y : Bool, p z x y)
    (pDo true true - pDo false true = 1 / 5 ∧ eCond true - eCond false = -1 / 25) ∧
    (let pU : Bool → ℝ := fun _ => 1 / 2
     let pXf : Bool → Bool → ℝ := fun x u => if x = u then 4 / 5 else 1 / 5
     let pMf : Bool → Bool → ℝ := fun m x => if m = x then 3 / 4 else 1 / 4
     let pYf : Bool → Bool → Bool → ℝ := fun y m u =>
       let pr := match m, u with
         | true, false => (4 / 5 : ℝ) | false, false => 2 / 5
         | true, true => 3 / 5 | false, true => 1 / 5
       if y then pr else 1 - pr
     let pF : Bool → Bool → Bool → Bool → ℝ := fun u x m y => pU u * pXf x u * pMf m x * pYf y m u
     let pX_m : Bool → ℝ := fun x => ∑ u : Bool, ∑ m : Bool, ∑ y : Bool, pF u x m y
     let pM_g_X : Bool → Bool → ℝ := fun m x => (∑ u : Bool, ∑ y : Bool, pF u x m y) / pX_m x
     let pY_g_MX : Bool → Bool → Bool → ℝ := fun y m x =>
       (∑ u : Bool, pF u x m y) / (∑ u : Bool, ∑ y' : Bool, pF u x m y')
     (∑ m : Bool, pM_g_X m true * ∑ x' : Bool, pY_g_MX true m x' * pX_m x') = 3 / 5 ∧
     (∑ m : Bool, pM_g_X m false * ∑ x' : Bool, pY_g_MX true m x' * pX_m x') = 2 / 5) ∧
    ((2 : ℝ) + 3 * (1 / 2) = 7 / 2 ∧
     (2 : ℝ) + 3 * 0 / ((1 / 2) * 4) = 2 ∧
     (2 : ℝ) + 3 * (1 / 2) / ((1 / 2) * 4) = 11 / 4 ∧
     (1 / 2 : ℝ) ^ 2 * 4 / 2 = 1 / 2) ∧
    (((irmScaleStationary 1 1 1 1 0 w_c w_s ∧
       irmScaleStationary 1 1 1 1 1 w_c w_s ∧
       irmScaleStationary 1 1 1 1 (-1) w_c w_s) ↔
      ((w_c = 0 ∧ w_s = 0) ∨ (w_c = 1 ∧ w_s = 0))) ∧
     irmRisk 1 1 1 1 1 (1 / 2) (1 / 2) = 1 / 2 ∧
     irmRisk 1 1 1 1 5 (1 / 2) (1 / 2) = 13 / 2 ∧
     irmRisk 1 1 1 1 5 1 0 = 1)

```

### `O46` — O46 (`O-11` | NEW Level-2 Frontier: Acceleration, Composite FISTA & Black-Box Complexity Lower Bounds)
*File*: `TheoryLab/NNSubRiemannian/O46NesterovAccelerationFISTAAndLowerBound.lean` (1486 lines | 4 theorems, 9 lemmas, 8 defs)

**Definitions**: `beckTeboulleT`, `simpleNesterovT`, `tridiagQ`, `nesterovChain`, `nesterovChainGrad`, `nesterovChainOpt`, `scNesterovChain`, `scNesterovChainGrad`

```lean
theorem nesterov_agd_o_inv_t2_and_fista {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {L : ℝ} (hL : 0 < L) {x_star : E} (hmin : ∀ x : E, F x_star ≤ F x)
    (hF_conv : ∀ (a b : E) (s : ℝ), 0 ≤ s → s ≤ 1 →
      F ((1 - s) • a + s • b) ≤ (1 - s) * F a + s * F b)
    (t : ℕ → ℝ) (ht0 : t 0 = 1) (ht_ge : ∀ k : ℕ, ((k : ℝ) + 2) / 2 ≤ t k)
    (ht_rec : ∀ k : ℕ, (t (k + 1)) ^ 2 - t (k + 1) ≤ (t k) ^ 2)
    (x y : ℕ → E) (hy0 : y 0 = x 0)
    (hy_rec : ∀ k : ℕ,
      y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    (h3pt : ∀ (k : ℕ) (z : E),
      F (x (k + 1)) - F z ≤ (L / 2) * (‖z - y k‖ ^ 2 - ‖z - x (k + 1)‖ ^ 2)) :
    let u : ℕ → E := fun k => t k • x (k + 1) - (t k - 1) • x k
    (∀ k : ℕ,
      (t (k + 1)) ^ 2 * (F (x (k + 2)) - F x_star) + (L / 2) * ‖u (k + 1) - x_star‖ ^ 2 ≤
      (t k) ^ 2 * (F (x (k + 1)) - F x_star) + (L / 2) * ‖u k - x_star‖ ^ 2) ∧
    (∀ T : ℕ,
      (t T) ^ 2 * (F (x (T + 1)) - F x_star) + (L / 2) * ‖u T - x_star‖ ^ 2 ≤
      (L / 2) * ‖x 0 - x_star‖ ^ 2) ∧
    (∀ T : ℕ,
      F (x (T + 1)) - F x_star ≤ 2 * L * ‖x 0 - x_star‖ ^ 2 / ((T : ℝ) + 2) ^ 2)

theorem nesterov_sc_agd_and_polyak_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ (f : E → ℝ) (grad : E → E) (μ L : ℝ) (x_star : E) (x y : ℕ → E),
      0 < μ → μ ≤ L →
      (∀ z : E, f x_star ≤ f z) →
      (∀ a b : E, f b + ⟪grad b, a - b⟫ + (μ / 2) * ‖a - b‖ ^ 2 ≤ f a) →
      (∀ a b : E, f a ≤ f b + ⟪grad b, a - b⟫ + (L / 2) * ‖a - b‖ ^ 2) →
      grad x_star = 0 →
      y 0 = x 0 →
      (∀ k : ℕ, x (k + 1) = y k - (1 / L) • grad (y k)) →
      (∀ k : ℕ,
        let s : ℝ := Real.sqrt (μ / L)
        y (k + 1) = x (k + 1) + ((1 - s) / (1 + s)) • (x (k + 1) - x k)) →
      let s : ℝ := Real.sqrt (μ / L)
      ∀ T : ℕ,
        f (x T) - f x_star ≤ (1 - s) ^ T * ((L + μ) / 2) * ‖x 0 - x_star‖ ^ 2) ∧
    (∀ (f : E → ℝ) (grad : E → E) (x_star : E) (x : ℕ → E),
      (∀ z : E, f x_star ≤ f z) →
      (∀ k : ℕ, f (x k) + ⟪grad (x k), x_star - x k⟫ ≤ f x_star) →
      (∀ k : ℕ,
        (grad (x k) = 0 → x (k + 1) = x k) ∧
        (grad (x k) ≠ 0 → x (k + 1) = x k - ((f (x k) - f x_star) / ‖grad (x k)‖ ^ 2) • grad (x k))) →
      (∀ k : ℕ, grad (x k) ≠ 0 →
        ‖x (k + 1) - x_star‖ ^ 2 ≤
        ‖x k - x_star‖ ^ 2 - (f (x k) - f x_star) ^ 2 / ‖grad (x k)‖ ^ 2) ∧
      (∀ (G : ℝ) (T : ℕ), 0 < G → 0 < T → (∀ k : ℕ, ‖grad (x k)‖ ≤ G) →
        ∃ k : ℕ, k < T ∧ f (x k) - f x_star ≤ G * ‖x 0 - x_star‖ / Real.sqrt T) ∧
      (∀ (μ L : ℝ), 0 < μ → μ ≤ L →
        (∀ k : ℕ, f (x k) + ⟪grad (x k), x_star - x k⟫ + (μ / 2) * ‖x_star - x k‖ ^ 2 ≤ f x_star) →
        (∀ k : ℕ, ‖grad (x k)‖ ^ 2 ≤ 2 * L * (f (x k) - f x_star)) →
        ∀ k : ℕ, ‖x (k + 1) - x_star‖ ^ 2 ≤ (1 - μ / (2 * L)) * ‖x k - x_star‖ ^ 2))

theorem nesterov_tridiagonal_lower_bounds :
    (∀ {d k : ℕ} {L : ℝ}, k < d → 0 < L →
      (∀ x y : Fin d → ℝ,
        nesterovChain L k y + dotProduct (nesterovChainGrad L k y) (x - y) ≤ nesterovChain L k x ∧
        nesterovChain L k x ≤ nesterovChain L k y +
          dotProduct (nesterovChainGrad L k y) (x - y) + (L / 2) * ∑ i : Fin d, (x i - y i) ^ 2) ∧
      nesterovChainGrad L k (nesterovChainOpt (d

theorem nesterov_fista_lower_o46_witness :
    (beckTeboulleT 1 = (1 + Real.sqrt 5) / 2 ∧
      (beckTeboulleT 1) ^ 2 - beckTeboulleT 1 = 1 ∧
      (3 / 2 : ℝ) ≤ beckTeboulleT 1) ∧
    (2 * (4 : ℝ) / ((3 : ℝ) + 1) ^ 2 = 1 / 2 ∧
      2 * (4 : ℝ) / ((3 : ℝ) + 2) ^ 2 = 8 / 25 ∧
      3 * (4 : ℝ) / (32 * ((3 : ℝ) + 1) ^ 2) = 3 / 128) ∧
    (1 - Real.sqrt ((1 : ℝ) / 100) = 9 / 10 ∧
      1 - (1 : ℝ) / 100 = 99 / 100 ∧
      (Real.sqrt ((100 : ℝ) / 1) - 1) / (Real.sqrt ((100 : ℝ) / 1) + 1) = 9 / 11) ∧
    (nesterovChain (d

```

### `D45` — D45 (`D-11` | New Level-2 Frontier: Reversible Markov Mixing, Cheeger's Inequality & Cutoff Phenomena): — Dirichlet-Form Spectral Gap, Full Co-Area Cheeger `Φ²/2 ≤ γ ≤ 2Φ`, Couplin
*File*: `TheoryLab/NNSubRiemannian/D45MarkovMixingCheegerAndCutoff.lean` (1751 lines | 4 theorems, 0 lemmas, 16 defs)

**Definitions**: `piInner`, `piMean`, `piVar`, `markovApply`, `markovPush`, `lazyKernel`, `dirichlet`, `cutFlow`, `setMass`, `tvDist`, `chiSq`, `hammingWeight`, `hammingDist`, `walshSign`, `cubeLazyKernel`, `cubeDist`

```lean
theorem reversible_dirichlet_and_l2_mixing :
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ)
      (_hπnn : ∀ x, 0 ≤ π x) (_hPnn : ∀ x y, 0 ≤ P x y)
      (_hrow : ∀ x, ∑ y : S, P x y = 1) (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (f g : S → ℝ),
      piInner π (markovApply P f) g = piInner π f (markovApply P g) ∧
      dirichlet P π f = piInner π f f - piInner π f (markovApply P f) ∧
      0 ≤ dirichlet P π f ∧ dirichlet P π f ≤ 2 * piInner π f f ∧
      piInner π (markovApply P f) (markovApply P f) ≤ piInner π f f) ∧
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ) (γ : ℝ)
      (_hπpos : ∀ x, 0 < π x) (_hπsum : ∑ x : S, π x = 1)
      (_hPnn : ∀ x y, 0 ≤ P x y) (_hrow : ∀ x, ∑ y : S, P x y = 1)
      (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (_hγ0 : 0 ≤ γ) (_hγ2 : γ ≤ 2)
      (_hgap : ∀ f : S → ℝ, γ * piVar π f ≤ dirichlet P π f)
      (μ₀ : S → ℝ) (_hμnn : ∀ x, 0 ≤ μ₀ x) (_hμsum : ∑ x : S, μ₀ x = 1) (t : ℕ),
      let μt := (markovPush (lazyKernel P))^[t] μ₀
      chiSq μt π ≤ (1 - γ / 2) ^ t * chiSq μ₀ π ∧
      chiSq μt π ≤ Real.exp (-γ * (t : ℝ) / 2) * chiSq μ₀ π ∧
      2 * tvDist μt π ≤ Real.sqrt (chiSq μt π)) ∧
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ) (f : S → ℝ) (lam M : ℝ) (x₀ : S)
      (_hπnn : ∀ x, 0 ≤ π x) (_hπsum : ∑ x : S, π x = 1)
      (_hPnn : ∀ x y, 0 ≤ P x y) (_hrow : ∀ x, ∑ y : S, P x y = 1)
      (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (_hlam0 : 0 ≤ lam) (_hM : 0 < M)
      (_hmean : piMean π f = 0) (_hf_bdd : ∀ x, |f x| ≤ M) (_hf_att : |f x₀| = M)
      (_heig : ∀ x, markovApply P f x = lam * f x) (t : ℕ),
      let δ₀ : S → ℝ := fun x => if x = x₀ then 1 else 0
      lam ^ t / 2 ≤ tvDist ((markovPush P)^[t] δ₀) π)

theorem cheeger_inequality_full :
    (∀ {S : Type u} [Fintype S] (π : S → ℝ) (P : S → S → ℝ) (Φ γ : ℝ)
      (_hπpos : ∀ x, 0 < π x) (_hπsum : ∑ x : S, π x = 1)
      (_hPnn : ∀ x y, 0 ≤ P x y) (_hrow : ∀ x, ∑ y : S, P x y = 1)
      (_hrev : ∀ x y, π x * P x y = π y * P y x)
      (_hΦnn : 0 ≤ Φ)
      (_hcheeg : ∀ A : Finset S, 0 < setMass π A → setMass π A ≤ 1 / 2 →
        Φ * setMass π A ≤ cutFlow P π A)
      (_hgap_le : ∀ f : S → ℝ, γ * piVar π f ≤ dirichlet P π f)
      (_hgap_att : ∃ A : Finset S, 0 < setMass π A ∧ setMass π A ≤ 1 / 2),
      (∀ A : Finset S, 0 < setMass π A → setMass π A ≤ 1 / 2 →
        γ ≤ 2 * (cutFlow P π A / setMass π A)) ∧
      (∀ f : S → ℝ, (Φ ^ 2 / 2) * piVar π f ≤ dirichlet P π f)) ∧
    (∀ {S : Type u} [Fintype S] (μ ν : S → ℝ) (Γ : S → S → ℝ),
      (∀ x y, 0 ≤ Γ x y) →
      (∀ x, ∑ y : S, Γ x y = μ x) →
      (∀ y, ∑ x : S, Γ x y = ν y) →
      tvDist μ ν ≤ ∑ x : S, ∑ y : S, if x ≠ y then Γ x y else 0)

theorem hypercube_walsh_mixing_and_cutoff :
    (∀ (d : ℕ) (_hd : 1 ≤ d),
      (∀ x y : Fin d → Bool, 0 ≤ cubeLazyKernel d x y) ∧
      (∀ x y : Fin d → Bool, cubeLazyKernel d x y = cubeLazyKernel d y x) ∧
      (∀ x : Fin d → Bool, ∑ y : Fin d → Bool, cubeLazyKernel d x y = 1) ∧
      (∀ S x : Fin d → Bool,
        markovApply (cubeLazyKernel d) (walshSign S) x =
          (1 - (hammingWeight S : ℝ) / (d : ℝ)) * walshSign S x)) ∧
    (∀ (d t : ℕ) (_hd : 1 ≤ d),
      let unif : (Fin d → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ d
      (∀ x : Fin d → Bool, cubeDist d t x = (markovPush (cubeLazyKernel d))^[t]
          (fun y => if y = (fun _ => false) then 1 else 0) x) ∧
      chiSq (cubeDist d t) unif =
        ∑ k ∈ Finset.range d, (Nat.choose d (k + 1) : ℝ) *
          (1 - ((k + 1 : ℕ) : ℝ) / (d : ℝ)) ^ (2 * t)) ∧
    (∀ (d t : ℕ) (c : ℝ) (_hd : 1 ≤ d) (_hc : 0 < c),
      (d : ℝ) * (Real.log d + c) / 2 ≤ (t : ℝ) →
      let unif : (Fin d → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ d
      chiSq (cubeDist d t) unif ≤ Real.exp (Real.exp (-c)) - 1 ∧
      2 * tvDist (cubeDist d t) unif ≤ Real.sqrt (Real.exp (Real.exp (-c)) - 1)) ∧
    (∀ (d t : ℕ) (c : ℝ) (_hd : 2 ≤ d) (_hc : 0 < c),
      (t : ℝ) ≤ ((d : ℝ) - 1) * (Real.log d - c) / 2 →
      let unif : (Fin d → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ d
      1 - 8 * Real.exp (-c) ≤ tvDist (cubeDist d t) unif)

theorem markov_cheeger_cutoff_d45_witness :
    (let π : Fin 2 → ℝ := fun _ => 1 / 2
     let P : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3 / 4 else 1 / 4
     (∀ f : Fin 2 → ℝ, (1 / 2 : ℝ) * piVar π f = dirichlet P π f) ∧
     cutFlow P π {0} / setMass π {0} = 1 / 4 ∧
     (1 / 4 : ℝ) ^ 2 / 2 ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 2 * (1 / 4)) ∧
    (let π : Fin 2 → ℝ := fun _ => 1 / 2
     let P : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 99 / 100 else 1 / 100
     (∀ f : Fin 2 → ℝ, (1 / 50 : ℝ) * piVar π f = dirichlet P π f) ∧
     (1 / 100 : ℝ) ^ 2 / 2 ≤ 1 / 50) ∧
    (chiSq (cubeDist 2 4) (fun _ => 1 / 4) = 1 / 128) ∧
    (∀ x : Fin 2 → Bool,
      markovApply (cubeLazyKernel 2) (walshSign (fun _ => false)) x = walshSign (fun _ => false) x ∧
      markovApply (cubeLazyKernel 2) (walshSign ![true, false]) x = (1 / 2) * walshSign ![true, false] x ∧
      markovApply (cubeLazyKernel 2) (walshSign (fun _ => true)) x = 0)

```

### `A45` — A45 (`A-11` | New Level-2 Frontier: Approximation Theory, Barron Spaces & Depth-Rate Separations): — Maurey–Barron `O(1/m)` Rate, Kolmogorov `m`-Width, Yarotsky `4^{-(K+1)}` ReLU D
*File*: `TheoryLab/NNSubRiemannian/A45ApproximationBarronAndYarotsky.lean` (1454 lines | 4 theorems, 0 lemmas, 7 defs)

**Definitions**: `walshBasis`, `relu`, `tent`, `yarotskySq`, `yarotskyMul`, `bernstein`, `chebPoly`

```lean
theorem maurey_barron_and_kolmogorov_width :
    (∀ {Ω E : Type u} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (p : Ω → ℝ) (_hp_nn : ∀ ω, 0 ≤ p ω) (_hp_sum : ∑ ω : Ω, p ω = 1)
      (g : Ω → E) (B : ℝ) (_hB : 0 ≤ B) (_hg_bdd : ∀ ω, ‖g ω‖ ≤ B)
      (m : ℕ) (_hm : 1 ≤ m),
      let f : E := ∑ ω : Ω, p ω • g ω
      let w : (Fin m → Ω) → ℝ := fun s => ∏ j : Fin m, p (s j)
      let avg : (Fin m → Ω) → E := fun s => (1 / (m : ℝ)) • ∑ j : Fin m, g (s j)
      (∑ s : Fin m → Ω, w s * ‖avg s - f‖ ^ 2 =
          (1 / (m : ℝ)) * ((∑ ω : Ω, p ω * ‖g ω‖ ^ 2) - ‖f‖ ^ 2)) ∧
      (∑ s : Fin m → Ω, w s * ‖avg s - f‖ ^ 2 ≤ (B ^ 2 - ‖f‖ ^ 2) / (m : ℝ)) ∧
      (∃ s : Fin m → Ω, ‖avg s - f‖ ^ 2 ≤ (B ^ 2 - ‖f‖ ^ 2) / (m : ℝ) ∧
        ‖avg s - f‖ ^ 2 ≤ B ^ 2 / (m : ℝ))) ∧
    (∀ {Ω : Type u} [Fintype Ω]
      (p : Ω → ℝ) (_hp_nn : ∀ ω, 0 ≤ p ω) (_hp_sum : ∑ ω : Ω, p ω = 1)
      (k : Ω → ℝ) (B : ℝ) (_hB : 0 ≤ B) (_hk_bdd : ∀ ω, |k ω| ≤ B ^ 2)
      (m : ℕ) (_hm : 1 ≤ m),
      let K : ℝ := ∑ ω : Ω, p ω * k ω
      let w : (Fin m → Ω) → ℝ := fun s => ∏ j : Fin m, p (s j)
      ∑ s : Fin m → Ω, w s * ((1 / (m : ℝ)) * (∑ j : Fin m, k (s j)) - K) ^ 2 ≤
        (B ^ 4 - K ^ 2) / (m : ℝ)) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {N m : ℕ} (_hN : 1 ≤ N) (_hm : m < N)
      (e : Fin N → E) (_he : ∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0)
      (v : Fin m → E) (_hv : ∀ r s, ⟪v r, v s⟫ = if r = s then 1 else 0),
      let proj : E → E := fun x => ∑ r : Fin m, ⟪v r, x⟫ • v r
      (N : ℝ) - (m : ℝ) ≤ ∑ i : Fin N, ‖e i - proj (e i)‖ ^ 2 ∧
      ∃ i : Fin N, ∀ c : Fin m → ℝ,
        1 - (m : ℝ) / (N : ℝ) ≤ ‖e i - ∑ r : Fin m, c r • v r‖ ^ 2) ∧
    (∀ (d m : ℕ) (_hm : m < 2 ^ d)
      (v : Fin m → EuclideanSpace ℝ (Fin d → Bool))
      (_hv : ∀ r s, ⟪v r, v s⟫ = if r = s then 1 else 0),
      ∃ S : Fin d → Bool, ∀ c : Fin m → ℝ,
        1 - (m : ℝ) / (2 : ℝ) ^ d ≤ ‖walshBasis d S - ∑ r : Fin m, c r • v r‖ ^ 2)

theorem yarotsky_exponential_depth_and_shallow_lower_bound :
    (∀ (K : ℕ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ yarotskySq K x - x ^ 2 ∧ yarotskySq K x - x ^ 2 ≤ 1 / (4 : ℝ) ^ (K + 1)) ∧
    (∀ (K : ℕ),
      yarotskySq K (1 / (2 : ℝ) ^ (K + 1)) - (1 / (2 : ℝ) ^ (K + 1)) ^ 2 = 1 / (4 : ℝ) ^ (K + 1) ∧
      ∀ (j : ℕ), j ≤ 2 ^ K →
        yarotskySq K ((j : ℝ) / (2 : ℝ) ^ K) = ((j : ℝ) / (2 : ℝ) ^ K) ^ 2) ∧
    (∀ (K : ℕ) (x y : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → y ∈ Set.Icc (-1 : ℝ) 1 →
      |yarotskyMul K x y - x * y| ≤ 1 / (4 : ℝ) ^ (K + 1)) ∧
    (∀ (m : ℕ) (c w₀ : ℝ) (a b : Fin m → ℝ),
      let h : ℝ → ℝ := fun x => c + w₀ * x + ∑ r : Fin m, a r * relu (x - b r)
      ∃ x ∈ Set.Icc (0 : ℝ) 1, 1 / (8 * ((m : ℝ) + 1) ^ 2) ≤ |h x - x ^ 2|) ∧
    (∀ (M : ℕ) (t : Fin (M + 2) → ℝ) (y₀ : ℝ) (s : Fin (M + 1) → ℝ),
      StrictMono t →
      let f : ℝ → ℝ := fun x =>
        y₀ + s 0 * (x - t 0) +
          ∑ j : Fin M, (s j.succ - s j.castSucc) * relu (x - t j.succ.castSucc)
      f (t 0) = y₀ ∧
      ∀ (k : Fin (M + 1)) (x : ℝ), t k.castSucc ≤ x → x ≤ t k.succ →
        f x = f (t k.castSucc) + s k * (x - t k.castSucc))

theorem bernstein_rate_and_chebyshev_polynomial_obstruction :
    (∀ (n : ℕ) (_hn : 1 ≤ n) (x : ℝ),
      bernstein n (fun _ => 1) x = 1 ∧
      bernstein n id x = x ∧
      bernstein n (fun t => (t - x) ^ 2) x = x * (1 - x) / (n : ℝ)) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n) (f : ℝ → ℝ) (L : ℝ) (_hL : 0 ≤ L)
      (_hlip : ∀ s t, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → |f s - f t| ≤ L * |s - t|)
      (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      |bernstein n f x - f x| ≤ L * Real.sqrt (x * (1 - x) / (n : ℝ)) ∧
      |bernstein n f x - f x| ≤ L / (2 * Real.sqrt n)) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n) (f : ℝ → ℝ) (x g M : ℝ) (_hM : 0 ≤ M)
      (_htay : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - f x - g * (t - x)| ≤ (M / 2) * (t - x) ^ 2),
      x ∈ Set.Icc (0 : ℝ) 1 →
      |bernstein n f x - f x| ≤ M / (8 * (n : ℝ))) ∧
    (∀ (D : ℕ) (p : Polynomial ℝ), p.natDegree ≤ D →
      ∃ j : Fin (D + 2),
        1 ≤ |p.eval (Real.cos ((j : ℝ) * Real.pi / ((D : ℝ) + 1))) - Real.cos ((j : ℝ) * Real.pi)|) ∧
    (∀ (D : ℕ),
      (∀ q : Polynomial ℝ, q.natDegree ≤ D →
        ∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 / (2 : ℝ) ^ D ≤ |x ^ (D + 1) - q.eval x|) ∧
      ∃ qstar : Polynomial ℝ, qstar.natDegree ≤ D ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, |x ^ (D + 1) - qstar.eval x| ≤ 1 / (2 : ℝ) ^ D) ∧
    (∀ (D m : ℕ) (c : ℝ) (a w b : Fin m → ℝ) (deg : Fin m → ℕ),
      (∀ r : Fin m, deg r ≤ D) →
      let net : ℝ → ℝ := fun x => c + ∑ r : Fin m, a r * (w r * x + b r) ^ deg r
      ∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 ≤ |net x - (chebPoly (D + 1)).eval x|)

theorem approx_barron_yarotsky_a45_witness :
    ((∑ s : Fin 4 → Fin 2, (∏ _j : Fin 4, (1 / 2 : ℝ)) *
        ((1 / 4 : ℝ) * ∑ j : Fin 4, (if s j = 0 then (1 : ℝ) else -1) - 0) ^ 2) = 1 / 4) ∧
    (∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2 → Bool)),
      (∀ r s, ⟪v r, v s⟫ = if r = s then 1 else 0) →
      ∃ S : Fin 2 → Bool, ∀ c : Fin 1 → ℝ,
        3 / 4 ≤ ‖walshBasis 2 S - ∑ r : Fin 1, c r • v r‖ ^ 2) ∧
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ yarotskySq 3 x - x ^ 2 ∧ yarotskySq 3 x - x ^ 2 ≤ 1 / 256) ∧
      yarotskySq 3 (1 / 16) - (1 / 16 : ℝ) ^ 2 = 1 / 256 ∧
      yarotskySq 3 (1 / 2) = 1 / 4) ∧
    (∀ (c w₀ : ℝ) (a b : Fin 3 → ℝ),
      ∃ x ∈ Set.Icc (0 : ℝ) 1,
        1 / 128 ≤ |(c + w₀ * x + ∑ r : Fin 3, a r * relu (x - b r)) - x ^ 2|) ∧
    (bernstein 4 (fun t => t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2 = 1 / 16) ∧
    ((∀ q : Polynomial ℝ, q.natDegree ≤ 2 →
        ∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 / 4 ≤ |x ^ 3 - q.eval x|) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |x ^ 3 - (3 / 4 : ℝ) * x| ≤ 1 / 4)

```
