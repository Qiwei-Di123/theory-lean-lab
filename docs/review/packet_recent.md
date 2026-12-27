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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `deab1a5`, committed `2026-12-27 08:44:08 +0000`)
- **Generated**: `2026-12-27 08:48 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 184 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `184` Lean files (`114,353` lines), **`1228`** public `theorem` declarations, **`407`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=38 (Architecture) | `O`=38 (Optimizers) | `D`=37 (Dynamics & Generalization) | `M`=38 (Macro Effective Theory) | Base=2

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `M38` — M38 (`M-8` | Level-2 Frontier: Mean-Field / Wasserstein Gradient Flow & Feature-Learning Bridges): — Entropic Boltzmann-Gibbs Global Optimality, Fenchel-Rockafellar Strong Duality,
*File*: `TheoryLab/NNSubRiemannian/M38MeanFieldEntropicAndMcKeanVlasov.lean` (768 lines | 5 theorems, 4 lemmas, 8 defs)

**Definitions**: `sqNorm`, `IsProb`, `mfPredict`, `klDiv`, `freeEnergy`, `gibbsDist`, `dualObj`, `mfEmpirical`

```lean
theorem klDiv_nonneg_and_eq_zero_iff {Θ : Type*} [Fintype Θ] {μ ν : Θ → ℝ}
    (hμ : IsProb μ) (hν_pos : ∀ θ, 0 < ν θ) (hν_sum : ∑ θ : Θ, ν θ = 1) :
    0 ≤ klDiv μ ν ∧ (klDiv μ ν = 0 ↔ μ = ν)

theorem meanfield_entropic_gibbs_global_optimality {Θ : Type*} [Fintype Θ] [Nonempty Θ] {d : ℕ}
    (φ : Θ → Fin d → ℝ) (μ₀ : Θ → ℝ) (hμ₀_pos : ∀ θ, 0 < μ₀ θ)
    (y : Fin d → ℝ) (τ : ℝ) (hτ : 0 < τ) :
    (∀ (μ : Θ → ℝ), (∀ θ, 0 ≤ μ θ) → ∑ θ : Θ, μ θ = 1 → ∀ lam : Fin d → ℝ,
      freeEnergy φ μ₀ y τ μ - dualObj φ μ₀ y τ lam =
        (1 / 2 : ℝ) * sqNorm ((mfPredict φ μ - y) - lam) +
          τ * klDiv μ (gibbsDist φ μ₀ τ lam)) ∧
    (∀ (μ : Θ → ℝ), IsProb μ → ∀ lam : Fin d → ℝ,
      dualObj φ μ₀ y τ lam ≤ freeEnergy φ μ₀ y τ μ) ∧
    (∀ (μStar : Θ → ℝ),
      let rStar := mfPredict φ μStar - y
      μStar = gibbsDist φ μ₀ τ rStar →
      dualObj φ μ₀ y τ rStar = freeEnergy φ μ₀ y τ μStar ∧
      (∀ μ : Θ → ℝ, IsProb μ →
        freeEnergy φ μ₀ y τ μ - freeEnergy φ μ₀ y τ μStar =
          (1 / 2 : ℝ) * sqNorm (mfPredict φ μ - mfPredict φ μStar) + τ * klDiv μ μStar ∧
        freeEnergy φ μ₀ y τ μStar ≤ freeEnergy φ μ₀ y τ μ ∧
        (freeEnergy φ μ₀ y τ μ = freeEnergy φ μ₀ y τ μStar ↔ μ = μStar)))

theorem meanfield_birth_death_dissipation {Θ : Type*} [Fintype Θ] [Nonempty Θ] {d : ℕ}
    (φ : Θ → Fin d → ℝ) (μ₀ : Θ → ℝ) (hμ₀_pos : ∀ θ, 0 < μ₀ θ)
    (y : Fin d → ℝ) (τ : ℝ) (hτ : 0 < τ) :
    (∀ (μ : ℝ → Θ → ℝ) (t : ℝ),
      let g := fun θ => dotProduct (φ θ) (mfPredict φ (μ t) - y) + τ * Real.log (μ t θ / μ₀ θ)
      let gbar := ∑ θ : Θ, μ t θ * g θ
      (∀ θ, 0 < μ t θ) →
      ∑ θ : Θ, μ t θ = 1 →
      (∀ θ, HasDerivAt (fun s => μ s θ) (-(μ t θ * (g θ - gbar))) t) →
      HasDerivAt (fun s => ∑ θ : Θ, μ s θ) 0 t ∧
      HasDerivAt (fun s => freeEnergy φ μ₀ y τ (μ s))
        (-∑ θ : Θ, μ t θ * (g θ - gbar) ^ 2) t ∧
      -∑ θ : Θ, μ t θ * (g θ - gbar) ^ 2 ≤ 0) ∧
    (∀ (μ : Θ → ℝ),
      let g := fun θ => dotProduct (φ θ) (mfPredict φ μ - y) + τ * Real.log (μ θ / μ₀ θ)
      let gbar := ∑ θ : Θ, μ θ * g θ
      (∀ θ, 0 < μ θ) → ∑ θ : Θ, μ θ = 1 →
      (∑ θ : Θ, μ θ * (g θ - gbar) ^ 2 = 0 ↔ μ = gibbsDist φ μ₀ τ (mfPredict φ μ - y)))

theorem mckean_vlasov_finite_particle_and_kantorovich {Θ : Type*} [Fintype Θ] {d m : ℕ}
    (φ : Θ → Fin d → ℝ) :
    (∀ (ω : Fin m → Θ) (π : Equiv.Perm (Fin m)), mfEmpirical φ (ω ∘ π) = mfEmpirical φ ω) ∧
    (0 < m → ∀ p : Θ → ℝ, ∑ θ : Θ, p θ = 1 →
      ∑ ω : Fin m → Θ, (∏ k : Fin m, p (ω k)) *
        sqNorm (mfEmpirical φ ω - mfPredict φ p) =
        (1 / (m : ℝ)) * ((∑ θ : Θ, p θ * sqNorm (φ θ)) - sqNorm (mfPredict φ p))) ∧
    (∀ (μ ν : Θ → ℝ) (γ : Θ → Θ → ℝ) (dist : Θ → Θ → ℝ) (L : ℝ),
      (∀ a b, 0 ≤ γ a b) →
      (∀ a, ∑ b : Θ, γ a b = μ a) →
      (∀ b, ∑ a : Θ, γ a b = ν b) →
      ∀ k : Fin d, (∀ a b, |φ a k - φ b k| ≤ L * dist a b) →
        |(mfPredict φ μ - mfPredict φ ν) k| ≤ L * ∑ a : Θ, ∑ b : Θ, γ a b * dist a b) ∧
    (0 < m → ∀ (r : ℝ),
      (m : ℝ) * (-(1 / (m : ℝ)) * r) = -r ∧
      (m : ℝ) * (-(1 / Real.sqrt (m : ℝ)) * r) / (m : ℝ) = -(r / Real.sqrt (m : ℝ)))

theorem meanfield_entropic_m38_witness :
    let φ : Fin 2 → Fin 1 → ℝ := fun θ _ => if θ = 0 then 1 else -1
    let μ₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μStar : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let y : Fin 1 → ℝ := ![1 / 2]
    let τ : ℝ := 1 / (3 * Real.log 2)
    let g := fun θ : Fin 2 => dotProduct (φ θ) (mfPredict φ μ₀ - y) + τ * Real.log (μ₀ θ / μ₀ θ)
    let gbar := ∑ θ : Fin 2, μ₀ θ * g θ
    (μStar = gibbsDist φ μ₀ τ (mfPredict φ μStar - y)) ∧
    (dualObj φ μ₀ y τ (mfPredict φ μStar - y) = freeEnergy φ μ₀ y τ μStar) ∧
    (freeEnergy φ μ₀ y τ μ₀ - freeEnergy φ μ₀ y τ μStar = 1 / 18 + τ * klDiv μ₀ μStar ∧
     freeEnergy φ μ₀ y τ μStar < freeEnergy φ μ₀ y τ μ₀) ∧
    (0 < ∑ θ : Fin 2, μ₀ θ * (g θ - gbar) ^ 2 ∧
     0 < -(μ₀ 0 * (g 0 - gbar)) ∧ -(μ₀ 1 * (g 1 - gbar)) < 0) ∧
    (∀ m : ℕ, 0 < m →
      ∑ ω : Fin m → Fin 2, (∏ k : Fin m, μ₀ (ω k)) *
        sqNorm (mfEmpirical φ ω - mfPredict φ μ₀) = 1 / (m : ℝ)) ∧
    (100 * (-(1 / (100 : ℝ)) * 1) = (-1 : ℝ) ∧
     100 * (-(1 / Real.sqrt 100) * 1) / 100 = (-1 / 10 : ℝ))

```

### `D37` — D37 (`D-9` | Level-2 Frontier: Multi-Agent, Self-Play & Game-Theoretic Training Dynamics): — Bilinear Min-Max Games — Simultaneous-GDA Blowup, Continuous Hamiltonian Conservation, 
*File*: `TheoryLab/NNSubRiemannian/D37BilinearMinMaxAndExtragradient.lean` (869 lines | 8 theorems, 11 lemmas, 8 defs)

**Definitions**: `sqNorm`, `bilinear`, `totalEnergy`, `simStep`, `altStep`, `altHam`, `egStep`, `IsOrthMatrix`

```lean
theorem simGDA_energy_blowup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (∀ z : (Fin m → ℝ) × (Fin n → ℝ),
      totalEnergy (simStep A η z) =
        totalEnergy z + η ^ 2 * (sqNorm (A *ᵥ z.2) + sqNorm (Aᵀ *ᵥ z.1))) ∧
    (0 < η → ∀ z : (Fin m → ℝ) × (Fin n → ℝ), (A *ᵥ z.2 ≠ 0 ∨ Aᵀ *ᵥ z.1 ≠ 0) →
      totalEnergy z < totalEnergy (simStep A η z)) ∧
    (∀ σ : ℝ,
      (∀ y, σ ^ 2 * sqNorm y ≤ sqNorm (A *ᵥ y)) →
      (∀ x, σ ^ 2 * sqNorm x ≤ sqNorm (Aᵀ *ᵥ x)) →
      ∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
        (1 + η ^ 2 * σ ^ 2) ^ t * totalEnergy z₀ ≤
          totalEnergy ((simStep A η)^[t] z₀)) ∧
    (0 < η → ∀ σ : ℝ, 0 < σ →
      (∀ y, σ ^ 2 * sqNorm y ≤ sqNorm (A *ᵥ y)) →
      (∀ x, σ ^ 2 * sqNorm x ≤ sqNorm (Aᵀ *ᵥ x)) →
      ∀ z₀ : (Fin m → ℝ) × (Fin n → ℝ), 0 < totalEnergy z₀ →
        Tendsto (fun t : ℕ => totalEnergy ((simStep A η)^[t] z₀)) atTop atTop)

theorem simGDA_orth_exact {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsOrthMatrix A)
    (η : ℝ) (z₀ : (Fin n → ℝ) × (Fin n → ℝ)) (t : ℕ) :
    totalEnergy ((simStep A η)^[t] z₀) = (1 + η ^ 2) ^ t * totalEnergy z₀

theorem continuousGDA_hamiltonian_and_nash {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ (x : ℝ → Fin m → ℝ) (y : ℝ → Fin n → ℝ),
      (∀ t i, HasDerivAt (fun s => x s i) (-(A *ᵥ y t) i) t) →
      (∀ t j, HasDerivAt (fun s => y s j) ((Aᵀ *ᵥ x t) j) t) →
      (∀ t, HasDerivAt (fun s => (1 / 2 : ℝ) * (sqNorm (x s) + sqNorm (y s))) 0 t) ∧
      (∀ t, totalEnergy (x t, y t) = totalEnergy (x 0, y 0)) ∧
      (0 < totalEnergy (x 0, y 0) →
        ¬ Tendsto (fun t : ℝ => totalEnergy (x t, y t)) atTop (nhds 0))) ∧
    (∀ (xs : Fin m → ℝ) (ys : Fin n → ℝ),
      ((∀ x y, bilinear A xs y ≤ bilinear A xs ys ∧ bilinear A xs ys ≤ bilinear A x ys) ↔
        (A *ᵥ ys = 0 ∧ Aᵀ *ᵥ xs = 0)) ∧
      (A *ᵥ ys = 0 ∧ Aᵀ *ᵥ xs = 0 → bilinear A xs ys = 0))

theorem altGDA_shadow_hamiltonian_conservation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (∀ z : (Fin m → ℝ) × (Fin n → ℝ), altHam A η (altStep A η z) = altHam A η z) ∧
    (∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
      altHam A η ((altStep A η)^[t] z₀) = altHam A η z₀) ∧
    (0 ≤ η → ∀ L : ℝ, 0 ≤ L → η * L < 2 →
      (∀ x y, |bilinear A x y| ≤ L * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y)) →
      ∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        (1 - η * L / 2) * totalEnergy z ≤ altHam A η z ∧
        altHam A η z ≤ (1 + η * L / 2) * totalEnergy z) ∧
    (0 ≤ η → ∀ L : ℝ, 0 ≤ L → η * L < 2 →
      (∀ x y, |bilinear A x y| ≤ L * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y)) →
      ∀ (z₀ : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℕ),
        (2 - η * L) / (2 + η * L) * totalEnergy z₀ ≤ totalEnergy ((altStep A η)^[t] z₀) ∧
        totalEnergy ((altStep A η)^[t] z₀) ≤ (2 + η * L) / (2 - η * L) * totalEnergy z₀)

theorem extragradient_exact_energy_and_phase_transition {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (∀ z : (Fin m → ℝ) × (Fin n → ℝ),
      totalEnergy (egStep A η z) =
        totalEnergy z
          - η ^ 2 * (sqNorm (Aᵀ *ᵥ z.1) + sqNorm (A *ᵥ z.2))
          + η ^ 4 * (sqNorm (A *ᵥ (Aᵀ *ᵥ z.1)) + sqNorm (Aᵀ *ᵥ (A *ᵥ z.2)))) ∧
    (∀ L : ℝ, 0 ≤ L →
      (∀ v, sqNorm (A *ᵥ v) ≤ L ^ 2 * sqNorm v) →
      (∀ u, sqNorm (Aᵀ *ᵥ u) ≤ L ^ 2 * sqNorm u) →
      ∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        totalEnergy (egStep A η z) ≤
          totalEnergy z - η ^ 2 * (1 - η ^ 2 * L ^ 2) *
            (sqNorm (Aᵀ *ᵥ z.1) + sqNorm (A *ᵥ z.2))) ∧
    (∀ L σ : ℝ, 0 < L → 0 ≤ σ → (0 < m ∨ 0 < n) → 0 < η → η < 1 / L →
      (∀ v, sqNorm (A *ᵥ v) ≤ L ^ 2 * sqNorm v) →
      (∀ u, sqNorm (Aᵀ *ᵥ u) ≤ L ^ 2 * sqNorm u) →
      (∀ v, σ ^ 2 * sqNorm v ≤ sqNorm (A *ᵥ v)) →
      (∀ u, σ ^ 2 * sqNorm u ≤ sqNorm (Aᵀ *ᵥ u)) →
      let ρ := 1 - η ^ 2 * (1 - η ^ 2 * L ^ 2) * σ ^ 2
      (∀ z : (Fin m → ℝ) × (Fin n → ℝ),
        totalEnergy (egStep A η z) ≤ ρ * totalEnergy z ∧
        ρ ≤ 1 - η ^ 2 * σ ^ 2 + η ^ 4 * L ^ 4) ∧
      (∀ z₀ t, totalEnergy ((egStep A η)^[t] z₀) ≤ ρ ^ t * totalEnergy z₀) ∧
      (0 < σ → ∀ z₀, Tendsto (fun t : ℕ => totalEnergy ((egStep A η)^[t] z₀)) atTop (nhds 0))) ∧
    (∀ L : ℝ, 0 < L →
      η ^ 2 * (1 - η ^ 2 * L ^ 2) ≤ 1 / (4 * L ^ 2) ∧
      (η ^ 2 * (1 - η ^ 2 * L ^ 2) = 1 / (4 * L ^ 2) ↔ η ^ 2 = 1 / (2 * L ^ 2)))

theorem extragradient_orth_phase_transition {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsOrthMatrix A) (η : ℝ) (z₀ : (Fin n → ℝ) × (Fin n → ℝ)) :
    (∀ t : ℕ, totalEnergy ((egStep A η)^[t] z₀) = (1 - η ^ 2 + η ^ 4) ^ t * totalEnergy z₀) ∧
    (0 < η → η < 1 →
      Tendsto (fun t : ℕ => totalEnergy ((egStep A η)^[t] z₀)) atTop (nhds 0)) ∧
    ((egStep A 1)^[4] z₀ = z₀ ∧
      ∀ t : ℕ, totalEnergy ((egStep A 1)^[t] z₀) = totalEnergy z₀) ∧
    (1 < η → 0 < totalEnergy z₀ →
      Tendsto (fun t : ℕ => totalEnergy ((egStep A η)^[t] z₀)) atTop atTop)

theorem proximal_point_unconditional_contraction {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (x x' : Fin m → ℝ) (y y' : Fin n → ℝ)
    (hx : x' = x - η • (A *ᵥ y')) (hy : y' = y + η • (Aᵀ *ᵥ x')) :
    totalEnergy (x', y') + η ^ 2 * (sqNorm (A *ᵥ y') + sqNorm (Aᵀ *ᵥ x')) = totalEnergy (x, y) ∧
    (0 < η → (A *ᵥ y' ≠ 0 ∨ Aᵀ *ᵥ x' ≠ 0) → totalEnergy (x', y') < totalEnergy (x, y)) ∧
    (∀ σ : ℝ,
      (∀ v, σ ^ 2 * sqNorm v ≤ sqNorm (A *ᵥ v)) →
      (∀ u, σ ^ 2 * sqNorm u ≤ sqNorm (Aᵀ *ᵥ u)) →
      totalEnergy (x', y') ≤ (1 / (1 + η ^ 2 * σ ^ 2)) * totalEnergy (x, y))

theorem minmax_five_way_d37_witness :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let z0 : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 0], ![0, 0])
    let MP : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![-1, 1]]
    let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ((∀ t, totalEnergy ((simStep I2 (1 / 2))^[t] z0) = (5 / 4 : ℝ) ^ t) ∧
     2 < totalEnergy ((simStep I2 (1 / 2))^[4] z0)) ∧
    (∀ t : ℝ, totalEnergy (![Real.cos t, 0], ![Real.sin t, 0]) = 1) ∧
    (altStep I2 (1 / 2) z0 = (![1, 0], ![1 / 2, 0]) ∧
     totalEnergy (altStep I2 (1 / 2) z0) = 5 / 4 ∧
     ∀ t : ℕ, (3 / 5 : ℝ) ≤ totalEnergy ((altStep I2 (1 / 2))^[t] z0) ∧
              totalEnergy ((altStep I2 (1 / 2))^[t] z0) ≤ 5 / 3) ∧
    ((∀ t, totalEnergy ((egStep I2 (1 / 2))^[t] z0) = (13 / 16 : ℝ) ^ t) ∧
     totalEnergy ((egStep I2 (1 / 2))^[4] z0) < 1 / 2 ∧
     (egStep I2 1)^[4] z0 = z0 ∧
     (∀ t, totalEnergy ((egStep I2 2)^[t] z0) = (13 : ℝ) ^ t)) ∧
    ((![4 / 5, 0] : Fin 2 → ℝ) = z0.1 - (1 / 2 : ℝ) • (I2 *ᵥ ![2 / 5, 0]) ∧
     (![2 / 5, 0] : Fin 2 → ℝ) = z0.2 + (1 / 2 : ℝ) • (I2ᵀ *ᵥ ![4 / 5, 0]) ∧
     totalEnergy ((![4 / 5, 0] : Fin 2 → ℝ), (![2 / 5, 0] : Fin 2 → ℝ)) = 4 / 5) ∧
    (bilinear MP pStar pStar = 0 ∧
     (∀ p : Fin 2 → ℝ, p 0 + p 1 = 1 → bilinear MP p pStar = 0) ∧
     (∀ q : Fin 2 → ℝ, q 0 + q 1 = 1 → bilinear MP pStar q = 0) ∧
     (∀ p : Fin 2 → ℝ, p 0 + p 1 = 1 → p ≠ pStar →
       ∃ q : Fin 2 → ℝ, ((q 0 = 1 ∧ q 1 = 0) ∨ (q 0 = 0 ∧ q 1 = 1)) ∧
         bilinear MP p q = |p 0 - p 1| ∧ 0 < bilinear MP p q) ∧
     (∀ p : Fin 2 → ℝ, p 0 + p 1 = 1 →
       (∀ q : Fin 2 → ℝ, q 0 + q 1 = 1 → bilinear MP p q ≤ 0) → p = pStar) ∧
     totalEnergy (egStep MP (1 / 4) (![1, -1], ![0, 0])) = (13 / 16 : ℝ) * 2 ∧
     totalEnergy (egStep MP (1 / 2) (![1, -1], ![0, 0])) = 2 ∧
     totalEnergy (egStep MP 1 (![1, -1], ![0, 0])) = 13 * 2)

```

### `O38` — O38 (`O-7` | Level-2 Frontier): Fisher-Rao Natural Gradient Invariance, Gauss-Newton vs. Hessian PSD Gap & K-FAC
*File*: `TheoryLab/NNSubRiemannian/O38NaturalGradGaussNewtonAndKFAC.lean` (272 lines | 4 theorems, 0 lemmas, 3 defs)

**Definitions**: `pullbackMetric`, `gaussNewton`, `resCurvature`

```lean
theorem fisher_natural_gradient_reparam_invariance
    {n : ℕ} (J Jinv Gθ GθInv : Matrix (Fin n) (Fin n) ℝ)
    (hJL : Jinv * J = 1) (hJR : J * Jinv = 1)
    (hGL : GθInv * Gθ = 1) (hGR : Gθ * GθInv = 1)
    (hGsym : Gθᵀ = Gθ)
    (hGpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (Gθ *ᵥ v)) :
    let Gη := pullbackMetric J Gθ
    let GηInv := Jinv * GθInv * Jinvᵀ
    Gηᵀ = Gη ∧
    (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (Gη *ᵥ v)) ∧
    GηInv * Gη = 1 ∧
    Gη * GηInv = 1 ∧
    (∀ gθ : Fin n → ℝ,
      -(GηInv *ᵥ (Jᵀ *ᵥ gθ)) = Jinv *ᵥ (-(GθInv *ᵥ gθ)) ∧
      J *ᵥ (-(GηInv *ᵥ (Jᵀ *ᵥ gθ))) = -(GθInv *ᵥ gθ)) ∧
    (∀ (θ θStar : Fin n → ℝ),
      θ - GθInv *ᵥ (Gθ *ᵥ (θ - θStar)) = θStar)

theorem gauss_newton_vs_full_hessian_psd_gap
    {k n : ℕ} (J : Matrix (Fin k) (Fin n) ℝ) (Hf : Matrix (Fin k) (Fin k) ℝ)
    (r : Fin k → ℝ) (Hfk : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    let GN := gaussNewton J Hf
    let R := resCurvature r Hfk
    let H := GN + R
    (∀ v : Fin n → ℝ,
      dotProduct v (H *ᵥ v) = dotProduct (J *ᵥ v) (Hf *ᵥ (J *ᵥ v)) +
        ∑ j : Fin k, r j * dotProduct v (Hfk j *ᵥ v)) ∧
    ((∀ u : Fin k → ℝ, 0 ≤ dotProduct u (Hf *ᵥ u)) →
      ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (GN *ᵥ v)) ∧
    (r = 0 → H = GN) ∧
    (∀ v : Fin n → ℝ,
      dotProduct (J *ᵥ v) (Hf *ᵥ (J *ᵥ v)) + ∑ j : Fin k, r j * dotProduct v (Hfk j *ᵥ v) < 0 →
      dotProduct v (H *ᵥ v) < 0)

theorem kfac_kronecker_inverse
    {m n : ℕ} (A Ainv : Matrix (Fin m) (Fin m) ℝ) (B Binv : Matrix (Fin n) (Fin n) ℝ)
    (hAL : Ainv * A = 1) (hAR : A * Ainv = 1)
    (hBL : Binv * B = 1) (hBR : B * Binv = 1) :
    (Ainv ⊗ₖ Binv) * (A ⊗ₖ B) = 1 ∧
    (A ⊗ₖ B) * (Ainv ⊗ₖ Binv) = 1

theorem natural_grad_kfac_o38_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
    let Jinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 2]
    let Gθ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let gθ : Fin 2 → ℝ := ![1, 1]
    (J *ᵥ -((Jinv * Gθ * Jinvᵀ) *ᵥ (Jᵀ *ᵥ gθ)) = ![-1, -1] ∧
     -(J *ᵥ (Jᵀ *ᵥ gθ)) = ![-4, -(1 / 4)]) ∧
    (let Jf : Matrix (Fin 1) (Fin 2) ℝ := 0
     let Hf : Matrix (Fin 1) (Fin 1) ℝ := 1
     let r : Fin 1 → ℝ := ![-2]
     let Hfk : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => ![![0, 1], ![1, 0]]
     let v : Fin 2 → ℝ := ![1, 1]
     dotProduct v (gaussNewton Jf Hf *ᵥ v) = 0 ∧
     dotProduct v ((gaussNewton Jf Hf + resCurvature r Hfk) *ᵥ v) = -4) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
     let Ainv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 1]
     let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 10]
     let Binv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 10]
     (Ainv ⊗ₖ Binv) * (A ⊗ₖ B) = 1 ∧ (A ⊗ₖ B) * (Ainv ⊗ₖ Binv) = 1)

```

### `A37` — A37 (`A-6` | Level-2 Frontier): Permutation-Invariant Attention vs. Recurrent State-Tracking Separation
*File*: `TheoryLab/NNSubRiemannian/A37AttentionVsRNNStateTracking.lean` (502 lines | 4 theorems, 0 lemmas, 9 defs)

**Definitions**: `unifAttn`, `softmaxAttn`, `parityStep`, `parityFrom`, `parityRun`, `modRun`, `permMat`, `s3From`, `s3Run`

```lean
theorem perm_invariant_pooling_impossibility
    {T : ℕ} {α β γ : Type*}
    (pool : (Fin T → α) → β) (read : β → γ)
    (hinv : ∀ (x : Fin T → α) (π : Equiv.Perm (Fin T)), pool (x ∘ π) = pool x) :
    (∀ (x : Fin T → α) (π : Equiv.Perm (Fin T)), read (pool (x ∘ π)) = read (pool x)) ∧
    (∀ (hT : 2 ≤ T) (a b : α), a ≠ b →
      ∀ (x : Fin T → α),
        x ⟨0, by omega⟩ = a → x ⟨1, by omega⟩ = b →
        let π := Equiv.swap (⟨0, by omega⟩ : Fin T) ⟨1, by omega⟩
        let x' := x ∘ π
        x' ⟨0, by omega⟩ = b ∧ x' ⟨1, by omega⟩ = a ∧
        x ≠ x' ∧ read (pool x) = read (pool x')) ∧
    (∀ (v : α → ℝ) (x : Fin T → α) (π : Equiv.Perm (Fin T)),
      unifAttn v (x ∘ π) = unifAttn v x) ∧
    (∀ (v : α → ℝ) (x y : Fin T → α) (i₀ : Fin T),
      (∀ i : Fin T, i ≠ i₀ → x i = y i) →
      |unifAttn v x - unifAttn v y| = |v (x i₀) - v (y i₀)| / (T : ℝ))

theorem bounded_logit_soft_attention_dilution
    {T : ℕ} (hT : 0 < T) {α : Type*}
    (s_x s_y : Fin T → ℝ) (v : α → ℝ) (x y : Fin T → α)
    (i₀ : Fin T) (c B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hagree_x : ∀ i : Fin T, i ≠ i₀ → x i = y i)
    (hagree_s : ∀ i : Fin T, i ≠ i₀ → s_x i = s_y i)
    (hsx_lo : ∀ i : Fin T, c ≤ s_x i) (hsx_hi : ∀ i : Fin T, s_x i ≤ c + B)
    (hsy_lo : ∀ i : Fin T, c ≤ s_y i) (hsy_hi : ∀ i : Fin T, s_y i ≤ c + B)
    (hv_bound : ∀ a : α, |v a| ≤ M) :
    let wx := fun i => Real.exp (s_x i) / ∑ j : Fin T, Real.exp (s_x j)
    let wy := fun i => Real.exp (s_y i) / ∑ j : Fin T, Real.exp (s_y j)
    (∑ i : Fin T, |wx i - wy i|) ≤ 2 * (Real.exp B - 1) / (T : ℝ) ∧
    |softmaxAttn s_x v x - softmaxAttn s_y v y| ≤ (3 * Real.exp B - 1) * M / (T : ℝ)

theorem rnn_ssm_parity_zk_and_s3_state_tracking :
    (∀ l : List Bool, parityRun l = (-1 : ℝ) ^ (l.count true) ∧ |parityRun l| = 1) ∧
    (∀ l₁ l₂ : List Bool, parityRun (l₁ ++ l₂) = parityRun l₁ * parityRun l₂) ∧
    (∀ (l₁ l₂ : List Bool) (b : Bool),
      |parityRun (l₁ ++ b :: l₂) - parityRun (l₁ ++ (!b) :: l₂)| = 2) ∧
    (∀ (k : ℕ) (l : List (ZMod k)), modRun k l = l.sum) ∧
    (∀ (k : ℕ), modRun k (List.replicate k (1 : ZMod k)) = 0) ∧
    (∀ l : List (Equiv.Perm (Fin 3)),
      s3Run l = permMat (l.foldl (fun g σ => σ * g) 1)) ∧
    (∀ l₁ l₂ : List (Equiv.Perm (Fin 3)), s3Run (l₁ ++ l₂) = s3Run l₂ * s3Run l₁) ∧
    (s3Run [Equiv.swap 0 1, Equiv.swap 1 2] ≠ s3Run [Equiv.swap 1 2, Equiv.swap 0 1])

theorem attention_vs_rnn_a37_witness :
    let v : Bool → ℝ := fun b => if b then -1 else 1
    let x100 : Fin 100 → Bool := fun _ => false
    let y100 : Fin 100 → Bool := fun i => if i = 0 then true else false
    (|unifAttn v x100 - unifAttn v y100| = 1 / 50) ∧
    (∀ (sx sy : Fin 100 → ℝ),
      (∀ i : Fin 100, i ≠ 0 → sx i = sy i) →
      (∀ i : Fin 100, 0 ≤ sx i ∧ sx i ≤ 1) →
      (∀ i : Fin 100, 0 ≤ sy i ∧ sy i ≤ 1) →
      |softmaxAttn sx v x100 - softmaxAttn sy v y100| ≤ (3 * Real.exp 1 - 1) / 100 ∧
      (3 * Real.exp 1 - 1) / 100 < 8 / 100) ∧
    (|parityRun (List.replicate 100 false) - parityRun (true :: List.replicate 99 false)| = 2) ∧
    (let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
     (∀ {β γ : Type*} (pool : (Fin 2 → Equiv.Perm (Fin 3)) → β) (read : β → γ),
       (∀ (z : Fin 2 → Equiv.Perm (Fin 3)) (π : Equiv.Perm (Fin 2)), pool (z ∘ π) = pool z) →
       read (pool ![s01, s12]) = read (pool ![s12, s01])) ∧
     s3Run [s01, s12] 0 1 = 1 ∧
     s3Run [s12, s01] 0 1 = 0)

```

### `M37` — M37 (`M-7` | Level-2 Frontier: Information Theory, Bottleneck & Rate-Distortion): — Gaussian Rate-Distortion Reverse Water-Filling, Shannon Data-Processing Chain Rule — & Exact Inf
*File*: `TheoryLab/NNSubRiemannian/M37RateDistortionAndIB.lean` (611 lines | 4 theorems, 0 lemmas, 7 defs)

**Definitions**: `gaussRate`, `waterFill`, `mutualInfo`, `condMutualInfo`, `ibRate`, `ibRel`, `ibLag`

```lean
theorem gaussian_rate_distortion_reverse_waterfilling {n : ℕ}
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) {θ : ℝ} (hθ : 0 < θ) :
    let dStar := waterFill v θ
    let D := ∑ i : Fin n, dStar i
    (∀ i, 0 < dStar i ∧ dStar i ≤ v i) ∧
    (∀ i, (1 / 2) * Real.log (v i / dStar i) = 0 ↔ v i ≤ θ) ∧
    (∀ i, 0 < (1 / 2) * Real.log (v i / dStar i) ↔ θ < v i) ∧
    (∀ d : Fin n → ℝ, (∀ i, 0 < d i ∧ d i ≤ v i) → (∑ i : Fin n, d i) ≤ D →
      (D - ∑ i : Fin n, d i) / (2 * θ) ≤ gaussRate v d - gaussRate v dStar ∧
      gaussRate v dStar ≤ gaussRate v d ∧
      (gaussRate v d = gaussRate v dStar ↔ ∀ i, d i = dStar i))

theorem shannon_data_processing_inequality {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : X → Y → ℝ) (K : Y → Z → ℝ)
    (hpXY : ∀ x y, 0 ≤ pXY x y) (hK : ∀ y z, 0 ≤ K y z)
    (hK_sum : ∀ y, ∑ z : Z, K y z = 1) :
    let pXYZ : X → Y → Z → ℝ := fun x y z => pXY x y * K y z
    let pXZ : X → Z → ℝ := fun x z => ∑ y : Y, pXYZ x y z
    let pYZ : Y → Z → ℝ := fun y z => ∑ x : X, pXYZ x y z
    let pZ : Z → ℝ := fun z => ∑ x : X, ∑ y : Y, pXYZ x y z
    mutualInfo pXY - mutualInfo pXZ = condMutualInfo pXYZ ∧
    0 ≤ condMutualInfo pXYZ ∧
    mutualInfo pXZ ≤ mutualInfo pXY ∧
    (mutualInfo pXZ = mutualInfo pXY ↔
      ∀ x y z, 0 < pXYZ x y z → pXYZ x y z * pZ z = pXZ x z * pYZ y z)

theorem gaussian_information_bottleneck_phase_transition {ρ2 : ℝ}
    (hρ0 : 0 < ρ2) (hρ1 : ρ2 < 1) :
    (∀ β α : ℝ, 0 < β → 0 ≤ α →
      HasDerivAt (ibLag ρ2 β)
        ((1 / (2 * (1 + α))) * (ρ2 / (1 + (1 - ρ2) * α) - β⁻¹)) α) ∧
    (∀ β : ℝ, 0 < β → β ≤ ρ2⁻¹ →
      ∀ α : ℝ, 0 < α → ibLag ρ2 β α < ibLag ρ2 β 0) ∧
    (∀ β : ℝ, ρ2⁻¹ < β →
      let αStar := (β * ρ2 - 1) / (1 - ρ2)
      0 < αStar ∧
      (∀ α : ℝ, 0 ≤ α → α ≠ αStar → ibLag ρ2 β α < ibLag ρ2 β αStar) ∧
      ibRel ρ2 αStar = (1 / 2) * Real.log ((1 - β⁻¹) / (1 - ρ2)) ∧
      0 < ibRel ρ2 αStar) ∧
    Tendsto (fun β : ℝ => ibRel ρ2 ((β * ρ2 - 1) / (1 - ρ2)))
      (nhdsWithin ρ2⁻¹ (Set.Ioi ρ2⁻¹)) (nhds 0) ∧
    Tendsto (fun β : ℝ => ibRel ρ2 ((β * ρ2 - 1) / (1 - ρ2)))
      atTop (nhds ((1 / 2) * Real.log (1 / (1 - ρ2))))

theorem info_bottleneck_waterfilling_m37_witness :
    let v : Fin 3 → ℝ := ![4, 1, 1 / 4]
    let dAlt : Fin 3 → ℝ := ![5 / 4, 3 / 4, 1 / 4]
    waterFill v 1 = ![1, 1, 1 / 4] ∧
    (∑ i : Fin 3, waterFill v 1 i) = 9 / 4 ∧
    gaussRate v (waterFill v 1) = Real.log 2 ∧
    gaussRate v (waterFill v 1) < gaussRate v dAlt ∧
    (∀ α : ℝ, 0 < α → ibLag (1 / 2) 2 α < ibLag (1 / 2) 2 0) ∧
    (∀ α : ℝ, 0 ≤ α → α ≠ 2 → ibLag (1 / 2) 4 α < ibLag (1 / 2) 4 2) ∧
    ibRate 2 = (1 / 2) * Real.log 3 ∧
    ibRel (1 / 2) 2 = (1 / 2) * Real.log (3 / 2)

```

### `D36` — D36 (`D-8` | Level-2 Frontier: Self-Supervised / Contrastive Learning & BYOL Anti-Collapse): — Hyperspherical InfoNCE Alignment-Uniformity, Simplex ETF Optimality, Dimensional-Coll
*File*: `TheoryLab/NNSubRiemannian/D36ContrastiveETFAndBYOL.lean` (718 lines | 5 theorems, 4 lemmas, 4 defs)

**Definitions**: `infoNCE`, `uniformity`, `frobSq`, `frobInner`

```lean
theorem infonce_alignment_uniformity_and_simplex_etf {K : ℕ} (hK : 2 ≤ K) {τ : ℝ} (hτ : 0 < τ) :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : Fin K → E),
      (∀ i, ‖u i‖ = 1) → (∀ i, ‖v i‖ = 1) →
      infoNCE u v τ =
        (1 / (2 * (K : ℝ) * τ)) * (∑ i : Fin K, ‖u i - v i‖ ^ 2) - 1 / τ +
        (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (∑ j : Fin K, Real.exp (⟪u j, v i⟫ / τ))) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (u : Fin K → E), (∀ i, ‖u i‖ = 1) →
      let lb := (K : ℝ) * ((K : ℝ) - 1) * Real.exp (-(1 / (((K : ℝ) - 1) * τ)))
      lb ≤ uniformity u τ ∧
      (uniformity u τ = lb ↔ ∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1))) ∧
      ((∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1))) →
        (∑ i : Fin K, u i = 0) ∧
        LinearIndependent ℝ (fun i : Fin (K - 1) => u ⟨i.val, by omega⟩)) ∧
      (Module.finrank ℝ E < K - 1 → lb < uniformity u τ)) ∧
    (∃ u : Fin K → EuclideanSpace ℝ (Fin K),
      (∀ i, ‖u i‖ = 1) ∧
      (∀ i j : Fin K, i ≠ j → ⟪u i, u j⟫ = -(1 / ((K : ℝ) - 1))) ∧
      uniformity u τ = (K : ℝ) * ((K : ℝ) - 1) * Real.exp (-(1 / (((K : ℝ) - 1) * τ))))

theorem symmetric_no_stopgrad_collapse {m d : ℕ}
    (W₁ W₂ : ℝ → Matrix (Fin m) (Fin d) ℝ) (SigmaM : Matrix (Fin d) (Fin d) ℝ)
    {σMin lam : ℝ}
    (hpsd : ∀ x : Fin d → ℝ, σMin * (∑ j : Fin d, x j ^ 2) ≤ ∑ j : Fin d, ∑ k : Fin d, x j * SigmaM j k * x k)
    (hW₁ : ∀ t i j, HasDerivAt (fun s => W₁ s i j) (-((W₁ t - W₂ t) * SigmaM) i j - lam * W₁ t i j) t)
    (hW₂ : ∀ t i j, HasDerivAt (fun s => W₂ s i j) (((W₁ t - W₂ t) * SigmaM) i j - lam * W₂ t i j) t) :
    (∀ t ≥ 0, frobSq (W₁ t - W₂ t) ≤ Real.exp (-2 * (2 * σMin + lam) * t) * frobSq (W₁ 0 - W₂ 0)) ∧
    (∀ t, W₁ = W₂ →
      frobSq (W₁ t) = Real.exp (-2 * lam * t) * frobSq (W₁ 0))

theorem byol_stopgrad_noether_and_anticollapse {m d : ℕ}
    (W : ℝ → Matrix (Fin m) (Fin d) ℝ) (P : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (SigmaM : Matrix (Fin d) (Fin d) ℝ) (hSigmaMsym : SigmaMᵀ = SigmaM)
    (hW : ∀ (t : ℝ) (i : Fin m) (j : Fin d),
      HasDerivAt (fun s => W s i j) (((((P t)ᵀ - (1 : Matrix (Fin m) (Fin m) ℝ)) * W t) * SigmaM) i j) t)
    (hP : ∀ (t : ℝ) (i j : Fin m),
      HasDerivAt (fun s => P s i j) ((((1 : Matrix (Fin m) (Fin m) ℝ) - P t) * (W t * SigmaM * (W t)ᵀ)) i j) t) :
    (∀ t, HasDerivAt (fun s => frobSq (W s))
      (2 * Matrix.trace (((P t)ᵀ - 1) * (W t * SigmaM * (W t)ᵀ))) t) ∧
    (∀ t, HasDerivAt (fun s => frobSq (W s) + 2 * Matrix.trace (P s)) 0 t) ∧
    (∀ t, frobSq (W t) + 2 * Matrix.trace (P t) = frobSq (W 0) + 2 * Matrix.trace (P 0)) ∧
    (∀ (t : ℝ) (lamP : ℝ) {r : ℕ} (B : Matrix (Fin d) (Fin r) ℝ),
      SigmaM = B * Bᵀ →
      (∀ x : Fin m → ℝ, (lamP - 1) * (∑ i : Fin m, x i ^ 2) ≤
        ∑ i : Fin m, ∑ j : Fin m, x i * (((P t)ᵀ - 1) i j) * x j) →
      2 * (lamP - 1) * Matrix.trace (W t * SigmaM * (W t)ᵀ) ≤
        2 * Matrix.trace (((P t)ᵀ - 1) * (W t * SigmaM * (W t)ᵀ)))

theorem byol_eigenmode_anticollapse (w p : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hw : ∀ t, HasDerivAt w ((p t - 1) * σ * w t) t)
    (hp : ∀ t, HasDerivAt p ((1 - p t) * σ * w t ^ 2) t) :
    (∀ t, p t + w t ^ 2 / 2 = p 0 + w 0 ^ 2 / 2) ∧
    (∀ t, HasDerivAt (fun s => w s ^ 2) (2 * (p t - 1) * σ * w t ^ 2) t) ∧
    (∀ t, 1 < p t → w t ≠ 0 → 0 < 2 * (p t - 1) * σ * w t ^ 2) ∧
    (∀ t, 1 < p 0 + w 0 ^ 2 / 2 → p t < 1 → 2 * (p 0 + w 0 ^ 2 / 2 - 1) < w t ^ 2)

theorem contrastive_etf_byol_d36_witness :
    let e2 : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]
    let uETF : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![e2 (1, 0), e2 (-1 / 2, Real.sqrt 3 / 2), e2 (-1 / 2, -(Real.sqrt 3 / 2))]
    let uCol : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![(WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1],
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![-1],
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]]
    let SigmaM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
    let P0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 2, 1 / 2]
    let W0 : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∀ i, ‖uETF i‖ = 1) ∧
    (∀ τ : ℝ, 0 < τ → uniformity uETF τ = 6 * Real.exp (-(1 / (2 * τ)))) ∧
    (∀ τ : ℝ, 0 < τ → 6 * Real.exp (-(1 / (2 * τ))) < uniformity uCol τ) ∧
    frobSq W0 + 2 * Matrix.trace P0 = 6 ∧
    2 * Matrix.trace ((P0ᵀ - 1) * (W0 * SigmaM * W0ᵀ)) = 3 / 2 ∧
    (2 * (P0 0 0 - 1) * SigmaM 0 0 * (W0 0 0) ^ 2 = 2) ∧
    (2 * (P0 1 1 - 1) * SigmaM 1 1 * (W0 1 1) ^ 2 = -(1 / 2))

```
