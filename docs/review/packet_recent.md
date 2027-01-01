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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `1c114d3`, committed `2027-01-01 09:29:37 +0000`)
- **Generated**: `2027-01-01 09:36 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 334 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `334` Lean files (`353,756` lines), **`2414`** public `theorem` declarations, **`1777`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=50 (Architecture) | `O`=59 (Optimizers) | `D`=52 (Dynamics & Generalization) | `M`=47 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O55` — O55 (`O-2` | `O52 × O54`): — Complete Subcritical & Critical Balanced Self-Stabilization (`0 < η z ≤ 1`, `η S₀ < 4`), — Exact `A' B' = (1 - R²)² A B` Unbalanced Lyapunov Law, and `
*File*: `TheoryLab/NNSubRiemannian/O55BilinearCriticalAndUnbalanced.lean` (1106 lines | 8 theorems, 6 lemmas, 1 defs)

**Definitions**: `balG`

```lean
theorem balanced_two_step_factor (ζ x : ℝ) :
    let u := 1 + ζ - x
    balG ζ (balG ζ x) = (u * (1 + ζ - balG ζ x)) ^ 2 * x ∧
    u * (1 + ζ - balG ζ x) - 1 = (u - 1) * (u + 1) * (u ^ 2 - (1 + ζ) * u + 1)

theorem balG_at_peak_gt_third {ζ : ℝ} (hζ0 : 1 / 2 < ζ) (hζ1 : ζ ≤ 1) :
    (1 + ζ) / 3 < balG ζ ((4 / 27 : ℝ) * (1 + ζ) ^ 3)

theorem balG_global_conv_half_to_one {ζ x₀ : ℝ} (hζ0 : 1 / 2 < ζ) (hζ1 : ζ ≤ 1)
    (hx0 : 0 < x₀) (hx1 : x₀ < 1 + ζ) :
    Tendsto (fun t => (balG ζ)^[t] x₀) atTop (nhds ζ)

theorem bilinear_balanced_global_conv_one {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hμ1 : η * z ≤ 1)
    (a₀ : Fin d → ℝ)
    (hx0 : 0 < η * dotProduct a₀ a₀) (hx1 : η * dotProduct a₀ a₀ < 1 + η * z) :
    let traj := bilinearVecIter η z a₀ a₀
    Tendsto (fun t => η * dotProduct (traj t).1 (traj t).1) atTop (nhds (η * z)) ∧
    Tendsto (fun t => bilinearRes z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop (nhds (2 * z))

theorem bilinearVec_AB_prod_step {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) :
    let A := bilinA η a b
    let B := bilinB η a b
    let R := η * bilinearRes z a b
    let p' := bilinearVecStep η z (a, b)
    bilinA η p'.1 p'.2 * bilinB η p'.1 p'.2 = (1 - R ^ 2) ^ 2 * (A * B)

theorem bilinear_unbalanced_conv_of_pos_lim {d : ℕ} {η z c : ℝ}
    (hη : 0 < η) (_hc_nn : 0 ≤ c) (hc_lt : c ^ 2 < 2)
    (a₀ b₀ : Fin d → ℝ)
    (hR_bd : ∀ t : ℕ, |η * bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2| ≤ c)
    (hpos : ∃ δ > 0, ∀ t : ℕ,
      δ ≤ bilinA η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2 *
          bilinB η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2) :
    Tendsto (fun t => bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0)

theorem bilinear_unbalanced_global_conv_subcrit {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hμ1 : η * z < 1)
    (a₀ b₀ : Fin d → ℝ)
    (hA0_pos : 0 < bilinA η a₀ b₀)
    (hA0_hi : bilinA η a₀ b₀ ≤ (1 / 54 : ℝ) * (3 + η * z) ^ 3)
    (hB0_lo : 0 ≤ bilinB η a₀ b₀)
    (hB0_hi : bilinB η a₀ b₀ ≤ (1 - η * z) / 2)
    (hP0_hi : bilinA η a₀ b₀ * bilinB η a₀ b₀ ≤
      ((1 - η * z) / 2) * ((1 - ((1 / 54 : ℝ) * (3 + η * z) ^ 3 - η * z)) ^ 2 * (η * z))) :
    let traj := bilinearVecIter η z a₀ b₀
    (∀ t : ℕ, |η * bilinearRes z (traj t).1 (traj t).2| < 1) ∧
    Tendsto (fun t => bilinearRes z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop (nhds 0)

theorem o55_bilinear_critical_and_unbalanced_witness :
    (let a₀ : Fin 2 → ℝ := ![Real.sqrt (19 / 10), 0]
     let traj := bilinearVecIter 1 1 a₀ a₀
     bilinearSharp a₀ a₀ = 19 / 5 ∧
     Tendsto (fun t => bilinearRes 1 (traj t).1 (traj t).2) atTop (nhds 0) ∧
     Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop (nhds 2)) ∧
    (let s := Real.sqrt (27 / 25)
     let a₀ : Fin 2 → ℝ := ![s + 1 / 10, 1 / 10]
     let b₀ : Fin 2 → ℝ := ![s - 1 / 10, -(1 / 10)]
     let traj := bilinearVecIter 1 (9 / 10) a₀ b₀
     0 < bilinB 1 a₀ b₀ ∧
     bilinearImb a₀ b₀ ≠ 0 ∧
     bilinearSharp a₀ b₀ = 11 / 5 ∧
     (∀ t : ℕ, |bilinearRes (9 / 10) (traj t).1 (traj t).2| < 1) ∧
     Tendsto (fun t => bilinearRes (9 / 10) (traj t).1 (traj t).2) atTop (nhds 0) ∧
     Tendsto (fun t => bilinearVecLoss (9 / 10) (traj t).1 (traj t).2) atTop (nhds 0))

```

### `M43` — M43 (`M-4` | `M32 × M42`): — Exact Discrete 1D ReLU Neural-Net NTK `a = 4` Eigenvalue Law (`Θ(m^{-4})` via Courant–Fischer), — First-Principles `Θ(t^{-(b-1)/4})` Scaling Law & 2× H
*File*: `TheoryLab/NNSubRiemannian/M43ReLUNTKEigenScaling.lean` (969 lines | 4 theorems, 9 lemmas, 0 defs)

```lean
theorem relu_ntk_exact_eigenvalue_band {N : ℕ} (hN : 1 ≤ N) :
    ∃ (lam : ℕ → ℝ) (u : Fin N → (Fin N → ℝ)),
      (∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ k : Fin N, (reluMat N * (reluMat N)ᵀ).mulVec (u k) =
        ((2 * (N : ℝ) + 1) ^ 4 * lam (k.val + 1)) • u k) ∧
      (∀ k₁ k₂ : Fin N, k₁ ≤ k₂ → lam (k₂.val + 1) ≤ lam (k₁.val + 1)) ∧
      (∀ m ∈ Finset.Icc 1 N,
        (1 / (10000 * Real.pi ^ 4)) * (m : ℝ) ^ (-(4 : ℝ)) ≤ lam m ∧
        lam m ≤ 16 * (m : ℝ) ^ (-(4 : ℝ)))

theorem relu_ntk_emergent_scaling {N : ℕ} {b : ℝ} (hN : 1 ≤ N) (hb : 1 < b) :
    ∃ (lam : ℕ → ℝ) (u : Fin N → (Fin N → ℝ)),
      (∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ k : Fin N, (reluMat N * (reluMat N)ᵀ).mulVec (u k) =
        ((2 * (N : ℝ) + 1) ^ 4 * lam (k.val + 1)) • u k) ∧
      let cSq : ℕ → ℝ := fun m => (m : ℝ) ^ (-b)
      let γ : ℝ := (b - 1) / 4
      let p : ℕ := Nat.ceil (b / 4)
      let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
      let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * 4 - b + 1) +
          (1 + 1 / (b - 1))
      let κ_lo : ℝ := 1 / (10000 * Real.pi ^ 4)
      let κ_hi : ℝ := 16
      (∀ m ∈ Finset.Icc 1 N, κ_lo * (m : ℝ) ^ (-(4 : ℝ)) ≤ lam m ∧ lam m ≤ κ_hi * (m : ℝ) ^ (-(4 : ℝ))) ∧
      (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
        generalSpectralLoss lam cSq N t ≤ c_hi * (κ_lo * t) ^ (-γ)) ∧
      (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_hi * t → 2 * Nat.ceil ((κ_hi * t) ^ (1 / (4 : ℝ))) ≤ N →
        c_lo * (κ_hi * t) ^ (-γ) ≤ generalSpectralLoss lam cSq N t)

theorem relu_vs_heaviside_scaling_separation {b t : ℝ} (hb : 1 < b) (ht : 1 < t) :
    let γ_relu : ℝ := (b - 1) / 4
    let γ_heav : ℝ := (b - 1) / 2
    0 < γ_relu ∧ γ_relu = γ_heav / 2 ∧ γ_relu < γ_heav ∧
      t ^ (-γ_heav) < t ^ (-γ_relu)

theorem m43_relu_ntk_eigen_scaling_witness :
    (dotProduct ((diffMat 4).mulVec (![0, 1, 2, 0] : Fin 4 → ℝ))
      ((diffMat 4).mulVec (![0, 1, 2, 0] : Fin 4 → ℝ)) =
      dotProduct (((diffMat 4)ᵀ).mulVec (![0, 1, 2, 0] : Fin 4 → ℝ))
        (((diffMat 4)ᵀ).mulVec (![0, 1, 2, 0] : Fin 4 → ℝ))) ∧
    (∃ lam : ℕ → ℝ,
      1 / (10000 * Real.pi ^ 4) ≤ lam 1 ∧ lam 1 ≤ 16 ∧
      1 / (2560000 * Real.pi ^ 4) ≤ lam 4 ∧ lam 4 ≤ 1 / 16) ∧
    (((5 : ℝ) - 1) / 4 = 1 ∧ ((5 : ℝ) - 1) / 2 = 2 ∧
      (1 : ℝ) < 2 ∧ (2 : ℝ) ^ (-(2 : ℝ)) < (2 : ℝ) ^ (-(1 : ℝ)))

```

### `O54` — O54 (`O-2` | `O43 × O52`): — Full `2d`-Dimensional Nonlinear Period-2 Local Attraction Basin (`1 < η z < √5 - 1`), — Exact `(A_t, B_t)` 2-Variable Bilinear Reduction, and Global Ba
*File*: `TheoryLab/NNSubRiemannian/O54BilinearEoSBasinAndBalancedGlobal.lean` (881 lines | 5 theorems, 1 lemmas, 3 defs)

**Definitions**: `bilinA`, `bilinB`, `abStep`

```lean
theorem bilinearVec_AB_exact_step {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) :
    let A := bilinA η a b
    let B := bilinB η a b
    let p' := bilinearVecStep η z (a, b)
    0 ≤ (if 0 ≤ η then A else -A) ∧
    0 ≤ (if 0 ≤ η then B else -B) ∧
    η * bilinearRes z a b = A - B - η * z ∧
    η * bilinearSharp a b = 2 * (A + B) ∧
    η ^ 2 * bilinearImb a b ^ 2 ≤ 16 * A * B ∧
    (bilinA η p'.1 p'.2, bilinB η p'.1 p'.2) = abStep (η * z) (A, B)

theorem bilinear_super_eos_period2_local_basin {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hsuper : 1 < η * z) (hupper : η * z < Real.sqrt 5 - 1) :
    let μ := η * z
    let Δ := Real.sqrt ((μ - 1) * (μ + 3))
    let u₁ := (μ + 1 + Δ) / 2
    let u₂ := (μ + 1 - Δ) / 2
    ∃ δ K ρ : ℝ, 0 < δ ∧ 1 ≤ K ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ a₀ b₀ : Fin d → ℝ,
        |bilinA η a₀ b₀ - u₁| + K * bilinB η a₀ b₀ ≤ δ →
        let traj := bilinearVecIter η z a₀ b₀
        let A := fun t => bilinA η (traj t).1 (traj t).2
        let B := fun t => bilinB η (traj t).1 (traj t).2
        let r := fun t => bilinearRes z (traj t).1 (traj t).2
        let S := fun t => bilinearSharp (traj t).1 (traj t).2
        let C := fun t => bilinearImb (traj t).1 (traj t).2
        (∀ k : ℕ, |A (2 * k) - u₁| + K * B (2 * k) ≤ ρ ^ k * (|A 0 - u₁| + K * B 0)) ∧
        Tendsto B atTop (nhds 0) ∧
        Tendsto C atTop (nhds 0) ∧
        Tendsto (fun k => A (2 * k)) atTop (nhds u₁) ∧
        Tendsto (fun k => A (2 * k + 1)) atTop (nhds u₂) ∧
        Tendsto (fun k => S (2 * k)) atTop (nhds (2 * u₁ / η)) ∧
        Tendsto (fun k => S (2 * k + 1)) atTop (nhds (2 * u₂ / η)) ∧
        Tendsto (fun k => r (2 * k)) atTop (nhds ((u₁ - μ) / η)) ∧
        Tendsto (fun k => r (2 * k + 1)) atTop (nhds ((u₂ - μ) / η)) ∧
        0 < (u₁ - μ) ^ 2 / (2 * η ^ 2) ∧ 0 < (u₂ - μ) ^ 2 / (2 * η ^ 2)

theorem balanced_map_strict_lyapunov_four_fifths {ζ x : ℝ}
    (hζ0 : 0 < ζ) (hζ_hi : ζ ≤ 4 / 5) (hx0 : 0 < x) (hx1 : x < 1 + ζ) (hne : x ≠ ζ) :
    let g := x * (1 + ζ - x) ^ 2
    0 < g ∧ g < 1 + ζ ∧ |g - ζ| < |x - ζ|

theorem bilinear_balanced_global_conv_four_fifths {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hηz : η * z ≤ 4 / 5)
    {a₀ : Fin d → ℝ}
    (hpos : 0 < η * dotProduct a₀ a₀)
    (hhi : η * dotProduct a₀ a₀ < 1 + η * z) :
    let traj := bilinearVecIter η z a₀ a₀
    let x := fun t => bilinA η (traj t).1 (traj t).2
    (∀ t, 0 < x t ∧ x t < 1 + η * z ∧ |x (t + 1) - η * z| ≤ |x t - η * z|) ∧
    Tendsto x atTop (nhds (η * z)) ∧
    Tendsto (fun t => bilinearRes z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop (nhds (2 * z))

theorem o54_bilinear_eos_basin_and_four_fifths_witness :
    (∃ δ K ρ : ℝ, 0 < δ ∧ 1 ≤ K ∧ 0 < ρ ∧ ρ < 1 ∧
      (∃ a₀ b₀ : Fin 2 → ℝ,
        bilinB 3 a₀ b₀ > 0 ∧ bilinearImb a₀ b₀ ≠ 0 ∧
        |bilinA 3 a₀ b₀ - 4 / 3| + K * bilinB 3 a₀ b₀ ≤ δ) ∧
      ∀ a₀ b₀ : Fin 2 → ℝ,
        |bilinA 3 a₀ b₀ - 4 / 3| + K * bilinB 3 a₀ b₀ ≤ δ →
        let traj := bilinearVecIter 3 (13 / 36) a₀ b₀
        Tendsto (fun t => bilinB 3 (traj t).1 (traj t).2) atTop (nhds 0) ∧
        Tendsto (fun t => bilinearImb (traj t).1 (traj t).2) atTop (nhds 0) ∧
        Tendsto (fun k => bilinearSharp (traj (2 * k)).1 (traj (2 * k)).2) atTop (nhds (8 / 9)) ∧
        Tendsto (fun k => bilinearSharp (traj (2 * k + 1)).1 (traj (2 * k + 1)).2) atTop (nhds (1 / 2))) ∧
    (bilinearSharp (![6 / 5, 0] : Fin 2 → ℝ) (![6 / 5, 0] : Fin 2 → ℝ) = 72 / 25 ∧
      Tendsto (fun t => bilinearRes (4 / 5)
        (bilinearVecIter 1 (4 / 5) ![6 / 5, 0] ![6 / 5, 0] t).1
        (bilinearVecIter 1 (4 / 5) ![6 / 5, 0] ![6 / 5, 0] t).2) atTop (nhds 0) ∧
      Tendsto (fun t => bilinearSharp
        (bilinearVecIter 1 (4 / 5) ![6 / 5, 0] ![6 / 5, 0] t).1
        (bilinearVecIter 1 (4 / 5) ![6 / 5, 0] ![6 / 5, 0] t).2) atTop (nhds (8 / 5)))

```

### `A50` — A50 (`A-5` | `A42 × A47`): — Unconditional `w₀ = 1` Selective-SSM Phase-0 Wiener Shrinkage Into the `Ω((8/5)^{2T}/(η T))` — Starvation Plateau & Coupled DeepSeek-V3 Bias-Balanced /
*File*: `TheoryLab/NNSubRiemannian/A50SelSSMPhase0AndBiasBalMoE.lean` (1120 lines | 6 theorems, 4 lemmas, 4 defs)

**Definitions**: `top1Load0`, `deepseekMoEStep`, `softMoeUniformLoss`, `softMoeSwitchLoss`

```lean
theorem jointSel_from_unit_init_full_plateau {T : ℕ} (hT : 35 ≤ T) {η : ℝ}
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 8) :
    let B : ℝ := (5 / 8 : ℝ) ^ (T + 1)
    let M : ℝ := 200 * ((T : ℝ) + 1) * (5 / 8 : ℝ) ^ (2 * T + 2)
    ∃ t₀ : ℕ,
      (t₀ : ℝ) ≤ 12 / (7 * η * B) + 1 ∧
      (∀ t : ℕ, t ≤ t₀ →
        let s := (jointSelStep T η)^[t] (0, 1, 1)
        s.2.1 = s.2.2 ∧ 0 ≤ s.2.1 ∧ s.2.1 ^ 2 ≤ 1 ∧ s.1 ≤ 9 / 20) ∧
      ((jointSelStep T η)^[t₀] (0, 1, 1)).2.1 ^ 2 ≤ 8 * B ∧
      (∀ t : ℕ, t₀ ≤ t → η * ((t - t₀ : ℕ) : ℝ) * M ≤ 1 / 20 →
        let s := (jointSelStep T η)^[t] (0, 1, 1)
        s.2.1 = s.2.2 ∧ 0 ≤ s.2.1 ∧ s.2.1 ^ 2 ≤ 8 * B ∧ s.1 ≤ 1 / 2 ∧
        |jointSelGradAlpha T s.1 s.2.1 s.2.2| ≤ M ∧
        1 / 3 ≤ jointSelLoss T s.1 s.2.1 s.2.2) ∧
      (∀ t : ℕ, (t ≤ t₀ ∨ η * ((t - t₀ : ℕ) : ℝ) * M ≤ 1 / 20) →
        let s := (jointSelStep T η)^[t] (0, 1, 1)
        1 / 3 ≤ jointSelLoss T s.1 s.2.1 s.2.2)

theorem deepseek_bias_bal_top1_moe_global_conv {r0 β γ η b0 w0 w1 : ℝ}
    (hβ : 0 < β) (hγ0 : 0 < γ) (hγ_le : γ ≤ 2 * β) (hη0 : 0 < η) (hη4 : η < 4) :
    ∃ Tesc : ℕ,
      let stT := (deepseekMoEStep r0 β γ η)^[Tesc] (b0, w0, w1)
      (-β ≤ r0 + stT.1 ∧ r0 + stT.1 < β) ∧
      (∀ t : ℕ,
        let st := (deepseekMoEStep r0 β γ η)^[Tesc + t] (b0, w0, w1)
        st.1 = stT.1 ∧ top1Load0 (r0 + st.1) β = 1 / 2 ∧
        top1MoeTaskLoss (r0 + st.1) β st.2.1 st.2.2 =
          (1 - η / 2) ^ (2 * t) * top1MoeTaskLoss (r0 + stT.1) β stT.2.1 stT.2.2) ∧
      Tendsto (fun t =>
        let st := (deepseekMoEStep r0 β γ η)^[Tesc + t] (b0, w0, w1)
        top1MoeTaskLoss (r0 + st.1) β st.2.1 st.2.2) atTop (nhds 0)

theorem deepseek_bias_bal_overshoot_counterexample (η w0 w1 : ℝ) :
    ∀ t : ℕ,
      let st := (deepseekMoEStep (3 / 2) 1 3 η)^[t] (0, w0, w1)
      (st.1 = if Even t then 0 else -3) ∧
      1 / 2 ≤ top1MoeTaskLoss ((3 / 2 : ℝ) + st.1) 1 st.2.1 st.2.2

theorem softMoe_router_bias_collapse (r0 w0 w1 : ℝ)
    (hwin : (w0 - 1) ^ 2 < (w1 - 1) ^ 2) :
    let p := A42MoESSM.selSigmoid r0
    let dr := (1 / 2 : ℝ) * ((w0 - 1) ^ 2 - (w1 - 1) ^ 2) * (p * (1 - p))
    HasDerivAt (fun r => softMoeUniformLoss r w0 w1) dr r0 ∧ dr < 0

theorem softMoe_coupled_specialization_derivs (β w : ℝ) :
    let p := A42MoESSM.selSigmoid β
    HasDerivAt (fun b => softMoeSwitchLoss 0 b w (-w)) (-2 * w * p * (1 - p)) β ∧
    HasDerivAt (fun r => softMoeSwitchLoss r β w (-w)) 0 0 ∧
    HasDerivAt (fun u => softMoeSwitchLoss 0 β u (-w)) ((1 / 2 : ℝ) * (w - (2 * p - 1))) w ∧
    HasDerivAt (fun v => softMoeSwitchLoss 0 β w v) (-(1 / 2 : ℝ) * (w - (2 * p - 1))) (-w)

theorem a50_selssm_phase0_and_moe_witness :
    (∃ t₀ : ℕ, ∀ t : ℕ, t ≤ t₀ + 10000000 →
      let s := (jointSelStep 35 (1 / 8))^[t] (0, 1, 1)
      1 / 3 ≤ jointSelLoss 35 s.1 s.2.1 s.2.2) ∧
    (∃ Tesc : ℕ,
      let stT := (deepseekMoEStep (5 / 2) 1 (1 / 2) 1)^[Tesc] (0, 0, 0)
      (-1 ≤ (5 / 2 : ℝ) + stT.1 ∧ (5 / 2 : ℝ) + stT.1 < 1) ∧
      Tendsto (fun t =>
        let st := (deepseekMoEStep (5 / 2) 1 (1 / 2) 1)^[Tesc + t] (0, 0, 0)
        top1MoeTaskLoss ((5 / 2 : ℝ) + st.1) 1 st.2.1 st.2.2) atTop (nhds 0)) ∧
    (∀ t : ℕ,
      let st := (deepseekMoEStep (3 / 2) 1 3 1)^[t] (0, 0, 0)
      1 / 2 ≤ top1MoeTaskLoss ((3 / 2 : ℝ) + st.1) 1 st.2.1 st.2.2) ∧
    (HasDerivAt (fun r => softMoeUniformLoss r (1 / 2) 0) (-3 / 32) 0) ∧
    (HasDerivAt (fun b => softMoeSwitchLoss 0 b (1 / 2) (-1 / 2)) (-1 / 4) 0 ∧
     HasDerivAt (fun r => softMoeSwitchLoss r 0 (1 / 2) (-1 / 2)) 0 0)

```

### `D50` — D50 (`D-1` | `D38 × D40 × D41`): — Universal `K`-Independent Staircase Balance-PL Inequality, — All-`K` Front-Advancement & `O(K)`-Time Global Exponential Gradient-Flow Convergence
*File*: `TheoryLab/NNSubRiemannian/D50AllKStaircaseBalancePLAndEscape.lean` (598 lines | 8 theorems, 3 lemmas, 0 defs)

```lean
theorem staircase_balance_pl_all_K {K : ℕ} (α w : Fin K → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i : Fin K, |w i| ≤ B) :
    ∑ m : Fin K, (α m - prefixProdW w m.val) ^ 2 * prefixProdW w m.val ^ 2 ≤
      4 * B ^ 2 * ∑ i : Fin K, stairNegGrad α w i ^ 2

theorem staircase_K_indep_pl_of_floor {K : ℕ} (α w : Fin K → ℝ) {B c : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c)
    (hw : ∀ i : Fin K, |w i| ≤ B)
    (hp : ∀ m : Fin K, c ≤ |prefixProdW w m.val|) :
    c ^ 2 / (2 * B ^ 2) * staircaseLoss α w ≤ ∑ i : Fin K, stairNegGrad α w i ^ 2 ∨ B = 0

theorem staircase_K_indep_pl_pos {K : ℕ} (α w : Fin K → ℝ) {B c : ℝ}
    (hB : 0 < B) (hc : 0 < c)
    (hw : ∀ i : Fin K, |w i| ≤ B)
    (hp : ∀ m : Fin K, c ≤ |prefixProdW w m.val|) :
    c ^ 2 / (2 * B ^ 2) * staircaseLoss α w ≤ ∑ i : Fin K, stairNegGrad α w i ^ 2

theorem staircase_prefix_front_lower {K : ℕ} {w : Fin K → ℝ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hw : ∀ i : Fin K, 0 ≤ w i)
    (r : Fin K)
    (hprev : ∀ m : Fin K, m.val < r.val → c ≤ prefixProdW w m.val)
    (htail : ∀ m : Fin K, r.val ≤ m.val → prefixProdW w m.val ≤ 1)
    (hr_lt : prefixProdW w r.val < c) :
    c * (1 - c) ≤ stairNegGrad (fun _ => 1) w r ∧
    c ^ 2 * (1 - c) ^ 2 ≤ ∑ i : Fin K, stairNegGrad (fun _ => 1) w i ^ 2

theorem staircase_all_K_global_gf_exp_conv {K : ℕ} (hK : 0 < K) {B : ℝ} (hB : 1 ≤ B)
    {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hbound : ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ B)
    (htail : ∀ t ≥ 0, ∀ r : Fin K, prefixProdW (w t) r.val < 1 / 2 →
      ∀ m : Fin K, r.val ≤ m.val → prefixProdW (w t) m.val ≤ 1) :
    let L : ℝ → ℝ := fun t => staircaseLoss (fun _ => 1) (w t)
    AntitoneOn L (Set.Ici 0) ∧
    (∃ T : ℝ, 0 ≤ T ∧ T ≤ 64 * B ^ 2 * L 0 ∧
      L T ≤ 1 / 8 ∧
      (∀ t ≥ T, L t ≤ (1 / 8 : ℝ) * Real.exp (-((t - T) / (8 * B ^ 2)))) ∧
      Tendsto L atTop (nhds 0) ∧
      (∀ i : Fin K, Tendsto (fun t => w t i) atTop (nhds 1)))

theorem staircase_all_K_gf_balance_ordering {K : ℕ} {w : ℝ → Fin K → ℝ}
    (h0 : w 0 = 0)
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) :
    (∀ t ≥ 0, staircaseLoss (fun _ => 1) (w t) ≤ (K : ℝ) / 2 ∧
      ∀ m : Fin K, |prefixProdW (w t) m.val| ≤ 1 + Real.sqrt K) ∧
    (∀ (T : ℝ) (i : Fin K) (hnext : i.val + 1 < K),
      (∀ τ ∈ Set.Icc 0 T, 0 ≤ prefixProdW (w τ) i.val ∧ prefixProdW (w τ) i.val ≤ 1) →
      ∀ t ∈ Set.Icc 0 T, w t ⟨i.val + 1, hnext⟩ ^ 2 ≤ w t i ^ 2)

theorem staircase_all_K_sublevel_box {K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (w : Fin K → ℝ)
    (hL : staircaseLoss (fun _ => 1) w ≤ δ ^ 2 / 2) (m : Fin K) :
    1 - δ ≤ prefixProdW w m.val ∧ prefixProdW w m.val ≤ 1 + δ

theorem d50_all_k_staircase_witness :
    (∀ (w4 : Fin 4 → ℝ), (∀ i, |w4 i| ≤ 6 / 5) → (∀ m : Fin 4, 1 / 2 ≤ |prefixProdW w4 m.val|) →
      (25 / 288 : ℝ) * staircaseLoss (fun _ => 1) w4 ≤ ∑ i : Fin 4, stairNegGrad (fun _ => 1) w4 i ^ 2) ∧
    (∀ (w8 : Fin 8 → ℝ), (∀ i, |w8 i| ≤ 6 / 5) → (∀ m : Fin 8, 1 / 2 ≤ |prefixProdW w8 m.val|) →
      (25 / 288 : ℝ) * staircaseLoss (fun _ => 1) w8 ≤ ∑ i : Fin 8, stairNegGrad (fun _ => 1) w8 i ^ 2) ∧
    (∀ (w20 : Fin 20 → ℝ), (∀ i, |w20 i| ≤ 6 / 5) → (∀ m : Fin 20, 1 / 2 ≤ |prefixProdW w20 m.val|) →
      (25 / 288 : ℝ) * staircaseLoss (fun _ => 1) w20 ≤ ∑ i : Fin 20, stairNegGrad (fun _ => 1) w20 i ^ 2) ∧
    ((1 / 4 : ℝ) ≤ stairNegGrad (fun _ => 1) (![1, 1, 0, 0] : Fin 4 → ℝ) 2 ∧
     (1 / 16 : ℝ) ≤ ∑ i : Fin 4, stairNegGrad (fun _ => 1) (![1, 1, 0, 0] : Fin 4 → ℝ) i ^ 2) ∧
    (∀ (w4 : Fin 4 → ℝ), staircaseLoss (fun _ => 1) w4 ≤ 1 / 8 →
      ∀ m : Fin 4, 1 / 2 ≤ prefixProdW w4 m.val ∧ prefixProdW w4 m.val ≤ 3 / 2)

```

### `M42` — M42 (`M-4` | `M32 × M04`): — `d`-Dimensional Periodic Sobolev/Matérn Scaling (`(2s - d)/(2α)` Curse of Dimensionality), — Exact Chinchilla Optimal `(N, D)` Compute-Allocation Front
*File*: `TheoryLab/NNSubRiemannian/M42MultiDimSobolevChinchillaAndReLUNTK.lean` (1029 lines | 12 theorems, 2 lemmas, 7 defs)

**Definitions**: `torusLapEig`, `shellRad`, `posCube`, `chinchillaLoss`, `heavisideMat`, `reluMat`, `diffMat`

```lean
theorem exists_shell_ordered_enum {d : ℕ} (hd : 0 < d) (R : ℕ) :
    ∃ e : Fin ((R + 1) ^ d - 1) ≃ posCube hd R,
      ∀ i : Fin ((R + 1) ^ d - 1),
        let r := shellRad hd (e i).val
        r ^ d ≤ i.val + 1 ∧ i.val + 1 ≤ (r + 1) ^ d - 1

theorem multidim_torus_matern_emergent_scaling {d N R : ℕ} {α s : ℝ}
    (hd : 0 < d) (hN : 2 ≤ N) (hR : R ≤ N / 2)
    (hα : 0 < α) (hs : (d : ℝ) / 2 < s) :
    let M : ℕ := (R + 1) ^ d - 1
    let a : ℝ := 2 * α / (d : ℝ)
    let b : ℝ := 2 * s / (d : ℝ)
    let γ : ℝ := (2 * s - (d : ℝ)) / (2 * α)
    ∃ (lam cSq : ℕ → ℝ),
      (∃ e : Fin M ≃ posCube hd R, ∀ i : Fin M,
        lam (i.val + 1) = ((N : ℝ) ^ 2 * torusLapEig N (e i).val) ^ (-α) ∧
        cSq (i.val + 1) = ((N : ℝ) ^ 2 * torusLapEig N (e i).val) ^ (-s)) ∧
      (0 < γ) ∧
      (let p : ℕ := Nat.ceil (b / a)
       let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
       let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
           (1 + 1 / (b - 1))
       let κ_lo : ℝ := (4 * Real.pi ^ 2 * (d : ℝ)) ^ (-α)
       let κ_hi : ℝ := (4 : ℝ) ^ (-α)
       let μ_lo : ℝ := (4 * Real.pi ^ 2 * (d : ℝ)) ^ (-s)
       let μ_hi : ℝ := (4 : ℝ) ^ (-s)
       (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
         generalSpectralLoss lam cSq M t ≤ μ_hi * c_hi * (κ_lo * t) ^ (-γ)) ∧
       (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_hi * t → 2 * Nat.ceil ((κ_hi * t) ^ (1 / a)) ≤ M →
         μ_lo * c_lo * (κ_hi * t) ^ (-γ) ≤ generalSpectralLoss lam cSq M t))

theorem curse_of_dim_exponent_drop {d1 d2 : ℕ} {α s : ℝ}
    (h12 : d1 < d2) (hα : 0 < α) :
    (2 * s - (d2 : ℝ)) / (2 * α) < (2 * s - (d1 : ℝ)) / (2 * α)

theorem chinchilla_optimal_allocation_exact {E A B α β C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) :
    let Nstar := ((α * A / (β * B)) * (C / 6) ^ β) ^ (1 / (α + β))
    let Dstar := (C / 6) / Nstar
    let Lstar := E + (α + β) * (A / β) ^ (β / (α + β)) * (B / α) ^ (α / (α + β)) *
        (C / 6) ^ (-(α * β / (α + β)))
    0 < Nstar ∧ 0 < Dstar ∧ 6 * Nstar * Dstar = C ∧
    α * A * Nstar ^ (-α) = β * B * Dstar ^ (-β) ∧
    chinchillaLoss E A B α β Nstar Dstar = Lstar ∧
    (∀ N D : ℝ, 0 < N → 0 < D → 6 * N * D = C →
      Lstar ≤ chinchillaLoss E A B α β N D ∧
      (chinchillaLoss E A B α β N D = Lstar ↔ N = Nstar ∧ D = Dstar))

theorem chinchilla_suboptimal_exponent_gap {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hne : p ≠ β / (α + β)) :
    min (α * p) (β * (1 - p)) < α * β / (α + β)

theorem heaviside_ntk_eq_min (N : ℕ) (i j : Fin N) :
    (heavisideMat N * (heavisideMat N)ᵀ) i j = ((min i.val j.val + 1 : ℕ) : ℝ)

theorem diffMat_mul_heavisideMat (N : ℕ) : diffMat N * heavisideMat N = 1

theorem diffMat_mul_reluMat (N : ℕ) : diffMat N * reluMat N = heavisideMat N

theorem diffMat_sq_mul_reluMat (N : ℕ) :
    (diffMat N * diffMat N) * reluMat N = 1 ∧
    (reluMat N * (reluMat N)ᵀ) * (((diffMat N * diffMat N)ᵀ) * (diffMat N * diffMat N)) = 1

theorem heaviside_ntk_exact_eig {N : ℕ} (k : Fin N) :
    let θ : ℝ := (2 * (k.val : ℝ) + 1) * Real.pi / (2 * (N : ℝ) + 1)
    let v : Fin N → ℝ := fun j => Real.sin (((j.val : ℝ) + 1) * θ)
    let μ : ℝ := 4 * Real.sin (θ / 2) ^ 2
    0 < μ ∧
    ((diffMat N)ᵀ * diffMat N).mulVec v = μ • v ∧
    (heavisideMat N * (heavisideMat N)ᵀ).mulVec v = μ⁻¹ • v

theorem heaviside_ntk_emergent_scaling {N : ℕ} {b : ℝ} (hN : 1 ≤ N) (hb : 1 < b) :
    let lam : ℕ → ℝ := fun m =>
      if 1 ≤ m ∧ m ≤ N then
        ((2 * (N : ℝ) + 1) ^ 2 * 4 *
          Real.sin ((2 * ((m - 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1))) ^ 2)⁻¹
      else 0
    let cSq : ℕ → ℝ := fun m => (m : ℝ) ^ (-b)
    let γ : ℝ := (b - 1) / 2
    let p : ℕ := Nat.ceil (b / 2)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * 2 - b + 1) +
        (1 + 1 / (b - 1))
    let κ_lo : ℝ := 1 / (4 * Real.pi ^ 2)
    (∀ m ∈ Finset.Icc 1 N, κ_lo * (m : ℝ) ^ (-(2 : ℝ)) ≤ lam m ∧ lam m ≤ 1 * (m : ℝ) ^ (-(2 : ℝ))) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
      generalSpectralLoss lam cSq N t ≤ c_hi * (κ_lo * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ t → 2 * Nat.ceil (t ^ (1 / (2 : ℝ))) ≤ N →
      c_lo * t ^ (-γ) ≤ generalSpectralLoss lam cSq N t)

theorem m42_multidim_chinchilla_relu_ntk_witness :
    ((2 * (2 : ℝ) - 3) / (2 * 1) < (2 * (2 : ℝ) - 2) / (2 * 1) ∧
     (2 * (2 : ℝ) - 2) / (2 * 1) < (2 * (2 : ℝ) - 1) / (2 * 1)) ∧
    (chinchillaLoss 0 1 1 1 1 2 2 = 1 ∧ chinchillaLoss 0 1 1 1 1 4 1 = 5 / 4 ∧
     ∀ N D : ℝ, 0 < N → 0 < D → 6 * N * D = 24 →
       1 ≤ chinchillaLoss 0 1 1 1 1 N D ∧
       (chinchillaLoss 0 1 1 1 1 N D = 1 ↔ N = 2 ∧ D = 2)) ∧
    ((heavisideMat 3 * (heavisideMat 3)ᵀ) 1 2 = 2 ∧
     (diffMat 3 * diffMat 3) * reluMat 3 = 1 ∧
     (reluMat 3 * (reluMat 3)ᵀ) * (((diffMat 3 * diffMat 3)ᵀ) * (diffMat 3 * diffMat 3)) = 1)

```
