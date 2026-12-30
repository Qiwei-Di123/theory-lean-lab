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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `5d62948`, committed `2026-12-30 14:34:28 +0000`)
- **Generated**: `2026-12-30 14:39 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 284 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `284` Lean files (`276,455` lines), **`1931`** public `theorem` declarations, **`1207`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=41 (Architecture) | `O`=43 (Optimizers) | `D`=41 (Dynamics & Generalization) | `M`=35 (Macro Effective Theory) | Base=93

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O43` — O43 (`O-2` | `O03 × O39 × C01`): — General-Angle & Arbitrary-`d` Rotating-Eigenspace EoS Phase Diagrams — and Exact Multi-Step Coupled Bilinear EoS Self-Stabilization
*File*: `TheoryLab/NNSubRiemannian/O43RotatingAndBilinearEoS.lean` (1683 lines | 13 theorems, 2 lemmas, 11 defs)

**Definitions**: `cycNext`, `signedCycShiftMat`, `cycMonoMat`, `bilinearVecLoss`, `bilinearRes`, `bilinearSharp`, `bilinearImb`, `bilinearAlpha`, `bilinearBeta`, `bilinearVecStep`, `bilinearVecIter`

```lean
theorem mat2_pow_tendsto_zero_iff_jury (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ x₀ : Fin 2 → ℝ, Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀))
      atTop (𝓝 0)) ↔
    |Matrix.det M| < 1 ∧ |Matrix.trace M| < 1 + Matrix.det M

theorem rotating_eos_general_angle_iff (ω η lam₁ lam₂ : ℝ) :
    let d₁ := 1 - η * lam₁
    let d₂ := 1 - η * lam₂
    let x := fun x₀ => rotGDIter ω η lam₁ lam₂ x₀
    Matrix.trace (monoMat ω η lam₁ lam₂) = (d₁ + d₂) * Real.cos ω ∧
    Matrix.det (monoMat ω η lam₁ lam₂) = d₁ * d₂ ∧
    ((∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (x x₀ t) (x x₀ t)) atTop (𝓝 0)) ↔
      |d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos ω| < 1 + d₁ * d₂)

theorem rotating_eos_angle_monotonicity_and_opt (ω₁ ω₂ η lam₁ lam₂ : ℝ)
    (hcos : |Real.cos ω₂| ≤ |Real.cos ω₁|) :
    let d₁ := 1 - η * lam₁
    let d₂ := 1 - η * lam₂
    ((|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos ω₁| < 1 + d₁ * d₂) →
      (|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos ω₂| < 1 + d₁ * d₂)) ∧
    ((|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos ω₁| < 1 + d₁ * d₂) →
      |d₁ * d₂| < 1) ∧
    (|d₁ * d₂| < 1 ↔
      (|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos (Real.pi / 2)| < 1 + d₁ * d₂))

theorem rotating_eos_recovers_static (η lam₁ lam₂ : ℝ) :
    let d₁ := 1 - η * lam₁
    let d₂ := 1 - η * lam₂
    (|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos 0| < 1 + d₁ * d₂) ↔ (|d₁| < 1 ∧ |d₂| < 1)

theorem cyclic_rotating_eos_iff {d : ℕ} (hd : 0 < d) (η : ℝ) (lam : Fin d → ℝ) :
    let M := cycMonoMat hd η lam
    let s : ℝ := if Even d then -1 else 1
    let p : ℝ := ∏ i : Fin d, (1 - η * lam i)
    let μ : ℝ := ∏ i : Fin d, |1 - η * lam i|
    M ^ d = (s * p) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    (∀ x₀ k, dotProduct ((M ^ (k * d)).mulVec x₀) ((M ^ (k * d)).mulVec x₀) =
      μ ^ (2 * k) * dotProduct x₀ x₀) ∧
    (μ < 1 → ∀ x₀, Tendsto (fun t => dotProduct ((M ^ t).mulVec x₀) ((M ^ t).mulVec x₀))
      atTop (𝓝 0)) ∧
    (μ = 1 → ∀ x₀ k,
      dotProduct ((M ^ (k * d)).mulVec x₀) ((M ^ (k * d)).mulVec x₀) = dotProduct x₀ x₀ ∧
      (M ^ (2 * d * k)).mulVec x₀ = x₀) ∧
    (1 < μ → ∀ x₀, 0 < dotProduct x₀ x₀ →
      Tendsto (fun k => dotProduct ((M ^ (k * d)).mulVec x₀) ((M ^ (k * d)).mulVec x₀))
        atTop atTop)

theorem cyclic_rotating_eos_super_deadbeat {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ)
    {i₀ : Fin d} (h1 : lam i₀ = 1) (x₀ : Fin d → ℝ) :
    (cycMonoMat hd 1 lam ^ d).mulVec x₀ = 0

theorem hasDerivAt_bilinearVecLoss {d : ℕ} (z : ℝ) (a b : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun s => bilinearVecLoss z (Function.update a i s) b)
      (bilinearRes z a b * b i) (a i) ∧
    HasDerivAt (fun s => bilinearVecLoss z a (Function.update b i s))
      (bilinearRes z a b * a i) (b i)

theorem bilinearVec_exact_macro_step {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) :
    let (a', b') := bilinearVecStep η z (a, b)
    let r := bilinearRes z a b
    let S := bilinearSharp a b
    let C := bilinearImb a b
    let α := bilinearAlpha a b
    let β := bilinearBeta a b
    bilinearAlpha a' b' = (1 - η * r) ^ 2 * α ∧
    bilinearBeta a' b' = (1 + η * r) ^ 2 * β ∧
    bilinearAlpha a' b' * bilinearBeta a' b' = (1 - η ^ 2 * r ^ 2) ^ 2 * (α * β) ∧
    bilinearImb a' b' = (1 - η ^ 2 * r ^ 2) * C ∧
    bilinearSharp a' b' = S + η * r ^ 2 * (η * S - 4) - 4 * η * z * r ∧
    bilinearRes z a' b' = (1 - η * S) * r + η ^ 2 * r ^ 2 * (r + z) ∧
    S = α + β ∧ 2 * (r + z) = α - β ∧ S ^ 2 = 4 * (α * β) + 4 * (r + z) ^ 2 ∧
    2 * |r + z| ≤ S

theorem bilinear_z0_eos_self_stabilization {d : ℕ} {η : ℝ} (hη : 0 < η)
    (a₀ b₀ : Fin d → ℝ) (_hS0_pos : 0 < bilinearSharp a₀ b₀)
    (hS0_lt : η * bilinearSharp a₀ b₀ < 4) :
    let traj := bilinearVecIter η 0 a₀ b₀
    let r := fun t => bilinearRes 0 (traj t).1 (traj t).2
    let S := fun t => bilinearSharp (traj t).1 (traj t).2
    let C := fun t => bilinearImb (traj t).1 (traj t).2
    (∀ t, 0 ≤ S t ∧ S (t + 1) ≤ S t ∧ (r t ≠ 0 → S (t + 1) < S t)) ∧
    (∀ T, ∑ t ∈ Finset.range T, r t ^ 2 ≤ S 0 / (η * (4 - η * S 0))) ∧
    Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun t => bilinearVecLoss 0 (traj t).1 (traj t).2) atTop (𝓝 0) ∧
    (∃ S_inf : ℝ, 0 ≤ S_inf ∧ S_inf ≤ S 0 ∧ Tendsto S atTop (𝓝 S_inf) ∧
      ((∀ t, r t ≠ 0) → S_inf ≤ 2 / η)) ∧
    (η * S 0 < 2 * Real.sqrt 2 →
      ∀ t, |C (t + 1)| ≤ |C t| ∧ (r t ≠ 0 → C t ≠ 0 → |C (t + 1)| < |C t|))

theorem bilinear_z0_sharp_4_over_eta_boundary {d : ℕ} {η : ℝ} (hη : 0 < η)
    (a₀ b₀ : Fin d → ℝ) :
    let traj := bilinearVecIter η 0 a₀ b₀
    let r := fun t => bilinearRes 0 (traj t).1 (traj t).2
    let S := fun t => bilinearSharp (traj t).1 (traj t).2
    (∀ t, 4 < η * S t → r t ≠ 0 → S t < S (t + 1)) ∧
    (a₀ = b₀ → 0 < r 0 →
      (η * S 0 = 4 → ∀ t, r t = r 0 ∧ S t = 4 / η) ∧
      (4 < η * S 0 → (∀ t, r t < r (t + 1) ∧ S t < S (t + 1)) ∧
        Tendsto r atTop atTop))

theorem bilinear_z0_below_eos_contraction {d : ℕ} {η : ℝ} (hη : 0 < η)
    (a b : Fin d → ℝ) (hS_pos : 0 < bilinearSharp a b) (hS_lt : η * bilinearSharp a b < 2) :
    let (a', b') := bilinearVecStep η 0 (a, b)
    let s := η * bilinearSharp a b
    let ρ := max ((1 - s / 2) ^ 2) (s - 1)
    ρ < 1 ∧ |bilinearRes 0 a' b'| ≤ ρ * |bilinearRes 0 a b|

theorem bilinear_nonzero_target_hyperbolic_eos {d : ℕ} {η z c : ℝ}
    (hη : 0 < η) (_hz : 0 ≤ z) (hc : c < 2)
    (a₀ b₀ : Fin d → ℝ)
    (hbnd : ∀ t, η ^ 2 * (bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) ^ 2 ≤ c) :
    let traj := bilinearVecIter η z a₀ b₀
    let r := fun t => bilinearRes z (traj t).1 (traj t).2
    let S := fun t => bilinearSharp (traj t).1 (traj t).2
    let C := fun t => bilinearImb (traj t).1 (traj t).2
    let P := fun t => bilinearAlpha (traj t).1 (traj t).2 * bilinearBeta (traj t).1 (traj t).2
    (∀ t, 0 ≤ P t ∧ P (t + 1) ≤ P t ∧ (r t ≠ 0 → 0 < P t → P (t + 1) < P t)) ∧
    (∀ t, |C (t + 1)| ≤ |C t| ∧ (r t ≠ 0 → C t ≠ 0 → |C (t + 1)| < |C t|)) ∧
    ∃ P_inf : ℝ, 0 ≤ P_inf ∧ Tendsto P atTop (𝓝 P_inf) ∧
      (0 < P_inf →
        Tendsto r atTop (𝓝 0) ∧
        Tendsto S atTop (𝓝 (2 * Real.sqrt (P_inf + z ^ 2))) ∧
        ((∀ t, r t ≠ 0) → 2 * Real.sqrt (P_inf + z ^ 2) ≤ 2 / η))

theorem o43_rotating_and_bilinear_eos_witness :
    (¬ (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (rotGDIter 0 (17/40) 5 1 x₀ t)
        (rotGDIter 0 (17/40) 5 1 x₀ t)) atTop (𝓝 0)) ∧
     (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (rotGDIter (Real.pi/3) (17/40) 5 1 x₀ t)
        (rotGDIter (Real.pi/3) (17/40) 5 1 x₀ t)) atTop (𝓝 0)) ∧
     ¬ (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (rotGDIter (Real.pi/3) (11/10) 5 1 x₀ t)
        (rotGDIter (Real.pi/3) (11/10) 5 1 x₀ t)) atTop (𝓝 0)) ∧
     (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (rotGDIter (Real.pi/2) (11/10) 5 1 x₀ t)
        (rotGDIter (Real.pi/2) (11/10) 5 1 x₀ t)) atTop (𝓝 0))) ∧
    (∀ x₀ : Fin 3 → ℝ, (cycMonoMat (by decide : 0 < 3) 1 ![10, 1, 1] ^ 3).mulVec x₀ = 0) ∧
    (let tr := bilinearVecIter (1/2) 0 (![2, 1] : Fin 2 → ℝ) ![1, -1]
     bilinearSharp (tr 0).1 (tr 0).2 = 7 ∧
     bilinearSharp (tr 1).1 (tr 1).2 = 27 / 4 ∧
     bilinearSharp (tr 3).1 (tr 3).2 < 1 ∧
     Tendsto (fun t => bilinearRes 0 (tr t).1 (tr t).2) atTop (𝓝 0) ∧
     (∀ t, bilinearSharp (bilinearVecIter (1/2) 0 (![2, 0] : Fin 2 → ℝ) ![2, 0] t).1
       (bilinearVecIter (1/2) 0 (![2, 0] : Fin 2 → ℝ) ![2, 0] t).2 = 8) ∧
     Tendsto (fun t => bilinearRes 0 (bilinearVecIter (1/2) 0 (![2, 1] : Fin 2 → ℝ) ![2, 1] t).1
       (bilinearVecIter (1/2) 0 (![2, 1] : Fin 2 → ℝ) ![2, 1] t).2) atTop atTop) ∧
    (let tr := bilinearVecIter (1/2) 1 (![2, 1] : Fin 2 → ℝ) ![1/2, 1/5]
     let P := fun t => bilinearAlpha (tr t).1 (tr t).2 * bilinearBeta (tr t).1 (tr t).2
     let C := fun t => bilinearImb (tr t).1 (tr t).2
     bilinearSharp (tr 0).1 (tr 0).2 = 529 / 100 ∧
     P 2 < P 1 ∧ P 1 < P 0 ∧ C 2 < C 1 ∧ C 1 < C 0)

```

### `A41` — A41 (`A-3` | `A39 × M31`): — Trained Zero-Bias `tanh` + Real `RMSNorm_ε` Pre-Norm vs. Post-Norm Finite-Step GD Trajectories
*File*: `TheoryLab/NNSubRiemannian/A41TrainedTanhPrePostNormGD.lean` (2053 lines | 10 theorems, 22 lemmas, 16 defs)

**Definitions**: `Euc`, `tanhVec`, `stdBasis`, `tanhVecDeriv`, `matCLM`, `outerVec`, `tanhBlock`, `tanhBlockDeriv`, `postNormTanhState`, `postNormTanhLoss`, `postNormTanhGrad`, `postNormTanhGD`, `preNormTanhState`, `preNormTanhLoss`, `preNormTanhGrad`, `preNormTanhGD`

```lean
theorem hasFDerivAt_tanhVec {d : ℕ} (z : Euc d) :
    HasFDerivAt tanhVec (tanhVecDeriv z) z

theorem tanhVecDeriv_opNorm_le_one {d : ℕ} (z : Euc d) :
    ‖tanhVecDeriv z‖ ≤ 1

theorem matCLM_opNorm_le_frobNorm {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    ‖matCLM W‖ ≤ frobNorm W

theorem norm_rmsNormEps_sub_le_two {d : ℕ} {ε c₀ : ℝ} (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 < c₀)
    {h h' : Euc d} (hh : c₀ * (d : ℝ) ≤ ‖h‖ ^ 2) (hh' : c₀ * (d : ℝ) ≤ ‖h'‖ ^ 2) :
    ‖rmsNormEps ε h' - rmsNormEps ε h‖ ≤ (2 / Real.sqrt (c₀ + ε)) * ‖h' - h‖

theorem norm_rmsNormEps_taylor_rem_le {d : ℕ} {ε c₀ : ℝ} (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 < c₀)
    {h h' : Euc d} (hh : c₀ * (d : ℝ) ≤ ‖h‖ ^ 2) (hh' : c₀ * (d : ℝ) ≤ ‖h'‖ ^ 2) :
    ‖rmsNormEps ε h' - rmsNormEps ε h - rmsNormEpsDerivCLM ε h (h' - h)‖ ≤
      (3 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖h' - h‖ ^ 2

theorem postNorm_tanh_gd_early_layer_freezing {d L T : ℕ} {ε α b L_F η : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hLF : 0 ≤ L_F) (hη : 0 ≤ η)
    (x₀ yStar : Euc d) (W₀ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hden : ∀ t < T, ∀ k < L,
      let Wt := postNormTanhGD ε α η x₀ yStar W₀ t
      let F := fun j => if hj : j < L then tanhBlock (Wt ⟨j, hj⟩) else fun _ => 0
      (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
        ‖postNormEpsState ε α F x₀ k + α • F k (postNormEpsState ε α F x₀ k)‖ ^ 2 + (d : ℝ) * ε)
    (hlip : ∀ t < T, ∀ k (hk : k < L),
      let Wt := postNormTanhGD ε α η x₀ yStar W₀ t
      let F := fun j => if hj : j < L then tanhBlock (Wt ⟨j, hj⟩) else fun _ => 0
      ‖tanhBlockDeriv (Wt ⟨k, hk⟩) (postNormEpsState ε α F x₀ k)‖ ≤ L_F) :
    let q := (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)
    ∀ ℓ : Fin L,
      (∀ t < T,
        frobNorm (postNormTanhGrad ε α x₀ yStar (postNormTanhGD ε α η x₀ yStar W₀ t) ℓ) ≤
          q ^ (L - 1 - ℓ.val) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) * Real.sqrt (d : ℝ) *
            (Real.sqrt (d : ℝ) + ‖yStar‖)) ∧
      frobNorm (postNormTanhGD ε α η x₀ yStar W₀ T ℓ - W₀ ℓ) ≤
        η * (T : ℝ) * q ^ (L - 1 - ℓ.val) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) *
          Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + ‖yStar‖)

theorem postNorm_tanh_saturated_ball_freezing {L : ℕ}
    (W : Fin L → Matrix (Fin 2) (Fin 2) ℝ)
    (hball : ∀ ℓ : Fin L, frobNorm (W ℓ - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2) :
    let x₀ : Euc 2 := WithLp.toLp 2 ![1, 1]
    let F := fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0
    (∀ ℓ ≤ L, ∀ i : Fin 2,
      (4 : ℝ) / 5 ≤ postNormEpsState (1 / 4) 1 F x₀ ℓ i ∧
      postNormEpsState (1 / 4) 1 F x₀ ℓ i ≤ (6 : ℝ) / 5) ∧
    (∀ k (hk : k < L),
      (1 + (133 / 10 : ℝ) ^ 2) * 2 ≤
        ‖postNormEpsState (1 / 4) 1 F x₀ k + F k (postNormEpsState (1 / 4) 1 F x₀ k)‖ ^ 2 + 2 * (1 / 4) ∧
      ‖tanhBlockDeriv (W ⟨k, hk⟩) (postNormEpsState (1 / 4) 1 F x₀ k)‖ ≤ (1158 : ℝ) / 100) ∧
    (1 + (1158 : ℝ) / 100) / Real.sqrt (1 + (133 / 10 : ℝ) ^ 2) ≤ (19 : ℝ) / 20

theorem preNorm_tanh_ball_conditioning_and_balance {d L : ℕ} {ε R : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hR_pos : 0 < R) (hR_lt : R < 1)
    (hγ_lt : R / Real.sqrt ((1 - R) ^ 2 + ε) < 1)
    (x₀ yStar : Euc d) (hx₀_lo : Real.sqrt (d : ℝ) ≤ ‖x₀‖)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R) :
    let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
    let mv := Real.sqrt ((1 - R) ^ 2 / ((1 - R) ^ 2 + ε)) / Real.cosh (Real.sqrt (d : ℝ))
    let F := fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0
    let DF := fun k z => if hk : k < L then tanhBlockDeriv (W ⟨k, hk⟩) z else 0
    (∀ ℓ ≤ L, (1 - R) * Real.sqrt (d : ℝ) ≤ ‖preNormTanhState ε x₀ W ℓ‖) ∧
    (∀ ℓ ≤ L,
      let J := preNormEpsJac ε (1 / (L : ℝ)) F DF ℓ (L - ℓ) (preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ)
      (∀ v : Euc d, (1 - γ) * ‖v‖ ≤ ‖J v‖ ∧ ‖J v‖ ≤ Real.exp γ * ‖v‖) ∧
      (∀ v : Euc d,
        (1 - γ) * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint J v‖ ∧
        ‖ContinuousLinearMap.adjoint J v‖ ≤ Real.exp γ * ‖v‖)) ∧
    (∀ ℓ : Fin L,
      ((1 - γ) * mv * Real.sqrt (d : ℝ) / (L : ℝ)) * ‖preNormTanhState ε x₀ W L - yStar‖ ≤
        frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ∧
      frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ≤
        (Real.exp γ * Real.sqrt (d : ℝ) / (L : ℝ)) * ‖preNormTanhState ε x₀ W L - yStar‖) ∧
    (2 * ((1 - γ) * mv) ^ 2 * (d : ℝ) / (L : ℝ)) * preNormTanhLoss ε x₀ yStar W ≤
      ∑ ℓ : Fin L, frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ^ 2

theorem preNorm_tanh_global_gd_convergence {d L : ℕ} {ε R η₀ : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hR_pos : 0 < R) (hR_lt : R < 1)
    (hγ_lt : R / Real.sqrt ((1 - R) ^ 2 + ε) < 1)
    (x₀ yStar : Euc d) (hx₀_lo : Real.sqrt (d : ℝ) ≤ ‖x₀‖)
    (hη₀_pos : 0 < η₀)
    (hη₀_le :
      let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
      let c₀ := (1 - R) ^ 2
      let mv := Real.sqrt (c₀ / (c₀ + ε)) / Real.cosh (Real.sqrt (d : ℝ))
      let μ₀ := ((1 - γ) * mv) ^ 2 * (d : ℝ)
      let Lφ := 2 / Real.sqrt (c₀ + ε)
      let Kφ := 4 / (c₀ + ε) + 3 / ((c₀ + ε) * Real.sqrt (d : ℝ))
      let K1 := Lφ * Real.exp (2 * γ) * Real.sqrt (d : ℝ) + R * Kφ * Real.exp (4 * γ) * (d : ℝ)
      let Cs := Real.exp γ * Real.sqrt (d : ℝ)
      let Cpos := (Real.exp (2 * γ) * Real.sqrt (d : ℝ) + Real.exp γ * K1) ^ 2 * Cs ^ 2 +
        2 * Real.exp γ * K1 * Cs ^ 2
      η₀ * Cs ≤ 1 ∧ η₀ ≤ μ₀ / Cpos ∧ η₀ * μ₀ ≤ 1)
    (hr₀_le :
      let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
      let c₀ := (1 - R) ^ 2
      let mv := Real.sqrt (c₀ / (c₀ + ε)) / Real.cosh (Real.sqrt (d : ℝ))
      let μ₀ := ((1 - γ) * mv) ^ 2 * (d : ℝ)
      let Cs := Real.exp γ * Real.sqrt (d : ℝ)
      ‖x₀ - yStar‖ ≤ 1 ∧ (2 * Cs / μ₀) * ‖x₀ - yStar‖ ≤ R) :
    let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
    let c₀ := (1 - R) ^ 2
    let mv := Real.sqrt (c₀ / (c₀ + ε)) / Real.cosh (Real.sqrt (d : ℝ))
    let μ₀ := ((1 - γ) * mv) ^ 2 * (d : ℝ)
    let Wt := preNormTanhGD ε (η₀ * (L : ℝ)) x₀ yStar (fun _ => 0)
    ∀ t : ℕ,
      (∀ ℓ : Fin L, frobNorm (Wt t ℓ) ≤ R) ∧
      (∀ ℓ : Fin L,
        frobNorm (Wt t ℓ) ≤
          (2 * Real.exp γ * Real.sqrt (d : ℝ) / μ₀) * ‖x₀ - yStar‖) ∧
      preNormTanhLoss ε x₀ yStar (Wt t) ≤
        (1 - η₀ * μ₀) ^ t * preNormTanhLoss ε x₀ yStar (fun _ : Fin L => 0)

theorem a41_trained_tanh_pre_post_witness :
    let x₀ : Euc 2 := WithLp.toLp 2 ![1, 1]
    (∀ (L T : ℕ) (η : ℝ) (yStar : Euc 2) (W₀ : Fin L → Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ η →
      (∀ t < T, ∀ ℓ : Fin L,
        frobNorm (postNormTanhGD (1 / 4) 1 η x₀ yStar W₀ t ℓ -
          (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2) →
      ∀ ℓ : Fin L,
        frobNorm (postNormTanhGD (1 / 4) 1 η x₀ yStar W₀ T ℓ - W₀ ℓ) ≤
          η * (T : ℝ) * ((19 : ℝ) / 20) ^ (L - 1 - ℓ.val) *
            (1 / Real.sqrt (1 + (133 / 10 : ℝ) ^ 2)) * Real.sqrt 2 * (Real.sqrt 2 + ‖yStar‖)) ∧
    ((2 / 5 : ℝ) / Real.sqrt ((1 - (2 / 5 : ℝ)) ^ 2 + 1 / 4) < 4 / 7) ∧
    (∀ (L : ℕ), 0 < L →
      ∃ (η₀ r₀ : ℝ), 0 < η₀ ∧ 0 < r₀ ∧
        ∀ yStar : Euc 2, ‖x₀ - yStar‖ ≤ r₀ →
          let γ := (2 / 5 : ℝ) / Real.sqrt ((1 - (2 / 5 : ℝ)) ^ 2 + 1 / 4)
          let c₀ := (1 - (2 / 5 : ℝ)) ^ 2
          let mv := Real.sqrt (c₀ / (c₀ + 1 / 4)) / Real.cosh (Real.sqrt 2)
          let μ₀ := ((1 - γ) * mv) ^ 2 * 2
          let Wt := preNormTanhGD (1 / 4) (η₀ * (L : ℝ)) x₀ yStar (fun _ => 0)
          ∀ t : ℕ,
            (∀ ℓ : Fin L, frobNorm (Wt t ℓ) ≤ 2 / 5) ∧
            preNormTanhLoss (1 / 4) x₀ yStar (Wt t) ≤
              (1 - η₀ * μ₀) ^ t * preNormTanhLoss (1 / 4) x₀ yStar (fun _ : Fin L => 0))

```

### `M34` — M34 (`M-5` | `M29 × M31 × Support.BooleanFourierHypercontractivityAndArrow × Support.ProductAzuma`): — Fresh-Prompt-Per-Task Nonlinear Softmax Attention In-Context Retrieval & Full
*File*: `TheoryLab/NNSubRiemannian/M34SoftmaxICLFreshPrompt.lean` (2592 lines | 23 theorems, 18 lemmas, 16 defs)

**Definitions**: `Prompt`, `attnLogit`, `shiftedLogit`, `attnProb`, `matchCount`, `matchProb`, `iclCELoss`, `valueCopyMSE`, `iclCEGrad`, `iclPopCELoss`, `iclPopCEGrad`, `iclEmpCELoss`, `iclEmpCEGrad`, `iclGDStep`, `iclGDIter`, `frobBallNet`

```lean
theorem iclCELoss_eq_lse_shift {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss Q X istar =
      Real.log ((matchCount X istar : ℝ) +
          ∑ j : Fin n, if X j ≠ X istar then Real.exp (shiftedLogit Q X istar j) else 0) -
        Real.log (matchCount X istar : ℝ)

theorem pop_matchCount_exact {d n : ℕ} (hn : 0 < n) :
    (Fintype.card (Prompt d n) : ℝ)⁻¹ * ∑ p : Prompt d n, (matchCount p.1 p.2 : ℝ) =
      1 + ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d

theorem iclPopCELoss_zero_lower {d n : ℕ} (hn : 0 < n) :
    Real.log ((n : ℝ) / (1 + ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d)) ≤
      iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ)

theorem iclPopCELoss_zero_lower_of_le_pow {d n : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ d) :
    Real.log ((n : ℝ) / 2) ≤ iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ)

theorem iclCELoss_scalar_upper {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss (β • (1 : Matrix (Fin d) (Fin d) ℝ)) X istar ≤
      ((n : ℝ) - 1) * Real.exp (-2 * β)

theorem hasDerivAt_iclCELoss_dir {d n : ℕ} (Q H : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    HasDerivAt (fun t : ℝ => iclCELoss (Q + t • H) X istar)
      (frobInner (iclCEGrad Q X istar) H) 0

theorem hasDerivAt_iclCELoss_entry {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) (a b : Fin d) :
    HasDerivAt
      (fun t : ℝ => iclCELoss (Q + t • Matrix.of (fun r c => if r = a ∧ c = b then (1 : ℝ) else 0))
        X istar)
      (iclCEGrad Q X istar a b) 0

theorem iclCELoss_convex {d n : ℕ} (Q Q' : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss Q X istar + frobInner (iclCEGrad Q X istar) (Q' - Q) ≤ iclCELoss Q' X istar

theorem iclCELoss_smooth {d n : ℕ} (Q Q' : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss Q' X istar ≤
      iclCELoss Q X istar + frobInner (iclCEGrad Q X istar) (Q' - Q) +
        (4 * (d : ℝ) ^ 2 / 2) * frobNorm (Q' - Q) ^ 2

theorem iclCELoss_lipschitz {d n : ℕ} (Q Q' : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    |iclCELoss Q' X istar - iclCELoss Q X istar| ≤ 2 * (d : ℝ) * frobNorm (Q' - Q)

theorem iclCELoss_ball_bound {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    0 ≤ iclCELoss Q X istar ∧
      iclCELoss Q X istar ≤ Real.log (n : ℝ) + 2 * (d : ℝ) * frobNorm Q

theorem iclPopCEGrad_zero {d n : ℕ} (hn : 0 < n) :
    iclPopCEGrad d n (0 : Matrix (Fin d) (Fin d) ℝ) =
      -(((n : ℝ) - 1) / (n : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem iclPopCEGrad_scalar_diag {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (β : ℝ) :
    ∃ g : ℝ,
      iclPopCEGrad d n (β • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        -g • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      (2 / (d : ℝ)) *
          ((Fintype.card (Prompt d n) : ℝ)⁻¹ *
            ∑ p : Prompt d n, (1 - matchProb (β • (1 : Matrix (Fin d) (Fin d) ℝ)) p.1 p.2)) ≤ g ∧
      g ≤ 2

theorem valueCopyMSE_eq_bExp {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    bExp (fun v : Fin n → Bool =>
      ((∑ j : Fin n, attnProb Q X (X istar) j *
          (if X j = X istar then sgnB (v istar) else sgnB (v j))) - sgnB (v istar)) ^ 2) =
      valueCopyMSE Q X istar

theorem valueCopyMSE_le_two_ce {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    valueCopyMSE Q X istar ≤ 2 * iclCELoss Q X istar

theorem prob_match_le_half_le_ce_div_log2 {d n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    ((Finset.univ.filter (fun p : Prompt d n => matchProb Q p.1 p.2 ≤ 1 / 2)).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ≤
      iclPopCELoss d n Q / Real.log 2

theorem icl_emp_gd_descent {d n K : ℕ} (S : Fin K → Prompt d n) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (d : ℝ) ^ 2)) (Q : Matrix (Fin d) (Fin d) ℝ) :
    iclEmpCELoss S (iclGDStep S η Q) ≤
      iclEmpCELoss S Q - (η / 2) * frobNorm (iclEmpCEGrad S Q) ^ 2

theorem icl_emp_gd_loss_and_norm_bound {d n K T : ℕ} (hn : 0 < n) (hT : 0 < T)
    (S : Fin K → Prompt d n)
    {η β : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (d : ℝ) ^ 2)) (hβ : 0 ≤ β) :
    let QT := iclGDIter S η T (0 : Matrix (Fin d) (Fin d) ℝ)
    iclEmpCELoss S QT ≤
        ((n : ℝ) - 1) * Real.exp (-2 * β) + (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) ∧
      (2 * η * (T : ℝ) * (((n : ℝ) - 1) * Real.exp (-2 * β)) ≤ (d : ℝ) * β ^ 2 →
        frobNorm QT ≤ 3 * Real.sqrt (d : ℝ) * β)

theorem finite_hoeffding_two_sided {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) {B : ℝ} (hB : 0 < B) (hbound : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B)
    (K : ℕ) (hK : 0 < K) {τ : ℝ} (hτ : 0 ≤ τ) :
    let μ := (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω
    ((Finset.univ.filter (fun S : Fin K → Ω =>
        τ ≤ |(K : ℝ)⁻¹ * (∑ k : Fin K, f (S k)) - μ|)).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ K ≤
      2 * Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2))

theorem icl_uniform_conv_frob_ball {d n K m : ℕ} (hd : 0 < d) (hn : 0 < n) (hK : 0 < K)
    (hmd : d ≤ m) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) :
    let B := Real.log (n : ℝ) + 4 * (d : ℝ) * R
    ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ∃ Q : Matrix (Fin d) (Fin d) ℝ, frobNorm Q ≤ R ∧
          4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) + τ ≤
            |iclPopCELoss d n Q - iclEmpCELoss S Q|)).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ^ K ≤
      2 * ((2 * m + 1 : ℝ) ^ (d * d)) *
        Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2))

theorem icl_softmax_fresh_prompt_meta_gd_pac {d n K T m : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hK : 0 < K) (hT : 0 < T) (hmd : d ≤ m)
    {η β τ : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (d : ℝ) ^ 2))
    (hβ_pos : 0 < β) (hτ_pos : 0 < τ)
    (hball : 2 * η * (T : ℝ) * (((n : ℝ) - 1) * Real.exp (-2 * β)) ≤ (d : ℝ) * β ^ 2) :
    let R := 3 * Real.sqrt (d : ℝ) * β
    let B := Real.log (n : ℝ) + 4 * (d : ℝ) * R
    let eps := ((n : ℝ) - 1) * Real.exp (-2 * β) +
      (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) +
      4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) + τ
    ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ¬ (iclPopCELoss d n (iclGDIter S η T 0) ≤ eps ∧
          ((Finset.univ.filter (fun p : Prompt d n =>
              matchProb (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)).card : ℝ) /
              (Fintype.card (Prompt d n) : ℝ) ≤ eps / Real.log 2 ∧
          (Fintype.card (Prompt d n) : ℝ)⁻¹ *
              ∑ p : Prompt d n, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 2 * eps))).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ^ K ≤
      2 * ((2 * m + 1 : ℝ) ^ (d * d)) *
        Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2))

theorem icl_softmax_beats_zero_pac {d n K : ℕ} (hd : 0 < d) (hn4 : 4 ≤ n) (hle : n ≤ 2 ^ d)
    {γ : ℝ} (hγ : 0 < γ)
    (hK_ge : let β := Real.log (4 * (n : ℝ))
             let R := 3 * Real.sqrt (d : ℝ) * β
             let m := Nat.ceil (64 * (d : ℝ) ^ 2 * R) + d
             let B := Real.log (n : ℝ) + 4 * (d : ℝ) * R
             512 * B ^ 2 * (2 * ((2 * m + 1 : ℝ) ^ (d * d)) / γ) ≤ (K : ℝ)) :
    let η := 1 / (4 * (d : ℝ) ^ 2)
    let β := Real.log (4 * (n : ℝ))
    let T := Nat.ceil (8 * (d : ℝ) * β ^ 2 / η) + 1
    ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ¬ (iclPopCELoss d n (iclGDIter S η T 0) ≤ 1 / 4 ∧
          1 / 4 < iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ) ∧
          (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt d n =>
              (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) /
              (Fintype.card (Prompt d n) : ℝ) ∧
          (Fintype.card (Prompt d n) : ℝ)⁻¹ *
              ∑ p : Prompt d n, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2))).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ^ K ≤ γ

theorem m34_softmax_icl_witness :
    Real.log 2 ≤ iclPopCELoss 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      iclPopCEGrad 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) =
        -(3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      iclPopCELoss 2 4 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) < 1 / 16 ∧
      (1 : ℝ) / 16 < Real.log 2 ∧
      (let X0 : Fin 4 → Fin 2 → Bool :=
         ![![false, false], ![false, true], ![true, false], ![true, true]]
       iclCEGrad (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0 = ![![(-1 : ℝ), -1], ![-1, -1]] ∧
         iclCELoss (0 - (1 / 32 : ℝ) • iclCEGrad (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0) X0 0 <
           iclCELoss (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0) ∧
      (∃ (K : ℕ) (S : Fin K → Prompt 2 4),
        let η := (1 : ℝ) / 16
        let β := Real.log 16
        let T := Nat.ceil (16 * β ^ 2 / η) + 1
        iclPopCELoss 2 4 (iclGDIter S η T 0) ≤ 1 / 4 ∧
          1 / 4 < iclPopCELoss 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
          (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt 2 4 =>
              (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) /
              (Fintype.card (Prompt 2 4) : ℝ) ∧
          (Fintype.card (Prompt 2 4) : ℝ)⁻¹ *
              ∑ p : Prompt 2 4, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)

```

### `D40` — D40 (`D-1` | `D38`): — General-`K` Coupled Hierarchical Staircase Geometry: — Unique Critical Point on `[0, ∞)^K`, Prefix Ceilings & Global Sublevel-Set GD Convergence
*File*: `TheoryLab/NNSubRiemannian/D40GeneralKStaircaseGD.lean` (1044 lines | 11 theorems, 2 lemmas, 4 defs)

**Definitions**: `stairPrevProd`, `stairTailProd`, `stairNegRem`, `stairGDStep`

```lean
theorem stairNegGrad_eq_prev_mul_rem {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) :
    D38Staircase.stairNegGrad α w i = stairPrevProd w i * stairNegRem α w i

theorem stairNegRem_last {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) (hlast : i.val + 1 = K) :
    stairNegRem α w i = α i - D38Staircase.prefixProdW w i.val

theorem stairNegRem_succ {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) (hnext : i.val + 1 < K) :
    let i1 : Fin K := ⟨i.val + 1, hnext⟩
    stairNegRem α w i = (α i - D38Staircase.prefixProdW w i.val) + w i1 * stairNegRem α w i1

theorem staircase_zero_coord_strict_repulsion {K : ℕ} (α w : Fin K → ℝ)
    (hα : ∀ j, 0 < α j) (hw : ∀ j, 0 ≤ w j) (m : Fin K)
    (hm0 : w m = 0) (hprev : ∀ j : Fin K, j.val < m.val → 0 < w j) :
    α m ≤ stairNegRem α w m ∧
    0 < stairPrevProd w m ∧
    stairPrevProd w m * α m ≤ D38Staircase.stairNegGrad α w m

theorem staircase_unique_crit_pt_nonneg {K : ℕ} (α w : Fin K → ℝ)
    (hα : ∀ j, 0 < α j) (hw : ∀ j, 0 ≤ w j) :
    (∀ i : Fin K, D38Staircase.stairNegGrad α w i = 0) ↔
      (∀ m : Fin K, D38Staircase.prefixProdW w m.val = α m)

theorem staircase_unique_crit_pt_ones {K : ℕ} (w : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∀ i : Fin K, D38Staircase.stairNegGrad (fun _ => 1) w i = 0) ↔
      (∀ i : Fin K, w i = 1)

theorem staircase_first_weight_ceiling {K : ℕ} (hK : 1 ≤ K) (w : Fin K → ℝ)
    (_hw : ∀ j, 0 ≤ w j) (hw0 : (1 + Real.sqrt (K : ℝ)) / 2 ≤ w ⟨0, hK⟩) :
    D38Staircase.stairNegGrad (fun _ => 1) w ⟨0, hK⟩ ≤ 0

theorem staircase_prefix_ceiling {K : ℕ} (w : Fin K → ℝ) (i : Fin K)
    (hwi : 0 < w i) (hpi : (1 + Real.sqrt ((K - i.val : ℕ) : ℝ)) / 2 ≤ D38Staircase.prefixProdW w i.val) :
    D38Staircase.stairNegGrad (fun _ => 1) w i ≤ 0

theorem staircase_sublevel_active_box {K : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hL : D38Staircase.staircaseLoss (fun _ => 1) w ≤ δ ^ 2 / 2) :
    (∀ k : Fin K, 1 - δ ≤ D38Staircase.prefixProdW w k.val ∧ D38Staircase.prefixProdW w k.val ≤ 1 + δ) ∧
    (∀ i : Fin K, (1 - δ) / (1 + δ) ≤ w i ∧ w i ≤ (1 + δ) / (1 - δ))

theorem staircase_sublevel_global_exp_conv {K : ℕ} (hK : 1 ≤ K) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let δBox := (1 - δ) / (1 + δ)
    let M := (1 + δ) / (1 - δ)
    let C_PL := (1 / 2 : ℝ) * ∑ j : Fin K,
      ((max 1 δBox⁻¹) ^ K * (1 + (K : ℝ) * (1 + M) ^ K)) ^ (2 * (K - j.val))
    let C_R := (K : ℝ) * (M + 1) ^ K
    let C_L := (K : ℝ) * M ^ (2 * K)
    let η₀ := min ((2 * (K : ℝ) * M ^ (K + 1))⁻¹)
      ((2 * (K : ℝ) * (C_R + C_L + (K : ℝ) * C_R ^ 2))⁻¹)
    0 < C_PL ∧ 0 < η₀ ∧
    ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
    ∀ w₀ : Fin K → ℝ, (∀ i, 0 ≤ w₀ i) →
      D38Staircase.staircaseLoss (fun _ => 1) w₀ ≤ δ ^ 2 / 2 →
    let traj : ℕ → Fin K → ℝ := fun t => (stairGDStep (fun _ => 1) η)^[t] w₀
    (∀ t i, δBox ≤ traj t i ∧ traj t i ≤ M) ∧
    (∀ t, D38Staircase.staircaseLoss (fun _ => 1) (traj t) ≤ δ ^ 2 / 2) ∧
    (∀ t, D38Staircase.staircaseLoss (fun _ => 1) (traj (t + 1)) ≤
      D38Staircase.staircaseLoss (fun _ => 1) (traj t) -
        (η / 2) * ∑ i : Fin K, D38Staircase.stairNegGrad (fun _ => 1) (traj t) i ^ 2) ∧
    (∀ t, D38Staircase.staircaseLoss (fun _ => 1) (traj t) ≤
      (1 - η / (2 * C_PL)) ^ t * D38Staircase.staircaseLoss (fun _ => 1) w₀)

theorem d40_general_k_staircase_witness :
    (D38Staircase.stairNegGrad (K

```

### `O42` — O42 (`O-3` | `O01 × O05 × E08 × O38`): — Coupled Stateful `(x_t, m_t, v_t)` Adam Global Linear Convergence, — Bias-Corrected Kingma–Ba Lyapunov, Warmup Boost & Cold-Start Instabili
*File*: `TheoryLab/NNSubRiemannian/O42NonCommutingAdamGlobal.lean` (1580 lines | 12 theorems, 8 lemmas, 9 defs)

**Definitions**: `quadLoss`, `adamPrecond`, `adamMomEnergy`, `adamLyapunov`, `adamRawStep`, `adamRawTraj`, `adamBCStep`, `adamBCTraj`, `adamBCLyapunov`

```lean
theorem symm_grad_sq_le_and_pl {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x) :
    (∀ x : Fin d → ℝ, dotProduct (H.mulVec x) (H.mulVec x) ≤ L * dotProduct x (H.mulVec x)) ∧
    (∀ x : Fin d → ℝ, μ * dotProduct x (H.mulVec x) ≤ dotProduct (H.mulVec x) (H.mulVec x))

theorem adam_single_step_lyapunov {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H) {L β₁ ε ηPrev ηCur α pCap : ℝ}
    (hL : 0 < L) (hHhi : ∀ y : Fin d → ℝ, dotProduct y (H.mulVec y) ≤ L * dotProduct y y)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hε : 0 < ε)
    (hηP : 0 < ηPrev) (hηC : 0 < ηCur)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hpCap : 0 < pCap)
    (x m v v' : Fin d → ℝ)
    (hv_nn : ∀ i, 0 ≤ v i)
    (hvv' : ∀ i, α * v i ≤ v' i)
    (hp_le : ∀ i, adamPrecond ε v' i ≤ pCap) :
    let g := H.mulVec x
    let m' : Fin d → ℝ := fun i => β₁ * m i + (1 - β₁) * g i
    let x' : Fin d → ℝ := fun i => x i - ηCur * adamPrecond ε v' i * m' i
    adamLyapunov H β₁ ε ηCur x' m' v' - adamLyapunov H β₁ ε ηPrev x m v ≤
      -(ηCur * (1 - β₁) / 2) * (1 - ηCur * L * pCap) *
          (∑ i : Fin d, adamPrecond ε v' i * g i ^ 2) -
        (ηPrev / (2 * (1 - β₁))) *
          (1 - (ηCur / ηPrev) * (Real.sqrt α)⁻¹ *
            (β₁ ^ 2 + ηCur * (1 - β₁) * β₁ * L * pCap)) *
          adamMomEnergy ε m v

theorem adamRawStep_zero_beta1_eq_rmsprop {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η β₂ ε : ℝ) (x m v : Fin d → ℝ) :
    let st' := adamRawStep H η 0 β₂ ε (x, m, v)
    (st'.1, st'.2.2) = O38.rmspropStep H η β₂ ε (x, v)

theorem adam_noncommuting_schedule_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L β₁ β₂ ε r VMax ηMin : ℝ} (ηSched : ℕ → ℝ)
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hr1 : 1 ≤ r) (hγr : r * β₁ ^ 2 < Real.sqrt β₂)
    (hη_pos : ∀ t : ℕ, 0 < ηSched t)
    (hη_ramp : ∀ t : ℕ, ηSched (t + 1) ≤ r * ηSched t)
    (hη_cap : ∀ t : ℕ, ηSched (t + 1) ≤ ε * (Real.sqrt β₂ - r * β₁ ^ 2) / (2 * r * L))
    (hη_min : ∀ t : ℕ, ηMin ≤ ηSched t) (hηMin_pos : 0 < ηMin)
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ m₀ v₀ : Fin d → ℝ) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hVMax_v : ∀ i, v₀ i ≤ VMax)
    (hVMax_E : 2 * L * adamLyapunov H β₁ ε (ηSched 0) x₀ m₀ v₀ ≤ VMax) :
    let traj := adamRawTraj H ηSched β₁ β₂ ε (x₀, m₀, v₀)
    let E : ℕ → ℝ := fun t => adamLyapunov H β₁ ε (ηSched t) (traj t).1 (traj t).2.1 (traj t).2.2
    let ρ : ℝ := min (ηMin * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε)))
      ((Real.sqrt β₂ - r * β₁ ^ 2) / (2 * Real.sqrt β₂))
    0 < ρ ∧ ρ ≤ 1 / 2 ∧
    (∀ t i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ VMax) ∧
    (∀ t, E (t + 1) ≤ E t) ∧
    (∀ t, E t ≤ (1 - ρ) ^ t * E 0) ∧
    (∀ t, quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * E 0) ∧
    (∀ t, dotProduct (traj t).1 (traj t).1 ≤ (2 / μ) * (1 - ρ) ^ t * E 0) ∧
    (∀ t, dotProduct (traj t).2.1 (traj t).2.1 ≤
      (2 * (1 - β₁) * (Real.sqrt VMax + ε) / ηMin) * (1 - ρ) ^ t * E 0)

theorem adam_noncommuting_global_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L η β₁ β₂ ε VMax : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hγ : β₁ ^ 2 < Real.sqrt β₂)
    (hη : η ≤ ε * (Real.sqrt β₂ - β₁ ^ 2) / (2 * L))
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ m₀ v₀ : Fin d → ℝ) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hVMax_v : ∀ i, v₀ i ≤ VMax)
    (hVMax_E : 2 * L * adamLyapunov H β₁ ε η x₀ m₀ v₀ ≤ VMax) :
    let traj := adamRawTraj H (fun _ => η) β₁ β₂ ε (x₀, m₀, v₀)
    let E : ℕ → ℝ := fun t => adamLyapunov H β₁ ε η (traj t).1 (traj t).2.1 (traj t).2.2
    let ρ : ℝ := min (η * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε)))
      ((Real.sqrt β₂ - β₁ ^ 2) / (2 * Real.sqrt β₂))
    0 < ρ ∧ ρ ≤ 1 / 2 ∧
    (∀ t i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ VMax) ∧
    (∀ t, E (t + 1) ≤ E t) ∧
    (∀ t, E t ≤ (1 - ρ) ^ t * E 0) ∧
    (∀ t, quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * E 0)

theorem adamBC_ema_bridge {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η β₁ β₂ ε : ℝ) (x₀ : Fin d → ℝ) :
    ∀ t i,
      let traj := adamBCTraj H η β₁ β₂ ε x₀
      (traj t).2.1 i = O38.adamEma β₁ (fun s => (H.mulVec (traj s).1) i) t ∧
      (traj t).2.2 i = O38.adamEma β₂ (fun s => (H.mulVec (traj s).1) i ^ 2) t

theorem adam_bias_corrected_noncommuting_global_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L η β₁ β₂ ε : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hγ : β₁ ^ 2 < β₂) (hε : 0 < ε)
    (hη : η ≤ ε * (1 - β₁) * (Real.sqrt β₂ - β₁) / (2 * L))
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ : Fin d → ℝ) :
    let traj := adamBCTraj H η β₁ β₂ ε x₀
    let EBC := adamBCLyapunov H η β₁ β₂ ε x₀
    let VMax := 2 * L * quadLoss H x₀
    let ρ := min (η * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε)))
      ((Real.sqrt β₂ - β₁) / (2 * Real.sqrt β₂))
    0 < ρ ∧ ρ ≤ 1 / 2 ∧
    (∀ t i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ (1 - β₂ ^ t) * VMax) ∧
    (∀ t, EBC (t + 1) ≤ EBC t) ∧
    (∀ t, EBC t ≤ (1 - ρ) ^ t * quadLoss H x₀) ∧
    (∀ t, quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * quadLoss H x₀) ∧
    (∀ t, dotProduct (traj t).1 (traj t).1 ≤ (2 / μ) * (1 - ρ) ^ t * quadLoss H x₀) ∧
    (∀ t i, |(traj (t + 1)).1 i - (traj t).1 i| ≤
      η * ((1 - β₁) / (1 - β₁ ^ (t + 1))) *
        Real.sqrt ((1 - β₂ ^ (t + 1)) / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))))

theorem adam_warmed_large_eta_descent {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {L η β₁ β₂ ε vLo : ℝ}
    (hL : 0 < L) (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (hη0 : 0 < η) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (_hvLo : 0 ≤ vLo) (hγ : β₁ ^ 2 < Real.sqrt β₂)
    (hη : η ≤ (Real.sqrt vLo + ε) * (Real.sqrt β₂ - β₁ ^ 2) / (2 * L))
    (x m v : Fin d → ℝ) (hv_nn : ∀ i, 0 ≤ v i)
    (hv_warm : ∀ i, vLo ≤ β₂ * v i + (1 - β₂) * (H.mulVec x i) ^ 2) :
    let st' := adamRawStep H η β₁ β₂ ε (x, m, v)
    let g := H.mulVec x
    adamLyapunov H β₁ ε η st'.1 st'.2.1 st'.2.2 ≤
      adamLyapunov H β₁ ε η x m v -
        (η * (1 - β₁) / 4) * (∑ i : Fin d, adamPrecond ε st'.2.2 i * g i ^ 2) -
        ((Real.sqrt β₂ - β₁ ^ 2) / (2 * Real.sqrt β₂)) *
          ((η / (2 * (1 - β₁))) * adamMomEnergy ε m v)

theorem adam_linear_warmup_ratio_bound {ηMax r : ℝ} {Tw t₀ : ℕ}
    (hηMax : 0 < ηMax) (hTw : 0 < Tw) (hr : 1 < r)
    (ht₀ : 1 ≤ (r - 1) * ((t₀ : ℝ) + 1)) :
    let ηLin : ℕ → ℝ := fun t => min ηMax (ηMax * ((t : ℝ) + 1) / (Tw : ℝ))
    ∀ t : ℕ, t₀ ≤ t → ηLin (t + 1) ≤ r * ηLin t

theorem adam_bias_corrected_step1_exact_and_overshoot_iff {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {η β₁ β₂ ε : ℝ} (hη : 0 < η) (hβ₁ : β₁ ≠ 1) (hβ₂ : β₂ ≠ 1)
    (x₀ : Fin d → ℝ) :
    let g0 := H.mulVec x₀
    let d0 : Fin d → ℝ := fun i => g0 i / (|g0 i| + ε)
    let x1 := (adamBCStep H η β₁ β₂ ε 0 (x₀, 0, 0)).1
    (∀ i, x1 i = x₀ i - η * d0 i) ∧
    (quadLoss H x₀ < quadLoss H x1 ↔
      2 * dotProduct g0 d0 < η * dotProduct d0 (H.mulVec d0))

theorem adam_cold_start_heavyball_jury {β₁ α : ℝ} (_hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) :
    let b := 1 + β₁ - α * (1 - β₁)
    let P : ℝ → ℝ := fun z => z ^ 2 - b * z + β₁
    (2 * (1 + β₁) / (1 - β₁) < α → ∃ z : ℝ, z < -1 ∧ P z = 0) ∧
    (0 < α → α < 2 * (1 + β₁) / (1 - β₁) →
      (∀ z : ℝ, P z = 0 → |z| < 1) ∧ (b ^ 2 - 4 * β₁ < 0 → β₁ < 1))

theorem o42_noncommuting_adam_global_witness :
    let H5 := O38.rot2Hess (Real.pi / 4) 5
    let x0 : Fin 2 → ℝ := ![1, 0]
    (H5 = ![![3, 2], ![2, 3]]) ∧
    (let traj := adamRawTraj H5 (fun _ => 1 / 200) (1 / 2) (3 / 4) (1 / 10) (x0, ![1, -1], ![0, 0])
     let E0 := adamLyapunov H5 (1 / 2) (1 / 10) (1 / 200) x0 ![1, -1] ![0, 0]
     let ρ := min ((1 / 200 : ℝ) * (1 - 1 / 2) * 1 / (2 * (Real.sqrt 16 + 1 / 10)))
       ((Real.sqrt (3 / 4) - (1 / 2) ^ 2) / (2 * Real.sqrt (3 / 4)))
     0 < ρ ∧ ∀ t : ℕ, quadLoss H5 (traj t).1 ≤ (1 - ρ) ^ t * E0) ∧
    (let traj := adamBCTraj H5 (1 / 800) (1 / 2) (3 / 4) (1 / 10) x0
     let ρ := min ((1 / 800 : ℝ) * (1 - 1 / 2) * 1 / (2 * (Real.sqrt 15 + 1 / 10)))
       ((Real.sqrt (3 / 4) - 1 / 2) / (2 * Real.sqrt (3 / 4)))
     0 < ρ ∧ ∀ t : ℕ, quadLoss H5 (traj t).1 ≤ (1 - ρ) ^ t * (3 / 2)) ∧
    (let st' := adamRawStep H5 (1 / 20) (1 / 2) (3 / 4) (1 / 100) (x0, ![0, 0], ![4 / 3, 4 / 3])
     adamLyapunov H5 (1 / 2) (1 / 100) (1 / 20) st'.1 st'.2.1 st'.2.2 <
       adamLyapunov H5 (1 / 2) (1 / 100) (1 / 20) x0 ![0, 0] ![4 / 3, 4 / 3]) ∧
    (quadLoss H5 ![1 / 10, 0] <
      quadLoss H5 (adamBCStep H5 1 (1 / 2) (3 / 4) (1 / 100) 0 (![1 / 10, 0], 0, 0)).1) ∧
    (∃ z : ℝ, z < -1 ∧ z ^ 2 - (1 + (1 / 2 : ℝ) - 125 * (1 - 1 / 2)) * z + 1 / 2 = 0)

```

### `A40` — A40 (`A-5` | `A07 × A37`): — Coupled Task + Load-Balancing MoE Joint Training Trajectories, — Exact `λ_crit` Phase Transition, KL Lyapunov & Starved-Expert Extinction
*File*: `TheoryLab/NNSubRiemannian/A40CoupledMoEJointTraining.lean` (2288 lines | 12 theorems, 3 lemmas, 4 defs)

**Definitions**: `klDiv`, `moeJointPotential`, `moeJointLoss`, `moeJointStep`

```lean
theorem hasDerivAt_moeJointPotential {E : ℕ} (hE : 0 < E) (lam : ℝ)
    (r s : Fin E → ℝ) (e : Fin E) :
    let p := moeRouter s
    let rBar := ∑ k : Fin E, p k * r k
    let pBar := ∑ k : Fin E, p k * p k
    HasDerivAt
      (fun t : ℝ => moeJointPotential lam r (moeRouter (Function.update s e (s e + t))))
      (-(p e * (r e - rBar)) + lam * (E : ℝ) * p e * (p e - pBar)) 0

theorem moeJointPotential_strong_convex_diff {E : ℕ} (lam : ℝ) (r p q : Fin E → ℝ) :
    moeJointPotential lam r p - moeJointPotential lam r q =
      (∑ e : Fin E, (p e - q e) * (lam * (E : ℝ) * q e - r e)) +
        (lam * (E : ℝ) / 2) * ∑ e : Fin E, (p e - q e) ^ 2

theorem moeJointPotential_interior_minimizer {E : ℕ} (hE : 0 < E) {lam : ℝ}
    (r : Fin E → ℝ)
    (hlam : ∀ e : Fin E, (E : ℝ)⁻¹ * (∑ k : Fin E, r k) - r e < lam) :
    let rMean := (E : ℝ)⁻¹ * ∑ k : Fin E, r k
    let rVar := (E : ℝ)⁻¹ * ∑ k : Fin E, (r k - rMean) ^ 2
    let pStar : Fin E → ℝ := fun e => (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))
    (∀ e, 0 < pStar e) ∧
    (∑ e : Fin E, pStar e = 1) ∧
    (∀ p : Fin E → ℝ, (∑ e : Fin E, p e = 1) →
      moeJointPotential lam r p - moeJointPotential lam r pStar =
        (lam * (E : ℝ) / 2) * ∑ e : Fin E, (p e - pStar e) ^ 2) ∧
    (moeAuxLoss pStar pStar = 1 + rVar / lam ^ 2) ∧
    (moeTaskLoss r pStar = -rMean - rVar / lam)

theorem moeJointPotential_collapse_minimizer {E : ℕ} {lam Δ : ℝ}
    (hlam : 0 ≤ lam) (r : Fin E → ℝ) (e₀ : Fin E)
    (hΔ : ∀ e : Fin E, e ≠ e₀ → Δ ≤ r e₀ - r e)
    (p : Fin E → ℝ) (hp_nn : ∀ e, 0 ≤ p e) (hp_sum : ∑ e : Fin E, p e = 1) :
    (Δ - lam * (E : ℝ)) * (1 - p e₀) ≤
      moeJointPotential lam r p - moeJointPotential lam r (Pi.single (M := fun _ => ℝ) e₀ 1)

theorem moeRouterStep_kl_descent {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη0 : 0 < η) (hlam : 0 < lam)
    (r s : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hlam_int : ∀ e : Fin E, (E : ℝ)⁻¹ * (∑ k : Fin E, r k) - r e < lam)
    (hη_lam : η * lam * (E : ℝ) ≤ 1 / 4)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 2) :
    let rMean := (E : ℝ)⁻¹ * ∑ k : Fin E, r k
    let pStar : Fin E → ℝ := fun e => (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))
    let p := moeRouter s
    let s' := moeRouterStep η lam r s
    let u : Fin E → ℝ := fun k => p k - pStar k
    let uBar := ∑ k : Fin E, p k * u k
    klDiv pStar (moeRouter s') - klDiv pStar p ≤
      -(η * lam * (E : ℝ) / 2) * ∑ k : Fin E, p k * (u k - uBar) ^ 2

theorem moe_coupled_aux_noncollapse_and_convergence {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη0 : 0 < η) (hlam : 0 < lam)
    (r s₀ : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hlam_int : ∀ e : Fin E, (E : ℝ)⁻¹ * (∑ k : Fin E, r k) - r e < lam)
    (hη_lam : η * lam * (E : ℝ) ≤ 1 / 4)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 2) :
    let traj : ℕ → Fin E → ℝ := fun t => (moeRouterStep η lam r)^[t] s₀
    let rMean := (E : ℝ)⁻¹ * ∑ k : Fin E, r k
    let pStar : Fin E → ℝ := fun e => (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))
    ∃ c₀ : ℝ, 0 < c₀ ∧ 0 < η * lam * (E : ℝ) * c₀ ^ 2 / 2 ∧ η * lam * (E : ℝ) * c₀ ^ 2 / 2 < 1 ∧
      (∀ t e, c₀ ≤ moeRouter (traj t) e) ∧
      (∀ t, klDiv pStar (moeRouter (traj t)) ≤
        (1 - η * lam * (E : ℝ) * c₀ ^ 2 / 2) ^ t * klDiv pStar (moeRouter s₀)) ∧
      (∀ t, ∑ e : Fin E, (moeRouter (traj t) e - pStar e) ^ 2 ≤
        2 * (1 - η * lam * (E : ℝ) * c₀ ^ 2 / 2) ^ t * klDiv pStar (moeRouter s₀))

theorem moe_coupled_subcritical_collapse {E : ℕ} (hE : 2 ≤ E) {η lam R Δ : ℝ}
    (hη0 : 0 < η) (hlam : 0 ≤ lam)
    (r s₀ : Fin E → ℝ) (e₀ : Fin E)
    (hr : ∀ i j, r i - r j ≤ R)
    (hΔ : ∀ e : Fin E, e ≠ e₀ → Δ ≤ r e₀ - r e)
    (hsub : lam * (E : ℝ) < Δ)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 4)
    (hbasin : (lam * (E : ℝ) + R) * (1 - moeRouter s₀ e₀) ≤ Δ - lam * (E : ℝ)) :
    let traj : ℕ → Fin E → ℝ := fun t => (moeRouterStep η lam r)^[t] s₀
    let a : ℕ → ℝ := fun t => -Real.log (moeRouter (traj t) e₀)
    let c := (η / 2) * (Δ - lam * (E : ℝ)) * (moeRouter s₀ e₀) ^ 3
    0 < c ∧
    (∀ t, moeRouter s₀ e₀ ≤ moeRouter (traj t) e₀) ∧
    (∀ t, a t ≤ a 0 / (1 + c * a 0 * (t : ℝ))) ∧
    Tendsto (fun t => moeRouter (traj t) e₀) atTop (nhds 1) ∧
    Tendsto (fun t => moeAuxLoss (moeRouter (traj t)) (moeRouter (traj t))) atTop (nhds (E : ℝ))

theorem hasDerivAt_moeJointLoss_w_and_s {E d : ℕ} (hE : 0 < E) (lam lamW : ℝ)
    (y : Fin E → Fin d → ℝ) (s : Fin E → ℝ) (w : Fin E → Fin d → ℝ)
    (e : Fin E) (i : Fin d) :
    let p := moeRouter s
    let r : Fin E → ℝ := fun k => -(1 / 2 : ℝ) * ∑ j : Fin d, (w k j - y k j) ^ 2
    let rBar := ∑ k : Fin E, p k * r k
    let pBar := ∑ k : Fin E, p k * p k
    HasDerivAt
      (fun t : ℝ => moeJointLoss lam lamW y s
        (Function.update w e (Function.update (w e) i (w e i + t))))
      (p e * (w e i - y e i) + lamW * w e i) 0 ∧
    HasDerivAt
      (fun t : ℝ => moeJointLoss lam lamW y (Function.update s e (s e + t)) w)
      (-(p e * (r e - rBar)) + lam * (E : ℝ) * p e * (p e - pBar)) 0

theorem moe_joint_no_aux_collapse_and_extinction {E d : ℕ} (hE : 2 ≤ E)
    {ηs ηw lamW M : ℝ}
    (hηs : 0 < ηs) (hηw : 0 < ηw) (hlamW0 : 0 < lamW) (hlamW1 : lamW ≤ 1 / 6) (hM : 0 < M)
    (y : Fin E → Fin d → ℝ) (hy : ∀ e, ∑ i : Fin d, y e i ^ 2 = M)
    (s₀ : Fin E → ℝ) (e₀ : Fin E)
    (hsym : ∀ e₁ e₂, e₁ ≠ e₀ → e₂ ≠ e₀ → s₀ e₁ = s₀ e₂)
    (hp₀ : 1 - lamW / 2 ≤ moeRouter s₀ e₀)
    (hηw_step : ηw * (1 + lamW) ≤ 1)
    (hηs_step : ηs * (M / 2) ≤ 1 / 4) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw 0 lamW y)^[t] (s₀, fun _ _ => 0)
    let p : ℕ → Fin E → ℝ := fun t => moeRouter (traj t).1
    (∀ t, p t e₀ ≤ p (t + 1) e₀) ∧
    (∃ T₀ : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ k : ℕ, -Real.log (p (T₀ + k) e₀) ≤
        (-Real.log (p T₀ e₀)) / (1 + c * (-Real.log (p T₀ e₀)) * (k : ℝ))) ∧
    Tendsto (fun t => p t e₀) atTop (nhds 1) ∧
    Tendsto (fun t => moeAuxLoss (p t) (p t)) atTop (nhds (E : ℝ)) ∧
    Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e₀ i - (1 + lamW)⁻¹ * y e₀ i) ^ 2) atTop (nhds 0) ∧
    (∀ e ≠ e₀, Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e i) ^ 2) atTop (nhds 0))

theorem moe_joint_aux_noncollapse {E d : ℕ} (hE : 0 < E)
    {ηs ηw lam lamW B : ℝ}
    (hηs : 0 < ηs) (hηw : 0 < ηw) (hlam : 0 < lam) (hlamW : 0 ≤ lamW) (hB : 0 < B)
    (y : Fin E → Fin d → ℝ) (hy : ∀ e, ∑ i : Fin d, y e i ^ 2 ≤ B ^ 2)
    (s₀ : Fin E → ℝ)
    (hkl₀ : klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (moeRouter s₀) ≤ 1 / (2 * (E : ℝ)))
    (hlam_bd : 200 * (E : ℝ) * (B ^ 2 / 2) ^ 2 ≤ lam ^ 2)
    (hηw_step : ηw * (1 + lamW) ≤ 1)
    (hηs_lam : ηs * lam * (E : ℝ) ≤ 1 / 16)
    (hηs_G : ηs * (lam * (E : ℝ) + B ^ 2 / 2) ≤ 1 / 2) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw lam lamW y)^[t] (s₀, fun _ _ => 0)
    let p : ℕ → Fin E → ℝ := fun t => moeRouter (traj t).1
    let c₀ := 1 / (5 * (E : ℝ))
    let α : ℕ → Fin E → ℝ :=
      Nat.rec (fun _ => 0) (fun t prev e => (1 - ηw * (p t e + lamW)) * prev e + ηw * p t e)
    (∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤ B ^ 2) ∧
    (∀ t, klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (p t) ≤ 1 / (2 * (E : ℝ))) ∧
    (∀ t e, c₀ ≤ p t e) ∧
    (∀ t e, (c₀ / (c₀ + lamW)) * (1 - (1 - ηw * (c₀ + lamW)) ^ t) ≤ α t e)

theorem moe_joint_aux_zero_wd_convergence {E d : ℕ} (hE : 0 < E)
    {ηs ηw lam B : ℝ}
    (hηs : 0 < ηs) (hηw : 0 < ηw) (hlam : 0 < lam) (hB : 0 < B)
    (y : Fin E → Fin d → ℝ) (s₀ : Fin E → ℝ) (w₀ : Fin E → Fin d → ℝ)
    (hw₀ : ∀ e, ∑ i : Fin d, (w₀ e i - y e i) ^ 2 ≤ B ^ 2)
    (hkl₀ : klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (moeRouter s₀) ≤ 1 / (2 * (E : ℝ)))
    (hlam_bd : 200 * (E : ℝ) * (B ^ 2 / 2) ^ 2 ≤ lam ^ 2)
    (hηw_step : ηw ≤ 1)
    (hηs_lam : ηs * lam * (E : ℝ) ≤ 1 / 16)
    (hηs_G : ηs * (lam * (E : ℝ) + B ^ 2 / 2) ≤ 1 / 2) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw lam 0 y)^[t] (s₀, w₀)
    let p : ℕ → Fin E → ℝ := fun t => moeRouter (traj t).1
    let c₀ := 1 / (5 * (E : ℝ))
    (∀ t e, c₀ ≤ p t e) ∧
    (∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤
      (1 - ηw * c₀) ^ (2 * t) * ∑ i : Fin d, (w₀ e i - y e i) ^ 2) ∧
    (∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧
      ∀ t, klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (p t) ≤ C * γ ^ t) ∧
    (∀ e, Tendsto (fun t => p t e) atTop (nhds (E : ℝ)⁻¹)) ∧
    Tendsto (fun t => moeAuxLoss (p t) (p t)) atTop (nhds 1)

theorem a40_coupled_moe_witness :
    let r : Fin 2 → ℝ := ![1, 0]
    let sSub : Fin 2 → ℝ := ![Real.log 4, 0]
    let yExt : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
    let sExt : Fin 2 → ℝ := ![Real.log 11, 0]
    let yAux : Fin 2 → Fin 1 → ℝ := fun _ _ => 1 / 4
    let sAux : Fin 2 → ℝ := ![Real.log 2, 0]
    (Tendsto (fun t => moeAuxLoss (moeRouter ((moeRouterStep (1 / 10) (1 / 4) r)^[t] sSub))
        (moeRouter ((moeRouterStep (1 / 10) (1 / 4) r)^[t] sSub))) atTop (nhds 2)) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t e, c₁ ≤ moeRouter ((moeRouterStep (1 / 12) 1 r)^[t] 0) e) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ t e, c₂ ≤ moeRouter ((moeRouterStep (1 / 20) 2 r)^[t] 0) e) ∧
    (Tendsto (fun t => ∑ i : Fin 1, (((moeJointStep (1 / 2) (1 / 2) 0 (1 / 6) yExt)^[t]
        (sExt, fun _ _ => 0)).2 1 i) ^ 2) atTop (nhds 0)) ∧
    (∀ t e, (1 / 10 : ℝ) ≤ moeRouter ((moeJointStep (1 / 32) (1 / 2) 1 (1 / 6) yAux)^[t]
        (sAux, fun _ _ => 0)).1 e) ∧
    (Tendsto (fun t => moeAuxLoss
        (moeRouter ((moeJointStep (1 / 32) (1 / 2) 1 0 yAux)^[t] (sAux, fun _ _ => 0)).1)
        (moeRouter ((moeJointStep (1 / 32) (1 / 2) 1 0 yAux)^[t] (sAux, fun _ _ => 0)).1))
      atTop (nhds 1))

```
