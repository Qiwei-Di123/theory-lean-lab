# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: Pillar `O` (Optimizers & Stochasticity) Deep Audit
> **Primary Audit Criteria**:
> - Evaluate optimizer theory depth (Muon, AdamW, Momentum, EoS, Mini-batch, RL/Post-training), flag repetitive Muon-ball wrappers, and identify missing high-D/stochastic optimization theorems.
> - Inspect the exact Lean `theorem` declarations below: highlight the strongest genuine milestones vs. repetitive wrappers or overly narrow assumptions;
> - Propose the 3 highest-value Level 2+ deep frontier conjectures for this pillar.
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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `3bc0da8`, committed `2026-12-29 05:52:46 +0000`)
- **Generated**: `2026-12-29 05:57 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 254 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `254` Lean files (`226,272` lines), **`1570`** public `theorem` declarations, **`853`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=55 (Architecture) | `O`=56 (Optimizers) | `D`=55 (Dynamics & Generalization) | `M`=55 (Macro Effective Theory) | Base=2

---
## All 56 Modules in Pillar `O` — Exact Lean Theorem Signatures (Proof Bodies Stripped)

### `O01` — O01 (Pillar 3.1): Heavy-Ball Momentum & Stateful EMA AdamW Equilibrium Dynamics
*File*: `TheoryLab/NNSubRiemannian/O01MomentumAndAdamW.lean` (526 lines | 9 theorems, 1 lemmas, 3 defs)

```lean
theorem heavyBall_imbalance_second_order_ode
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ V₁ : ℝ → Matrix r d_in ℝ) (W₂ V₂ : ℝ → Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ) (m γ lam t : ℝ) (hm : m ≠ 0)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (V₁ t i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (V₂ t i j) t)
    (hV₁ : ∀ i j, HasDerivAt (fun τ => V₁ τ i j)
      ((horizStep1 (W₂ t) U i j - γ * V₁ t i j - lam * W₁ t i j) / m) t)
    (hV₂ : ∀ i j, HasDerivAt (fun τ => V₂ τ i j)
      ((horizStep2 (W₁ t) U i j - γ * V₂ t i j - lam * W₂ t i j) / m) t)
    (i j : r) :
    HasDerivAt (fun τ => imbalance (W₁ τ) (W₂ τ) i j) (imbalanceVel (W₁ t) (V₁ t) (W₂ t) (V₂ t) i j) t ∧
    HasDerivAt (fun τ => m * imbalanceVel (W₁ τ) (V₁ τ) (W₂ τ) (V₂ τ) i j)
      (-γ * imbalanceVel (W₁ t) (V₁ t) (W₂ t) (V₂ t) i j -
        2 * lam * imbalance (W₁ t) (W₂ t) i j +
        2 * m * imbalance (V₁ t) (V₂ t) i j) t

theorem heavyBall_noether_angular_momentum_ode
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ V₁ : ℝ → Matrix r d_in ℝ) (W₂ V₂ : ℝ → Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ) (m γ lam t : ℝ) (hm : m ≠ 0)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (V₁ t i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (V₂ t i j) t)
    (hV₁ : ∀ i j, HasDerivAt (fun τ => V₁ τ i j)
      ((horizStep1 (W₂ t) U i j - γ * V₁ t i j - lam * W₁ t i j) / m) t)
    (hV₂ : ∀ i j, HasDerivAt (fun τ => V₂ τ i j)
      ((horizStep2 (W₁ t) U i j - γ * V₂ t i j - lam * W₂ t i j) / m) t)
    (i j : r) :
    HasDerivAt (fun τ => noetherAngMom (W₁ τ) (V₁ τ) (W₂ τ) (V₂ τ) i j)
      (-(γ / m) * noetherAngMom (W₁ t) (V₁ t) (W₂ t) (V₂ t) i j) t

theorem heavyBall_noether_angular_momentum_decay_open
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W₁ V₁ : ℝ → Matrix r d_in ℝ) (W₂ V₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ) (m γ lam : ℝ) (hm : m ≠ 0)
    (hW₁ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (V₁ t i j) t)
    (hW₂ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (V₂ t i j) t)
    (hV₁ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => V₁ τ i j)
      ((horizStep1 (W₂ t) (U t) i j - γ * V₁ t i j - lam * W₁ t i j) / m) t)
    (hV₂ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => V₂ τ i j)
      ((horizStep2 (W₁ t) (U t) i j - γ * V₂ t i j - lam * W₂ t i j) / m) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    noetherAngMom (W₁ t) (V₁ t) (W₂ t) (V₂ t) =
      Real.exp (-(γ / m) * (t - t₀)) • noetherAngMom (W₁ t₀) (V₁ t₀) (W₂ t₀) (V₂ t₀)

theorem heavyBall_rotational_equilibrium_exact
    {η lam β c r : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hβ : β < 1) (hc : 0 < c) (hr : 0 < r) :
    let r_star := (1 - β) ^ (-(1 / 2 : ℝ)) * rotEqRadius η lam c
    let r_next_sq := (1 - η * lam) ^ 2 * r ^ 2 + η ^ 2 * (c / (r ^ 2 * (1 - β) ^ 2))
    (0 < r_star) ∧
    (r_next_sq = r ^ 2 ↔ r = r_star) ∧
    (r < r_star → r ^ 2 < r_next_sq) ∧
    (r_star < r → r_next_sq < r ^ 2)

theorem ema_rotating_tangent_steady_state {β φ s : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let D := 1 - 2 * β * Real.cos φ + β ^ 2
    let m_rad := (1 - β) * β * Real.sin φ / D * s
    let m_tan := (1 - β) * (1 - β * Real.cos φ) / D * s
    0 < D ∧
    (m_rad = β * (Real.cos φ * m_rad + Real.sin φ * m_tan)) ∧
    (m_tan = β * (-Real.sin φ * m_rad + Real.cos φ * m_tan) + (1 - β) * s) ∧
    (m_rad ^ 2 + m_tan ^ 2 = (1 - β) ^ 2 / D * s ^ 2) ∧
    (m_rad ^ 2 + m_tan ^ 2 ≤ s ^ 2)

theorem adamw_const_ema_exact (β x₀ g : ℝ) (n : ℕ) :
    emaIter β x₀ (fun _ => g) n = g + β ^ n * (x₀ - g)

theorem adamw_const_bias_corrected {β₁ β₂ g : ℝ} (hβ₁ : β₁ < 1) (hβ₁0 : 0 ≤ β₁)
    (hβ₂ : β₂ < 1) (hβ₂0 : 0 ≤ β₂) {n : ℕ} (hn : 1 ≤ n) :
    emaIter β₁ 0 (fun _ => g) n / (1 - β₁ ^ n) = g ∧
    emaIter β₂ 0 (fun _ => g ^ 2) n / (1 - β₂ ^ n) = g ^ 2

theorem adamw_alternating_noise_attenuation {β₁ s : ℝ} (hβ₁0 : 0 ≤ β₁)
    (hs : 0 < s) :
    let g : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * s
    let m_amp : ℝ := (1 - β₁) / (1 + β₁) * s
    (∀ n : ℕ, (g n) ^ 2 = s ^ 2) ∧
    (∀ n : ℕ, emaIter β₁ (-m_amp) g n = (-1 : ℝ) ^ (n + 1) * m_amp) ∧
    (m_amp / s = (1 - β₁) / (1 + β₁)) ∧
    (0 < β₁ → m_amp / s < 1)

theorem momentum_adamw_o01_witnesses :
    ((1 - (3 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) = 2) ∧
    (let β : ℝ := 1 / 2
     let D := 1 - 2 * β * Real.cos (Real.pi / 2) + β ^ 2
     (1 - β) ^ 2 / D = 1 / 5 ∧
     (1 - β) * β * Real.sin (Real.pi / 2) / D = 1 / 5) ∧
    ((1 - (9 / 10 : ℝ)) / (1 + (9 / 10 : ℝ)) = 1 / 19)

```

### `O02` — O02 (Pillar 3.2): Non-Euclidean Steepest-Descent Sub-Riemannian Geometry (Muon / Finsler Base)
*File*: `TheoryLab/NNSubRiemannian/O02NonEuclideanFinsler.lean` (327 lines | 7 theorems, 0 lemmas, 4 defs)

```lean
theorem steepest_descent_first_order_rate
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (u : F)
    {pNorm dNorm : E → ℝ} (hpair : IsDualPairing pNorm dNorm)
    {Δ : E} (hΔ : IsSteepestDir pNorm dNorm (horizField Φ u θ) Δ) :
    inner ℝ u (fderiv ℝ Φ θ Δ) = dNorm (horizField Φ u θ) ∧
    ∀ v : E, pNorm v ≤ 1 → inner ℝ u (fderiv ℝ Φ θ v) ≤ inner ℝ u (fderiv ℝ Φ θ Δ)

theorem euclidean_steepest_zero_vertical_leakage
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (u : F)
    {v₀ : E} (hv₀ : v₀ ∈ vertSpace Φ θ) :
    inner ℝ v₀ ((‖horizField Φ u θ‖)⁻¹ • horizField Φ u θ) = 0

theorem euclidean_dual_pairing_exact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsDualPairing (fun v : E => ‖v‖) (fun g : E => ‖g‖) ∧
    ∀ g : E, g ≠ 0 → IsSteepestDir (fun v : E => ‖v‖) (fun g : E => ‖g‖) g (‖g‖⁻¹ • g)

theorem linf_l1_dual_pairing_exact {d : ℕ} :
    IsDualPairing (lInfNorm (d

theorem frobInner_le_trace_of_isPolarDecomp_specLe {n : Type*} [Fintype n] [DecidableEq n]
    {G P S : Matrix n n ℝ} (hpol : IsPolarDecomp G P S) :
    SpecLe P 1 ∧
    frobInner G P = Matrix.trace S ∧
    ∀ V : Matrix n n ℝ, SpecLe V 1 → frobInner G V ≤ frobInner G P

theorem muon_artificial_conditioning_speedup_2x2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
    let nF := Real.sqrt (a ^ 2 + b ^ 2)
    IsPolarDecomp G 1 G ∧
    frobInner G 1 = a + b ∧
    nF < a + b ∧
    ((b / nF) / (a / nF) = b / a) ∧
    (((1 : ℝ) / 1) / ((b / nF) / (a / nF)) = a / b)

theorem finsler_muon_o02_witnesses :
    (let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -4]
     let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 3]
     ‖g‖ = 5 ∧ l1Norm g = 7 ∧ inner ℝ w g = 0 ∧ inner ℝ w (signVec g) = 1) ∧
    (let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![64, 1]
     frobInner G 1 = 65 ∧ Real.sqrt (64 ^ 2 + 1 ^ 2) < 65 ∧
     ((1 : ℝ) / 1) / ((1 / Real.sqrt (64 ^ 2 + 1 ^ 2)) / (64 / Real.sqrt (64 ^ 2 + 1 ^ 2))) = 64)

```

### `O03` — O03 (Pillar 3.3): Large-Step Stability & Edge of Stability (EoS) Self-Stabilization Boundary
*File*: `TheoryLab/NNSubRiemannian/O03EdgeOfStability.lean` (225 lines | 5 theorems, 1 lemmas, 3 defs)

```lean
theorem gd_quadratic_stability_trichotomy {η lam x₀ : ℝ} (hη : 0 < η) (hlam : 0 < lam) :
    (η * lam < 2 → Filter.Tendsto (quadGDIter η lam x₀) Filter.atTop (nhds 0)) ∧
    (η * lam = 2 → ∀ n : ℕ, quadGDIter η lam x₀ n = (-1 : ℝ) ^ n * x₀) ∧
    (2 < η * lam → x₀ ≠ 0 →
      Filter.Tendsto (fun n => |quadGDIter η lam x₀ n|) Filter.atTop Filter.atTop)

theorem bilinear_gd_exact_identities (a b y_star η : ℝ) :
    let r := a * b - y_star
    let a' := a - η * r * b
    let b' := b - η * r * a
    (a' * b' - y_star = r * (1 - η * (a ^ 2 + b ^ 2) + η ^ 2 * a * b * r)) ∧
    ((a' ^ 2 + b' ^ 2) - (a ^ 2 + b ^ 2) = η * r * (η * r * (a ^ 2 + b ^ 2) - 4 * a * b)) ∧
    (a' ^ 2 - b' ^ 2 = (a ^ 2 - b ^ 2) * (1 - η ^ 2 * r ^ 2))

theorem eos_self_stabilization_finite_crossing {η x₀ s₀ : ℝ} (hη : 0 < η) (hx₀ : x₀ ≠ 0) :
    (∀ n : ℕ, (eosIter η x₀ s₀ (n + 1)).2 ≤ (eosIter η x₀ s₀ n).2) ∧
    (∀ n : ℕ, 2 / η ≤ (eosIter η x₀ s₀ n).2 →
      |(eosIter η x₀ s₀ n).1| ≤ |(eosIter η x₀ s₀ (n + 1)).1|) ∧
    (∃ N : ℕ, (eosIter η x₀ s₀ N).2 < 2 / η)

theorem rmsnorm_gd_sharpness_strict_drop
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W g : E} {η c : ℝ}
    (hW : W ≠ 0) (hg : g ≠ 0) (horth : inner ℝ W g = 0) (hη : η ≠ 0) (hc : 0 < c) :
    ‖W‖ ^ 2 < ‖W + η • g‖ ^ 2 ∧
    c / ‖W + η • g‖ ^ 2 < c / ‖W‖ ^ 2

theorem eos_o03_witnesses :
    (∀ n : ℕ, quadGDIter 1 2 1 n = (-1 : ℝ) ^ n) ∧
    (let a0 : ℝ := 9 / 10
     let η : ℝ := 3 / 2
     let r0 := a0 * a0 - 1
     let a1 := a0 - η * r0 * a0
     let r1 := a1 * a1 - 1
     let a2 := a1 - η * r1 * a1
     2 * a2 ^ 2 < 2 * a0 ^ 2) ∧
    ((eosIter 1 1 3 1).2 = 5 / 2 ∧ (eosIter 1 1 3 2).2 = 1 / 2 ∧
     (eosIter 1 1 3 2).2 < 2 / 1)

```

### `O04` — O04 (Pillar 3.4): Newton-Schulz Polynomial Polar Orthogonalization (Real-World Muon Geometry)
*File*: `TheoryLab/NNSubRiemannian/O04NewtonSchulzMuon.lean` (985 lines | 11 theorems, 15 lemmas, 6 defs)

```lean
theorem nsMatPoly_orthogonal_equivariance {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (a b c : ℝ) (X : Matrix m n ℝ) (U : Matrix m m ℝ) (V : Matrix n n ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    nsMatPoly a b c (U * X * Vᵀ) = U * nsMatPoly a b c X * Vᵀ

theorem nsIter_rectangular_svd_action {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (a b c : ℝ) (k : ℕ) (Q : Matrix m n ℝ) (V : Matrix n n ℝ) (σ : n → ℝ)
    (hQ : Qᵀ * Q = 1) (hV : Vᵀ * V = 1) :
    nsIter a b c k (Q * Matrix.diagonal σ * Vᵀ) =
      Q * Matrix.diagonal (fun i => (nsScalar a b c)^[k] (σ i)) * Vᵀ

theorem nsIter_polar_metrics {n : Type*} [Fintype n] [DecidableEq n]
    {G P S : Matrix n n ℝ} (hpol : IsPolarDecomp G P S) :
    ∃ (U : Matrix n n ℝ) (σ : n → ℝ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ i, 0 < σ i) ∧
      S = U * Matrix.diagonal σ * Uᵀ ∧
      ∀ (a b c : ℝ) (k : ℕ),
        let Xk := nsIter a b c k G
        Xk = P * U * Matrix.diagonal (fun i => (nsScalar a b c)^[k] (σ i)) * Uᵀ ∧
        frobInner G Xk = ∑ i : n, σ i * (nsScalar a b c)^[k] (σ i) ∧
        frobInner G P - frobInner G Xk =
          ∑ i : n, σ i * (1 - (nsScalar a b c)^[k] (σ i)) ∧
        frobInner (Xk - P) (Xk - P) =
          ∑ i : n, ((nsScalar a b c)^[k] (σ i) - 1) ^ 2 ∧
        (∀ B : ℝ, 0 ≤ B → (∀ i, |(nsScalar a b c)^[k] (σ i)| ≤ B) → SpecLe Xk B)

theorem nsCubic_convergence_and_threshold :
    (∀ s : ℝ, 1 - nsCubic s = (1 - s) ^ 2 * (s + 2) / 2) ∧
    (∀ s : ℝ, 0 < s → s ≤ 1 →
      s ≤ nsCubic s ∧ nsCubic s ≤ 1) ∧
    (∀ s : ℝ, 0 < s → s < Real.sqrt 3 →
      Tendsto (fun k => nsCubic^[k] s) atTop (nhds 1)) ∧
    (∀ s : ℝ, 1 / 3 < s → s ≤ 1 → ∀ k : ℕ,
      0 ≤ 1 - nsCubic^[k] s ∧
      1 - nsCubic^[k] s ≤ (2 / 3) * ((3 / 2) * (1 - s)) ^ (2 ^ k)) ∧
    (nsCubic (Real.sqrt 3) = 0 ∧
      nsCubic 2 = -1 ∧ nsCubic (-1) = -1 ∧
      ∀ s : ℝ, 3 ≤ |s| → ∀ k : ℕ, 3 ^ k * |s| ≤ |nsCubic^[k] s|)

theorem nsFlat5_cubic_convergence :
    (∀ s : ℝ, 1 - nsFlat5 s = (1 - s) ^ 3 * (3 * s ^ 2 + 9 * s + 8) / 8) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → s ≤ nsFlat5 s ∧ nsFlat5 s ≤ 1) ∧
    (∀ s : ℝ, 1 / 2 ≤ s → s ≤ 1 → ∀ k : ℕ,
      0 ≤ 1 - nsFlat5^[k] s ∧
      1 - nsFlat5^[k] s ≤ (1 / 2) * (2 * (1 - s)) ^ (3 ^ k))

theorem nsJordan_maps_trap {s : ℝ} (hlo : 17 / 25 ≤ s) (hhi : s ≤ 6 / 5) :
    17 / 25 ≤ nsJordan s ∧ nsJordan s ≤ 6 / 5

theorem nsJordan_iter_mem_trap {s : ℝ} (hlo : 17 / 25 ≤ s) (hhi : s ≤ 6 / 5) (k : ℕ) :
    17 / 25 ≤ nsJordan^[k] s ∧ nsJordan^[k] s ≤ 6 / 5

theorem nsJordan_repelling_fixed_point :
    nsJordan 1 = 701 / 1000 ∧ nsJordan 1 ≠ 1 ∧
    ∃ r : ℝ, 86 / 100 < r ∧ r < 88 / 100 ∧
      nsJordan r = r ∧ deriv nsJordan r < -3 / 2

theorem specLe_approx_muon_envelope {m n : Type*} [Fintype m] [Fintype n]
    (W P : ℕ → Matrix m n ℝ) {s₀ B η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW₀ : SpecLe (W 0) s₀)
    (hP : ∀ k, SpecLe (P k) B)
    (hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • P k) :
    ∀ k : ℕ, SpecLe (W k) (B / lam + (1 - η * lam) ^ k * (s₀ - B / lam))

theorem nsJordan_muon_descent_guarantee {n : Type*} [Fintype n] [DecidableEq n]
    {G P S : Matrix n n ℝ} (hpol : IsPolarDecomp G P S)
    {U : Matrix n n ℝ} {σ : n → ℝ}
    (hspec : S = U * Matrix.diagonal σ * Uᵀ) (hU2 : Uᵀ * U = 1)
    (hσ : ∀ i : n, 17 / 25 ≤ σ i ∧ σ i ≤ 6 / 5) (k : ℕ) :
    let Xk := nsIter (6889 / 2000) (-191 / 40) (4063 / 2000) k G
    SpecLe Xk (6 / 5) ∧
    (17 / 25) * frobInner G P ≤ frobInner G Xk ∧
    frobInner G Xk ≤ (6 / 5) * frobInner G P ∧
    frobInner (Xk - P) (Xk - P) ≤ (Fintype.card n : ℝ) * (8 / 25) ^ 2

theorem ns_five_step_acceleration_witness :
    nsCubic^[5] (1 / 100) < 1 / 10 ∧
    nsFlat5^[5] (1 / 100) < 1 / 4 ∧
    (∀ k : ℕ, 4 ≤ k → 17 / 25 ≤ nsJordan^[k] (1 / 100) ∧ nsJordan^[k] (1 / 100) ≤ 6 / 5)

```

### `O05` — O05 (Pillar 3 | Fills `O-3` High-D Adaptive Preconditioning + `O-4` Critical Batch Size): — Block-Heterogeneous Curvature Dichotomy & Mini-Batch Critical Batch Size Pareto Law
*File*: `TheoryLab/NNSubRiemannian/O05AdaptiveAndCriticalBatch.lean` (660 lines | 6 theorems, 2 lemmas, 6 defs)

```lean
theorem block_gd_kappa_lower_bound {B : ℕ} {d : Fin B → ℕ}
    (lam : Fin B → ℝ) (hlam_pos : ∀ b, 0 < lam b)
    (b_max b_min : Fin B) (hlam_max : ∀ b, lam b ≤ lam b_max)
    (hκ : 2 < lam b_max / lam b_min) :
    let κ : ℝ := lam b_max / lam b_min
    (∀ η : ℝ, 0 < η → η < 2 / lam b_max → ∀ b : Fin B, |1 - η * lam b| < 1) ∧
    (∀ η : ℝ, 2 / lam b_max < η → 1 < |1 - η * lam b_max|) ∧
    (∀ η : ℝ, 0 < η → η < 2 / lam b_max →
      0 < 1 - 2 / κ ∧ 1 - 2 / κ < 1 - η * lam b_min ∧
      ∀ t : ℕ, Real.exp (-2 * (t : ℝ) / (κ - 2)) ≤ (1 - 2 / κ) ^ t) ∧
    (∀ η : ℝ, 0 < η → η < 2 / lam b_max →
      ∀ (x : (b : Fin B) → Fin (d b) → ℝ) (i : Fin (d b_min)), x b_min i ≠ 0 →
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℕ,
        (((blockGD lam η)^[t] x) b_min i) ^ 2 ≤ ε * (x b_min i) ^ 2 →
        ((κ - 2) / 4) * Real.log (1 / ε) ≤ (t : ℝ))

theorem block_sign_and_adam_kappa_independent {B : ℕ} {d : Fin B → ℕ}
    (lam : Fin B → ℝ) (hlam_pos : ∀ b, 0 < lam b) :
    (∀ (R : ℝ), 0 < R → ∀ x : (b : Fin B) → Fin (d b) → ℝ,
      (∀ b i, |x b i| ≤ R) →
      ∀ t : ℕ,
        (∀ b i, |iterSignGeom lam R x t b i| ≤ R / (2 : ℝ) ^ t) ∧
        blockQuadLoss lam (iterSignGeom lam R x t) ≤
          (1 / 4 : ℝ) ^ t * ((1 / 2 : ℝ) * ∑ b : Fin B, lam b * (d b : ℝ) * R ^ 2)) ∧
    (∀ (η : ℝ), 0 < η → ∀ x : (b : Fin B) → Fin (d b) → ℝ,
      ∀ t : ℕ, ∀ b i,
        |((blockSignSGD lam η)^[t] x) b i| ≤ max η (|x b i| - (t : ℝ) * η)) ∧
    (∀ (η : ℝ) (x : (b : Fin B) → Fin (d b) → ℝ) (t : ℕ),
      blockQuadLoss lam ((blockIdealAdam lam η)^[t] x) =
        (1 - η) ^ (2 * t) * blockQuadLoss lam x)

theorem minibatch_variance_scaling {ι_E : Type*} [Fintype ι_E] {B p : ℕ} (hB : 0 < B)
    (wt : ι_E → ℝ) (g : Fin B → ι_E → Fin p → ℝ) (μ : Fin p → ℝ) (σSq : ℝ)
    (hsum : ∑ ω, wt ω = 1)
    (hmean : ∀ i : Fin B, ∀ j : Fin p, ∑ ω, wt ω * (g i ω j - μ j) = 0)
    (hvar : ∀ i : Fin B, ∑ ω, wt ω * ((g i ω - μ) ⬝ᵥ (g i ω - μ)) = σSq)
    (huncorr : ∀ i₁ i₂ : Fin B, i₁ ≠ i₂ →
      ∑ ω, wt ω * ((g i₁ ω - μ) ⬝ᵥ (g i₂ ω - μ)) = 0) :
    let gB : ι_E → Fin p → ℝ := fun ω j => (B : ℝ)⁻¹ * ∑ i : Fin B, g i ω j
    (∀ j : Fin p, ∑ ω, wt ω * gB ω j = μ j) ∧
    (∑ ω, wt ω * ((gB ω - μ) ⬝ᵥ (gB ω - μ)) = σSq / (B : ℝ)) ∧
    (∑ ω, wt ω * (gB ω ⬝ᵥ gB ω) = μ ⬝ᵥ μ + σSq / (B : ℝ))

theorem critical_batch_size_and_pareto_law {L gSq σSq : ℝ}
    (hL : 0 < L) (hgSq : 0 < gSq) (hσSq : 0 ≤ σSq) :
    let Bcrit : ℝ := σSq / gSq
    let deltaMax : ℝ := gSq / (2 * L)
    let etaStar : ℝ → ℝ := fun B => (1 / L) * (B / (B + Bcrit))
    let deltaStar : ℝ → ℝ := fun B => deltaMax * (B / (B + Bcrit))
    (∀ B : ℝ, 0 < B → ∀ η : ℝ,
      batchDescent L gSq σSq η B =
        deltaStar B - (L / 2) * (gSq + σSq / B) * (η - etaStar B) ^ 2 ∧
      batchDescent L gSq σSq η B ≤ deltaStar B ∧
      (batchDescent L gSq σSq η B = deltaStar B ↔ η = etaStar B)) ∧
    (0 < σSq → ∀ D₀ : ℝ, 0 < D₀ →
      let Smin : ℝ := D₀ / deltaMax
      let Emin : ℝ := Smin * Bcrit
      let S : ℝ → ℝ := fun B => D₀ / deltaStar B
      let E : ℝ → ℝ := fun B => B * S B
      (deltaStar Bcrit = deltaMax / 2 ∧ S Bcrit = 2 * Smin ∧ E Bcrit = 2 * Emin) ∧
      (∀ B : ℝ, 0 < B →
        S B = Smin * (1 + Bcrit / B) ∧
        E B = Emin * (1 + B / Bcrit) ∧
        (S B / Smin - 1) * (E B / Emin - 1) = 1) ∧
      (∀ B : ℝ, 0 < B → B ≤ Bcrit →
        E B ≤ 2 * Emin ∧ deltaMax / (2 * Bcrit) ≤ deltaStar B / B) ∧
      (∀ B : ℝ, Bcrit < B →
        S B < 2 * Smin ∧ (B / Bcrit) * Emin < E B ∧ deltaStar B / B < deltaMax / (2 * Bcrit)))

theorem hessian_critical_batch_size {gSq curv noiseCurv : ℝ}
    (hgSq : 0 < gSq) (hcurv : 0 < curv) (hnc : 0 ≤ noiseCurv) :
    let BcritH : ℝ := noiseCurv / curv
    (∀ B : ℝ, 0 < B → ∀ η : ℝ,
      η * gSq - (η ^ 2 / 2) * (curv + noiseCurv / B) =
        (gSq ^ 2 / (2 * curv)) * (B / (B + BcritH)) -
          ((curv + noiseCurv / B) / 2) * (η - (gSq / curv) * (B / (B + BcritH))) ^ 2) ∧
    (∀ L σSq : ℝ, 0 < L →
      (L * σSq) / (L * gSq) = σSq / gSq)

theorem adaptiveAndCriticalBatch_o05_witnesses :
    (let lam : Fin 2 → ℝ := ![10 ^ 6, 1]
     ((∀ η : ℝ, 0 < η → η < 2 / lam 0 →
        ∀ (x : (b : Fin 2) → Fin 1 → ℝ), x 1 0 ≠ 0 → ∀ t : ℕ,
          (((blockGD lam η)^[t] x) 1 0) ^ 2 ≤ Real.exp (-4) * (x 1 0) ^ 2 →
          (999995 : ℝ) < (t : ℝ)) ∧
      (∀ (R : ℝ), 0 < R → ∀ x : (b : Fin 2) → Fin 1 → ℝ, (∀ b i, |x b i| ≤ R) →
        ∀ b i, (iterSignGeom lam R x 7 b i) ^ 2 ≤ (1 / 10000 : ℝ) * R ^ 2))) ∧
    (let gSq : ℝ := 1
     let σSq : ℝ := 100
     let L : ℝ := 2
     let Bcrit : ℝ := σSq / gSq
     let deltaMax : ℝ := gSq / (2 * L)
     let deltaStar : ℝ → ℝ := fun B => deltaMax * (B / (B + Bcrit))
     Bcrit = 100 ∧
     deltaStar 100 = 1 / 8 ∧
     (9 / 10 : ℝ) * (deltaMax / Bcrit) < deltaStar 10 / 10 ∧
     deltaStar 1000 / 1000 < (1 / 10 : ℝ) * (deltaMax / Bcrit))

```

### `O06` — O06 (Cross-Pillar `O01 × O03 × D04 × M03` | Upgrades `O-2` & `D-5`): — Heavy-Ball Momentum Edge of Stability (`2(1 + β)/η`) & Noise-Driven Flatness Drift
*File*: `TheoryLab/NNSubRiemannian/O06MomentumEoSAndFlatness.lean` (501 lines | 6 theorems, 1 lemmas, 3 defs)

```lean
theorem heavyBall_schur_stability_iff {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ μ : ℂ, hbCharPoly β α μ = 0 → ‖μ‖ < 1) ↔ (0 < α ∧ α < 2 * (1 + β))

theorem heavyBall_boundary_and_divergence {β : ℝ} (hβ0 : 0 ≤ β) :
    (∀ (η lam : ℝ), η * lam = 2 * (1 + β) →
      hbCharPoly β (η * lam) (-1) = 0 ∧
      ∀ t : ℕ, ((heavyBallStep β η lam)^[t] (1, 2)).1 = (-1 : ℝ) ^ t ∧
        ((heavyBallStep β η lam)^[t] (1, 2)).2 = 2 * (-1 : ℝ) ^ t) ∧
    (hbCharPoly β 0 1 = 0) ∧
    (∀ α : ℝ, 2 * (1 + β) < α → ∃ r : ℝ, hbCharPoly β α (r : ℂ) = 0 ∧ r < -1) ∧
    (∀ α : ℝ, α < 0 → ∃ r : ℝ, hbCharPoly β α (r : ℂ) = 0 ∧ 1 < r)

theorem heavyBall_optimal_contraction_rate {β η lam : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlo : (1 - Real.sqrt β) ^ 2 ≤ η * lam)
    (hhi : η * lam ≤ (1 + Real.sqrt β) ^ 2) :
    let b : ℝ := 1 + β - η * lam
    (b ^ 2 ≤ 4 * β) ∧
    (∀ μ : ℂ, hbCharPoly β (η * lam) μ = 0 → ‖μ‖ = Real.sqrt β) ∧
    (∀ s : ℝ × ℝ, ∀ t : ℕ,
      let st := (heavyBallStep β η lam)^[t] s
      let st1 := (heavyBallStep β η lam)^[t + 1] s
      let s1 := heavyBallStep β η lam s
      let V : ℝ → ℝ → ℝ := fun x y => x ^ 2 - b * x * y + β * y ^ 2
      V st1.1 st.1 = β ^ t * V s1.1 s.1 ∧
      (b ^ 2 < 4 * β →
        st1.1 ^ 2 ≤ (V s1.1 s.1 / (1 - b ^ 2 / (4 * β))) * β ^ t))

theorem valley_label_noise_exact_2step_drift {m : ℕ} {ι : Type*} [Fintype ι]
    (wt : ι → ℝ) (ε₀ ε₁ : ι → Fin m → ℝ) (η : ℝ) (s σSq : Fin m → ℝ)
    (hη : 0 < η) (hs : ∀ k, 0 < s k) (hσ : ∀ k, 0 < σSq k)
    (hvar0 : ∀ k, ∑ ω, wt ω * (ε₀ ω k) ^ 2 = σSq k)
    (hcross : ∀ k, ∑ ω, wt ω * (ε₀ ω k * ε₁ ω k) = 0) :
    let step1 := fun ω => valleyNoiseSGD η 0 s (ε₀ ω)
    let step2 := fun ω => valleyNoiseSGD η (step1 ω).1 (step1 ω).2 (ε₁ ω)
    (∀ ω k, (step1 ω).2 k = s k) ∧
    (∀ k, ∑ ω, wt ω * ((step2 ω).2 k - s k) = -(η ^ 3 * (s k) ^ 3 * σSq k)) ∧
    (∀ k, ∑ ω, wt ω * ((step2 ω).2 k - s k) < 0)

theorem valley_equilibrium_flatness_drift {η σSq s_k : ℝ}
    (hη : 0 < η) (hσ : 0 < σSq) (hs : 0 < s_k) (heos : η * s_k ^ 2 < 2) :
    let vStar : ℝ := η * σSq / (2 - η * s_k ^ 2)
    let drift : ℝ → ℝ := fun s => -(η ^ 2 * s * σSq / (2 - η * s ^ 2))
    ((1 - η * s_k ^ 2) ^ 2 * vStar + η ^ 2 * (s_k ^ 2 * σSq) = vStar) ∧
    (-η * s_k * vStar = drift s_k ∧ drift s_k < 0) ∧
    (∀ v₀ : ℝ, ∀ n : ℕ,
      noisyVarIter (fun _ => η) (s_k ^ 2) (s_k ^ 2 * σSq) v₀ n - vStar =
        (1 - η * s_k ^ 2) ^ (2 * n) * (v₀ - vStar)) ∧
    (∀ s_flat : ℝ, 0 < s_flat → s_flat < s_k → drift s_k < drift s_flat)

theorem momentumEoSAndFlatness_o06_witnesses :
    ((2 * (1 + (81 / 100 : ℝ)) = 181 / 50) ∧
     (∀ μ : ℂ, hbCharPoly (81 / 100) (5 / 2) μ = 0 → ‖μ‖ = 9 / 10) ∧
     (1 < |1 - (5 / 2 : ℝ)|) ∧
     (∀ t : ℕ, ((heavyBallStep (81 / 100) (181 / 50) 1)^[t] (1, 2)).1 = (-1 : ℝ) ^ t)) ∧
    (let drift : ℝ → ℝ := fun s => -((1 / 10 : ℝ) ^ 2 * s * 1 / (2 - (1 / 10 : ℝ) * s ^ 2))
     drift 4 = -(1 / 10) ∧
     drift 1 = -(1 / 190) ∧
     drift 4 = 19 * drift 1)

```

### `O07` — O07 (`O × M01` | Upgrades `O-1 → ✅`): Modular-Norm Steepest Descent & Heterogeneous Layerwise Duality
*File*: `TheoryLab/NNSubRiemannian/O07ModularSteepestDescent.lean` (910 lines | 7 theorems, 1 lemmas, 6 defs)

```lean
theorem exists_rect_polar_decomp {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ), IsRectPolar G P S

theorem rect_polar_vonNeumann_duality {m n : ℕ}
    {G P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hpol : IsRectPolar G P S) :
    frobInner G P = Matrix.trace S ∧
    (∀ V : Matrix (Fin m) (Fin n) ℝ, SpecLe V 1 → frobInner G V ≤ Matrix.trace S) ∧
    (∀ {c : ℝ}, 0 ≤ c → ∀ V : Matrix (Fin m) (Fin n) ℝ, SpecLe V c →
      frobInner G V ≤ c * Matrix.trace S)

theorem rmsOpLe_muon_dual_pairing {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {G P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hpol : IsRectPolar G P S) :
    let α : ℝ := Real.sqrt ((m : ℝ) / (n : ℝ))
    let Δstar : Matrix (Fin m) (Fin n) ℝ := α • P
    RmsOpLe Δstar 1 ∧
    frobInner G Δstar = α * Matrix.trace S ∧
    (∀ V : Matrix (Fin m) (Fin n) ℝ, RmsOpLe V 1 → frobInner G V ≤ frobInner G Δstar) ∧
    (∀ {η : ℝ}, 0 ≤ η →
      RmsOpLe (η • Δstar) η ∧
      frobInner G (η • Δstar) = η * α * Matrix.trace S ∧
      ∀ ΔW : Matrix (Fin m) (Fin n) ℝ, RmsOpLe ΔW η →
        frobInner G ΔW ≤ frobInner G (η • Δstar))

theorem embed_l1_to_rms_dual_pairing {V d : ℕ} (hd : 0 < d) (G : Fin V → Fin d → ℝ) :
    (∀ (E : Fin V → Fin d → ℝ) (c : ℝ),
      EmbedNormLe E c ↔
        0 ≤ c ∧ ∀ x : Fin V → ℝ, rmsNormSq (∑ t : Fin V, x t • E t) ≤ c ^ 2 * (∑ t : Fin V, |x t|) ^ 2) ∧
    EmbedNormLe (embedSteepest G) 1 ∧
    ∑ t : Fin V, dotProduct (G t) (embedSteepest G t) = (d : ℝ) * embedDualNorm G ∧
    (∀ (E : Fin V → Fin d → ℝ) {c : ℝ}, EmbedNormLe E c →
      ∑ t : Fin V, dotProduct (G t) (E t) ≤ c * ((d : ℝ) * embedDualNorm G))

theorem readout_rms_to_l2_dual_pairing {o d : ℕ} (hd : 0 < d)
    {G P : Matrix (Fin o) (Fin d) ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hpol : IsRectPolar G P S) :
    let β : ℝ := 1 / Real.sqrt (d : ℝ)
    let Δstar : Matrix (Fin o) (Fin d) ℝ := β • P
    (∀ (R : Matrix (Fin o) (Fin d) ℝ) (c : ℝ),
      RmsToL2Le R c ↔ SpecLe R (c / Real.sqrt (d : ℝ))) ∧
    RmsToL2Le Δstar 1 ∧
    frobInner G Δstar = Matrix.trace S / Real.sqrt (d : ℝ) ∧
    (∀ V : Matrix (Fin o) (Fin d) ℝ, RmsToL2Le V 1 → frobInner G V ≤ frobInner G Δstar)

theorem heterogeneous_modular_composition_bound {V o L : ℕ}
    (ho : 0 < o) {dims : ℕ → ℕ} (hdims : ∀ k, 0 < dims k)
    {E ΔE : Fin V → Fin (dims 0) → ℝ}
    {W ΔW : ∀ k : ℕ, Matrix (Fin (dims (k + 1))) (Fin (dims k)) ℝ}
    {R ΔR : Matrix (Fin o) (Fin (dims L)) ℝ}
    {δ : ℝ}
    (hE : EmbedNormLe E 1) (hΔE : EmbedNormLe ΔE δ)
    (hW : ∀ k, RmsOpLe (W k) 1) (hΔW : ∀ k, RmsOpLe (ΔW k) δ)
    (hR : RmsToL2Le R 1) (hΔR : RmsToL2Le ΔR δ)
    (tok : Fin V) :
    let y : Fin o → ℝ := R.mulVec ((modProd W L).mulVec (E tok))
    let y' : Fin o → ℝ := (R + ΔR).mulVec ((modProd (fun k => W k + ΔW k) L).mulVec (E tok + ΔE tok))
    dotProduct y y ≤ 1 ∧
    Real.sqrt (dotProduct (y' - y) (y' - y)) ≤ (1 + δ) ^ (L + 2) - 1 ∧
    (∀ η : ℝ, 0 ≤ η → δ = η / ((L + 2 : ℕ) : ℝ) →
      Real.sqrt (dotProduct (y' - y) (y' - y)) ≤ Real.exp η - 1)

theorem modular_steepest_o07_witnesses :
    (let G24 : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0
     let G42 : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0
     RmsOpLe ((1 / Real.sqrt 2) • G24) 1 ∧
     frobInner G24 ((1 / Real.sqrt 2) • G24) = Real.sqrt 2 ∧
     RmsOpLe (Real.sqrt 2 • G42) 1 ∧
     frobInner G42 (Real.sqrt 2 • G42) = 2 * Real.sqrt 2) ∧
    (let Gsing : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 0]
     let Psing : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
     IsRectPolar Gsing Psing Gsing ∧ frobInner Gsing Psing = 3) ∧
    (let GE : Fin 2 → Fin 4 → ℝ := fun t _ => if t = 0 then 3 else 4
     embedDualNorm GE = 7 ∧
     (1 / Real.sqrt (4 : ℝ) = 1 / 2))

```

### `O08` — O08 (`O01 × E04 × E07 × D04` | Upgrades `O-5 → ✅`): Discrete-Time Coupled `AdamW` + RMSNorm Effective Learning Rate & Weight-Norm Equilibrium
*File*: `TheoryLab/NNSubRiemannian/O08AdamWRmsNormEquilibrium.lean` (1163 lines | 13 theorems, 0 lemmas, 8 defs)

```lean
theorem adamw_effective_lr_and_angular_step {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W s : E} (hW : W ≠ 0) (η lam : ℝ) :
    let r := ‖W‖
    let wHat := r⁻¹ • W
    let sPerp := s - inner ℝ wHat s • wHat
    let W' := (1 - η * lam) • W + η • s
    let rEff := (1 - η * lam) * r + η * inner ℝ wHat s
    (W' = rEff • wHat + η • sPerp) ∧
    (inner ℝ wHat sPerp = 0) ∧
    (‖W'‖ ^ 2 = rEff ^ 2 + η ^ 2 * ‖sPerp‖ ^ 2) ∧
    (HasDerivAt (fun t : ℝ =>
        ‖(1 - t * lam) • W + t • s‖⁻¹ • ((1 - t * lam) • W + t • s))
      (r⁻¹ • sPerp) 0) ∧
    (0 ≤ η → 0 < rEff →
      0 < ‖W'‖ ∧
      inner ℝ (‖W'‖⁻¹ • W') wHat = rEff / ‖W'‖ ∧
      ‖‖W'‖⁻¹ • W' - wHat‖ ≤ η * ‖sPerp‖ / rEff)

theorem adamw_angular_stability_uniform {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W s : E} (hW : W ≠ 0) {η lam α : ℝ}
    (hη : 0 ≤ η) (hα : ‖s‖ ≤ α) (hsafe : η * α < (1 - η * lam) * ‖W‖) :
    let wHat := ‖W‖⁻¹ • W
    let sPerp := s - inner ℝ wHat s • wHat
    let W' := (1 - η * lam) • W + η • s
    (inner ℝ W s = 0 →
      η * ‖sPerp‖ / ((1 - η * lam) * ‖W‖ + η * inner ℝ wHat s) =
        (η / (1 - η * lam)) * (‖s‖ / ‖W‖)) ∧
    0 < (1 - η * lam) * ‖W‖ + η * inner ℝ wHat s ∧
    ‖‖W'‖⁻¹ • W' - wHat‖ ≤ η * α / ((1 - η * lam) * ‖W‖ - η * α)

theorem emaIter_zero_eq_sum (β : ℝ) (g : ℕ → ℝ) :
    ∀ n : ℕ, emaIter β 0 g n = (1 - β) * ∑ k ∈ Finset.range n, β ^ (n - 1 - k) * g k
  | 0 => by simp [emaIter]
  | n + 1 => by
    rw [emaIter, emaIter_zero_eq_sum β g n, Finset.sum_range_succ]
    have hsub : n + 1 - 1 - n = 0

theorem adamw_zero_eps_scale_invariant (β₁ β₂ c : ℝ) (hc : 0 < c) (g : ℕ → ℝ) (n : ℕ) :
    adamwRawCoord β₁ β₂ 0 (fun k => c⁻¹ * g k) n = adamwRawCoord β₁ β₂ 0 g n ∧
    adamwBiasCoord β₁ β₂ 0 (fun k => c⁻¹ * g k) n = adamwBiasCoord β₁ β₂ 0 g n

theorem adamw_kingmaBa_coord_bound {β₁ β₂ ε : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hγ : β₁ ^ 2 < β₂) (hε : 0 ≤ ε)
    (g : ℕ → ℝ) (n : ℕ) :
    let m := emaIter β₁ 0 g n
    let v := emaIter β₂ 0 (fun k => (g k) ^ 2) n
    let K := kingmaBaConstSq β₁ β₂
    0 ≤ v ∧
    0 < K ∧
    m ^ 2 ≤ K * v ∧
    |adamwRawCoord β₁ β₂ ε g n| ≤ Real.sqrt K ∧
    (1 ≤ n → |adamwBiasCoord β₁ β₂ ε g n| ≤
      (Real.sqrt (1 - β₂ ^ n) / (1 - β₁ ^ n)) * Real.sqrt K)

theorem adamw_ema_vec_norm_bound {d : ℕ} {β₁ β₂ ε : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hγ : β₁ ^ 2 < β₂) (hε : 0 ≤ ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ‖adamwRawVec β₁ β₂ ε g n‖ ≤ Real.sqrt (d : ℝ) * Real.sqrt (kingmaBaConstSq β₁ β₂)

theorem adamw_alternating_noise_vec_norm {d : ℕ} {β₁ β₂ : ℝ} (_hβ₁0 : 0 ≤ β₁) (_hβ₁1 : β₁ < 1)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ∀ i, u i ≠ 0) (n : ℕ) :
    let factor := (1 - β₁) / (1 + β₁)
    let g : ℕ → EuclideanSpace ℝ (Fin d) := fun k => ((-1 : ℝ) ^ k) • u
    let s : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i =>
      emaIter β₁ (-(factor * u i)) (fun k => g k i) n /
        Real.sqrt (emaIter β₂ ((u i) ^ 2) (fun k => (g k i) ^ 2) n)
    ‖s‖ ^ 2 = (d : ℝ) * factor ^ 2

theorem adamw_rmsnorm_zero_leakage_equilibrium
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    (θ s : ℕ → EuclideanSpace ℝ (dW ⊕ dR)) {η lam c_s : ℝ} {d : ℕ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hc : 0 < c_s) (hd : 0 < d)
    (hstep : ∀ n, θ (n + 1) = θ n + η • s n - (η * lam) • projW (θ n))
    (horth : ∀ n, inner ℝ (projW (θ n)) (projW (s n)) = 0)
    (hnorm : ∀ n, ‖projW (s n)‖ ^ 2 = c_s * (d : ℝ)) :
    let rStar := adamwEqRadius η lam c_s d
    (rStar ^ 2 = c_s * (d : ℝ) * η / (lam * (2 - η * lam))) ∧
    (∀ n, ‖projW (θ n)‖ ^ 2 - rStar ^ 2 =
      (1 - η * lam) ^ (2 * n) * (‖projW (θ 0)‖ ^ 2 - rStar ^ 2)) ∧
    Tendsto (fun n => ‖projW (θ n)‖) atTop (𝓝 rStar) ∧
    (effLR η rStar = Real.sqrt (η * lam * (2 - η * lam) / (c_s * (d : ℝ)))) ∧
    (η * lam ≤ 1 →
      Real.sqrt (c_s * (d : ℝ) * η / (2 * lam)) ≤ rStar ∧
      rStar ≤ Real.sqrt (c_s * (d : ℝ) * η / lam) ∧
      Real.sqrt (η * lam / (c_s * (d : ℝ))) ≤ effLR η rStar ∧
      effLR η rStar ≤ Real.sqrt (2 * η * lam / (c_s * (d : ℝ))))

theorem adamw_rmsnorm_expected_equilibrium
    {dW dR : Type*} [Fintype dW] [Fintype dR] {M : ℕ}
    (θ : EuclideanSpace ℝ (dW ⊕ dR)) (s : Fin M → EuclideanSpace ℝ (dW ⊕ dR))
    (p : Fin M → ℝ) {η lam c_s : ℝ} {d : ℕ}
    (hp_sum : ∑ i : Fin M, p i = 1)
    (hmean_leak : ∑ i : Fin M, p i * inner ℝ (projW θ) (projW (s i)) = 0)
    (hmean_sq : ∑ i : Fin M, p i * ‖projW (s i)‖ ^ 2 = c_s * (d : ℝ))
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hc : 0 < c_s) (_hd : 0 < d) :
    let uNext := ∑ i : Fin M, p i * ‖projW (θ + η • s i - (η * lam) • projW θ)‖ ^ 2
    let uStar := (adamwEqRadius η lam c_s d) ^ 2
    uNext = (1 - η * lam) ^ 2 * ‖projW θ‖ ^ 2 + η ^ 2 * (c_s * (d : ℝ)) ∧
    uNext - uStar = (1 - η * lam) ^ 2 * (‖projW θ‖ ^ 2 - uStar)

theorem adamw_radial_leakage_absorbing_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W s : ℕ → E) {η lam α δ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hpos : 0 < α ∨ 0 < δ)
    (hstep : ∀ n, W (n + 1) = (1 - η * lam) • W n + η • s n)
    (hsnorm : ∀ n, ‖s n‖ ≤ α)
    (hleak : ∀ n, |inner ℝ (W n) (s n)| ≤ δ * ‖W n‖) :
    let R := leakageAbsorbRadius η lam α δ
    let ρ := (1 + (1 - η * lam) ^ 2) / 2
    0 < R ∧
    ((1 - η * lam) ^ 2 * R ^ 2 + 2 * η * (1 - η * lam) * δ * R + η ^ 2 * α ^ 2 = R ^ 2) ∧
    (∀ n, ‖W n‖ ≤ R → ‖W (n + 1)‖ ≤ R) ∧
    (∀ n, max (‖W n‖ ^ 2 - R ^ 2) 0 ≤ ρ ^ n * max (‖W 0‖ ^ 2 - R ^ 2) 0) ∧
    (leakageAbsorbRadius η lam α 0 = normEqRadius η lam α) ∧
    (2 * (1 - η * lam) * δ / (lam * (2 - η * lam)) ≤ R)

theorem adamw_wsd_schedule_tracking {η_high η_low lam α : ℝ}
    (hlow : 0 < η_low) (hlt : η_low < η_high) (hlam : 0 < lam)
    (hhi1 : η_high * lam < 1) (hα : 0 < α) :
    let rHigh := normEqRadius η_high lam α
    let rLow := normEqRadius η_low lam α
    let u := normSgdwIter ((1 - η_low * lam) ^ 2) (η_low ^ 2 * α ^ 2) (rHigh ^ 2)
    rLow ^ 2 < rHigh ^ 2 ∧
    (∀ n, rLow ^ 2 < u (n + 1) ∧ u (n + 1) < u n ∧ u n ≤ rHigh ^ 2) ∧
    Tendsto (fun n => Real.sqrt (u n)) atTop (𝓝 rLow) ∧
    (∀ n, effLR η_low rHigh ≤ effLR η_low (Real.sqrt (u n)) ∧
      effLR η_low (Real.sqrt (u n)) ≤ effLR η_low rLow) ∧
    (η_low / η_high < effLR η_low rLow / effLR η_high rHigh)

theorem adamw_eps_crossover_unique {η lam g₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hg₀ : 0 < g₀) (hε : 0 < ε) :
    let R_adam := normEqRadius η lam 1
    let R_sgd := rotEqRadius η lam ((g₀ / ε) ^ 2)
    (∃! r : ℝ, 0 < r ∧
      (1 - η * lam) ^ 2 * r ^ 2 + η ^ 2 * (g₀ / (g₀ + ε * r)) ^ 2 = r ^ 2) ∧
    (∀ r : ℝ, 0 < r →
      (1 - η * lam) ^ 2 * r ^ 2 + η ^ 2 * (g₀ / (g₀ + ε * r)) ^ 2 = r ^ 2 →
      r < R_adam ∧
      (ε * r ≤ g₀ → R_adam / 2 ≤ r) ∧
      (g₀ ≤ ε * r → R_sgd / Real.sqrt 2 ≤ r ∧ r < R_sgd))

theorem adamw_rmsnorm_o08_witness :
    (kingmaBaConstSq (9 / 10) (999 / 1000) = 370 / 7) ∧
    (adamwEqRadius (1 / 10) (1 / 10) (((1 - (9 / 10 : ℝ)) / (1 + (9 / 10 : ℝ))) ^ 2) 2 /
      adamwEqRadius (1 / 10) (1 / 10) 1 2 = 1 / 19) ∧
    (effLR (1 / 10) (adamwEqRadius (1 / 10) (1 / 10) (((1 - (9 / 10 : ℝ)) / (1 + (9 / 10 : ℝ))) ^ 2) 2) /
      effLR (1 / 10) (adamwEqRadius (1 / 10) (1 / 10) 1 2) = 19) ∧
    (let W : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 2 | 1 => 1
     let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => -1
     let W' := (1 - (1 / 10 : ℝ) * (1 / 10)) • W + (1 / 10 : ℝ) • s
     ‖W'‖ ^ 2 = 10237 / 2000 ∧
     ‖‖W'‖⁻¹ • W' - ‖W‖⁻¹ • W‖ ≤ 6 / 101) ∧
    ((1 / 40 : ℝ) / (1 / 10) <
      effLR (1 / 40) (normEqRadius (1 / 40) 1 1) / effLR (1 / 10) (normEqRadius (1 / 10) 1 1))

```

### `O09` — O09 (`O03 × O06 × O08 × D04` | Deepens `O-2`, `O-5`): — Smooth Cosine LR Schedule Laws & Nonlinear Coupled EoS Sharpness Self-Stabilization
*File*: `TheoryLab/NNSubRiemannian/O09CosineAndNonlinearEoS.lean` (333 lines | 6 theorems, 0 lemmas, 4 defs)

```lean
theorem cosineLR_profile_and_derivative {η_min η_max T : ℝ}
    (hη : η_min < η_max) (hT : 0 < T) :
    cosineLR_o09 η_min η_max T 0 = η_max ∧
    cosineLR_o09 η_min η_max T T = η_min ∧
    cosineLR_o09 η_min η_max T (T / 2) = (η_max + η_min) / 2 ∧
    (∀ t : ℝ, η_min ≤ cosineLR_o09 η_min η_max T t ∧ cosineLR_o09 η_min η_max T t ≤ η_max) ∧
    (∀ t : ℝ, HasDerivAt (cosineLR_o09 η_min η_max T)
      (-(Real.pi * (η_max - η_min) / (2 * T)) * Real.sin (Real.pi * t / T)) t) ∧
    (HasDerivAt (cosineLR_o09 η_min η_max T) 0 0 ∧
     HasDerivAt (cosineLR_o09 η_min η_max T) 0 T) ∧
    StrictAntiOn (cosineLR_o09 η_min η_max T) (Set.Icc 0 T) ∧
    (∀ t : ℝ, cosineLR_o09 η_min η_max T t + cosineLR_o09 η_min η_max T (T - t) = η_max + η_min)

theorem cosineLR_discrete_sum_exact {η_min η_max T : ℝ} {N : ℕ}
    (hη : η_min < η_max) (hT : 0 < T) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), cosineLR_o09 η_min η_max T ((k : ℝ) * T / (N : ℝ)) =
      ((N + 1 : ℕ) : ℝ) / 2 * (η_max + η_min)

theorem cosineLR_equilibrium_radius_tracking {η_min η_max T lam c_s : ℝ} {d : ℕ}
    (hmin : 0 < η_min) (hη : η_min < η_max) (hT : 0 < T)
    (hlam : 0 < lam) (hhi2 : η_max * lam < 2) (hc : 0 ≤ c_s) (t : ℝ) :
    let ηt := cosineLR_o09 η_min η_max T t
    adamwEqRadius η_min lam c_s d ≤ adamwEqRadius ηt lam c_s d ∧
    adamwEqRadius ηt lam c_s d ≤ adamwEqRadius η_max lam c_s d

theorem eosCoupled_exact_grad_and_threshold {η x u : ℝ} (hη : 0 < η) :
    let p' := eosCoupledStep η (x, u)
    HasDerivAt (fun x' => eosCoupledLoss x' u) (u * x) x ∧
    HasDerivAt (fun u' => eosCoupledLoss x u') ((1 / 2 : ℝ) * x ^ 2) u ∧
    (0 < η * u → η * u < 2 → x ≠ 0 → |p'.1| < |x|) ∧
    (η * u = 2 → p'.1 = -x ∧ |p'.1| = |x|) ∧
    (2 < η * u → x ≠ 0 → |x| < |p'.1| ∧ p'.2 < u) ∧
    (0 ≤ p'.2 ↔ η * x ^ 2 ≤ 2 * u)

theorem eosCoupled_finite_step_self_stabilization {η x₀ u₀ : ℝ}
    (hη : 0 < η) (hx₀ : x₀ ≠ 0) (hu₀ : 2 / η < u₀) :
    let K := Nat.ceil (2 * (u₀ - 2 / η) / (η * x₀ ^ 2)) + 1
    ∃ N : ℕ, N ≤ K ∧ (eosCoupledIter η (x₀, u₀) N).2 ≤ 2 / η

theorem cosine_eos_o09_witness :
    (cosineLR_o09 0 1 4 0 = 1 ∧ cosineLR_o09 0 1 4 2 = 1 / 2 ∧ cosineLR_o09 0 1 4 4 = 0 ∧
     HasDerivAt (cosineLR_o09 0 1 4) 0 0 ∧ HasDerivAt (cosineLR_o09 0 1 4) 0 4 ∧
     ∑ k ∈ Finset.range 5, cosineLR_o09 0 1 4 ((k : ℝ) * 4 / 4) = 5 / 2) ∧
    (eosCoupledIter 1 (2, 5 / 2) 1 = (-3, 1 / 2) ∧
     eosCoupledIter 1 (2, 5 / 2) 2 = (-3 / 2, -4))

```

### `O10` — O10 (`O01 × O05 × O08 × O06` | Deepens `O-2`, `O-3`, `O-5`): — Exact `Adam` Bias-Correction Factor, Coupled-`L₂` vs. Decoupled-`AdamW` Non-Equivalence & `SAM` Dual-Norm Flatness Re
*File*: `TheoryLab/NNSubRiemannian/O10AdamBiasL2AndSAM.lean` (466 lines | 7 theorems, 1 lemmas, 8 defs)

```lean
theorem adam_bias_correction_unbiased {β₁ β₂ : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    (∀ g : ℝ, g ≠ 0 →
      emaIter β₁ 0 (fun _ => g) t / (1 - β₁ ^ t) = g ∧
      emaIter β₂ 0 (fun _ => g ^ 2) t / (1 - β₂ ^ t) = g ^ 2 ∧
      adamwBiasCoord β₁ β₂ 0 (fun _ => g) t = g / |g|) ∧
    (∀ g : ℕ → ℝ,
      adamwBiasCoord β₁ β₂ 0 g t = adamBiasFactor β₁ β₂ t * adamwRawCoord β₁ β₂ 0 g t)

theorem adam_bias_factor_dichotomy {β₁ β₂ : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) :
    (∀ t : ℕ, 1 ≤ t →
      (adamBiasFactor β₁ β₂ t ≤ 1 ↔ 1 - β₂ ^ t ≤ (1 - β₁ ^ t) ^ 2) ∧
      (1 < adamBiasFactor β₁ β₂ t ↔ (1 - β₁ ^ t) ^ 2 < 1 - β₂ ^ t)) ∧
    adamBiasFactor β₁ β₂ 1 = Real.sqrt (1 - β₂) / (1 - β₁) ∧
    Tendsto (adamBiasFactor β₁ β₂) atTop (nhds 1)

theorem adamw_vs_coupledL2_exact_and_impossibility {d : ℕ}
    (η lamW : ℝ) (w g s : Fin d → ℝ) :
    (∀ (lam2 : ℝ) (i : Fin d), η ≠ 0 → w i ≠ 0 → s i ≠ 0 →
      (coupledL2Update η lam2 (w i) (g i) (s i) = decoupledAdamWUpdate η lamW (w i) (g i) (s i) ↔
        lam2 = s i * lamW)) ∧
    (∀ (i j : Fin d), 0 < η → 0 < lamW → w i ≠ 0 → w j ≠ 0 → 0 < s i → 0 < s j → s i ≠ s j →
      ¬ ∃ lam2 : ℝ,
        coupledL2Update η lam2 (w i) (g i) (s i) = decoupledAdamWUpdate η lamW (w i) (g i) (s i) ∧
        coupledL2Update η lam2 (w j) (g j) (s j) = decoupledAdamWUpdate η lamW (w j) (g j) (s j)) ∧
    (∀ (lam2 : ℝ) (i j : Fin d), 0 < η → 0 < lam2 → 0 < s i → s i < s j →
      η * lam2 / s j < η * lam2 / s i) ∧
    (∀ (h : Fin d → ℝ) (lam2 : ℝ) (i : Fin d), 0 < h i → w i ≠ 0 →
      coupledL2Update η lam2 (w i) (h i * w i) (h i * |w i|) =
        (1 - η * lam2 / (h i * |w i|)) * w i - η * (w i / |w i|))

theorem sam_l2_dual_perturbation {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (g : Fin d → ℝ) :
    (∀ δ : Fin d → ℝ, vecL2Sq δ ≤ ρ ^ 2 → vecDot g δ ≤ ρ * vecL2 g) ∧
    (0 < vecL2 g →
      let δstar : Fin d → ℝ := fun i => (ρ / vecL2 g) * g i
      vecL2Sq δstar = ρ ^ 2 ∧ vecDot g δstar = ρ * vecL2 g)

theorem sam_linf_dual_perturbation {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (g : Fin d → ℝ) :
    (∀ δ : Fin d → ℝ, (∀ i, |δ i| ≤ ρ) → vecDot g δ ≤ ρ * vecL1 g) ∧
    (let δstar : Fin d → ℝ := fun i => if 0 ≤ g i then ρ else -ρ
     (∀ i, |δstar i| ≤ ρ) ∧ vecDot g δstar = ρ * vecL1 g)

theorem sam_quadratic_curvature_regularization {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h w : Fin d → ℝ) :
    let g : Fin d → ℝ := fun i => h i * w i
    let δstar : Fin d → ℝ := fun i => (ρ / vecL2 g) * g i
    (0 < vecL2 g →
      diagQuadLoss h (fun i => w i + δstar i) =
        diagQuadLoss h w + ρ * vecL2 g +
          (ρ ^ 2 / 2) * (∑ i : Fin d, (h i) ^ 3 * (w i) ^ 2) / (vecL2 g) ^ 2) ∧
    (0 < ρ → 0 < vecL2 g → ∀ i j : Fin d, 0 < h j → h j < h i →
      h i / h j < (h i * (1 + ρ * h i / vecL2 g)) / (h j * (1 + ρ * h j / vecL2 g)))

theorem adam_l2_sam_o10_witness :
    (adamBiasFactor (9 / 10) (999 / 1000) 1 < 1 ∧
     1 < adamBiasFactor (9 / 10) (1 / 2) 1 ∧
     ((19 / 20 : ℝ) < Real.sqrt (99 / 100) ∧ adamBiasFactor (19 / 20) (99 / 100) 1 = 2)) ∧
    (let w : Fin 2 → ℝ := fun _ => 1
     let g : Fin 2 → ℝ := fun _ => 1
     let s : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 10
     (¬ ∃ lam2 : ℝ,
       coupledL2Update (1 / 10) lam2 (w 0) (g 0) (s 0) =
         decoupledAdamWUpdate (1 / 10) (1 / 10) (w 0) (g 0) (s 0) ∧
       coupledL2Update (1 / 10) lam2 (w 1) (g 1) (s 1) =
         decoupledAdamWUpdate (1 / 10) (1 / 10) (w 1) (g 1) (s 1)) ∧
     ((1 / 10 : ℝ) * (1 / 10) / s 0 = 10 * ((1 / 10 : ℝ) * (1 / 10) / s 1))) ∧
    (let h : Fin 2 → ℝ := fun i => match i with | 0 => 10 | 1 => 1
     let w : Fin 2 → ℝ := fun _ => 1
     let g : Fin 2 → ℝ := fun i => h i * w i
     let δstar : Fin 2 → ℝ := fun i => (1 / vecL2 g) * g i
     diagQuadLoss h w = 11 / 2 ∧
     vecL2 g = Real.sqrt 101 ∧
     diagQuadLoss h (fun i => w i + δstar i) = 11 / 2 + Real.sqrt 101 + 1001 / 202 ∧
     vecL1 g = 11 ∧
     10 < (10 * (1 + 10 / vecL2 g)) / (1 * (1 + 1 / vecL2 g)))

```

### `O11` — O11 (`O01 × O02 × O06 × O10` | Deepens `O-1`, `O-2`, `O-4`): — `Lion` Sign-Momentum Absorbing Box, `Nesterov` (`NAG`) Sharp EoS Limit `2(1+β)/(1+2β)` & Hybrid `Muon+AdamW` Modular 
*File*: `TheoryLab/NNSubRiemannian/O11LionNesterovAndHybridBudget.lean` (390 lines | 5 theorems, 2 lemmas, 2 defs)

```lean
theorem lion_trust_region_and_absorbing_box {d : ℕ} {η lam β₂ G : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hβ0 : 0 ≤ β₂) (hβ1 : β₂ ≤ 1) :
    (∀ u : Fin d → ℝ,
      (∀ i, |η * lionSign (u i)| = η) ∧
      vecL2 (fun i => η * lionSign (u i)) = η * Real.sqrt (d : ℝ)) ∧
    (∀ (g δ : Fin d → ℝ), (∀ i, |δ i| ≤ η) →
      vecDot g δ ≤ vecDot g (fun i => η * lionSign (g i)) ∧
      vecDot g (fun i => η * lionSign (g i)) = η * vecL1 g) ∧
    (∀ (w s : ℝ), |s| ≤ 1 →
      (|w| ≤ 1 / lam → |(1 - η * lam) * w - η * s| ≤ 1 / lam) ∧
      (1 / lam < |w| → |(1 - η * lam) * w - η * s| < |w|)) ∧
    (∀ (w₀ : ℝ) (s : ℕ → ℝ), (∀ k, |s k| ≤ 1) →
      let wseq : ℕ → ℝ := fun k => Nat.rec w₀ (fun n wn => (1 - η * lam) * wn - η * s n) k
      ∀ k : ℕ, max 0 (|wseq k| - 1 / lam) ≤ (1 - η * lam) ^ k * max 0 (|w₀| - 1 / lam)) ∧
    (∀ (m₀ : ℝ) (g : ℕ → ℝ), |m₀| ≤ G → (∀ k, |g k| ≤ G) →
      let mseq : ℕ → ℝ := fun k => Nat.rec m₀ (fun n mn => β₂ * mn + (1 - β₂) * g n) k
      ∀ k : ℕ, |mseq k| ≤ G)

theorem nag_eos_jury_exact {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 < s)
    (hs_hi : s < 2 * (1 + β) / (1 + 2 * β)) :
    (0 < nagCharPoly β s 1) ∧
    (0 < nagCharPoly β s (-1)) ∧
    (|β * (1 - s)| < 1) ∧
    (∀ z : ℂ, z ^ 2 - ((1 - s) * (1 + β) : ℝ) * z + (β * (1 - s) : ℝ) = 0 → ‖z‖ < 1)

theorem nag_eos_vs_heavyball_and_instability :
    (∀ β : ℝ, 0 < β → β < 1 →
      2 * (1 + β) / (1 + 2 * β) = 1 + 1 / (1 + 2 * β) ∧
      (4 / 3 : ℝ) < 2 * (1 + β) / (1 + 2 * β) ∧
      2 * (1 + β) / (1 + 2 * β) < 2 ∧
      (2 : ℝ) < 2 * (1 + β)) ∧
    Tendsto (fun β : ℝ => 2 * (1 + β) / (1 + 2 * β)) (𝓝 1) (𝓝 (4 / 3)) ∧
    (∀ β : ℝ, 0 < β → β < 1 →
      let s_b := 2 * (1 + β) / (1 + 2 * β)
      let x : ℕ → ℝ := fun k => (-1 : ℝ) ^ k
      ∀ k : ℕ, x (k + 2) = (1 - s_b) * (1 + β) * x (k + 1) - β * (1 - s_b) * x k) ∧
    (∀ β s : ℝ, 0 < β → β < 1 → 2 * (1 + β) / (1 + 2 * β) < s →
      ∃ r : ℝ, r < -1 ∧ nagCharPoly β s r = 0)

theorem hybrid_modular_lipschitz_budget {L : ℕ} (η : Fin L → ℝ) {η_tot : ℝ}
    (hnn : ∀ ℓ, 0 ≤ η ℓ) (hsum : ∑ ℓ : Fin L, η ℓ ≤ η_tot) :
    (∏ ℓ : Fin L, (1 + η ℓ)) ≤ Real.exp (∑ ℓ : Fin L, η ℓ) ∧
    (∏ ℓ : Fin L, (1 + η ℓ)) ≤ Real.exp η_tot ∧
    (∏ ℓ : Fin L, (1 + η ℓ)) - 1 ≤ Real.exp η_tot - 1

theorem lion_nag_hybrid_o11_witness :
    (∀ u : Fin 100 → ℝ, vecL2 (fun i => (1 / 10 : ℝ) * lionSign (u i)) = 1) ∧
    (∀ s : ℝ, |s| ≤ 1 → |((1 - (1 / 10 : ℝ) * (1 / 10)) * 20 - (1 / 10) * s)| < 20) ∧
    ((4 / 3 : ℝ) < 2 * (1 + 9 / 10) / (1 + 2 * (9 / 10)) ∧
     (2 * (1 + 9 / 10) / (1 + 2 * (9 / 10)) : ℝ) = 19 / 14 ∧
     (19 / 14 : ℝ) < 2 ∧ (2 : ℝ) < 2 * (1 + 9 / 10) ∧
     (∃ r : ℝ, r < -1 ∧ nagCharPoly (9 / 10) (3 / 2) r = 0)) ∧
    (let η : Fin 3 → ℝ := fun i => match i with | 0 => 1 / 2 | 1 => 1 / 4 | 2 => 1 / 4
     (∏ ℓ : Fin 3, (1 + η ℓ)) = 75 / 32 ∧ (75 / 32 : ℝ) ≤ Real.exp 1)

```

### `O12` — O12 (`O01 × O02 × O05 × O11` | Deepens `O-1`, `O-3`, `O-4`): — `Adafactor` Factored Preconditioner Exactness, Global Gradient Clipping Descent & Cosine Decay Envelope
*File*: `TheoryLab/NNSubRiemannian/O12AdafactorClipAndCosine.lean` (287 lines | 4 theorems, 0 lemmas, 6 defs)

```lean
theorem adafactor_marginals_rank1_and_mem :
    (∀ {m n : ℕ} (V : Fin m → Fin n → ℝ), 0 < matTotalSum V →
      (∀ i : Fin m, matRowSum (adafactorApprox V) i = matRowSum V i) ∧
      (∀ j : Fin n, matColSum (adafactorApprox V) j = matColSum V j) ∧
      matTotalSum (adafactorApprox V) = matTotalSum V ∧
      ((∀ i j, 0 ≤ V i j) → ∀ i j, 0 ≤ adafactorApprox V i j)) ∧
    (∀ {m n : ℕ}, 0 < m → 0 < n → ∀ (u : Fin m → ℝ) (v : Fin n → ℝ),
      (∀ i, 0 < u i) → (∀ j, 0 < v j) →
      ∀ i j, adafactorApprox (fun a b => u a * v b) i j = u i * v j) ∧
    (∀ m n : ℕ, 3 ≤ m → 3 ≤ n → m + n < m * n)

theorem gradClip_norm_inner_and_descent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : ℝ} (hB : 0 < B) (g : E) :
    ‖gradClip_o12 B g‖ = min ‖g‖ B ∧
    ‖gradClip_o12 B g‖ ≤ B ∧
    inner ℝ g (gradClip_o12 B g) = min ‖g‖ B * ‖g‖ ∧
    (g ≠ 0 → 0 < inner ℝ g (gradClip_o12 B g)) ∧
    (∀ (fx fnext η L : ℝ), 0 < L → 0 < η → η ≤ L⁻¹ →
      fnext ≤ fx - η * inner ℝ g (gradClip_o12 B g) + (L * η ^ 2 / 2) * ‖gradClip_o12 B g‖ ^ 2 →
      fnext ≤ fx - (η / 2) * (min ‖g‖ B * ‖g‖))

theorem cosineLR_endpoints_bounds_and_antitone {η_min η_max T : ℝ}
    (hT : 0 < T) (hη : η_min ≤ η_max) :
    cosineLR η_min η_max T 0 = η_max ∧
    cosineLR η_min η_max T (T / 2) = (η_max + η_min) / 2 ∧
    cosineLR η_min η_max T T = η_min ∧
    AntitoneOn (cosineLR η_min η_max T) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T,
      η_min ≤ cosineLR η_min η_max T t ∧ cosineLR η_min η_max T t ≤ η_max)

theorem adafactor_clip_cosine_o12_witness :
    ((let u : Fin 3 → ℝ := fun i => match i with | 0 => 1 | 1 => 2 | 2 => 3
      let v : Fin 3 → ℝ := fun j => match j with | 0 => 1 | 1 => 1 | 2 => 2
      (∀ i j, adafactorApprox (fun a b => u a * v b) i j = u i * v j) ∧
        3 + 3 < 3 * 3) ∧
     (let I2 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
      adafactorApprox I2 0 0 = 1 / 2 ∧ adafactorApprox I2 0 0 ≠ I2 0 0) ∧
     (100 * 100 = 50 * (100 + 100))) ∧
    (‖gradClip_o12 1 (1000 : ℝ)‖ = 1 ∧
      ∀ fx fnext : ℝ,
        fnext ≤ fx - (1 / 2) * inner ℝ (1000 : ℝ) (gradClip_o12 1 (1000 : ℝ)) +
          (2 * (1 / 2 : ℝ) ^ 2 / 2) * ‖gradClip_o12 1 (1000 : ℝ)‖ ^ 2 →
        fnext ≤ fx - 250) ∧
    (cosineLR (1 / 10) 1 100 50 = 11 / 20)

```

### `O13` — O13 (`O02 × O03 × O04 × O05 × O12` | Deepens `O-1`, `O-2`, `O-3`, `O-4`): — Shampoo Rank-1 Polar Collapse, Linear-Warmup Curvature Stability & Gradient Accumulation vs. Micro-Clipp
*File*: `TheoryLab/NNSubRiemannian/O13ShampooWarmupAndGradAccum.lean` (522 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem shampoo_rank1_polar_and_mem {m n : ℕ}
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hu : 0 < vecNormSq u) (hv : 0 < vecNormSq v) :
    let G := rankOneMat u v
    let Gsh := shampooRank1Step u v
    (G * Gᵀ = vecNormSq v • rankOneMat u u) ∧
    (Gᵀ * G = vecNormSq u • rankOneMat v v) ∧
    ((G * Gᵀ).mulVec u = (vecNormSq u * vecNormSq v) • u) ∧
    ((Gᵀ * G).mulVec v = (vecNormSq u * vecNormSq v) • v) ∧
    (Gsh = rankOneMat (fun i => u i / vecNorm u) (fun j => v j / vecNorm v)) ∧
    (∑ i : Fin m, ∑ j : Fin n, Gsh i j ^ 2 = 1) ∧
    (∀ x : Fin n → ℝ, vecNormSq (Gsh.mulVec x) ≤ vecNormSq x) ∧
    (∀ c : ℝ, 0 < c → shampooRank1Step (fun i => c * u i) v = Gsh) ∧
    (∀ m' n' : ℕ, 2 ≤ m' → 2 ≤ n' → m' ^ 2 + n' ^ 2 < (m' * n') ^ 2)

theorem linear_warmup_stability_law {η_max lam0 c : ℝ} {W : ℕ}
    (hη : 0 < η_max) (hlam : 0 < lam0) (hc : 0 < c) (hW : 1 ≤ W) :
    (2 / η_max < lam0 → 1 < |1 - η_max * lam0|) ∧
    ((∀ t : ℕ, ∃ r : ℝ, 1 < r ∧
        ∀ (lamSeq : ℕ → ℝ) (θ : ℕ → ℝ),
          (∀ k, 2 / η_max < lamSeq k) →
          (∀ k, lam0 ≤ lamSeq k) →
          (∀ k, θ (k + 1) = (1 - η_max * lamSeq k) * θ k) →
          r ^ t * |θ 0| ≤ |θ t|) ∨ 2 / η_max ≥ lam0) ∧
    ((∀ t : ℕ, t < W → warmupLR η_max W t * (lam0 / (1 + c * (t : ℝ))) ≤ 2) ↔
      (η_max * lam0 ≤ 2 * (W : ℝ) ∧ η_max * lam0 ≤ 2 * (1 + c * ((W : ℝ) - 1)))) ∧
    ((η_max * lam0 ≤ 2 * (W : ℝ) ∧ η_max * lam0 ≤ 2 * (1 + c * ((W : ℝ) - 1))) →
      ∀ (lamSeq : ℕ → ℝ) (θ : ℕ → ℝ),
        (∀ t, 0 ≤ lamSeq t ∧ lamSeq t ≤ lam0 / (1 + c * (t : ℝ))) →
        (∀ t, θ (t + 1) = (1 - warmupLR η_max W t * lamSeq t) * θ t) →
        ∀ t, |1 - warmupLR η_max W t * lamSeq t| ≤ 1 ∧ |θ (t + 1)| ≤ |θ t|)

theorem grad_accum_exact_vs_microclip {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (hK : 0 < K) (g : Fin K → E) {B : ℝ} (hB : 0 < B) :
    let mean : E := (K : ℝ)⁻¹ • ∑ k : Fin K, g k
    let macroClip : E := gradClip_o12 B mean
    let microClipMean : E := (K : ℝ)⁻¹ • ∑ k : Fin K, gradClip_o12 B (g k)
    (∑ k : Fin K, (K : ℝ)⁻¹ • g k = mean) ∧
    (‖macroClip‖ ≤ B) ∧
    (‖microClipMean‖ ≤ B) ∧
    ((∀ k : Fin K, ‖g k‖ ≤ B) → macroClip = mean ∧ microClipMean = mean)

theorem shampoo_warmup_accum_o13_witness :
    (let u : Fin 2 → ℝ := ![3, 4]
      let v : Fin 2 → ℝ := ![1, 0]
      let Gsh := shampooRank1Step u v
      Gsh ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ = 3 / 5 ∧
      Gsh ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ = 4 / 5 ∧
      Gsh ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ = 0 ∧
      ∑ i : Fin 2, ∑ j : Fin 2, Gsh i j ^ 2 = 1 ∧
      ((1024 * 1024) ^ 2 : ℕ) = 524288 * (1024 ^ 2 + 1024 ^ 2)) ∧
    (|1 - (1 / 2 : ℝ) * 10| = 4 ∧
      (∀ (lamSeq : ℕ → ℝ) (θ : ℕ → ℝ),
        (∀ t, 0 ≤ lamSeq t ∧ lamSeq t ≤ 10 / (1 + (1 / 2 : ℝ) * (t : ℝ))) →
        (∀ t, θ (t + 1) = (1 - warmupLR (1 / 2) 10 t * lamSeq t) * θ t) →
        ∀ t, |θ (t + 1)| ≤ |θ t|)) ∧
    (let g : Fin 2 → ℝ := ![10, -2]
      let mean : ℝ := (2 : ℝ)⁻¹ * ∑ k : Fin 2, g k
      let macroClip : ℝ := gradClip_o12 2 mean
      let microClipMean : ℝ := (2 : ℝ)⁻¹ * ∑ k : Fin 2, gradClip_o12 2 (g k)
      mean = 4 ∧ macroClip = 2 ∧ microClipMean = 0)

```

### `O14` — O14 (`O01 × O05 × O10 × O11 × D04 × D11` | Deepens `O-1`, `O-2`, `O-3`, `O-4`): — `Polyak–Ruppert` Optimal Variance (`σ² / (λ² T)`), `Adam` Scale Invariance & Armijo Line Search
*File*: `TheoryLab/NNSubRiemannian/O14PolyakAdamScaleAndArmijo.lean` (321 lines | 4 theorems, 0 lemmas, 3 defs)

```lean
theorem polyak_ruppert_variance_law {η lam σ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hσ : 0 < σ) (hstab : η * lam < 1) :
    let a := 1 - η * lam
    let vInf := sgdStatVar η lam σ
    (0 < a ∧ a < 1) ∧
    (vInf = η * σ ^ 2 / (lam * (2 - η * lam))) ∧
    (vInf * ((1 + a) / (1 - a)) = σ ^ 2 / lam ^ 2) ∧
    (∀ T : ℕ, 1 ≤ T → polyakVar T a vInf < σ ^ 2 / (lam ^ 2 * (T : ℝ))) ∧
    (∀ T : ℕ, 1 ≤ T → (2 - η * lam) / (η * lam) < (T : ℝ) → polyakVar T a vInf < vInf)

theorem adam_scale_invariance_and_damping {mHat vHat : ℝ} (hv : 0 < vHat) :
    (∀ c : ℝ, 0 < c → adamStep (c * mHat) (c ^ 2 * vHat) 0 = adamStep mHat vHat 0) ∧
    (|mHat| = Real.sqrt vHat → |adamStep mHat vHat 0| = 1) ∧
    (∀ {ε : ℝ}, 0 < ε → mHat ≠ 0 →
      (|adamStep mHat vHat ε| < |adamStep mHat vHat 0|) ∧
      (∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ →
        |adamStep (c₁ * mHat) (c₁ ^ 2 * vHat) ε| < |adamStep (c₂ * mHat) (c₂ ^ 2 * vHat) ε|) ∧
      (∀ c : ℝ, 0 < c → c * Real.sqrt vHat = ε →
        |adamStep (c * mHat) (c ^ 2 * vHat) ε| = |adamStep mHat vHat 0| / 2) ∧
      Tendsto (fun c : ℝ => |adamStep (c * mHat) (c ^ 2 * vHat) ε|)
        atTop (𝓝 |adamStep mHat vHat 0|))

theorem armijo_backtracking_termination {L gSq c₁ η₀ ρ fx : ℝ}
    (hL : 0 < L) (hg : 0 < gSq) (_hc1_0 : 0 < c₁) (hc1_1 : c₁ < 1)
    (hη₀ : 0 < η₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ η : ℝ, 0 < η → η ≤ 2 * (1 - c₁) / L →
      fx - η * gSq + (L * η ^ 2 / 2) * gSq ≤ fx - c₁ * η * gSq) ∧
    (∃ k : ℕ, η₀ * ρ ^ k ≤ 2 * (1 - c₁) / L) ∧
    (∀ k : ℕ, η₀ * ρ ^ k ≤ 2 * (1 - c₁) / L →
      fx - (η₀ * ρ ^ k) * gSq + (L * (η₀ * ρ ^ k) ^ 2 / 2) * gSq ≤
        fx - c₁ * (η₀ * ρ ^ k) * gSq)

theorem polyak_adam_armijo_o14_witness :
    (sgdStatVar 1 (1 / 10) 1 = 100 / 19 ∧
      polyakVar 1000 (1 - 1 * (1 / 10)) (sgdStatVar 1 (1 / 10) 1) < 1 / 10) ∧
    (adamStep 1 1 0 = 1 ∧ adamStep 1 1 1 = 1 / 2 ∧
      adamStep (100 * 1) (100 ^ 2 * 1) 1 = 100 / 101) ∧
    (∀ (fx gSq : ℝ), 0 < gSq →
      fx - (1 * (1 / 2 : ℝ) ^ 2) * gSq + (4 * (1 * (1 / 2 : ℝ) ^ 2) ^ 2 / 2) * gSq ≤
        fx - (1 / 2) * (1 * (1 / 2 : ℝ) ^ 2) * gSq)

```

### `O15` — O15 (`O02 × O03 × O05 × O11 × O12 × O14` | Deepens `O-1`, `O-2`, `O-3`, `O-5`): — `SignSGD` `ℓ_∞` Duality, `Heavy-Ball` Critical Damping & Decoupled Weight-Decay Absorbing Ball
*File*: `TheoryLab/NNSubRiemannian/O15SignSGDCritDampAndWDEnvelope.lean` (267 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem signsgd_linf_duality {n : ℕ} (g d : Fin n → ℝ) :
    ((∀ i, |d i| ≤ 1) → ∑ i : Fin n, g i * d i ≤ l1Norm_o15 g) ∧
    ((∀ i, |vecSign (g i)| ≤ 1) ∧ ∑ i : Fin n, g i * vecSign (g i) = l1Norm_o15 g) ∧
    (Real.sqrt (l2NormSq g) ≤ l1Norm_o15 g ∧ l1Norm_o15 g ≤ Real.sqrt (n : ℝ) * Real.sqrt (l2NormSq g))

theorem heavy_ball_critical_damping {η lam : ℝ} (hpos : 0 < η * lam) (hlt : η * lam < 1) :
    let rStar := 1 - Real.sqrt (η * lam)
    let βStar := rStar ^ 2
    (∀ r : ℝ, hbCharPoly_o15 η lam βStar r = (r - rStar) ^ 2) ∧
    ((1 - η * lam + βStar) ^ 2 - 4 * βStar = 0) ∧
    (0 < rStar ∧ rStar < 1 - η * lam ∧ 1 - η * lam < 1) ∧
    (∀ x : ℕ → ℝ, x 0 = 1 → x 1 = 1 →
      (∀ t : ℕ, x (t + 2) = (1 - η * lam + βStar) * x (t + 1) - βStar * x t) →
      ∀ t : ℕ, x t = rStar ^ t * (1 + (t : ℝ) * (1 - rStar) / rStar))

theorem decoupled_wd_absorbing_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w u : ℕ → E) {η lam B : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hstab : η * lam < 1) (hB : 0 ≤ B)
    (hu : ∀ t, ‖u t‖ ≤ B)
    (hstep : ∀ t, w (t + 1) = (1 - η * lam) • w t - η • u t) :
    (∀ t : ℕ, ‖w t‖ ≤ (1 - η * lam) ^ t * ‖w 0‖ + (B / lam) * (1 - (1 - η * lam) ^ t)) ∧
    (∀ t : ℕ, ‖w t‖ ≤ (1 - η * lam) ^ t * ‖w 0‖ + B / lam) ∧
    (‖w 0‖ ≤ B / lam → ∀ t : ℕ, ‖w t‖ ≤ B / lam)

theorem signsgd_hb_wd_o15_witness :
    (let g : Fin 2 → ℝ := ![3, -4];
      ∑ i : Fin 2, g i * vecSign (g i) = 7 ∧ Real.sqrt (l2NormSq g) = 5 ∧
      Real.sqrt (l2NormSq g) < l1Norm_o15 g) ∧
    (let rStar := 1 - Real.sqrt (1 / 4 : ℝ);
      rStar = 1 / 2 ∧ rStar ^ 2 = 1 / 4 ∧ rStar < 1 - (1 / 4 : ℝ) ∧
      ∀ x : ℕ → ℝ, x 0 = 1 → x 1 = 1 →
        (∀ t, x (t + 2) = (1 - (1 / 4 : ℝ) + rStar ^ 2) * x (t + 1) - rStar ^ 2 * x t) →
        x 2 = 3 / 4) ∧
    (∀ (w u : ℕ → ℝ), (∀ t, |u t| ≤ 1) →
      (∀ t, w (t + 1) = (1 - (1 / 4 : ℝ) * (1 / 2)) * w t - (1 / 4) * u t) →
      |w 0| ≤ 2 → ∀ t, |w t| ≤ 2)

```

### `O16` — O16 (`O01 × O06 × O10 × O11 × D09` | Deepens `O-2`, `O-3`, `O-4`, `O-5`): — `LAMB` Layerwise Trust Ratio, `EMA` Bias-Correction Exactness & `NAG` vs. `Heavy-Ball` Critical-Step Pha
*File*: `TheoryLab/NNSubRiemannian/O16LambEmaAndNagPhase.lean` (456 lines | 5 theorems, 0 lemmas, 5 defs)

```lean
theorem lamb_trust_ratio_scaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w u : E} {η : ℝ} (hη : 0 ≤ η) (hw : w ≠ 0) (hu : u ≠ 0) :
    0 < lambTrustRatio w u ∧
    ‖lambStep η w u‖ = η * ‖w‖ ∧
    ‖lambStep η w u‖ / ‖w‖ = η ∧
    (∀ c : ℝ, 0 < c → lambStep η w (c • u) = lambStep η w u) ∧
    (∀ M : ℝ, 0 < M →
      0 < lambCappedTrust M w u ∧
      lambCappedTrust M w u ≤ M ∧
      ‖lambCappedStep η M w u‖ = η * min ‖w‖ (M * ‖u‖) ∧
      ‖lambCappedStep η M w u‖ ≤ η * ‖w‖ ∧
      ‖lambCappedStep η M w u‖ ≤ η * M * ‖u‖ ∧
      ‖lambCappedStep η M w u‖ / ‖w‖ ≤ η ∧
      (‖lambCappedStep η M w u‖ / ‖w‖ = η ↔ η = 0 ∨ ‖w‖ ≤ M * ‖u‖))

theorem lamb_wd_orthogonal_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w u : E} {η lam : ℝ} (hη : 0 ≤ η) (hw : w ≠ 0) (hu : u ≠ 0) (horth : inner ℝ w u = 0) :
    ‖(1 - η * lam) • w - lambStep η w u‖ ^ 2 = ((1 - η * lam) ^ 2 + η ^ 2) * ‖w‖ ^ 2

theorem ema_bias_correction_and_variance {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ t : ℕ, ∀ g : ℝ, emaIter β 0 (fun _ => g) t = (1 - β ^ t) * g) ∧
    (∀ t : ℕ, 1 ≤ t → ∀ g : ℝ, emaIter β 0 (fun _ => g) t / (1 - β ^ t) = g) ∧
    (∀ t : ℕ, 1 ≤ t → emaVarFactorFinite β t / (1 - β ^ t) ^ 2 = emaBiasCorrVarFactor β t) ∧
    (∀ {S : Type*} [Fintype S] (p : S → ℝ) (ξ : ℕ → S → ℝ) {σsq : ℝ},
      (∀ k, ensVar p (ξ k) = σsq) →
      (∀ i j, i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) →
      ∀ t : ℕ, 1 ≤ t →
        ensVar p (fun ω => emaIter β 0 (fun k => ξ k ω) t / (1 - β ^ t)) =
          emaBiasCorrVarFactor β t * σsq) ∧
    (emaBiasCorrVarFactor β 1 = 1) ∧
    (∀ t : ℕ, 1 ≤ t →
      emaVarFactor β ≤ emaBiasCorrVarFactor β t ∧
      emaBiasCorrVarFactor β t ≤ 1 ∧
      (0 < β → emaVarFactor β < emaBiasCorrVarFactor β t) ∧
      (0 < β → 2 ≤ t → emaBiasCorrVarFactor β t < 1)) ∧
    (0 < β → ∀ t : ℕ, 1 ≤ t → emaBiasCorrVarFactor β (t + 1) < emaBiasCorrVarFactor β t) ∧
    Tendsto (fun t : ℕ => emaBiasCorrVarFactor β t) atTop (nhds (emaVarFactor β))

theorem nag_vs_heavyball_critical_step {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ z : ℝ, nagCharPoly β 1 z = z ^ 2) ∧
    (((1 - (1 : ℝ)) * (1 + β)) ^ 2 - 4 * (β * (1 - 1)) = 0) ∧
    (∀ z : ℂ, z ^ 2 - (((1 - (1 : ℝ)) * (1 + β) : ℝ) : ℂ) * z + ((β * (1 - 1) : ℝ) : ℂ) = 0 →
      z = 0) ∧
    (∀ x : ℕ → ℝ,
      (∀ t : ℕ, x (t + 2) = (1 - 1) * (1 + β) * x (t + 1) - β * (1 - 1) * x t) →
      ∀ t : ℕ, x (t + 2) = 0) ∧
    (β ^ 2 - 4 * β = β * (β - 4) ∧ β ^ 2 - 4 * β < 0) ∧
    (∀ μ : ℂ, hbCharPoly β 1 μ = 0 → μ.im ≠ 0 ∧ ‖μ‖ = Real.sqrt β) ∧
    (0 < Real.sqrt β ∧ Real.sqrt β < 1) ∧
    (∀ x : ℕ → ℝ, x 0 = 1 → x 1 = 0 →
      (∀ t : ℕ, x (t + 2) = (1 + β - 1) * x (t + 1) - β * x t) →
      x 2 = -β ∧ x 2 ≠ 0) ∧
    (∀ s : ℝ,
      ((1 - s) * (1 + β)) ^ 2 - 4 * (β * (1 - s)) = (1 - s) * ((1 - s) * (1 + β) ^ 2 - 4 * β) ∧
      (1 < s → 0 < ((1 - s) * (1 + β)) ^ 2 - 4 * (β * (1 - s))))

theorem lamb_ema_nag_o16_witness :
    (let w : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![3, 4]
     let u : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![6, -8]
     lambTrustRatio w u = 1 / 2 ∧
     ‖lambStep (1 / 10) w u‖ / ‖w‖ = 1 / 10 ∧
     lambStep (1 / 10) w ((7 : ℝ) • u) = lambStep (1 / 10) w u ∧
     ‖lambCappedStep (1 / 10) (1 / 4) w u‖ = 1 / 4 ∧
     ‖lambCappedStep (1 / 10) (1 / 4) w u‖ / ‖w‖ = 1 / 20) ∧
    (1 / (1 - (9 / 10 : ℝ) ^ 1) = 10 ∧
     emaBiasCorrVarFactor (9 / 10) 1 = 1 ∧
     1 / (1 - (9 / 10 : ℝ) ^ 10) = (10 : ℝ) ^ 10 / 6513215599 ∧
     emaBiasCorrVarFactor (9 / 10) 10 =
       ((10 : ℝ) ^ 10 + 9 ^ 10) / (19 * ((10 : ℝ) ^ 10 - 9 ^ 10)) ∧
     (1 / 19 : ℝ) < emaBiasCorrVarFactor (9 / 10) 10 ∧
     emaBiasCorrVarFactor (9 / 10) 10 < 1) ∧
    ((9 / 10 : ℝ) ^ 2 - 4 * (9 / 10) = -279 / 100 ∧
     (∀ μ : ℂ, hbCharPoly (9 / 10) 1 μ = 0 → μ.im ≠ 0 ∧ ‖μ‖ = Real.sqrt (9 / 10)) ∧
     (∀ x : ℕ → ℝ, x 0 = 1 → x 1 = 0 →
       (∀ t : ℕ, x (t + 2) = (1 + (9 / 10) - 1) * x (t + 1) - (9 / 10) * x t) →
       x 2 = -(9 / 10)) ∧
     (∀ x : ℕ → ℝ,
       (∀ t : ℕ, x (t + 2) = (1 - 1) * (1 + (9 / 10)) * x (t + 1) - (9 / 10) * (1 - 1) * x t) →
       x 2 = 0))

```

### `O17` — O17 (`O01 × O03 × O08 × O10 × O14 × O15 × O16` | Deepens `O-1`, `O-2`, `O-3`, `O-4`): — Hilbert-Space `L`-Smooth Descent & `O(1/T)` Stationarity, `Polyak` Step Size Contraction & `
*File*: `TheoryLab/NNSubRiemannian/O17SmoothPolyakAndAdamEnv.lean` (322 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem hilbert_lsmooth_descent_and_stationarity {L : ℝ} (hL : 0 < L) :
    (∀ η : ℝ, η * (1 - L * η / 2) ≤ 1 / (2 * L) ∧
      (η * (1 - L * η / 2) = 1 / (2 * L) ↔ η = 1 / L) ∧
      (0 < η * (1 - L * η / 2) ↔ 0 < η ∧ η < 2 / L)) ∧
    ((2 / L) * (1 - L * (2 / L) / 2) = 0) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (x g : E) (η : ℝ),
      f (x - η • g) ≤ f x - η * ‖g‖ ^ 2 + (L / 2) * ‖η • g‖ ^ 2 →
      f (x - η • g) ≤ f x - η * (1 - L * η / 2) * ‖g‖ ^ 2) ∧
    (∀ (fVal gNormSq : ℕ → ℝ) (fStar η : ℝ) (T : ℕ),
      1 ≤ T → 0 < η → η < 2 / L →
      (∀ t : ℕ, fStar ≤ fVal t) →
      (∀ t : ℕ, fVal (t + 1) ≤ fVal t - η * (1 - L * η / 2) * gNormSq t) →
      (∑ t ∈ Finset.range T, gNormSq t ≤ 2 * (fVal 0 - fStar) / (η * (2 - L * η))) ∧
      (∃ t ∈ Finset.range T,
        gNormSq t ≤ 2 * (fVal 0 - fStar) / ((T : ℝ) * η * (2 - L * η))))

theorem hilbert_polyak_step_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ (x xStar g : E) (fx fStar : ℝ),
      g ≠ 0 → fStar ≤ fx → fx - fStar ≤ inner ℝ g (x - xStar) →
      let η := (fx - fStar) / ‖g‖ ^ 2
      ‖(x - η • g) - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - (fx - fStar) ^ 2 / ‖g‖ ^ 2) ∧
    (∀ (x : ℕ → E) (xStar : E) {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 →
      (∀ t : ℕ, ‖x (t + 1) - xStar‖ ^ 2 ≤ (1 - ρ) * ‖x t - xStar‖ ^ 2) →
      ∀ T : ℕ, ‖x T - xStar‖ ^ 2 ≤ (1 - ρ) ^ T * ‖x 0 - xStar‖ ^ 2)

theorem adam_ema_linf_envelope (g : ℕ → ℝ) {G β₁ β₂ ε : ℝ}
    (hG : 0 ≤ G) (hg : ∀ k, |g k| ≤ G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t) :
    let m := emaIter β₁ 0 g t
    let v := emaIter β₂ 0 (fun k => (g k) ^ 2) t
    let mHat := m / (1 - β₁ ^ t)
    let vHat := v / (1 - β₂ ^ t)
    |m| ≤ (1 - β₁ ^ t) * G ∧
    |mHat| ≤ G ∧
    0 ≤ v ∧ v ≤ (1 - β₂ ^ t) * G ^ 2 ∧
    0 ≤ vHat ∧ vHat ≤ G ^ 2 ∧
    |mHat| / (Real.sqrt vHat + ε) ≤ G / ε

theorem smooth_polyak_adam_o17_witness :
    ((1 / 4 : ℝ) * (1 - 4 * (1 / 4) / 2) = 1 / 8 ∧
     (1 / 2 : ℝ) * (1 - 4 * (1 / 2) / 2) = 0 ∧
     ∀ (fVal gNormSq : ℕ → ℝ) (fStar : ℝ),
       (∀ t, fStar ≤ fVal t) →
       (∀ t, fVal (t + 1) ≤ fVal t - (1 / 4) * (1 - 4 * (1 / 4) / 2) * gNormSq t) →
       ∃ t ∈ Finset.range 10, gNormSq t ≤ (4 / 5) * (fVal 0 - fStar)) ∧
    (let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 4]
     let g₀ : EuclideanSpace ℝ (Fin 2) := (4 : ℝ) • x₀
     let f₀ : ℝ := 2 * ‖x₀‖ ^ 2
     let η₀ : ℝ := f₀ / ‖g₀‖ ^ 2
     f₀ = 50 ∧ η₀ = 1 / 8 ∧
     ‖x₀ - η₀ • g₀‖ ^ 2 = 25 / 4 ∧
     ‖x₀ - η₀ • g₀‖ ^ 2 ≤ ‖x₀‖ ^ 2 - f₀ ^ 2 / ‖g₀‖ ^ 2) ∧
    (∀ g : ℕ → ℝ, (∀ k, |g k| ≤ 5) →
      let mHat := emaIter (9 / 10) 0 g 10 / (1 - (9 / 10 : ℝ) ^ 10)
      let vHat := emaIter (99 / 100) 0 (fun k => (g k) ^ 2) 10 / (1 - (99 / 100 : ℝ) ^ 10)
      vHat ≤ 25 ∧ |mHat| / (Real.sqrt vHat + 1 / 2) ≤ 10)

```

### `O18` — O18 (`O01 × O04 × O05 × O12 × O15 × O16 × O17` | Deepens `O-1`, `O-2`, `O-3`, `O-5`): — Hilbert `Gradient Clipping` Projection Optimality, `AdaGrad` Telescoping Bound & `Newton–Sch
*File*: `TheoryLab/NNSubRiemannian/O18ClipAdaGradAndNS3.lean` (258 lines | 4 theorems, 0 lemmas, 3 defs)

```lean
theorem hilbert_grad_clip_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} (hC : 0 < C) (g : E) :
    (‖gradClip C g‖ ≤ C ∧ (‖gradClip C g‖ = C ↔ C ≤ ‖g‖)) ∧
    (∀ v : E, ‖v‖ ≤ C → inner ℝ (g - gradClip C g) (v - gradClip C g) ≤ 0) ∧
    (∀ v : E, ‖v‖ ≤ C → ‖g - gradClip C g‖ ≤ ‖g - v‖ ∧
      (C < ‖g‖ → v ≠ gradClip C g → ‖g - gradClip C g‖ < ‖g - v‖)) ∧
    (inner ℝ g (gradClip C g) = min ‖g‖ C * ‖g‖)

theorem adagrad_telescoping_bound (g : ℕ → ℝ) {ε : ℝ}
    (hg : ∀ k, 0 ≤ g k) (hε : 0 < ε) :
    (∀ t : ℕ, g t / Real.sqrt (ε + cumEnergy g (t + 1)) ≤
      2 * (Real.sqrt (ε + cumEnergy g (t + 1)) - Real.sqrt (ε + cumEnergy g t))) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, g t / Real.sqrt (ε + cumEnergy g (t + 1)) ≤
      2 * (Real.sqrt (ε + cumEnergy g T) - Real.sqrt ε)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, g t / Real.sqrt (ε + cumEnergy g (t + 1)) ≤
      2 * Real.sqrt (cumEnergy g T))

theorem newton_schulz_ns3_quadratic :
    (∀ x : ℝ, 1 - ns3Step x = (1 - x) ^ 2 * (2 + x) / 2) ∧
    (ns3Step 1 = 1) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      x ≤ ns3Step x ∧ ns3Step x ≤ 1 ∧
      0 ≤ 1 - ns3Step x ∧ 1 - ns3Step x ≤ (3 / 2) * (1 - x) ^ 2)

theorem clip_adagrad_ns3_o18_witness :
    (let g : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 8]
     let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 5]
     gradClip 5 g = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 4] ∧
     ‖g - gradClip 5 g‖ < ‖g - v‖) ∧
    (∑ t ∈ Finset.range 4, (1 : ℝ) / Real.sqrt (1 + cumEnergy (fun _ => (1 : ℝ)) (t + 1)) ≤
       2 * (Real.sqrt 5 - 1) ∧
     ∑ t ∈ Finset.range 4, (1 : ℝ) / Real.sqrt (1 + cumEnergy (fun _ => (1 : ℝ)) (t + 1)) ≤ 4) ∧
    (ns3Step (1 / 2) = 11 / 16 ∧
     1 - ns3Step (1 / 2) = 5 / 16 ∧
     1 - ns3Step (1 / 2) ≤ (3 / 2) * (1 - (1 / 2 : ℝ)) ^ 2)

```

### `O19` — O19 (`O01 × O04 × O15 × O16 × O17 × O18 × D16` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Hilbert Firm Non-Expansive Projected Subgradient `O(1/√T)` Regret, `NS-3` Multi-Step 
*File*: `TheoryLab/NNSubRiemannian/O19ProjSubgradNS3IterAndCond.lean` (372 lines | 5 theorems, 0 lemmas, 3 defs)

```lean
theorem hilbert_grad_clip_firm_nonexp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} (hC : 0 < C) (x y : E) :
    ‖gradClip C x - gradClip C y‖ ^ 2 +
        ‖(x - gradClip C x) - (y - gradClip C y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 ∧
    ‖gradClip C x - gradClip C y‖ ≤ ‖x - y‖

theorem hilbert_proj_subgrad_regret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} (hC : 0 < C) (x g : ℕ → E) (xStar : E) (hxStar : ‖xStar‖ ≤ C) :
    (∀ {η : ℝ}, 0 < η → ∀ T : ℕ,
      (∀ t < T, x (t + 1) = gradClip C (x t - η • g t)) →
      ∑ t ∈ Finset.range T, inner ℝ (g t) (x t - xStar) ≤
        ‖x 0 - xStar‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2) ∧
    (∀ {D G : ℝ} {T : ℕ}, 0 < D → 0 < G → 1 ≤ T →
      let η := D / (G * Real.sqrt T)
      ‖x 0 - xStar‖ ≤ D →
      (∀ t < T, ‖g t‖ ≤ G) →
      (∀ t < T, x (t + 1) = gradClip C (x t - η • g t)) →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, inner ℝ (g t) (x t - xStar) ≤
        D * G / Real.sqrt T)

theorem ns3_multistep_quadratic_rate :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ T : ℕ,
      x ≤ ns3Iter x T ∧ ns3Iter x T ≤ 1 ∧
      0 ≤ 1 - ns3Iter x T ∧
      1 - ns3Iter x T ≤ (2 / 3) * ((3 / 2) * (1 - x)) ^ (2 ^ T)) ∧
    (∀ x : ℝ, 1 / 3 < x → x ≤ 1 →
      0 ≤ (3 / 2) * (1 - x) ∧ (3 / 2) * (1 - x) < 1)

theorem gd_vs_hb_cond_separation {κ : ℝ} (hκ : 1 < κ) :
    (0 < hbCondRate κ ∧ hbCondRate κ < gdCondRate κ ∧ gdCondRate κ < 1) ∧
    ((1 - hbCondRate κ) / (1 - gdCondRate κ) = (κ + 1) / (Real.sqrt κ + 1) ∧
      Real.sqrt κ / 2 < (κ + 1) / (Real.sqrt κ + 1)) ∧
    (∀ T : ℕ,
      hbCondRate κ ^ T ≤ Real.exp (-2 * (T : ℝ) / (Real.sqrt κ + 1)) ∧
      gdCondRate κ ^ T ≤ Real.exp (-2 * (T : ℝ) / (κ + 1)))

theorem psgd_ns3_cond_o19_witness :
    (let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 8]
     let y : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 10]
     ‖gradClip 5 x - gradClip 5 y‖ ^ 2 = 10 ∧
     ‖(x - gradClip 5 x) - (y - gradClip 5 y)‖ ^ 2 = 10 ∧
     ‖x - y‖ ^ 2 = 40 ∧
     ‖gradClip 5 x - gradClip 5 y‖ ^ 2 + ‖(x - gradClip 5 x) - (y - gradClip 5 y)‖ ^ 2 ≤
       ‖x - y‖ ^ 2) ∧
    (ns3Iter (1 / 2) 1 = 11 / 16 ∧
     1 - ns3Iter (1 / 2) 3 ≤ 2187 / 32768 ∧
     (2187 / 32768 : ℝ) < 1 / 14) ∧
    (hbCondRate 100 = 9 / 11 ∧ gdCondRate 100 = 99 / 101 ∧
     (1 - hbCondRate 100) / (1 - gdCondRate 100) = 101 / 11 ∧
     (9 : ℝ) < (1 - hbCondRate 100) / (1 - gdCondRate 100))

```

### `O20` — O20 (`O01 × O02 × O15 × O17 × O18 × O19 × D15 × D16` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Hilbert Co-Coercive `(μ, L)`-GD Contraction (Grounding `O19.gdCondRate`), Proje
*File*: `TheoryLab/NNSubRiemannian/O20CoCoerciveFWAndKLProx.lean` (412 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem hilbert_sc_smooth_gd_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (g : E → E) (xStar : E) (hgStar : g xStar = 0)
    (hcoco : ∀ x : E,
      (μ * L / (μ + L)) * ‖x - xStar‖ ^ 2 + (1 / (μ + L)) * ‖g x - g xStar‖ ^ 2 ≤
        inner ℝ (g x - g xStar) (x - xStar)) :
    (∀ (η : ℝ) (x : E), 0 < η → η ≤ 2 / (L + μ) →
      ‖(x - η • g x) - xStar‖ ^ 2 ≤ (1 - 2 * η * μ * L / (μ + L)) * ‖x - xStar‖ ^ 2) ∧
    (∀ x : E,
      let ηStar := 2 / (L + μ)
      ‖(x - ηStar • g x) - xStar‖ ≤ gdCondRate (L / μ) * ‖x - xStar‖) ∧
    (∀ (x : ℕ → E) (T : ℕ),
      (∀ t < T, x (t + 1) = x t - (2 / (L + μ)) • g (x t)) →
      ‖x T - xStar‖ ≤ gdCondRate (L / μ) ^ T * ‖x 0 - xStar‖)

theorem hilbert_frank_wolfe_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (x s : ℕ → E) (xStar : E) {L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (T : ℕ)
    (hsmooth : ∀ u v : E, f v ≤ f u + inner ℝ (g u) (v - u) + (L / 2) * ‖v - u‖ ^ 2)
    (hconv : ∀ u : E, f u + inner ℝ (g u) (xStar - u) ≤ f xStar)
    (hstep : ∀ t < T,
      let γ := (2 : ℝ) / ((t : ℝ) + 2)
      x (t + 1) = (1 - γ) • x t + γ • s t)
    (hdiam : ∀ t < T, ‖s t - x t‖ ≤ D)
    (hlmo : ∀ t < T, inner ℝ (g (x t)) (s t - x t) ≤ inner ℝ (g (x t)) (xStar - x t)) :
    (∀ t : ℕ, 1 ≤ t → t ≤ T →
      f (x t) - f xStar ≤ 2 * L * D ^ 2 / ((t : ℝ) + 2)) ∧
    (1 ≤ T → f (x T) - f xStar ≤ 2 * L * D ^ 2 / ((T : ℝ) + 2))

theorem kl_prox_exact_softmax {K : ℕ} (hK : 1 ≤ K) (q g : Fin K → ℝ) (η : ℝ)
    (hq : ∀ i, 0 < q i) (hsq : ∑ i : Fin K, q i = 1) :
    let pStar := klProxDist q g η
    (0 < klProxZ q g η ∧ (∀ i, 0 < pStar i) ∧ ∑ i : Fin K, pStar i = 1) ∧
    (∀ p : Fin K → ℝ, (∀ i, 0 < p i) → ∑ i : Fin K, p i = 1 →
      ((η * ∑ i : Fin K, p i * g i + klDiv p q) -
        (η * ∑ i : Fin K, pStar i * g i + klDiv pStar q) = klDiv p pStar) ∧
      0 ≤ klDiv p pStar ∧
      (klDiv p pStar = 0 ↔ p = pStar))

theorem coco_fw_klprox_o20_witness :
    (gdCondRate 3 = 1 / 2 ∧
     let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun v => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, 3 * v 1]
     let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
     let x₁ : EuclideanSpace ℝ (Fin 2) := x₀ - ((2 : ℝ) / (3 + 1)) • g x₀
     ‖x₁‖ ≤ gdCondRate (3 / 1) * ‖x₀‖ ∧
     ‖x₁‖ ^ 2 = (1 / 4 : ℝ) * ‖x₀‖ ^ 2) ∧
    (2 * (2 : ℝ) * 1 ^ 2 / ((8 : ℝ) + 2) = 2 / 5 ∧
     let f : ℝ → ℝ := fun u => u ^ 2
     let g : ℝ → ℝ := fun u => 2 * u
     let x : ℕ → ℝ := fun t => if t = 0 then 1 else -1 / 2
     let s : ℕ → ℝ := fun _ => -1 / 2
     f (x 1) = 1 / 4 ∧ f (x 1) - f 0 ≤ 2 * 2 * (3 / 2 : ℝ) ^ 2 / ((1 : ℝ) + 2) ∧
     ‖s 0 - x 0‖ ≤ 3 / 2 ∧ inner ℝ (g (x 0)) (s 0 - x 0) ≤ inner ℝ (g (x 0)) (0 - x 0)) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let g : Fin 2 → ℝ := ![0, 1]
     klProxZ q g (Real.log 2) = 3 / 4 ∧
     klProxDist q g (Real.log 2) 0 = 2 / 3 ∧
     klProxDist q g (Real.log 2) 1 = 1 / 3)

```

### `O21` — O21 (`O01 × O02 × O04 × O15 × O17 × O18 × O19 × O20 × A20` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Hilbert `Proximal-Point` Firm Non-Expansiveness & Unconditional Contracti
*File*: `TheoryLab/NNSubRiemannian/O21ProxComplexityAndRoPEGauge.lean` (233 lines | 4 theorems, 0 lemmas, 1 defs)

```lean
theorem hilbert_proximal_firm_nonexp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E → E) {η : ℝ} (hη : 0 < η) {u v x y : E}
    (hu : u + η • T u = x) (hv : v + η • T v = y) :
    (0 ≤ inner ℝ (T u - T v) (u - v) →
      ‖u - v‖ ^ 2 + ‖(x - u) - (y - v)‖ ^ 2 ≤ ‖x - y‖ ^ 2 ∧
      ‖u - v‖ ≤ ‖x - y‖) ∧
    (∀ {μ : ℝ}, 0 < μ → μ * ‖u - v‖ ^ 2 ≤ inner ℝ (T u - T v) (u - v) →
      ‖u - v‖ ≤ (1 / (1 + η * μ)) * ‖x - y‖)

theorem iter_complexity_sqrt_kappa_law {κ ε : ℝ} (hκ : 1 < κ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ T : ℕ, ((κ + 1) / 2) * Real.log (1 / ε) ≤ (T : ℝ) → gdCondRate κ ^ T ≤ ε) ∧
    (∀ T : ℕ, ((Real.sqrt κ + 1) / 2) * Real.log (1 / ε) ≤ (T : ℝ) → hbCondRate κ ^ T ≤ ε) ∧
    ((((κ + 1) / 2) * Real.log (1 / ε)) / (((Real.sqrt κ + 1) / 2) * Real.log (1 / ε)) =
        (κ + 1) / (Real.sqrt κ + 1) ∧
      Real.sqrt κ / 2 < (κ + 1) / (Real.sqrt κ + 1))

theorem rope_gd_equivariance {F : ℕ} (ω : Fin F → ℝ) (p η : ℝ) (q g : Fin F → ℝ × ℝ) :
    ropeApply ω p (ropeGDStep η q g) = ropeGDStep η (ropeApply ω p q) (ropeApply ω p g) ∧
    ropeSqNorm (ropeApply ω p g) = ropeSqNorm g ∧
    ropeSqNorm (ropeApply ω p (ropeGDStep η q g)) = ropeSqNorm (ropeGDStep η q g)

theorem prox_complexity_rope_o21_witness :
    (let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 6]
     let u : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 2]
     ‖u‖ ≤ (1 / (1 + (1 : ℝ) * 2)) * ‖x‖ ∧ ‖u‖ ^ 2 = (1 / 9 : ℝ) * ‖x‖ ^ 2) ∧
    (((100 + 1 : ℝ) / 2) * Real.log (1 / Real.exp (-2)) = 101 ∧
     ((Real.sqrt 100 + 1) / 2) * Real.log (1 / Real.exp (-2)) = 11 ∧
     gdCondRate 100 ^ 101 ≤ Real.exp (-2) ∧
     hbCondRate 100 ^ 11 ≤ Real.exp (-2)) ∧
    (let ω : Fin 2 → ℝ := ![1, 2]
     let q : Fin 2 → ℝ × ℝ := ![(1, 2), (3, 4)]
     let g : Fin 2 → ℝ × ℝ := ![(2, -1), (0, 5)]
     ropeApply ω 3 (ropeGDStep (1 / 4) q g) =
       ropeGDStep (1 / 4) (ropeApply ω 3 q) (ropeApply ω 3 g) ∧
     ropeSqNorm (ropeApply ω 3 g) = 30)

```

### `O22` — O22 (`O01 × O02 × O15 × O17 × O18 × O19 × O20 × O21 × A21` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Hilbert `Mann–Krasnoselskii` Over-Relaxed (`λ ∈ (0, 2)`) Fejér Monotonici
*File*: `TheoryLab/NNSubRiemannian/O22MannOverRelaxAndKLSoup.lean` (257 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem hilbert_mann_fejer_monotone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E → E) (x : ℕ → E) (xStar : E) {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) (T : ℕ)
    (hfirm : ∀ u : E, ‖P u - xStar‖ ^ 2 + ‖u - P u‖ ^ 2 ≤ ‖u - xStar‖ ^ 2)
    (hstep : ∀ t < T, x (t + 1) = (1 - lam) • x t + lam • P (x t)) :
    (∀ t < T, ‖x (t + 1) - xStar‖ ^ 2 ≤
      ‖x t - xStar‖ ^ 2 - ((2 - lam) / lam) * ‖x (t + 1) - x t‖ ^ 2) ∧
    (∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (lam / (2 - lam)) * ‖x 0 - xStar‖ ^ 2) ∧
    (1 ≤ T → ∃ t < T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (lam / ((2 - lam) * (T : ℝ))) * ‖x 0 - xStar‖ ^ 2)

theorem gradclip_overrelaxed_fejer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C lam : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam2 : lam < 2)
    (x : ℕ → E) (xStar : E) (hxStar : ‖xStar‖ ≤ C) (T : ℕ)
    (hstep : ∀ t < T, x (t + 1) = (1 - lam) • x t + lam • gradClip C (x t)) :
    (∀ t < T, ‖x (t + 1) - xStar‖ ^ 2 ≤
      ‖x t - xStar‖ ^ 2 - ((2 - lam) / lam) * ‖x (t + 1) - x t‖ ^ 2) ∧
    (∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (lam / (2 - lam)) * ‖x 0 - xStar‖ ^ 2) ∧
    (1 ≤ T → ∃ t < T, ‖x (t + 1) - x t‖ ^ 2 ≤
      (lam / ((2 - lam) * (T : ℝ))) * ‖x 0 - xStar‖ ^ 2)

theorem lora_soup_optimal_kl_merge {M m r n : ℕ} (hM : 1 ≤ M)
    (q ℓ : Fin M → ℝ) (η : ℝ) (hq : ∀ s, 0 < q s) (hsq : ∑ s : Fin M, q s = 1)
    (B : Fin M → Fin m → Fin r → ℝ) (A : Fin M → Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    let wStar := klProxDist q ℓ η
    (∀ w : Fin M → ℝ, (∀ s, 0 < w s) → ∑ s : Fin M, w s = 1 →
      ((η * ∑ s : Fin M, w s * ℓ s + klDiv w q) -
        (η * ∑ s : Fin M, wStar s * ℓ s + klDiv wStar q) = klDiv w wStar) ∧
      0 ≤ klDiv w wStar ∧ (klDiv w wStar = 0 ↔ w = wStar)) ∧
    (∑ s : Fin M, wStar s * ∑ i : Fin m, loraAct (B s) (A s) x i ^ 2 =
      (∑ i : Fin m, loraSoupAct wStar B A x i ^ 2) +
        ∑ s : Fin M, wStar s * ∑ i : Fin m,
          (loraAct (B s) (A s) x i - loraSoupAct wStar B A x i) ^ 2) ∧
    (∑ i : Fin m, loraSoupAct wStar B A x i ^ 2 ≤
      (∑ s : Fin M, wStar s *
          (∑ i : Fin m, ∑ k : Fin r, B s i k ^ 2) *
          (∑ k : Fin r, ∑ j : Fin n, A s k j ^ 2)) *
        (∑ j : Fin n, x j ^ 2))

theorem mann_mirrormerge_o22_witness :
    (let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 8]
     let x₁ : EuclideanSpace ℝ (Fin 2) := (1 - (3 / 2 : ℝ)) • x₀ + (3 / 2 : ℝ) • gradClip 5 x₀
     ‖x₁‖ ^ 2 = 25 / 4 ∧ ‖x₀‖ ^ 2 = 100 ∧ ‖x₁ - x₀‖ ^ 2 = 225 / 4 ∧
     ‖x₁‖ ^ 2 ≤ ‖x₀‖ ^ 2 - ((2 - (3 / 2 : ℝ)) / (3 / 2 : ℝ)) * ‖x₁ - x₀‖ ^ 2) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ℓ : Fin 2 → ℝ := ![0, 1]
     klProxDist q ℓ (Real.log 2) 0 = 2 / 3 ∧
     klProxDist q ℓ (Real.log 2) 1 = 1 / 3) ∧
    ((3 / 2 : ℝ) / ((2 - 3 / 2) * 12) = 1 / 4)

```

### `O23` — O23 (`O01 × O02 × O15 × O17 × O18 × O19 × O20 × O21 × O22 × A22 × M22` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — Temperature-Scaled `Boltzmann–KL` Mirror Step, `gradClip ∘ ce
*File*: `TheoryLab/NNSubRiemannian/O23BoltzmannMirrorClipCenterAndLSEStab.lean` (270 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem boltzmann_kl_prox_and_shift_invariance {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    let q : Fin K → ℝ := fun _ => 1 / (K : ℝ)
    let bz : Fin K → ℝ := fun i => β * z i
    klProxDist q (fun i => -z i) β = smaxVec bz ∧
    (∀ c : ℝ, klProxDist q (fun i => -(z i + c)) β = klProxDist q (fun i => -z i) β) ∧
    (∀ p : Fin K → ℝ, (∀ i, 0 < p i) → ∑ i : Fin K, p i = 1 →
      lseVec bz - (β * ∑ i : Fin K, p i * z i + finEnt p) = klDiv p (smaxVec bz) ∧
      β * ∑ i : Fin K, p i * z i + finEnt p ≤ lseVec bz ∧
      (β * ∑ i : Fin K, p i * z i + finEnt p = lseVec bz ↔ p = smaxVec bz))

theorem nonexp_comp_and_clip_center_contraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ (f g : E → E),
      (∀ x y : E, ‖f x - f y‖ ≤ ‖x - y‖) →
      (∀ x y : E, ‖g x - g y‖ ≤ ‖x - y‖) →
      ∀ x y : E, ‖f (g x) - f (g y)‖ ≤ ‖x - y‖) ∧
    (∀ {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 0 < C),
      (∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradClip C (centerVec x) - gradClip C (centerVec y)‖ ≤ ‖x - y‖) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖gradClip C (centerVec x)‖ ≤ C) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), vecMean (gradClip C (centerVec x)) = 0) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        gradClip C (centerVec (x + c • onesVec d)) = gradClip C (centerVec x)) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ C → vecMean x = 0 →
        gradClip C (centerVec x) = x))

theorem klprox_logz_linf_stability {K : ℕ} (hK : 1 ≤ K) (q g g' : Fin K → ℝ) (η δ : ℝ)
    (hq : ∀ i, 0 < q i) (hη : 0 < η) (hdiff : ∀ i, |g i - g' i| ≤ δ) :
    0 < klProxZ q g η ∧ 0 < klProxZ q g' η ∧
    |Real.log (klProxZ q g η) - Real.log (klProxZ q g' η)| ≤ η * δ

theorem boltzmann_clip_lse_o23_witness :
    (let q : Fin 4 → ℝ := fun _ => 1 / 4
     let z : Fin 4 → ℝ := ![1, 2, 3, 5]
     klProxDist q (fun i => -z i) 10 = smaxVec (fun i => 10 * z i) ∧
     klProxDist q (fun i => -(z i + 10)) 10 = klProxDist q (fun i => -z i) 10) ∧
    (let e := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 3) := e ![1, 4, 7]
     let y : EuclideanSpace ℝ (Fin 3) := e ![2, 5, 8]
     let v : EuclideanSpace ℝ (Fin 3) := e ![-3, 0, 3]
     ‖gradClip 5 (centerVec x) - gradClip 5 (centerVec y)‖ = 0 ∧
     ‖gradClip 5 (centerVec x) - gradClip 5 (centerVec y)‖ ≤ ‖x - y‖ ∧
     gradClip 5 (centerVec v) = v) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let g : Fin 2 → ℝ := ![0, 0]
     let g' : Fin 2 → ℝ := ![2, 2]
     |Real.log (klProxZ q g (1 / 2)) - Real.log (klProxZ q g' (1 / 2))| = 1 ∧
     |Real.log (klProxZ q g (1 / 2)) - Real.log (klProxZ q g' (1 / 2))| ≤ 1)

```

### `O24` — O24 (`O02 × O04 × O15 × O20 × O23 × A23 × D21 × M23` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — `PPO` Clipped Surrogate Trust Region (`Schulman 2017`), `Muon` Spectral-to-Nucl
*File*: `TheoryLab/NNSubRiemannian/O24PPOMuonNuclearAndHedge.lean` (584 lines | 4 theorems, 0 lemmas, 1 defs)

```lean
theorem ppo_clipped_surrogate_trust_region {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) :
    (∀ A : ℝ, ppoClip 1 ε A = A) ∧
    (∀ r A : ℝ, ppoClip r ε A ≤ r * A) ∧
    (∀ r A : ℝ, 1 - ε ≤ r → r ≤ 1 + ε → ppoClip r ε A = r * A) ∧
    (∀ r A : ℝ, 0 ≤ A → ppoClip r ε A ≤ (1 + ε) * A ∧ (1 + ε ≤ r → ppoClip r ε A = (1 + ε) * A)) ∧
    (∀ r A : ℝ, A ≤ 0 → ppoClip r ε A ≤ (1 - ε) * A ∧ (r ≤ 1 - ε → ppoClip r ε A = (1 - ε) * A)) ∧
    (∀ r₁ r₂ A : ℝ, |ppoClip r₁ ε A - ppoClip r₂ ε A| ≤ |A| * |r₁ - r₂|)

theorem muon_polar_nuclear_duality {r : Type*} [Fintype r] [DecidableEq r]
    {G U P : Matrix r r ℝ} (hpol : IsPolarDecomp G U P) :
    (∀ X : Matrix r r ℝ, SpecLe X 1 → (Gᵀ * X).trace ≤ P.trace) ∧
    (Gᵀ * U).trace = P.trace

theorem hedge_optimal_sqrt_regret {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) {G : ℝ} (hG : 0 < G) :
    (∀ (η : ℝ), 0 < η → ∀ (ℓ : ℕ → Fin K → ℝ) (p : ℕ → Fin K → ℝ) (u : Fin K → ℝ),
      p 0 = (fun _ => 1 / (K : ℝ)) →
      (∀ i, 0 < u i) → ∑ i : Fin K, u i = 1 →
      (∀ t < T, p (t + 1) = klProxDist (p t) (ℓ t) η) →
      (∀ t < T, ∀ i : Fin K, 0 ≤ ℓ t i ∧ ℓ t i ≤ G) →
      ∑ t ∈ Finset.range T, ∑ i : Fin K, (p t i - u i) * ℓ t i ≤
        Real.log (K : ℝ) / η + (η / 8) * (T : ℝ) * G ^ 2) ∧
    (let ηStar := Real.sqrt (8 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2))
     0 < ηStar ∧
     Real.log (K : ℝ) / ηStar + (ηStar / 8) * (T : ℝ) * G ^ 2 =
       G * Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2) ∧
     ∀ η' : ℝ, 0 < η' →
       G * Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2) ≤
         Real.log (K : ℝ) / η' + (η' / 8) * (T : ℝ) * G ^ 2) ∧
    (let ηStd := Real.sqrt (2 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2))
     0 < ηStd ∧
     Real.log (K : ℝ) / ηStd + (ηStd / 2) * (T : ℝ) * G ^ 2 =
       G * Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ)) ∧
     ∀ η' : ℝ, 0 < η' →
       G * Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ)) ≤
         Real.log (K : ℝ) / η' + (η' / 2) * (T : ℝ) * G ^ 2)

theorem ppo_muon_hedge_o24_witness :
    (ppoClip 1 (1 / 5) 2 = 2 ∧
     ppoClip (3 / 2) (1 / 5) 2 = 12 / 5 ∧
     ppoClip (1 / 2) (1 / 5) (-2) = -(8 / 5) ∧
     ppoClip (9 / 10) (1 / 5) 2 = 9 / 5) ∧
    (let U : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]
     let P : Matrix (Fin 2) (Fin 2) ℝ := ![![3, 0], ![0, 1]]
     let G : Matrix (Fin 2) (Fin 2) ℝ := U * P
     IsPolarDecomp G U P ∧ (Gᵀ * U).trace = 4 ∧ (Gᵀ * 1).trace = 0 ∧
     (∀ X : Matrix (Fin 2) (Fin 2) ℝ, SpecLe X 1 → (Gᵀ * X).trace ≤ 4)) ∧
    (let ηStar := Real.sqrt (8 * Real.log 4 / 16)
     let ηStd := Real.sqrt (2 * Real.log 4 / 16)
     Real.log 4 / ηStar + (ηStar / 8) * 16 = Real.sqrt (8 * Real.log 4) ∧
     Real.log 4 / ηStd + (ηStd / 2) * 16 = Real.sqrt (32 * Real.log 4))

```

### `O25` — O25 (`O02 × O15 × O18 × O20 × O23 × O24 × A24 × M23` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — `Attention` Robustness Under `KL-Prox` Score Noise, Multi-Step `Muon` Spectral-
*File*: `TheoryLab/NNSubRiemannian/O25AttnKLProxMuonEnvAndRMSLeak.lean` (251 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem attn_klprox_score_robustness {T d : ℕ} (hT : 1 ≤ T)
    (q g g' : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d)) (η δ B : ℝ)
    (hq : ∀ j, 0 < q j) (hη : 0 < η) (hdiff : ∀ j, |g j - g' j| ≤ δ)
    (hV : ∀ j, ‖V j‖ ≤ B) :
    ‖(∑ j : Fin T, klProxDist q g η j • V j) - (∑ j : Fin T, klProxDist q g' η j • V j)‖ ≤
      2 * B * Real.sqrt (η * δ)

theorem muon_multistep_spectral_envelope {m n : Type*} [Fintype m] [Fintype n]
    (W U : ℕ → Matrix m n ℝ) {η lam R₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t) :
    (∀ t : ℕ, SpecLe (W t) ((1 - η * lam) ^ t * R₀ + (1 - (1 - η * lam) ^ t) / lam)) ∧
    (R₀ ≤ 1 / lam → ∀ t : ℕ, SpecLe (W t) (1 / lam))

theorem rmsnorm_eps_leakage_monotone_decay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    (∀ x : E, 0 < ε / (‖x‖ ^ 2 + ε) ∧ (x ≠ 0 → ε / (‖x‖ ^ 2 + ε) < 1)) ∧
    (∀ x y : E, ‖x‖ ≤ ‖y‖ → ε / (‖y‖ ^ 2 + ε) ≤ ε / (‖x‖ ^ 2 + ε)) ∧
    (∀ x y : E, ‖x‖ < ‖y‖ → ε / (‖y‖ ^ 2 + ε) < ε / (‖x‖ ^ 2 + ε)) ∧
    (∀ x : E, HasDerivAt (fun t : ℝ => rmsNormEpsVec ε ((1 + t) • x))
      ((ε / (‖x‖ ^ 2 + ε)) • rmsNormEpsVec ε x) 0)

theorem attn_muon_rmsnorm_o25_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![-4, 3]]
     ‖(∑ j : Fin 2, klProxDist q ![0, 0] (1 / 8) j • V j) -
       (∑ j : Fin 2, klProxDist q ![0, 2] (1 / 8) j • V j)‖ ≤ 5) ∧
    (let env : ℕ → ℝ := fun t => (1 - (1 / 2 : ℝ) * (1 / 2)) ^ t * 4 +
       (1 - (1 - (1 / 2 : ℝ) * (1 / 2)) ^ t) / (1 / 2)
     env 0 = 4 ∧ env 1 = 7 / 2 ∧ env 2 = 25 / 8 ∧ env 2 < env 1 ∧ env 1 < env 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     let y : EuclideanSpace ℝ (Fin 2) := e ![6, 8]
     (1 / 4 : ℝ) / (‖x‖ ^ 2 + 1 / 4) = 1 / 101 ∧
     (1 / 4 : ℝ) / (‖y‖ ^ 2 + 1 / 4) = 1 / 401 ∧
     (1 / 4 : ℝ) / (‖y‖ ^ 2 + 1 / 4) < (1 / 4 : ℝ) / (‖x‖ ^ 2 + 1 / 4))

```

### `O26` — O26 (`O02 × O20 × O25 × A24 × A25 × M23 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`): — `Multi-Head` `KL-Prox` Score-Noise Robustness, `Muon`-Trained `Pre-Norm` Causal Stack
*File*: `TheoryLab/NNSubRiemannian/O26MHAKLProxMuonStackAndRoPE.lean` (426 lines | 4 theorems, 1 lemmas, 1 defs)

```lean
theorem mha_klprox_score_robustness {H T d_v d_o : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T)
    (q g g' : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o)))
    (L η δ : Fin H → ℝ) (B : ℝ)
    (hq : ∀ h j, 0 < q h j)
    (hη : ∀ h, 0 < η h)
    (hL_nn : ∀ h, 0 ≤ L h)
    (hWO : ∀ h u, ‖W_O h u‖ ≤ L h * ‖u‖)
    (hV : ∀ h j, ‖V h j‖ ≤ B)
    (hdiff : ∀ h j, |g h j - g' h j| ≤ δ h) :
    ‖(∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) (η h) j • V h j)) -
      (∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) (η h) j • V h j))‖ ≤
      2 * B * ∑ h : Fin H, L h * Real.sqrt (η h * δ h) ∧
    (∀ η₀ δ₀ : ℝ, 0 < η₀ → (∀ h, η h = η₀) → (∀ h, δ h = δ₀) →
      ‖(∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) (η h) j • V h j)) -
        (∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) (η h) j • V h j))‖ ≤
        2 * B * (∑ h : Fin H, L h) * Real.sqrt (η₀ * δ₀))

theorem muon_prenorm_causal_stack_bound {T d L : ℕ} {ε η lam R₀ : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (W_V U : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hW0 : ∀ ℓ, SpecLe (W_V ℓ 0) R₀) (hR₀ : R₀ ≤ 1 / lam)
    (hU : ∀ ℓ t, SpecLe (U ℓ t) 1)
    (hstep : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η * lam) • W_V ℓ t + η • U ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let h := fun t => prenormCausalStack ε (1 / (L : ℝ)) (z t) (V_step t) h₀
    let h' := fun t => prenormCausalStack ε (1 / (L : ℝ)) (z t) (V_step t) h₀'
    (∀ t ℓ, SpecLe (W_V ℓ t) (1 / lam)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + 1 / lam) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem rope_qk_perturbation_and_klprox_stability {T d : ℕ} (hT : 1 ≤ T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R_pos : ℤ → (E ≃ₗᵢ[ℝ] E))
    (hadd : ∀ a b : ℤ, ∀ x : E, R_pos a (R_pos b x) = R_pos (a + b) x)
    (hzero : ∀ x : E, R_pos 0 x = x)
    (q_pr : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (pos : Fin T → ℤ) (q q' : E) (k k' : Fin T → E)
    (s η δ B : ℝ)
    (hq_pr : ∀ j, 0 < q_pr j) (hη : 0 < η) (hV : ∀ j, ‖V j‖ ≤ B)
    (hδ : ∀ j, |s| * (‖q - q'‖ * ‖k j‖ + ‖q'‖ * ‖k j - k' j‖) ≤ δ) :
    (∀ p r : ℤ, ∀ u u' v v' : E,
      |inner ℝ (R_pos p u) (R_pos r v) - inner ℝ (R_pos p u') (R_pos r v')| ≤
        ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖) ∧
    (∀ Δ : ℤ,
      let g : Fin T → ℝ := fun j => s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q) (R_pos (pos j + Δ) (k j))
      let g' : Fin T → ℝ := fun j => s * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q') (R_pos (pos j + Δ) (k' j))
      ‖(∑ j : Fin T, klProxDist q_pr g η j • V j) - (∑ j : Fin T, klProxDist q_pr g' η j • V j)‖ ≤
        2 * B * Real.sqrt (η * δ))

theorem mha_muon_rope_o26_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → Fin 2 → ℝ := fun _ => ![1 / 2, 1 / 2]
     let g : Fin 2 → Fin 2 → ℝ := fun _ => ![0, 0]
     let g' : Fin 2 → Fin 2 → ℝ := fun _ => ![0, 2]
     let V : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![![e ![3, 4], e ![-4, 3]], ![e ![0, 5], e ![5, 0]]]
     let W_O : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ => (1 / 2 : ℝ) • LinearMap.id
     ‖(∑ h : Fin 2, W_O h (∑ j : Fin 2, klProxDist (q h) (g h) (1 / 8) j • V h j)) -
       (∑ h : Fin 2, W_O h (∑ j : Fin 2, klProxDist (q h) (g' h) (1 / 8) j • V h j))‖ ≤ 5) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let U : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖prenormCausalStack (1 / 4) (1 / 4) (z t) (V_step t) h₀ 4 i‖ ≤ ‖h₀ i‖ + 2) ∧
     (∀ t : ℕ,
       prenormCausalStack (1 / 4) (1 / 4) (z t) (V_step t) h₀' 4 0 =
         prenormCausalStack (1 / 4) (1 / 4) (z t) (V_step t) h₀ 4 0)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : EuclideanSpace ℝ (Fin 2) := e ![1, 2]
     let k : EuclideanSpace ℝ (Fin 2) := e ![3, -1]
     inner ℝ (rot90Group 1000000 q) (rot90Group 999997 k) =
       inner ℝ (rot90Group 3 q) (rot90Group 0 k))

```

### `O27` — O27 (`O20 × O25 × O26 × A26 × M23 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — 137th Lean file): — `MoE` `KL-Prox` Router Robustness, `Muon`-Trained Full `Attn + MLP` Stack
*File*: `TheoryLab/NNSubRiemannian/O27MoEKLProxMuonFullStackAndCE.lean` (335 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem moe_klprox_router_robustness {E d : ℕ} (hE : 1 ≤ E)
    (q g g' : Fin E → ℝ) (f : Fin E → EuclideanSpace ℝ (Fin d))
    (eStar : Fin E) {η δ B_e Δ : ℝ}
    (hq : ∀ e, 0 < q e) (hη : 0 < η) (hdiff : ∀ e, |g e - g' e| ≤ δ)
    (hF : ∀ e, ‖f e‖ ≤ B_e)
    (hgap : ∀ e : Fin E, e ≠ eStar →
      (Real.log (q e) - η * g e) + Δ ≤ Real.log (q eStar) - η * g eStar) :
    ‖(∑ e : Fin E, klProxDist q g η e • f e) -
      (∑ e : Fin E, klProxDist q g' η e • f e)‖ ≤ 2 * B_e * Real.sqrt (η * δ) ∧
    1 / (1 + ((E : ℝ) - 1) * Real.exp (-Δ)) ≤ klProxDist q g η eStar ∧
    ‖(∑ e : Fin E, klProxDist q g η e • f e) - f eStar‖ ≤
      2 * B_e * (1 - klProxDist q g η eStar)

theorem muon_full_transformer_stack_bound {T d L : ℕ}
    {ε η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ, SpecLe (W_V ℓ 0) R_a) (hRa : R_a ≤ 1 / lam_a)
    (hUV : ∀ ℓ t, SpecLe (U_V ℓ t) 1)
    (hstepV : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η_a * lam_a) • W_V ℓ t + η_a • U_V ℓ t)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : R_m ≤ 1 / lam_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    let h := fun t => fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀
    let h' := fun t => fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀'
    (∀ t ℓ, SpecLe (W_V ℓ t) (1 / lam_a) ∧ SpecLe (W_M ℓ t) (1 / lam_m)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + 1 / lam_a + 1 / lam_m) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem ce_loss_muon_logit_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    (∀ t : ℕ, SpecLe (W_lm t) (1 / lam)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j - z' t j| ≤ ε_h / lam) ∧
    (∀ t : ℕ, |ceLoss p (z t) - ceLoss p (z' t)| ≤ 2 * ε_h / lam)

theorem moe_muon_ce_o27_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
     let g : Fin 4 → ℝ := ![0, 0, 0, 0]
     let g' : Fin 4 → ℝ := ![0, 2, 0, 2]
     let f : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![0, 5], e ![-4, 3], e ![5, 0]]
     ‖(∑ j : Fin 4, klProxDist q g (1 / 8) j • f j) -
       (∑ j : Fin 4, klProxDist q g' (1 / 8) j • f j)‖ ≤ 5) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 6) ∧
     (∀ t : ℕ,
       fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (mlp_step t) h₀' 4 0 =
         fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (mlp_step t) h₀ 4 0)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
       fun _ => Matrix.of fun i j => if i.val = j.val then (2 : ℝ) else 0
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1, 1]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![1, 5 / 4]
     ∀ t : ℕ,
       |ceLoss p ((W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)) -
         ceLoss p ((W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h'))| ≤ 1)

```

### `O28` — O28 (`O25 × O26 × O27 × A27 × D15 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — 141st Lean file): — `Muon` Soft-Capped & Temperature-Scaled `CE` LM-Head Stability, `KL` Gap 
*File*: `TheoryLab/NNSubRiemannian/O28MuonSoftcapTempKLAndMHAStack.lean` (323 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_softcap_and_temp_ce_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h c β : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hc : 0 < c) (hβ : 0 < β)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    (∀ t : ℕ, SpecLe (W_lm t) (1 / lam)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j - z' t j| ≤ ε_h / lam) ∧
    (∀ t : ℕ, ceLoss p (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c) ∧
    (∀ t : ℕ, |ceLoss p (fun j => logitSoftcap27 c (z t j)) -
      ceLoss p (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h / lam) ∧
    (∀ t : ℕ, |ceLoss p (fun j => β * z t j) -
      ceLoss p (fun j => β * z' t j)| ≤ 2 * β * ε_h / lam)

theorem muon_kl_div_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h β : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hβ : 0 < β)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    (∀ t : ℕ, 0 ≤ klDiv p (smaxVec (fun j => β * z t j))) ∧
    (∀ t : ℕ, |klDiv p (smaxVec (fun j => β * z t j)) -
      klDiv p (smaxVec (fun j => β * z' t j))| ≤ 2 * β * ε_h / lam)

theorem muon_full_mha_mlp_stack_bound {H T d L : ℕ}
    {ε η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_a) (hRa : R_a ≤ 1 / lam_a)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_a * lam_a) • W_V ℓ hd t + η_a • U_V ℓ hd t)
    (W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : R_m ≤ 1 / lam_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (W_O : ℕ → Fin H → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (L_head : Fin H → ℝ) (hLh_nn : ∀ hd, 0 ≤ L_head hd)
    (hWO : ∀ ℓ hd u, ‖W_O ℓ hd u‖ ≤ L_head hd * ‖u‖)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let L_tot : ℝ := ∑ hd : Fin H, L_head hd
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    let h := fun t => fullMHABlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) W_O (mlp_step t) h₀
    let h' := fun t => fullMHABlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) W_O (mlp_step t) h₀'
    (∀ t ℓ hd, SpecLe (W_V ℓ hd t) (1 / lam_a)) ∧
    (∀ t ℓ, SpecLe (W_M ℓ t) (1 / lam_m)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + L_tot / lam_a + 1 / lam_m) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem muon_softcap_kl_mha_o28_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 2 else 0
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     (∀ t : ℕ, ceLoss p (fun j => logitSoftcap27 2 (z t j)) ≤ Real.log 4 + 4) ∧
     (∀ t : ℕ, |ceLoss p (fun j => logitSoftcap27 2 (z t j)) -
       ceLoss p (fun j => logitSoftcap27 2 (z' t j))| ≤ 1) ∧
     (∀ t : ℕ, |klDiv p (smaxVec (fun j => 3 * z t j)) -
       klDiv p (smaxVec (fun j => 3 * z' t j))| ≤ 3)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ _ => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ => (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_O : ℕ → Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ _ => (1 / 2 : ℝ) • LinearMap.id
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) W_O (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 6) ∧
     (∀ t : ℕ,
       fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) W_O (mlp_step t) h₀' 4 0 =
         fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) W_O (mlp_step t) h₀ 4 0))

```

### `O29` — O29 (`O25 × O27 × O28 × A28 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — 145th Lean file): — `Muon`-Trained `Label-Smoothing` `CE`/`KL` Stability, `SwiGLU` Triple-Spectral-
*File*: `TheoryLab/NNSubRiemannian/O29MuonLabelSmoothSwiGLUAndConcat.lean` (450 lines | 4 theorems, 1 lemmas, 1 defs)

```lean
theorem muon_label_smoothing_ce_kl_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h α c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let ps := smoothLabel α p
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    (∀ t : ℕ, SpecLe (W_lm t) (1 / lam)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j - z' t j| ≤ ε_h / lam) ∧
    (∀ t : ℕ, |ceLoss ps (z t) - ceLoss ps (z' t)| ≤ 2 * ε_h / lam) ∧
    (∀ t : ℕ, 0 ≤ klDiv ps (smaxVec (z t))) ∧
    (∀ t : ℕ, |klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t))| ≤ 2 * ε_h / lam) ∧
    (∀ t : ℕ, ceLoss ps (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c) ∧
    (∀ t : ℕ, |ceLoss ps (fun j => logitSoftcap27 c (z t j)) -
      ceLoss ps (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h / lam)

theorem muon_swiglu_triple_ball_bound {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g) (hRg : R_g ≤ 1 / lam_g) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u) (hRu : R_u ≤ 1 / lam_u) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d) (hRd : R_d ≤ 1 / lam_d) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t) :
    (∀ t : ℕ, SpecLe (W_gate t) (1 / lam_g) ∧ SpecLe (W_up t) (1 / lam_u) ∧
      SpecLe (W_down t) (1 / lam_d)) ∧
    (∀ t : ℕ, ∀ u : EuclideanSpace ℝ (Fin d),
      ‖swigluFFN (rectMatToEuclLin (W_gate t)) (rectMatToEuclLin (W_up t))
        (rectMatToEuclLin (W_down t)) u‖ ≤ (1 / (lam_d * lam_g * lam_u)) * ‖u‖ ^ 2)

theorem muon_concat_mha_swiglu_stack_bound {H T d d_v d_ff L : ℕ}
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : R_o ≤ 1 / lam_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_v) (hRv : R_v ≤ 1 / lam_v)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_v * lam_v) • W_V ℓ hd t + η_v • U_V ℓ hd t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : R_g ≤ 1 / lam_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : R_u ≤ 1 / lam_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : R_d ≤ 1 / lam_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => fullMHACatBlockStack ε α α (z t) (V_step t) (WO_step t) (mlp_step t) h₀
    let h' := fun t => fullMHACatBlockStack ε α α (z t) (V_step t) (WO_step t) (mlp_step t) h₀'
    (∀ t ℓ, SpecLe (W_O_cat ℓ t) (1 / lam_o) ∧
      (∀ hd, SpecLe (W_V ℓ hd t) (1 / lam_v)) ∧
      SpecLe (W_gate ℓ t) (1 / lam_g) ∧ SpecLe (W_up ℓ t) (1 / lam_u) ∧
      SpecLe (W_down ℓ t) (1 / lam_d)) ∧
    (∀ t i, ‖h t L i‖ ≤
      ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem muon_ls_swiglu_concat_o29_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 2 else 0
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let ps := smoothLabel (1 / 4) p
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     (∀ t : ℕ, |ceLoss ps (z t) - ceLoss ps (z' t)| ≤ 1) ∧
     (∀ t : ℕ, |klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t))| ≤ 1) ∧
     (∀ t : ℕ, ceLoss ps (fun j => logitSoftcap27 2 (z t j)) ≤ Real.log 4 + 4)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_O0 : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := fun _ _ => W_O0
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ _ => (Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ :=
       fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ :=
       fun i j => if i.val = j.val then 2 else 0
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ _ => W_d0
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (WO_step t) (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 4) ∧
     (∀ t : ℕ,
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (WO_step t) (mlp_step t) h₀' 4 0 =
         fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (WO_step t) (mlp_step t) h₀ 4 0))

```

### `O30` — O30 (`O29 × A29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **30th `O` milestone, 149th Lean file!**): — `Muon`-Trained `Z-Loss` Regularized `CE` Gradient/Stability, Exact
*File*: `TheoryLab/NNSubRiemannian/O30MuonZLossShiftAndGQAStack.lean` (431 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_zloss_ce_grad_and_drift {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα : 0 < α_z)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    (∀ t : ℕ, SpecLe (W_lm t) (1 / lam)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j| ≤ R_h / lam) ∧
    (∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h / lam) ∧
    (∀ t : ℕ, zLoss α_z (z t) ≤ α_z * (Real.log (V : ℝ) + R_h / lam) ^ 2) ∧
    (∀ t : ℕ, ∀ j : Fin V,
      HasDerivAt (fun s : ℝ =>
        ceLoss p (Function.update (z t) j (z t j + s)) +
          zLoss α_z (Function.update (z t) j (z t j + s)))
        ((smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j) 0) ∧
    (∀ t : ℕ,
      ∑ j : Fin V, |(smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j| ≤
        2 + 2 * α_z * |lseVec (z t)|)

theorem zloss_shift_centering_gd_step {V : ℕ} (hV : 1 ≤ V) {α_z η : ℝ} (hα : 0 < α_z)
    (z : Fin V → ℝ) (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hstep : ∀ t : ℕ, c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))) :
    (∀ t : ℕ, lseVec (fun j => z j + c (t + 1)) = (1 - 2 * η * α_z) * lseVec (fun j => z j + c t)) ∧
    (∀ t : ℕ, lseVec (fun j => z j + c t) = (1 - 2 * η * α_z) ^ t * lseVec z) ∧
    (∀ t : ℕ, zLoss α_z (fun j => z j + c t) = (1 - 2 * η * α_z) ^ (2 * t) * zLoss α_z z) ∧
    (η = 1 / (2 * α_z) → zLoss α_z (fun j => z j + c 1) = 0)

theorem muon_gqa_concat_swiglu_stack_bound {H H_kv T d d_v d_ff L : ℕ}
    (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d)
    (grp : Fin H → Fin H_kv)
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : R_o ≤ 1 / lam_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : R_v ≤ 1 / lam_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : R_g ≤ 1 / lam_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : R_u ≤ 1 / lam_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : R_d ≤ 1 / lam_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => fullMHACatBlockStack ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀
    let h' := fun t => fullMHACatBlockStack ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀'
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (∀ t ℓ, SpecLe (W_O_cat ℓ t) (1 / lam_o) ∧
      (∀ hk, SpecLe (W_V_kv ℓ hk t) (1 / lam_v)) ∧
      SpecLe (W_gate ℓ t) (1 / lam_g) ∧ SpecLe (W_up ℓ t) (1 / lam_u) ∧
      SpecLe (W_down ℓ t) (1 / lam_d)) ∧
    (∀ t i, ‖h t L i‖ ≤
      ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j)

theorem muon_zloss_gqa_o30_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 2 else 0
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     (∀ t : ℕ, |lseVec (z t)| ≤ Real.log 4 + 1) ∧
     (∀ t : ℕ,
       ∑ j : Fin 4, |(smaxVec (z t) j - p j) + 2 * (1 / 4 : ℝ) * lseVec (z t) * smaxVec (z t) j| ≤
         2 + (Real.log 4 + 1) / 2)) ∧
    (let z : Fin 4 → ℝ := ![2, 2, 2, 2]
     let c : ℕ → ℝ := Nat.rec 0 (fun _ ct => ct - 2 * (2 * (1 / 4 : ℝ) * (lseVec z + ct)))
     zLoss (1 / 4) (fun j => z j + c 1) = 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 2 else 0
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := fun _ _ => W_O0
     let W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ _ => W_d0
     let V_kv_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 4 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (((2 * 2 * 2 : ℕ) : ℝ) / ((4 * 2 * 2 : ℕ) : ℝ) = 1 / 2) ∧
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 4) ∧
     (∀ t : ℕ,
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀' 4 0 =
         fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 0))

```

### `O31` — O31 (`O30 × A30 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **153rd Lean file!**): — `Muon`-Trained `CE + Z-Loss` Full Directional Hessian (Non-Convexity vs. Global PSD Th
*File*: `TheoryLab/NNSubRiemannian/O31MuonZLossHessianAndSWAStack.lean` (638 lines | 4 theorems, 0 lemmas, 1 defs)

```lean
theorem zloss_full_hessian_and_ce_psd_dichotomy {V : ℕ} (hV : 1 ≤ V)
    {α_z : ℝ} (hα : 0 < α_z) (p_tgt z v : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1) :
    let p := smaxVec z
    let μ : ℝ := ∑ i : Fin V, p i * v i
    let μt : ℝ → ℝ := fun t => ∑ i : Fin V, smaxVec (fun k => z k + t * v k) i * v i
    (∀ t : ℝ,
      HasDerivAt (fun s : ℝ => zLoss α_z (fun k => z k + s * v k))
        (2 * α_z * lseVec (fun k => z k + t * v k) * μt t) t) ∧
    HasDerivAt
      (fun t : ℝ => 2 * α_z * lseVec (fun k => z k + t * v k) * μt t)
      (zLossHessQuad α_z z v) 0 ∧
    HasDerivAt
      (fun t : ℝ =>
        (∑ i : Fin V, (smaxVec (fun k => z k + t * v k) i - p_tgt i) * v i) +
          2 * α_z * lseVec (fun k => z k + t * v k) * μt t)
      (ceFisherQuad z v + zLossHessQuad α_z z v) 0 ∧
    (ceFisherQuad z v + zLossHessQuad α_z z v =
      2 * α_z * μ ^ 2 + (1 + 2 * α_z * lseVec z) * ceFisherQuad z v) ∧
    (0 ≤ lseVec z → 0 ≤ zLossHessQuad α_z z v) ∧
    (0 ≤ 1 + 2 * α_z * lseVec z → 0 ≤ ceFisherQuad z v + zLossHessQuad α_z z v) ∧
    (|ceFisherQuad z v + zLossHessQuad α_z z v| ≤
      ((1 / 2) + 2 * α_z * (1 + |lseVec z|)) * ∑ i : Fin V, (v i) ^ 2)

theorem muon_ce_zloss_hessian_psd_and_ceiling {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p_tgt i) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    (∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h / lam) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v| ≤
        ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + R_h / lam)) * ∑ i : Fin V, (v i) ^ 2) ∧
    (2 * α_z * (Real.log (V : ℝ) + R_h / lam) ≤ 1 →
      ∀ t : ℕ, ∀ v : Fin V → ℝ, 0 ≤ ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v)

theorem muon_swa_gqa_swiglu_stack_bound {H H_kv T d d_v d_ff L : ℕ} (W : ℕ)
    (hT : 1 ≤ T) (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d)
    (grp : Fin H → Fin H_kv)
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : R_o ≤ 1 / lam_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : R_v ≤ 1 / lam_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : R_g ≤ 1 / lam_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : R_u ≤ 1 / lam_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : R_d ≤ 1 / lam_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_window : ∀ t ℓ u u' i,
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => swaMHACatBlockStack W ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀
    let h' := fun t => swaMHACatBlockStack W ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀'
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
      ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) ≤
      ((W + 1 : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (∀ t ℓ, SpecLe (W_O_cat ℓ t) (1 / lam_o) ∧
      (∀ hk, SpecLe (W_V_kv ℓ hk t) (1 / lam_v)) ∧
      SpecLe (W_gate ℓ t) (1 / lam_g) ∧ SpecLe (W_up ℓ t) (1 / lam_u) ∧
      SpecLe (W_down ℓ t) (1 / lam_d)) ∧
    (∀ t i, ‖h t L i‖ ≤
      ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
    (∀ t K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t K j = h t K j) ∧
    (∀ t K i, (∀ j : Fin T, (i.val ≤ j.val + K * W ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
      h' t K i = h t K i)

theorem muon_zloss_hess_swa_o31_witness :
    (let z : Fin 2 → ℝ := ![-2, -2]
     let v : Fin 2 → ℝ := ![1, -1]
     zLossHessQuad (1 / 4) z v < 0 ∧
     ceFisherQuad z v + zLossHessQuad (1 / 4) z v = Real.log 2 / 2 ∧
     0 < ceFisherQuad z v + zLossHessQuad (1 / 4) z v) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 2 else 0
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => W₀
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     2 * (1 / 8 : ℝ) * (Real.log 4 + (1 / 2 : ℝ) / (1 / 2)) ≤ 1 ∧
     ∀ t : ℕ, ∀ v : Fin 4 → ℝ, 0 ≤ ceFisherQuad (z t) v + zLossHessQuad (1 / 8) (z t) v) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 2 else 0
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := fun _ _ => W_O0
     let W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ _ => W_d0
     let V_kv_step : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 5 → Fin 4 → Fin 5 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     let h_stale : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![999, 999], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     let h_fut : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![999, 999]]
     (((min 5 (1 + 1) * 2 * 2 : ℕ) : ℝ) / ((5 * 4 * 2 : ℕ) : ℝ) = 1 / 5) ∧
     (∀ t : ℕ, ∀ i : Fin 5,
       ‖swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 4) ∧
     (∀ t : ℕ,
       swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h_stale 1 2 =
         swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 1 2) ∧
     (∀ t : ℕ, ∀ j : Fin 5, j ≤ 3 →
       swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h_fut 4 j =
         swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 j))

```

### `O32` — O32 (`O31 × A31 × O25 × O29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **157th Lean file!**): — `Muon`-Trained `SWA` Score-to-Output Jacobian (`1/(√2 λ_v)`), Inverse-Temp
*File*: `TheoryLab/NNSubRiemannian/O32MuonSWAJacTempAndQKV.lean` (518 lines | 4 theorems, 1 lemmas, 0 defs)

```lean
theorem muon_swa_score_jacobian_bound {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 R_x : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z u : Fin T → ℝ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let p : Fin T → ℝ := swaCausalSmax W z i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p j * (u j - μ)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (1 / lam_v)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => z k + s * u k) (V t) i) (D t) 0) ∧
    (∀ t : ℕ, ∀ c : ℝ, u = (fun _ => c) → D t = 0) ∧
    (∀ t : ℕ, (∀ j ∈ Win, u j = 0) → D t = 0) ∧
    (∀ t : ℕ, ‖D t‖ ≤ (R_x / lam_v) * Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2)) ∧
    (∀ t : ℕ, ‖D t‖ ≤ (R_x / (Real.sqrt 2 * lam_v)) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2))

theorem muon_temp_ce_zloss_hessian_psd_and_ceiling {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h β α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hβ : 0 < β) (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let zβ : ℕ → Fin V → ℝ := fun t k => β * z t k
    (∀ t : ℕ, |lseVec (zβ t)| ≤ Real.log (V : ℝ) + β * R_h / lam) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k)| ≤
        β ^ 2 * ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h / lam)) *
          ∑ i : Fin V, (v i) ^ 2) ∧
    (2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) ≤ 1 →
      ∀ t : ℕ, ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k))

theorem muon_swa_qk_input_jacobian_bound {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 R_x R_k δ_q : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z : ℕ → Fin T → ℝ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (z t) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (u t j - μ t)) • V t j
    (∀ t : ℕ, ∀ j ∈ Win, |u t j| ≤ δ_q * R_k / (lam_q * lam_k)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun m => z t m + s * u t m) (V t) i) (D t) 0) ∧
    (∀ t : ℕ,
      ‖D t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ)) /
        (Real.sqrt 2 * lam_v * lam_q * lam_k) * δ_q)

theorem muon_swa_jac_temp_o32_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbed32
     let U_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbed32
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![999, 999], e2 ![1, 0], e2 ![0, 1], e2 ![999, 999]]
     let Win := swaWin (T := 4) 1 2
     let p := swaCausalSmax 1 z 2
     let μ := ∑ j ∈ Win, p j * u j
     ∀ t : ℕ,
       (W_V (t + 1) = (1 - (1 : ℝ) * (1 / 2)) • W_V t + (1 : ℝ) • U_V t) ∧
       ‖∑ j ∈ Win, (p j * (u j - μ)) • rectMatToEuclLin (W_V t) (x j)‖ ≤ 2) ∧
    (let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => 0
     let h : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z2 : ℕ → Fin 4 → ℝ := fun t k => (2 : ℝ) * z t k
     2 * ((1 : ℝ) / 16) * (Real.log (4 : ℝ) + 2 * (1 / 2) / 1) ≤ 1 ∧
     ∀ t : ℕ, ∀ v : Fin 4 → ℝ,
       0 ≤ ceFisherQuad (z2 t) (fun k => (2 : ℝ) * v k) +
         zLossHessQuad (1 / 16) (z2 t) (fun k => (2 : ℝ) * v k)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbed32
     let z : ℕ → Fin 5 → ℝ := fun _ _ => 0
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let p : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (z t) 3
     let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
     ∀ t : ℕ,
       ‖∑ j ∈ Win, (p t j * (u t j - μ t)) • rectMatToEuclLin (W_Q t) (x j)‖ ≤ 1 / 2)

```

### `O33` — O33 (`O32 × A32 × O25 × O29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **161st Lean file!**): — `Muon`-Trained Soft-Capped `SWA` `sech²`-Damped Jacobian, `RMSNorm-ε → Lin
*File*: `TheoryLab/NNSubRiemannian/O33MuonSoftcapRMSNormAndQKV.lean` (480 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_softcap_swa_jacobian_bound {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 c R_x κ : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z u : Fin T → ℝ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hκ : ∀ j ∈ swaWin W i, 1 / Real.cosh (z j / c) ^ 2 ≤ κ) :
    let Win := swaWin W i
    let zsc : Fin T → ℝ := fun k => logitSoftcap27 c (z k)
    let psc : Fin T → ℝ := swaCausalSmax W zsc i
    let w : Fin T → ℝ := fun k => (1 / Real.cosh (z k / c) ^ 2) * u k
    let μsc : ℝ := ∑ j ∈ Win, psc j * w j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc j * (w j - μsc)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (1 / lam_v)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => logitSoftcap27 c (z k + s * u k)) (V t) i)
        (Dsc t) 0) ∧
    (∀ t : ℕ, ‖Dsc t‖ ≤ (R_x * κ / (Real.sqrt 2 * lam_v)) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ t : ℕ, ‖Dsc t‖ ≤ (R_x / (Real.sqrt 2 * lam_v)) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ x0 : ℝ, 1 / Real.cosh x0 ^ 2 ≤ 4 * Real.exp (-2 * |x0|)) ∧
    (∀ j : Fin T,
      psc j ≤ Real.exp (2 * c) / (Real.exp (2 * c) + ((Win.card : ℝ) - 1)))

theorem muon_rmsnorm_linear_jacobian_chain {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Drms
    (∀ t : ℕ, SpecLe (W t) (1 / lam)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))) (Dlin t) 0) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v‖ / (lam * r)) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v‖ / (lam * Real.sqrt ε)) ∧
    (v = x → ∀ t : ℕ, ‖Dlin t‖ ≤ ε * ‖x‖ / (lam * r ^ 3))

theorem muon_softcap_swa_qkv_jacobian_bound {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 c R_x R_k δ_q κ : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z : ℕ → Fin T → ℝ)
    (hκ : ∀ t : ℕ, ∀ j ∈ swaWin W i, 1 / Real.cosh (z t j / c) ^ 2 ≤ κ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let psc : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (fun m => logitSoftcap27 c (z t m)) i
    let w : ℕ → Fin T → ℝ := fun t j => (1 / Real.cosh (z t j / c) ^ 2) * u t j
    let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc t j * (w t j - μsc t)) • V t j
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        swaCausalAttnOut W (fun m => logitSoftcap27 c (z t m + s * u t m)) (V t) i) (Dsc t) 0) ∧
    (∀ t : ℕ,
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ)) /
        (Real.sqrt 2 * lam_v * lam_q * lam_k) * δ_q)

theorem muon_softcap_rmsnorm_o33_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbedO33
     let z : Fin 4 → ℝ := ![0, 10, 10, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![999,999], e2 ![1,0], e2 ![0,1], e2 ![999,999]]
     let Win := swaWin (T := 4) 1 2
     let psc := swaCausalSmax 1 (fun k => logitSoftcap27 1 (z k)) 2
     let w : Fin 4 → ℝ := fun k => (1 / Real.cosh (z k / 1) ^ 2) * u k
     let μsc := ∑ j ∈ Win, psc j * w j
     ∀ t : ℕ,
       ‖∑ j ∈ Win, (psc j * (w j - μsc)) • rectMatToEuclLin (W_V t) (x j)‖ ≤
         8 * Real.exp (-20) ∧ 8 * Real.exp (-20) < (1 : ℝ) / 500) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbedO33
     let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
     let v_orth : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let D_orth := r⁻¹ • (v_orth - ((r ^ 2)⁻¹ * inner ℝ x v_orth) • x)
     let D_rad := r⁻¹ • (x - ((r ^ 2)⁻¹ * inner ℝ x x) • x)
     ∀ t : ℕ,
       ‖rectMatToEuclLin (W t) D_orth‖ ≤ Real.sqrt 2 ∧
       ‖rectMatToEuclLin (W t) D_rad‖ ≤ 1 / Real.sqrt 2) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbedO33
     let z : ℕ → Fin 5 → ℝ := fun _ => ![0, 10, 10, 10, 0]
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let psc : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (fun m => logitSoftcap27 1 (z t m)) 3
     let w : ℕ → Fin 5 → ℝ := fun t j => (1 / Real.cosh (z t j / 1) ^ 2) * u t j
     let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
     ∀ t : ℕ,
       ‖∑ j ∈ Win, (psc t j * (w t j - μsc t)) • rectMatToEuclLin (W_Q t) (x j)‖ ≤
         2 * Real.exp (-20) ∧ 2 * Real.exp (-20) < (1 : ℝ) / 2000)

```

### `O34` — O34 (`O33 × A33 × O25 × O29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **165th Lean file!**): — `Muon`-Trained Dimension-Free `SwiGLU` Jacobian, `Pre-Norm` `L`-Layer Resi
*File*: `TheoryLab/NNSubRiemannian/O34MuonSwiGLUJacAndPreNormBlock.lean` (526 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_swiglu_directional_jacobian_bound {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g) (hRg : R_g ≤ 1 / lam_g) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u) (hRu : R_u ≤ 1 / lam_u) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d) (hRd : R_d ≤ 1 / lam_d) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (u v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t v k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t v k)))
    (∀ t : ℕ, SpecLe (W_gate t) (1 / lam_g) ∧ SpecLe (W_up t) (1 / lam_u) ∧
      SpecLe (W_down t) (1 / lam_d)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swigluFFN (Wg t) (Wu t) (Wd t) (u + s • v)) (Dffn t) 0) ∧
    (∀ t : ℕ,
      ‖Dffn t‖ ≤ (9 / 4) / (lam_d * lam_g * lam_u) * ‖u‖ * ‖v‖)

theorem muon_prenorm_residual_stack_jacobian {m d L : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (G : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (D_F : ℕ → EuclideanSpace ℝ (Fin d))
    {η lam R₀ ε L_F : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (hLF : 0 ≤ L_F) (hL : 1 ≤ L)
    (x v : EuclideanSpace ℝ (Fin d))
    (hG_deriv : ∀ t : ℕ,
      HasDerivAt (fun s : ℝ => G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (D_F t) 0)
    (hG_bound : ∀ t : ℕ,
      ‖D_F t‖ ≤ L_F * ‖rectMatToEuclLin (W t)
        ((Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ •
          (v - ((Real.sqrt (‖x‖ ^ 2 + ε) ^ 2)⁻¹ * inner ℝ x v) • x))‖) :
    let α : ℝ := 1 / (L : ℝ)
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • D_F t
    (∀ t : ℕ, SpecLe (W t) (1 / lam)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (Dblock t) 0) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + L_F / ((L : ℝ) * lam * r)) * ‖v‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + L_F / ((L : ℝ) * lam * Real.sqrt ε)) * ‖v‖) ∧
    ((1 + L_F / ((L : ℝ) * lam * Real.sqrt ε)) ^ L ≤ Real.exp (L_F / (lam * Real.sqrt ε))) ∧
    (∀ v_seq : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ ℓ < L, ‖v_seq (ℓ + 1)‖ ≤ (1 + L_F / ((L : ℝ) * lam * Real.sqrt ε)) * ‖v_seq ℓ‖) →
      ‖v_seq L‖ ≤ Real.exp (L_F / (lam * Real.sqrt ε)) * ‖v_seq 0‖)

theorem muon_swiglu_prenorm_block_bound {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d ε α : ℝ} {L : ℕ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g) (hRg : R_g ≤ 1 / lam_g) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u) (hRu : R_u ≤ 1 / lam_u) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d) (hRd : R_d ≤ 1 / lam_d) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (hε : 0 < ε) (hL : 1 ≤ L) (x v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let u : EuclideanSpace ℝ (Fin d) := rmsNormEpsVec ε x
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t Drms k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t Drms k)))
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • Dffn t
    let K : ℝ := (9 / 4) / (lam_d * lam_g * lam_u)
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • swigluFFN (Wg t) (Wu t) (Wd t) (rmsNormEpsVec ε (x + s • v)))
        (Dblock t) 0) ∧
    (∀ t : ℕ, ‖Dffn t‖ ≤ K * ‖Drms‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + |α| * K / r) * ‖v‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + |α| * K / Real.sqrt ε) * ‖v‖) ∧
    ((1 + K / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (K / Real.sqrt ε))

theorem muon_swiglu_prenorm_o34_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let Wg : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbed32O34
    let Wu : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectSwap32O34
    let Wd : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ => (2 : ℝ) • rectProj23O34
    let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    (Wg 0 ≠ Wu 0) ∧
    (∀ t : ℕ,
      let Lwg := rectMatToEuclLin (Wg t)
      let Lwu := rectMatToEuclLin (Wu t)
      let Lwd := rectMatToEuclLin (Wd t)
      let Dffn := Lwd (e3 (fun k =>
        siluDeriv33 (Lwg x k) * (Lwg v k) * (Lwu x k) + silu28 (Lwg x k) * (Lwu v k)))
      HasDerivAt (fun s : ℝ => swigluFFN Lwg Lwu Lwd (x + s • v)) Dffn 0 ∧
      ‖Dffn‖ ≤ 9 / 2) ∧
    (let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbed32O34
     let G : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
       fun _ y => rectMatToEuclLin rectProj23O34 y
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     (∀ t : ℕ,
       let D_F := G t (rectMatToEuclLin (W t) Drms)
       HasDerivAt (fun s : ℝ =>
         (x + s • v) + (1 / (4 : ℝ)) • G t (rectMatToEuclLin (W t) (rmsNormEpsVec 1 (x + s • v))))
         (v + (1 / (4 : ℝ)) • D_F) 0 ∧
       ‖v + (1 / (4 : ℝ)) • D_F‖ ≤ 3 / 2) ∧
     (3 / 2 : ℝ) ^ 4 ≤ Real.exp 2) ∧
    (let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let u := rmsNormEpsVec 1 x
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     (∀ t : ℕ,
       let Lwg := rectMatToEuclLin (Wg t)
       let Lwu := rectMatToEuclLin (Wu t)
       let Lwd := rectMatToEuclLin (Wd t)
       let Dffn := Lwd (e3 (fun k =>
         siluDeriv33 (Lwg u k) * (Lwg Drms k) * (Lwu u k) + silu28 (Lwg u k) * (Lwu Drms k)))
       HasDerivAt (fun s : ℝ =>
         (x + s • v) + (1 / (4 : ℝ)) • swigluFFN Lwg Lwu Lwd (rmsNormEpsVec 1 (x + s • v)))
         (v + (1 / (4 : ℝ)) • Dffn) 0 ∧
       ‖v + (1 / (4 : ℝ)) • Dffn‖ ≤ 17 / 8) ∧
     (17 / 8 : ℝ) ^ 4 ≤ Real.exp (9 / 2))

```

### `O35` — O35 (`O34 × O25 × O29 × A34 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **169th Lean file!**): — `Muon`-Trained `QK-Norm` Score Sensitivity, `QK-Norm + RoPE + SWA` Context
*File*: `TheoryLab/NNSubRiemannian/O35MuonQKNormRoPESWA.lean` (427 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_qknorm_logit_jacobian_bound {F d : ℕ}
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 ε s : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hε : 0 < ε) (hs : 0 < s)
    (x_q x_k δ_q δ_k : EuclideanSpace ℝ (Fin d)) :
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let k : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) x_k
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let v : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) δ_k
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → ℝ := fun t => Real.sqrt (‖k t‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rk t)⁻¹ • (v t - (((rk t) ^ 2)⁻¹ * inner ℝ (k t) (v t)) • k t)
    let dz : ℕ → ℝ :=
      fun t => (inner ℝ (Dq t) (rmsNormEpsVec ε (k t)) +
        inner ℝ (rmsNormEpsVec ε (q t)) (Dk t)) / s
    (∀ t : ℕ, SpecLe (W_Q t) (1 / lam_q) ∧ SpecLe (W_K t) (1 / lam_k)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun τ : ℝ =>
        inner ℝ (rmsNormEpsVec ε (rectMatToEuclLin (W_Q t) (x_q + τ • δ_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin (W_K t) (x_k + τ • δ_k))) / s) (dz t) 0) ∧
    (∀ t : ℕ, |dz t| ≤ (‖δ_q‖ / lam_q + ‖δ_k‖ / lam_k) / (s * Real.sqrt ε))

theorem muon_qknorm_rope_swa_qkv_jacobian_bound {T F d d_v : ℕ} (W : ℕ) (i : Fin T)
    (ω : Fin F → ℝ) {ω_max ε s R_x δ_k_max : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos : Fin T → ℝ)
    (x_q δ_q : EuclideanSpace ℝ (Fin d))
    (x δ_k : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hδk : ∀ j ∈ swaWin W i, ‖δ_k j‖ ≤ δ_k_max) :
    let Win := swaWin W i
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let k : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (x j)
    let v : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (δ_k j)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → Fin T → ℝ := fun t j => Real.sqrt (‖k t j‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => (rk t j)⁻¹ • (v t j - (((rk t j) ^ 2)⁻¹ * inner ℝ (k t j) (v t j)) • k t j)
    let zt : ℕ → ℝ → Fin T → ℝ := fun t τ j =>
      inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t + τ • u t)))
        (rmsNormEpsVec ε (k t j + τ • v t j)) / s
    let dz : ℕ → Fin T → ℝ := fun t j =>
      (inner ℝ (ropeF ω (pos i - pos j) (Dq t)) (rmsNormEpsVec ε (k t j)) +
        inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t))) (Dk t j)) / s
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (zt t 0) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * dz t j
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (dz t j - μ t)) • V t j
    (∀ t : ℕ, HasDerivAt (fun τ : ℝ => swaCausalAttnOut W (zt t τ) (V t) i) (Dout t) 0) ∧
    (∀ t : ℕ,
      ‖Dout t‖ ≤ (R_x * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (s * lam_v * Real.sqrt (2 * ε))) * (‖δ_q‖ / lam_q + δ_k_max / lam_k))

theorem muon_qknorm_rope_shift_stability {F d : ℕ}
    (ω : Fin F → ℝ) {ω_max ε s : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (W_Q W_K : Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (x_q x_k : EuclideanSpace ℝ (Fin d)) (Δ Δ' : ℝ) :
    |inner ℝ (ropeF ω Δ (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
        (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s -
      inner ℝ (ropeF ω Δ' (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
        (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s| ≤
      ω_max * |Δ - Δ'| / s

theorem muon_qknorm_rope_swa_o35_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let W_Q : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun _ => matId12O35
    let W_K : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun _ => matSwap12O35
    let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbed32O35
    let ω : Fin 1 → ℝ := ![1]
    let x_q : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let δ_q : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
    let δ_k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
    let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let Win := swaWin (T := 5) 1 3
    (W_Q 0 ≠ W_K 0) ∧
    (∀ t : ℕ,
      let q := rectMatToEuclLin (W_Q t) x_q
      let u := rectMatToEuclLin (W_Q t) δ_q
      let k := fun j => rectMatToEuclLin (W_K t) (x j)
      let v := fun j => rectMatToEuclLin (W_K t) (δ_k j)
      let V := fun j => rectMatToEuclLin (W_V t) (x j)
      let rq := Real.sqrt (‖q‖ ^ 2 + 1)
      let rk := fun j => Real.sqrt (‖k j‖ ^ 2 + 1)
      let Dq := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
      let Dk := fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
      let z0 := fun j =>
        inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k j)) / Real.sqrt 2
      let dz := fun j =>
        (inner ℝ (ropeF ω (pos 3 - pos j) Dq) (rmsNormEpsVec 1 (k j)) +
          inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (Dk j)) / Real.sqrt 2
      let p := swaCausalSmax 1 z0 3
      let μ := ∑ j ∈ Win, p j * dz j
      |dz 2| ≤ Real.sqrt 2 ∧
      ‖∑ j ∈ Win, (p j * (dz j - μ)) • V j‖ ≤ 2 * Real.sqrt 2) ∧
    (∀ Δ Δ' : ℝ,
      |inner ℝ (ropeF ω Δ (rmsNormEpsVec 1 (rectMatToEuclLin (W_Q 0) x_q)))
          (rmsNormEpsVec 1 (rectMatToEuclLin (W_K 0) (x 0))) / Real.sqrt 2 -
        inner ℝ (ropeF ω Δ' (rmsNormEpsVec 1 (rectMatToEuclLin (W_Q 0) x_q)))
          (rmsNormEpsVec 1 (rectMatToEuclLin (W_K 0) (x 0))) / Real.sqrt 2| ≤
        |Δ - Δ'| / Real.sqrt 2)

```

### `O36` — O36 (`O35 × O25 × O29 × A35 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **173rd Lean file!**): — `LayerNorm-ε → Muon Linear` Shift-Annihilation Chain, `Muon` `QuickGELU(β)
*File*: `TheoryLab/NNSubRiemannian/O36MuonLayerNormQuickGELUAndALiBi.lean` (340 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem muon_layernorm_linear_jacobian_chain {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hd : 1 ≤ d) (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let xc := meanCenter35 x
    let vc := meanCenter35 v
    let rc := Real.sqrt (‖xc‖ ^ 2 + ε)
    let Dln := rc⁻¹ • (vc - ((rc ^ 2)⁻¹ * inner ℝ xc vc) • xc)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Dln
    (∀ t : ℕ, SpecLe (W t) (1 / lam)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun τ : ℝ => rectMatToEuclLin (W t) (layerNormEps35 ε (x + τ • v))) (Dlin t) 0) ∧
    (∀ c : ℝ, v = c • onesVec35 d → ∀ t : ℕ, Dlin t = 0) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v‖ / (lam * rc)) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v‖ / (lam * Real.sqrt ε))

theorem muon_quickgelu_mlp_lipschitz_and_relu_gap {d d_ff : ℕ}
    (W_1 U_1 : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_2 U_2 : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_1 lam_1 R_1 η_2 lam_2 R_2 β : ℝ}
    (hη_1 : 0 < η_1) (hlam_1 : 0 < lam_1) (hηlam_1 : η_1 * lam_1 ≤ 1)
    (hW10 : SpecLe (W_1 0) R_1) (hR1 : R_1 ≤ 1 / lam_1) (hU1 : ∀ t, SpecLe (U_1 t) 1)
    (hstep1 : ∀ t, W_1 (t + 1) = (1 - η_1 * lam_1) • W_1 t + η_1 • U_1 t)
    (hη_2 : 0 < η_2) (hlam_2 : 0 < lam_2) (hηlam_2 : η_2 * lam_2 ≤ 1)
    (hW20 : SpecLe (W_2 0) R_2) (hR2 : R_2 ≤ 1 / lam_2) (hU2 : ∀ t, SpecLe (U_2 t) 1)
    (hstep2 : ∀ t, W_2 (t + 1) = (1 - η_2 * lam_2) • W_2 t + η_2 • U_2 t)
    (hβ : 0 < β) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let mlpQG : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t x => rectMatToEuclLin (W_2 t)
        (e fun k => quickGelu35 β (rectMatToEuclLin (W_1 t) x k))
    let mlpReLU : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t x => rectMatToEuclLin (W_2 t)
        (e fun k => max (rectMatToEuclLin (W_1 t) x k) 0)
    (∀ t : ℕ, SpecLe (W_1 t) (1 / lam_1) ∧ SpecLe (W_2 t) (1 / lam_2)) ∧
    (∀ t : ℕ, ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖mlpQG t x - mlpQG t y‖ ≤ (5 / 4) / (lam_1 * lam_2) * ‖x - y‖) ∧
    (∀ t : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖mlpQG t x - mlpReLU t x‖ ≤ Real.sqrt (d_ff : ℝ) / (lam_2 * β))

theorem muon_alibi_swa_slope_jacobian_bound {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 R_x : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos z₀ : Fin T → ℝ) (m δ_m : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hpos : ∀ j ∈ swaWin W i, 0 ≤ pos i - pos j ∧ pos i - pos j ≤ (W : ℝ))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let z_m : Fin T → ℝ := fun j => z₀ j - m * (pos i - pos j)
    let u : Fin T → ℝ := fun j => -(δ_m * (pos i - pos j))
    let p : Fin T → ℝ := swaCausalSmax W z_m i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) := fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) := fun t => ∑ j ∈ Win, (p j * (u j - μ)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (1 / lam_v)) ∧
    (∀ t : ℕ, HasDerivAt (fun τ : ℝ =>
      swaCausalAttnOut W (fun j => z₀ j - (m + τ * δ_m) * (pos i - pos j)) (V t) i) (Dout t) 0) ∧
    (∀ t : ℕ,
      ‖Dout t‖ ≤ (R_x * (W : ℝ) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (Real.sqrt 2 * lam_v)) * |δ_m|)

theorem muon_ln_qg_alibi_o36_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbed32O36
    let W1 : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbed32O36
    let W2 : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ => (2 : ℝ) • rectProj23O36
    (let x : EuclideanSpace ℝ (Fin 2) := 0
     let v : EuclideanSpace ℝ (Fin 2) := onesVec35 2
     let rc := Real.sqrt (‖meanCenter35 x‖ ^ 2 + 1)
     let Dln := rc⁻¹ • (meanCenter35 v - ((rc ^ 2)⁻¹ * inner ℝ (meanCenter35 x) (meanCenter35 v)) • meanCenter35 x)
     ∀ t : ℕ, rectMatToEuclLin (W t) Dln = 0) ∧
    (∀ t : ℕ, ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖rectMatToEuclLin (W2 t) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 t) x k)) -
        rectMatToEuclLin (W2 t) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 t) y k))‖ ≤
        (5 / 2) * ‖x - y‖ ∧
      ‖rectMatToEuclLin (W2 t) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 t) x k)) -
        rectMatToEuclLin (W2 t) (e3 fun k => max (rectMatToEuclLin (W1 t) x k) 0)‖ ≤
        (20 / 17) * Real.sqrt 3) ∧
    (let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
     let z₀ : Fin 5 → ℝ := fun _ => 0
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let Win := swaWin (T := 5) 1 3
     let z_m : Fin 5 → ℝ := fun j => z₀ j - (1 / 2) * (pos 3 - pos j)
     let u : Fin 5 → ℝ := fun j => -((1 : ℝ) * (pos 3 - pos j))
     let p := swaCausalSmax 1 z_m 3
     let μ := ∑ j ∈ Win, p j * u j
     ∀ t : ℕ, ‖∑ j ∈ Win, (p j * (u j - μ)) • rectMatToEuclLin (W t) (x j)‖ ≤ 2)

```

### `O37` — O37 (`O-8` | Level-2 Frontier: RL Policy-Gradient, Trust-Region Monotonic Improvement & Reward Hacking): — Exact Performance-Difference Lemma, KL-Mirror Symmetric Ascent & Goodhart
*File*: `TheoryLab/NNSubRiemannian/O37RLPolicyGradAndGoodhart.lean` (701 lines | 5 theorems, 3 lemmas, 6 defs)

```lean
theorem performance_difference_lemma [Fintype S] [Fintype A]
    (r : S → A → ℝ) (P : S → A → S → ℝ) (μ : S → ℝ) (_π π' : S → A → ℝ) (γ : ℝ)
    (V d : S → ℝ)
    (hπ'_sum : ∀ s, ∑ a : A, π' s a = 1)
    (hocc : ∀ s', d s' = μ s' + γ * ∑ s : S, d s * ∑ a : A, π' s a * P s a s') :
    let Q : S → A → ℝ := fun s a => r s a + γ * ∑ s' : S, P s a s' * V s'
    let adv : S → A → ℝ := fun s a => Q s a - V s
    let J' : ℝ := ∑ s : S, d s * ∑ a : A, π' s a * r s a
    let J : ℝ := ∑ s : S, μ s * V s
    J' - J = ∑ s : S, d s * ∑ a : A, π' s a * adv s a

theorem finite_horizon_performance_difference [Fintype S] [Fintype A]
    (r : S → A → ℝ) (P : S → A → S → ℝ) (μ : S → ℝ) (π π' : S → A → ℝ) (γ : ℝ)
    (hπ'_sum : ∀ s, ∑ a : A, π' s a = 1) (T : ℕ) :
    (∑ s : S, μ s * finiteValue r P π' γ T s) - (∑ s : S, μ s * finiteValue r P π γ T s) =
      ∑ t ∈ Finset.range T, γ ^ t * ∑ s : S, stateDist μ P π' t s *
        ∑ a : A, π' s a *
          (r s a + γ * (∑ s' : S, P s a s' * finiteValue r P π γ (T - 1 - t) s') -
            finiteValue r P π γ (T - t) s)

theorem kl_mirror_policy_improvement [Fintype A] [Nonempty A]
    (π r : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : ∑ a : A, π a = 1) {η : ℝ} (hη : 0 < η) :
    let π' := tiltedPolicy π r η
    let Z := tiltedZ π r η
    (∀ a, 0 < π' a) ∧ (∑ a : A, π' a = 1) ∧
    klDiv π' π = η * expect π' r - Real.log Z ∧
    klDiv π π' = Real.log Z - η * expect π r ∧
    klDiv π' π + klDiv π π' = η * (expect π' r - expect π r) ∧
    expect π' r - expect π r = (1 / η) * (klDiv π' π + klDiv π π') ∧
    expect π r ≤ expect π' r ∧
    (expect π r < expect π' r ↔ ∃ a b : A, r a ≠ r b) ∧
    (∀ q : A → ℝ, (∀ a, 0 ≤ q a) → (∑ a : A, q a = 1) →
      expect q r - (1 / η) * klDiv q π = (1 / η) * Real.log Z - (1 / η) * klDiv q π' ∧
      expect q r - (1 / η) * klDiv q π ≤ (1 / η) * Real.log Z ∧
      (expect q r - (1 / η) * klDiv q π = (1 / η) * Real.log Z ↔ q = π'))

theorem goodhart_reward_hacking_dichotomy [Fintype A] [Nonempty A]
    (πRef rTrue rHat : A → ℝ) (hπ : ∀ a, 0 < πRef a) (hsum : ∑ a : A, πRef a = 1) :
    let baseT := expect πRef rTrue
    let baseH := expect πRef rHat
    let cov := expect πRef (fun a => (rTrue a - baseT) * (rHat a - baseH))
    HasDerivAt (fun u : ℝ => expect (tiltedPolicy πRef rHat u) rTrue) cov 0 ∧
    (0 < cov → ∃ βStar > 0, ∀ β ≥ βStar,
      baseT < expect (tiltedPolicy πRef rHat (1 / β)) rTrue) ∧
    (∀ aHat : A, (∀ a : A, a ≠ aHat → rHat a < rHat aHat) →
      Tendsto (fun β : ℝ => expect (tiltedPolicy πRef rHat (1 / β)) rTrue)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (rTrue aHat)) ∧
      (rTrue aHat < baseT → ∃ β0 > 0, ∀ β ∈ Set.Ioo 0 β0,
        expect (tiltedPolicy πRef rHat (1 / β)) rTrue < baseT))

theorem rl_goodhart_o37_witness :
    let πRef : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let rTrue : Fin 3 → ℝ := ![3, 0, -1]
    let rHat : Fin 3 → ℝ := ![2, -2, 3]
    expect πRef rTrue = 2 / 3 ∧
    expect πRef (fun a => (rTrue a - 2 / 3) * (rHat a - 1)) = 1 / 3 ∧
    Tendsto (fun β : ℝ => expect (tiltedPolicy πRef rHat (1 / β)) rTrue)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) ∧
    2 / 3 < expect (tiltedPolicy πRef rHat (1 / 40)) rTrue ∧
    expect (tiltedPolicy πRef rHat 2) rTrue < 2 / 3 ∧
    (let π2 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let r2 : Fin 2 → ℝ := ![0, 1]
     let π2' := tiltedPolicy π2 r2 1
     klDiv π2' π2 + klDiv π2 π2' = expect π2' r2 - 1 / 2 ∧
     1 / 2 < expect π2' r2)

```

### `O38` — O38 (`O-7` | Level-2 Frontier): Fisher-Rao Natural Gradient Invariance, Gauss-Newton vs. Hessian PSD Gap & K-FAC
*File*: `TheoryLab/NNSubRiemannian/O38NaturalGradGaussNewtonAndKFAC.lean` (272 lines | 4 theorems, 0 lemmas, 3 defs)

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

### `O39` — O39 (`O-6` | Level-2 Frontier: SDE / Fokker-Planck & Continuous-vs-Discrete Stochastic Dynamics): — Anisotropic Discrete-SGD Stationary Covariance, Continuous OU Fokker-Planck PDE 
*File*: `TheoryLab/NNSubRiemannian/O39AnisotropicSGDDiffusion.lean` (1512 lines | 7 theorems, 0 lemmas, 18 defs)

```lean
theorem discrete_sgd_lyapunov_exact_and_convergence {n : ℕ}
    (H Q SigmaM : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (η : ℝ)
    (hEig : IsOrthEigen H Q lam) (hSigmaM : IsSymmMat SigmaM) (hη : 0 < η)
    (hpos : ∀ i, 0 < lam i) (hstab : ∀ i, η * lam i < 2) :
    let Cinf := discreteCovFromBasis Q lam SigmaM η
    IsSymmMat Cinf ∧
    IsDiscreteLyapSol H SigmaM η Cinf ∧
    (∀ C, IsDiscreteLyapSol H SigmaM η C → C = Cinf) ∧
    (∀ i, (Qᵀ * Cinf * Q) i i = discModeCov η (lam i) ((Qᵀ * SigmaM * Q) i i)) ∧
    (∀ C₀ t i j,
      (Qᵀ * (discreteLyapSeq H SigmaM η C₀ t - Cinf) * Q) i j =
        ((1 - η * lam i) * (1 - η * lam j)) ^ t * (Qᵀ * (C₀ - Cinf) * Q) i j) ∧
    (∀ C₀ i j, Filter.Tendsto (fun t => discreteLyapSeq H SigmaM η C₀ t i j) atTop (nhds (Cinf i j))) ∧
    (IsPSDMat SigmaM → IsPSDMat Cinf) ∧
    (IsSPDMat SigmaM → IsSPDMat Cinf)

theorem exists_unique_discrete_sgd_stationary_cov {n : ℕ}
    (H SigmaM : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (hH_spd : IsSPDMat H) (hH_upper : ∀ v : Fin n → ℝ, v ≠ 0 → η * dotProduct v (H *ᵥ v) < 2 * dotProduct v v)
    (hSigmaM : IsPSDMat SigmaM) (hη : 0 < η) :
    ∃! C : Matrix (Fin n) (Fin n) ℝ, IsDiscreteLyapSol H SigmaM η C ∧ IsPSDMat C

theorem gaussian_fokker_planck_pde_identity {n : ℕ}
    (H SigmaM P : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (hP : IsSymmMat P) (θ : Fin n → ℝ) :
    let p := gaussianDensity P
    let e := fun (k : Fin n) (s : ℝ) => θ + s • (Pi.single k (1 : ℝ) : Fin n → ℝ)
    let d1 := fun (k : Fin n) (x : Fin n → ℝ) => -(P *ᵥ x) k * p x
    (∀ k, HasDerivAt (fun s => p (e k s)) (d1 k θ) 0) ∧
    (∀ i, HasDerivAt (fun s => (H *ᵥ e i s) i * p (e i s))
      ((H i i - (H *ᵥ θ) i * (P *ᵥ θ) i) * p θ) 0) ∧
    (∀ i j, HasDerivAt (fun s => d1 i (e j s))
      ((-P i j + (P *ᵥ θ) i * (P *ᵥ θ) j) * p θ) 0) ∧
    (∑ i : Fin n, (H i i - (H *ᵥ θ) i * (P *ᵥ θ) i) * p θ) +
      (η / 2) * (∑ i : Fin n, ∑ j : Fin n, SigmaM i j * ((-P i j + (P *ᵥ θ) i * (P *ᵥ θ) j) * p θ)) =
      fpResidual H SigmaM P η θ * p θ

theorem continuous_ou_fokker_planck_and_detailed_balance {n : ℕ}
    (H Q SigmaM : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (η : ℝ)
    (hEig : IsOrthEigen H Q lam) (hSigmaM : IsSymmMat SigmaM) (hη : 0 < η)
    (hpos : ∀ i, 0 < lam i) :
    let Cou := contCovFromBasis Q lam SigmaM η
    IsSymmMat Cou ∧
    IsContLyapSol H SigmaM η Cou ∧
    (∀ C, IsContLyapSol H SigmaM η C → C = Cou) ∧
    (∀ i j, Filter.Tendsto (fun step => step⁻¹ * discreteCovFromBasis Q lam SigmaM step i j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (contCovFromBasis Q lam SigmaM 1 i j))) ∧
    (∀ i j, 0 < η * lam i → η * lam i < 2 → η * lam j < 2 →
      discPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) =
        ((lam i + lam j) / (lam i + lam j - η * lam i * lam j)) *
          contPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) ∧
      (0 < (Qᵀ * SigmaM * Q) i j →
        contPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) <
          discPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j))) ∧
    (∀ C P, IsSymmMat C → IsSymmMat P → P * C = 1 → C * P = 1 →
      ((∀ θ, fpResidual H SigmaM P η θ = 0) ↔ IsContLyapSol H SigmaM η C) ∧
      (IsContLyapSol H SigmaM η C →
        (fpSkewCurrent H SigmaM C η)ᵀ = -fpSkewCurrent H SigmaM C η ∧
        (∀ θ, dotProduct (P *ᵥ θ) (fpFlux H SigmaM P η θ) = 0) ∧
        (fpSkewCurrent H SigmaM C η = 0 ↔ H * SigmaM = SigmaM * H)))

theorem non_gibbs_effective_temperature_and_fisher_noise {n : ℕ}
    (H Q SigmaM : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (η σSq c : ℝ)
    (hEig : IsOrthEigen H Q lam) (hη : 0 < η) (hpos : ∀ i, 0 < lam i) :
    (let Cgibbs := contCovFromBasis Q lam (σSq • 1) η
     (∀ i, lam i * (Qᵀ * Cgibbs * Q) i i = η * σSq / 2) ∧
     (∀ i j, i ≠ j → (Qᵀ * Cgibbs * Q) i j = 0) ∧
     fpSkewCurrent H (σSq • 1) Cgibbs η = 0) ∧
    (∀ i j,
      lam i * (Qᵀ * contCovFromBasis Q lam SigmaM η * Q) i i =
        lam j * (Qᵀ * contCovFromBasis Q lam SigmaM η * Q) j j ↔
      (Qᵀ * SigmaM * Q) i i = (Qᵀ * SigmaM * Q) j j) ∧
    (0 < σSq → ∀ i j, η * lam i < 2 → η * lam j < 2 →
      (lam i * discModeCov η (lam i) σSq = lam j * discModeCov η (lam j) σSq ↔
        lam i = lam j) ∧
      (lam i < lam j →
        lam i * discModeCov η (lam i) σSq < lam j * discModeCov η (lam j) σSq ∧
        (lam j * discModeCov η (lam j) σSq) / (lam i * discModeCov η (lam i) σSq) =
          (2 - η * lam i) / (2 - η * lam j))) ∧
    (contCovFromBasis Q lam (c • H) η = (η * c / 2) • 1 ∧
     (∀ i, lam i * (Qᵀ * contCovFromBasis Q lam (c • H) η * Q) i i = (η * c / 2) * lam i) ∧
     (∀ i, η * lam i < 2 →
       (Qᵀ * discreteCovFromBasis Q lam (c • H) η * Q) i i = η * c / (2 - η * lam i)))

theorem linear_scaling_rule_and_finite_batch_breakdown {n : ℕ}
    (H Q SigmaM : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (κ : ℝ)
    (hEig : IsOrthEigen H Q lam) (hκ : 0 < κ) (hpos : ∀ i, 0 < lam i) :
    (∀ B : ℝ, 0 < B →
      contCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B) = contCovFromBasis Q lam SigmaM κ) ∧
    (∀ B : ℝ, 0 < B → (∀ i, κ * B * lam i < 2) →
      (∀ i, (Qᵀ * discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B) * Q) i i =
        κ * (Qᵀ * SigmaM * Q) i i / (lam i * (2 - κ * B * lam i))) ∧
      expectedExcessLoss H (discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B)) =
        (1 / 2 : ℝ) * ∑ i : Fin n, κ * (Qᵀ * SigmaM * Q) i i / (2 - κ * B * lam i)) ∧
    (∀ i B₁ B₂, 0 < B₁ → B₁ < B₂ → κ * B₂ * lam i < 2 → 0 < (Qᵀ * SigmaM * Q) i i →
      discModeCov (κ * B₁) (lam i) (B₁⁻¹ * (Qᵀ * SigmaM * Q) i i) <
        discModeCov (κ * B₂) (lam i) (B₂⁻¹ * (Qᵀ * SigmaM * Q) i i)) ∧
    (∀ i, 0 < (Qᵀ * SigmaM * Q) i i →
      Filter.Tendsto
        (fun B : ℝ => discModeCov (κ * B) (lam i) (B⁻¹ * (Qᵀ * SigmaM * Q) i i))
        (nhdsWithin (2 / (κ * lam i)) (Set.Iio (2 / (κ * lam i)))) atTop ∧
      (∀ B : ℝ, 2 / (κ * lam i) ≤ B → 1 ≤ |1 - κ * B * lam i|))

theorem anisotropic_sgd_diffusion_o39_witness :
    let lam : Fin 2 → ℝ := ![1, 10]
    let H1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal lam
    let SigmaM1 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Cou1 := contCovFromBasis 1 lam SigmaM1 (1 / 10)
    let Cdisc1 := discreteCovFromBasis 1 lam SigmaM1 (1 / 10)
    (Cou1 0 0 = 1 / 20 ∧ Cou1 1 1 = 1 / 200 ∧
     lam 0 * Cou1 0 0 = 1 / 20 ∧ lam 1 * Cou1 1 1 = 1 / 20 ∧
     fpSkewCurrent H1 SigmaM1 Cou1 (1 / 10) = 0 ∧
     expectedExcessLoss H1 Cou1 = 1 / 20) ∧
    (Cdisc1 0 0 = 1 / 19 ∧ Cdisc1 1 1 = 1 / 100 ∧
     lam 0 * Cdisc1 0 0 = 1 / 19 ∧ lam 1 * Cdisc1 1 1 = 1 / 10 ∧
     (lam 1 * Cdisc1 1 1) / (lam 0 * Cdisc1 0 0) = 19 / 10 ∧
     expectedExcessLoss H1 Cdisc1 = 29 / 380 ∧
     expectedExcessLoss H1 Cdisc1 / expectedExcessLoss H1 Cou1 = 29 / 19) ∧
    (discModeCov ((1 / 100 : ℝ) * 1) 10 (1⁻¹ * 1) = 1 / 1900 ∧
     discModeCov ((1 / 100 : ℝ) * 10) 10 (10⁻¹ * 1) = 1 / 1000 ∧
     discModeCov ((1 / 100 : ℝ) * 10) 10 (10⁻¹ * 1) /
       discModeCov ((1 / 100 : ℝ) * 1) 10 (1⁻¹ * 1) = 19 / 10 ∧
     (2 : ℝ) / ((1 / 100 : ℝ) * 10) = 20) ∧
    (let H2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
     let SigmaM2 : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
     let Cou2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1 / 3], ![1 / 3, 1 / 2]]
     let P2 : Matrix (Fin 2) (Fin 2) ℝ := ![![9 / 7, -6 / 7], ![-6 / 7, 18 / 7]]
     H2 * SigmaM2 ≠ SigmaM2 * H2 ∧
     IsContLyapSol H2 SigmaM2 1 Cou2 ∧
     P2 * Cou2 = 1 ∧ Cou2 * P2 = 1 ∧
     (∀ θ : Fin 2 → ℝ, fpResidual H2 SigmaM2 P2 1 θ = 0) ∧
     fpSkewCurrent H2 SigmaM2 Cou2 1 = ![![0, 1 / 6], ![-1 / 6, 0]] ∧
     fpSkewCurrent H2 SigmaM2 Cou2 1 ≠ 0)

```

### `O40` — O40 (`O-9` | Level-2 Frontier: Non-Convex Saddle Escape, Perturbed GD & Distributed Optimization): — Strict-Saddle Perturbed-GD Escape, Local-SGD / DiLoCo Client-Drift Tradeoff, — 
*File*: `TheoryLab/NNSubRiemannian/O40SaddleEscapeDiLoCoAndAsyncSGD.lean` (1425 lines | 6 theorems, 0 lemmas, 14 defs)

```lean
theorem strict_saddle_trap_and_pgd_escape {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hU : U.transpose * U = 1)
    (γ L η r R : ℝ) (hγ : 0 < γ) (hL : 0 < L) (hη : 0 < η) (hηL : η * L < 2)
    (hlam0 : lam 0 = -γ) (hlam_pos : ∀ i : Fin (n + 1), i ≠ 0 → 0 ≤ lam i ∧ lam i ≤ L)
    (hr : 0 < r) (hrR : r ≤ R) :
    (∀ x₀ : Fin (n + 1) → ℝ, (U.transpose.mulVec x₀) 0 = 0 →
      ∀ t : ℕ,
        (U.transpose.mulVec ((orthSaddleStep η lam U)^[t] x₀)) 0 = 0 ∧
        0 ≤ orthSaddleLoss lam U ((orthSaddleStep η lam U)^[t] x₀)) ∧
    (let T : ℕ := Nat.ceil (Real.log (R / r) / Real.log (1 + η * γ))
     (T : ℝ) < Real.log (R / r) / Real.log (1 + η * γ) + 1 ∧
     (η * γ ≤ 1 → (T : ℝ) ≤ (2 / (η * γ)) * Real.log (R / r) + 1) ∧
     (1 ≤ T → (1 + η * γ) ^ (T - 1) < R / r) ∧
     ∀ x₀ : Fin (n + 1) → ℝ, r ≤ |(U.transpose.mulVec x₀) 0| →
       R ≤ |(U.transpose.mulVec ((orthSaddleStep η lam U)^[T] x₀)) 0| ∧
       orthSaddleLoss lam U ((orthSaddleStep η lam U)^[T] x₀) ≤
         orthSaddleLoss lam U x₀ - (γ / 2) * (R ^ 2 - r ^ 2))

theorem diloco_local_sgd_drift_tradeoff {M : ℕ} (hM : 0 < M)
    (lam η : ℝ) (hlam : 0 < lam) (hη : 0 < η) (hηlam : η * lam < 1)
    (xStar : Fin M → E) (x₀ : E) :
    let q : ℝ := 1 - η * lam
    let xBar : E := workerMean xStar
    let ζ2 : ℝ := workerDisp xStar
    let w : ℕ → Fin M → E := fun h m => (localQuadStep η lam (xStar m))^[h] x₀
    let wBar : ℕ → E := fun h => workerMean (w h)
    let D : ℕ → ℝ := fun h => workerDisp (w h)
    (∀ h m, w h m = q ^ h • x₀ + (1 - q ^ h) • xStar m) ∧
    (∀ h, wBar h = q ^ h • x₀ + (1 - q ^ h) • xBar) ∧
    (∀ h, D h = (1 - q ^ h) ^ 2 * ζ2) ∧
    (0 < ζ2 → ∀ h₁ h₂ : ℕ, h₁ < h₂ → D h₁ < D h₂) ∧
    Tendsto D atTop (nhds ζ2) ∧
    (∀ H : ℕ, (1 / (M : ℝ)) * ∑ m : Fin M, globalQuadLoss lam xStar (w H m) =
      globalQuadLoss lam xStar (wBar H) + (lam / 2) * D H) ∧
    (∀ H : ℕ, 1 ≤ H →
      let sH : ℝ := 1 - q ^ H
      let outerStep : ℝ → E → E := fun α x =>
        x + α • (workerMean (fun m => (localQuadStep η lam (xStar m))^[H] x) - x)
      (∀ α x, outerStep α x - xBar = (1 - α * sH) • (x - xBar)) ∧
      (∀ α : ℝ, ∀ R : ℕ,
        ‖(outerStep α)^[R] x₀ - xBar‖ = |1 - α * sH| ^ R * ‖x₀ - xBar‖) ∧
      (∀ α : ℝ, |1 - α * sH| < 1 ↔ 0 < α ∧ α < 2 / sH) ∧
      (outerStep (1 / sH) x₀ = xBar))

theorem async_sgd_tau0_and_tau1_iff (s : ℝ) :
    ((∀ x₀ : ℝ, Tendsto (fun t : ℕ => (1 - s) ^ t * x₀) atTop (nhds 0)) ↔ 0 < s ∧ s < 2) ∧
    (s = 2 → ∀ t : ℕ, (1 - s) ^ t = (-1 : ℝ) ^ t) ∧
    (2 < s → ∀ x₀ : ℝ, x₀ ≠ 0 → Tendsto (fun t : ℕ => |(1 - s) ^ t * x₀|) atTop atTop) ∧
    (∀ x₀ x₁ : ℝ, ∀ t : ℕ,
      stale1Quad s (stale1Rec s x₀ x₁ (t + 1)) (stale1Rec s x₀ x₁ t) =
        s ^ t * stale1Quad s x₁ x₀) ∧
    ((∀ x₀ x₁ : ℝ, Tendsto (stale1Rec s x₀ x₁) atTop (nhds 0)) ↔ 0 < s ∧ s < 1) ∧
    (s = 1 → ∀ x₀ x₁ : ℝ, ∀ t : ℕ,
      stale1Rec s x₀ x₁ (t + 3) = -stale1Rec s x₀ x₁ t ∧
      stale1Rec s x₀ x₁ (t + 6) = stale1Rec s x₀ x₁ t) ∧
    (1 < s → ∀ x₀ x₁ : ℝ, (x₀ ≠ 0 ∨ x₁ ≠ 0) →
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ,
        c * s ^ t ≤ (stale1Rec s x₀ x₁ t) ^ 2 + (stale1Rec s x₀ x₁ (t + 1)) ^ 2)

theorem async_sgd_tau2_golden_ratio_iff (s : ℝ) :
    (∀ r : ℝ, r ^ 3 - r ^ 2 + goldenCrit =
      (r + goldenCrit) * (r ^ 2 - (1 + goldenCrit) * r + 1)) ∧
    ((∀ x₀ x₁ x₂ : ℝ, Tendsto (stale2Rec s x₀ x₁ x₂) atTop (nhds 0)) ↔
      0 < s ∧ s < goldenCrit) ∧
    (let x : ℕ → ℝ := fun t => Real.cos ((t : ℝ) * Real.pi / 5)
     (∀ t : ℕ, x (t + 3) = x (t + 2) - goldenCrit * x t) ∧
     (∀ t : ℕ, x (t + 5) = -x t ∧ x (t + 10) = x t) ∧
     (∀ k : ℕ, 1 ≤ k → k < 10 → x k ≠ x 0)) ∧
    (goldenCrit < s → ∃ x₀ x₁ x₂ : ℝ, ¬ Tendsto (stale2Rec s x₀ x₁ x₂) atTop (nhds 0)) ∧
    (goldenCrit < 1 ∧ (1 : ℝ) < 2)

theorem quartic_strict_saddle_nonconvex_bonus (γ L η : ℝ)
    (hγ : 0 < γ) (hL : 0 < L) (hη : 0 < η) (hηL : η * L < 2) (hηγ : η * γ ≤ 1 / 3) :
    (∀ x y : ℝ, -γ ^ 2 / 4 ≤ quarticSaddleLoss γ L x y) ∧
    quarticSaddleLoss γ L (Real.sqrt γ) 0 = -γ ^ 2 / 4 ∧
    quarticSaddleLoss γ L (-Real.sqrt γ) 0 = -γ ^ 2 / 4 ∧
    (∀ y₀ : ℝ, ∀ t : ℕ,
      ((quarticSaddleStep η γ L)^[t] (0, y₀)).1 = 0 ∧
      0 ≤ quarticSaddleLoss γ L ((quarticSaddleStep η γ L)^[t] (0, y₀)).1
        ((quarticSaddleStep η γ L)^[t] (0, y₀)).2) ∧
    (∀ x₀ y₀ : ℝ, 0 < |x₀| → |x₀| < Real.sqrt γ →
      let p₁ := quarticSaddleStep η γ L (x₀, y₀)
      |x₀| < |p₁.1| ∧ p₁.1 ^ 2 < 2 * γ ∧
      (y₀ = 0 → quarticSaddleLoss γ L p₁.1 p₁.2 < 0))

theorem saddle_diloco_async_o40_witness :
    (let lam : Fin 2 → ℝ := ![-1, 2]
     let x₀ : Fin 2 → ℝ := ![1 / 10, 1]
     orthSaddleLoss lam 1 ((orthSaddleStep (1 / 2) lam 1)^[6] x₀) ≤
       orthSaddleLoss lam 1 x₀ - 99 / 200 ∧
     1 ≤ |(1 + (1 / 2 : ℝ) * 1) ^ 6 * (1 / 10 : ℝ)|) ∧
    (let xStar : Fin 2 → ℝ := ![2, -2]
     workerDisp (fun m => (localQuadStep (1 / 2) 1 (xStar m))^[1] (0 : ℝ)) = 1 ∧
     workerDisp (fun m => (localQuadStep (1 / 2) 1 (xStar m))^[2] (0 : ℝ)) = 9 / 4 ∧
     workerDisp (fun m => (localQuadStep (1 / 2) 1 (xStar m))^[3] (0 : ℝ)) = 49 / 16 ∧
     (1 / (1 - (1 - (1 / 2 : ℝ) * 1) ^ 2) : ℝ) = 4 / 3) ∧
    (stale1Rec 1 1 0 0 = 1 ∧ stale1Rec 1 1 0 1 = 0 ∧ stale1Rec 1 1 0 2 = -1 ∧
     stale1Rec 1 1 0 3 = -1 ∧ stale1Rec 1 1 0 4 = 0 ∧ stale1Rec 1 1 0 5 = 1 ∧
     stale1Rec 1 1 0 6 = 1) ∧
    (1 / 2 < goldenCrit ∧ goldenCrit < 1 ∧ (1 : ℝ) < 2 ∧
     ∀ r : ℝ, r ^ 3 - r ^ 2 + goldenCrit =
       (r + goldenCrit) * (r ^ 2 - (1 + goldenCrit) * r + 1))

```

### `O41` — O41 (`O-8` | Level-2 Deepening toward `SOLID`: RL, Post-Training & Preference Optimization Geometry): — Off-Policy Importance-Sampling `χ²` / ESS Horizon Blowup, PPO Clipped Surrog
*File*: `TheoryLab/NNSubRiemannian/O41OffPolicyISPPOPolicyGradAndRLOO.lean` (691 lines | 4 theorems, 5 lemmas, 9 defs)

```lean
theorem is_variance_chi2_ess_and_horizon_blowup :
    (∀ {n : ℕ} {π μ : Fin n → ℝ} (f : Fin n → ℝ), IsSimplex π → IsPosSimplex μ →
      (∑ i, μ i * ((π i / μ i) * f i) = ∑ i, π i * f i) ∧
      (∑ i, μ i * (π i / μ i - 1) ^ 2 = chi2Div π μ) ∧
      (0 ≤ chi2Div π μ ∧ (chi2Div π μ = 0 ↔ π = μ)) ∧
      (∀ N : ℝ, 0 < N → ess N π μ ≤ N ∧ (ess N π μ = N ↔ π = μ))) ∧
    (∀ {n : ℕ} {π μ : Fin n → ℝ} (hπ : IsSimplex π) (hμ : IsPosSimplex μ) (H : ℕ),
      (∑ seq : Fin H → Fin n, prodDist μ H seq * (prodDist π H seq / prodDist μ H seq) ^ 2) =
        (1 + chi2Div π μ) ^ H) ∧
    (∀ {n : ℕ} {π μ : Fin n → ℝ} (hπ : IsSimplex π) (hμ : IsPosSimplex μ), π ≠ μ →
      Tendsto (fun H : ℕ => (1 + chi2Div π μ) ^ H) atTop atTop ∧
      (∀ N : ℝ, Tendsto (fun H : ℕ => N / (1 + chi2Div π μ) ^ H) atTop (nhds 0))) ∧
    (∀ {n : ℕ} {π μ : Fin n → ℝ}, IsSimplex π → IsPosSimplex μ →
      2 * (tvDist π μ) ^ 2 ≤ chi2Div π μ ∧
      klDiv π μ ≤ Real.log (1 + chi2Div π μ) ∧
      Real.log (1 + chi2Div π μ) ≤ chi2Div π μ)

theorem ppo_clipped_surrogate_and_trust_region :
    (∀ ε r A : ℝ, ppoClip ε r A ≤ r * A) ∧
    (∀ ε r A : ℝ, 0 < ε →
      ((1 - ε < r ∧ r < 1 + ε) →
        ppoClip ε r A = r * A ∧ HasDerivAt (fun x => ppoClip ε x A) A r) ∧
      ((0 < A ∧ 1 + ε < r) →
        ppoClip ε r A = (1 + ε) * A ∧ HasDerivAt (fun x => ppoClip ε x A) 0 r) ∧
      ((A < 0 ∧ r < 1 - ε) →
        ppoClip ε r A = (1 - ε) * A ∧ HasDerivAt (fun x => ppoClip ε x A) 0 r) ∧
      ((0 < A ∧ r < 1 - ε) →
        ppoClip ε r A = r * A ∧ HasDerivAt (fun x => ppoClip ε x A) A r) ∧
      ((A < 0 ∧ 1 + ε < r) →
        ppoClip ε r A = r * A ∧ HasDerivAt (fun x => ppoClip ε x A) A r)) ∧
    (∀ {n : ℕ} {π' π : Fin n → ℝ} (ε : ℝ),
      0 ≤ ε → IsSimplex π' → IsPosSimplex π → (∀ i, |π' i / π i - 1| ≤ ε) →
      tvDist π' π ≤ ε / 2 ∧ chi2Div π' π ≤ ε ^ 2 ∧
      klDiv π' π ≤ Real.log (1 + ε ^ 2) ∧ Real.log (1 + ε ^ 2) ≤ ε ^ 2) ∧
    (∀ {S A : ℕ} (P : Fin S → Fin A → Fin S → ℝ) (μ : Fin S → ℝ)
      (π π' : Fin S → Fin A → ℝ) (dπ dπ' : Fin S → ℝ) (Aπ : Fin S → Fin A → ℝ)
      (γ δ M : ℝ),
      0 ≤ γ → γ < 1 → 0 ≤ M →
      (∀ s a s', 0 ≤ P s a s') → (∀ s a, ∑ s', P s a s' = 1) →
      (∀ s, IsSimplex (π s) ∧ IsSimplex (π' s)) →
      IsSimplex dπ → IsSimplex dπ' →
      (∀ s', dπ s' = (1 - γ) * μ s' + γ * ∑ s, dπ s * ∑ a, π s a * P s a s') →
      (∀ s', dπ' s' = (1 - γ) * μ s' + γ * ∑ s, dπ' s * ∑ a, π' s a * P s a s') →
      (∀ s, tvDist (π' s) (π s) ≤ δ) →
      (∀ s a, |Aπ s a| ≤ M) →
      (∑ s, |dπ' s - dπ s| ≤ 2 * γ * δ / (1 - γ)) ∧
      ((∑ s, dπ' s * ∑ a, π' s a * Aπ s a) / (1 - γ) -
       (∑ s, dπ s * ∑ a, π' s a * Aπ s a) / (1 - γ) ≥ -(2 * M * γ * δ / (1 - γ) ^ 2)))

theorem reinforce_optimal_baseline_and_rloo :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
      (p : Fin n → ℝ) (g : Fin n → E) (R : Fin n → ℝ),
      ∑ i, p i • g i = 0 →
      (∀ b : ℝ, ∑ i, p i • ((R i - b) • g i) = ∑ i, p i • (R i • g i)) ∧
      (0 < ∑ i, p i * ‖g i‖ ^ 2 →
        let bStar := (∑ i, p i * (R i * ‖g i‖ ^ 2)) / (∑ i, p i * ‖g i‖ ^ 2)
        ∀ b : ℝ,
          ∑ i, p i * ‖(R i - b) • g i‖ ^ 2 =
            ∑ i, p i * ‖(R i - bStar) • g i‖ ^ 2 + (b - bStar) ^ 2 * ∑ i, p i * ‖g i‖ ^ 2 ∧
          ∑ i, p i * ‖(R i - bStar) • g i‖ ^ 2 ≤ ∑ i, p i * ‖(R i - b) • g i‖ ^ 2 ∧
          (∑ i, p i * ‖(R i - b) • g i‖ ^ 2 = ∑ i, p i * ‖(R i - bStar) • g i‖ ^ 2 ↔ b = bStar))) ∧
    (∀ {K : ℕ} (hK : 2 ≤ K) (i : Fin K) (cross : Fin K → Fin K → ℝ) (G : ℝ),
      cross i i = G → (∀ j, j ≠ i → cross j i = 0) →
      let rloo := ∑ j, if j = i then cross j i else -(((K : ℝ) - 1)⁻¹) * cross j i
      let meanBase := ∑ j, (if j = i then (1 : ℝ) else 0) * cross j i - (K : ℝ)⁻¹ * ∑ j, cross j i
      rloo = G ∧ meanBase = (((K : ℝ) - 1) / (K : ℝ)) * G ∧ (G ≠ 0 → meanBase ≠ G))

theorem rl_is_ppo_rloo_o41_witness :
    (let μ : Fin 2 → ℝ := ![9 / 10, 1 / 10];
      let π : Fin 2 → ℝ := ![1 / 2, 1 / 2];
      chi2Div π μ = 16 / 9 ∧
      (∀ N : ℝ, ess N π μ = (9 / 25) * N) ∧
      (1 + chi2Div π μ) ^ 5 = (25 / 9 : ℝ) ^ 5 ∧ (160 : ℝ) < (1 + chi2Div π μ) ^ 5) ∧
    (ppoClip (1 / 5) 2 1 = 6 / 5 ∧ HasDerivAt (fun x => ppoClip (1 / 5) x 1) 0 2 ∧
      ppoClip (1 / 5) 2 (-1) = -2 ∧ HasDerivAt (fun x => ppoClip (1 / 5) x (-1)) (-1) 2 ∧
      (∀ {n : ℕ} {π' π : Fin n → ℝ}, IsSimplex π' → IsPosSimplex π →
        (∀ i, |π' i / π i - 1| ≤ 1 / 5) →
        tvDist π' π ≤ 1 / 10 ∧ chi2Div π' π ≤ 1 / 25 ∧ klDiv π' π ≤ 1 / 25)) ∧
    (let p : Fin 2 → ℝ := ![3 / 4, 1 / 4];
      let g : Fin 2 → ℝ := ![1, -3];
      let R : Fin 2 → ℝ := ![0, 4];
      ∑ i, p i • g i = 0 ∧
      (∑ i, p i * (R i * ‖g i‖ ^ 2)) / (∑ i, p i * ‖g i‖ ^ 2) = 3 ∧
      ∑ i, p i * ‖(R i - 3) • g i‖ ^ 2 = 9 ∧
      ∑ i, p i * ‖(R i - 1) • g i‖ ^ 2 = 21 ∧
      ∑ i, p i * ‖(R i - 0) • g i‖ ^ 2 = 36) ∧
    (let cross : Fin 4 → Fin 4 → ℝ := fun j i => if j = i then 1 else 0;
      (∑ j, if j = (0 : Fin 4) then cross j 0 else -(((4 : ℝ) - 1)⁻¹) * cross j 0) = 1 ∧
      (∑ j, (if j = (0 : Fin 4) then (1 : ℝ) else 0) * cross j 0) -
        (4 : ℝ)⁻¹ * ∑ j, cross j 0 = 3 / 4)

```

### `O42` — O42 (`O-7` | Level-2 Deepening toward `SOLID`: Second-Order, Natural Gradient, K-FAC & Spectral — Preconditioning): — Empirical K-FAC Kronecker-Expectation Error & Van Loan–Pitsian
*File*: `TheoryLab/NNSubRiemannian/O42KFACNewtonSOAPAndRankCollapse.lean` (1026 lines | 4 theorems, 1 lemmas, 10 defs)

```lean
theorem kfac_kronecker_expectation_error_and_nkp :
    (∀ {S₁ S₂ m n : ℕ} (pA : Fin S₁ → ℝ) (pG : Fin S₂ → ℝ)
      (a : Fin S₁ → Fin m → ℝ) (g : Fin S₂ → Fin n → ℝ),
      ∑ s₁ : Fin S₁, pA s₁ = 1 → ∑ s₂ : Fin S₂, pG s₂ = 1 →
      (∑ s₁ : Fin S₁, ∑ s₂ : Fin S₂, (pA s₁ * pG s₂) • (outer (a s₁) ⊗ₖ outer (g s₂))) =
        (∑ s₁ : Fin S₁, pA s₁ • outer (a s₁)) ⊗ₖ (∑ s₂ : Fin S₂, pG s₂ • outer (g s₂)) ∧
      (∑ s₁ : Fin S₁, ∑ s₂ : Fin S₂, (pA s₁ * pG s₂) • outer (a s₁)) =
        ∑ s₁ : Fin S₁, pA s₁ • outer (a s₁) ∧
      (∑ s₁ : Fin S₁, ∑ s₂ : Fin S₂, (pA s₁ * pG s₂) • outer (g s₂)) =
        ∑ s₂ : Fin S₂, pG s₂ • outer (g s₂)) ∧
    (∀ {S m n : ℕ} (p : Fin S → ℝ) (a : Fin S → Fin m → ℝ) (g : Fin S → Fin n → ℝ),
      (kfacEmp p a g - kfacFact p a g).trace =
        (∑ s : Fin S, p s * (dotProduct (a s) (a s) * dotProduct (g s) (g s))) -
        (∑ s : Fin S, p s * dotProduct (a s) (a s)) *
          (∑ s : Fin S, p s * dotProduct (g s) (g s))) ∧
    (∀ {m n : ℕ} (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
      (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      frobSqP (M - A ⊗ₖ B) =
        frobSqP (rearrange M - Matrix.of fun (p : Fin m × Fin m) (q : Fin n × Fin n) => A p.1 p.2 * B q.1 q.2)) ∧
    (∀ {α β : Type*} [Fintype α] [Fintype β] (F K : Matrix α β ℝ),
      0 < frobSqP K →
      let cStar := frobInnerP F K / frobSqP K
      ∀ c : ℝ,
        frobSqP (F - c • K) = frobSqP (F - cStar • K) + (c - cStar) ^ 2 * frobSqP K ∧
        frobSqP (F - cStar • K) ≤ frobSqP (F - c • K))

theorem newton_quadratic_convergence_and_damping_interpolator :
    (∀ {n : ℕ} (J Jinv H Hinv : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ),
      J * Jinv = 1 → Hᵀ = H → H * Hinv = 1 →
      (∀ w : Fin n → ℝ, 0 ≤ dotProduct w (H *ᵥ w)) →
      let gη := Jᵀ *ᵥ g
      let Hηinv := Jinv * Hinv * Jinvᵀ
      dotProduct gη (Hηinv *ᵥ gη) = dotProduct g (Hinv *ᵥ g) ∧
      Real.sqrt (dotProduct gη (Hηinv *ᵥ gη)) = Real.sqrt (dotProduct g (Hinv *ᵥ g)) ∧
      (∀ v : Fin n → ℝ,
        dotProduct g v + (1 / 2 : ℝ) * dotProduct v (H *ᵥ v) =
          -(1 / 2 : ℝ) * dotProduct g (Hinv *ᵥ g) +
          (1 / 2 : ℝ) * dotProduct (v + Hinv *ᵥ g) (H *ᵥ (v + Hinv *ᵥ g)) ∧
        -(1 / 2 : ℝ) * dotProduct g (Hinv *ᵥ g) ≤
          dotProduct g v + (1 / 2 : ℝ) * dotProduct v (H *ᵥ v)) ∧
      dotProduct g (-(Hinv *ᵥ g)) + (1 / 2 : ℝ) * dotProduct (-(Hinv *ᵥ g)) (H *ᵥ (-(Hinv *ᵥ g))) =
        -(1 / 2 : ℝ) * dotProduct g (Hinv *ᵥ g)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (x g step : ℕ → E) (H Hinv : ℕ → E →ₗ[ℝ] E) (xStar : E) {μ M : ℝ},
      0 < μ → 0 < M →
      (∀ k : ℕ, x (k + 1) = x k - step k) →
      (∀ k : ℕ, step k = Hinv k (g k)) →
      (∀ k : ℕ, ∀ v : E, Hinv k (H k v) = v) →
      (∀ k : ℕ, ∀ v : E, ‖Hinv k v‖ ≤ μ⁻¹ * ‖v‖) →
      (∀ k : ℕ, ‖g k - H k (x k - xStar)‖ ≤ (M / 2) * ‖x k - xStar‖ ^ 2) →
      let q := (M / (2 * μ)) * ‖x 0 - xStar‖
      (∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ (M / (2 * μ)) * ‖x k - xStar‖ ^ 2) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤ (2 * μ / M) * q ^ (2 ^ k)) ∧
      (q < 1 → Tendsto (fun k => ‖x k - xStar‖) atTop (𝓝 0))) ∧
    (∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (γ : ℝ),
      Qᵀ * Q = 1 → Q * Qᵀ = 1 → (∀ i : Fin n, 0 < lam i) → 0 < γ →
      let H := Q * Matrix.diagonal lam * Qᵀ
      let Dinv := dampedInv Q lam γ
      (H + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Dinv = 1 ∧
      Dinv * (H + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 ∧
      (∀ (g v : Fin n → ℝ),
        dotProduct g (-(Dinv *ᵥ g)) + (1 / 2 : ℝ) * dotProduct (-(Dinv *ᵥ g)) ((H + γ • 1) *ᵥ (-(Dinv *ᵥ g))) ≤
        dotProduct g v + (1 / 2 : ℝ) * dotProduct v ((H + γ • 1) *ᵥ v)) ∧
      (∀ (lamMin : ℝ), 0 < lamMin → (∀ i : Fin n, lamMin ≤ lam i) → ∀ (dx : Fin n → ℝ),
        let dx1 := dx - Dinv *ᵥ (H *ᵥ dx)
        dotProduct dx1 dx1 ≤ (γ / (lamMin + γ)) ^ 2 * dotProduct dx dx) ∧
      (∀ (γ₂ : ℝ), γ < γ₂ → ∀ (g : Fin n → ℝ), g ≠ 0 →
        dotProduct (dampedInv Q lam γ₂ *ᵥ g) (dampedInv Q lam γ₂ *ᵥ g) <
        dotProduct (Dinv *ᵥ g) (Dinv *ᵥ g)))

theorem shampoo_soap_polar_equivalence_and_adam_rank_collapse :
    (∀ {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
      (σ : Fin r → ℝ),
      Uᵀ * U = 1 → Vᵀ * V = 1 → (∀ i : Fin r, 0 < σ i) →
      let G := U * Matrix.diagonal σ * Vᵀ
      let L := G * Gᵀ
      let R := Gᵀ * G
      let Linv4 := U * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * Uᵀ
      let Rinv4 := V * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * Vᵀ
      (Linv4 * Linv4) * (Linv4 * Linv4) * L = U * Uᵀ ∧
      (Rinv4 * Rinv4) * (Rinv4 * Rinv4) * R = V * Vᵀ ∧
      Linv4 * G * Rinv4 = U * Vᵀ) ∧
    (∀ {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
      (G : Matrix (Fin m) (Fin n) ℝ),
      Uᵀ * U = 1 → U * Uᵀ = 1 → Vᵀ * V = 1 → V * Vᵀ = 1 →
      frobSqP (Uᵀ * G * V) = frobSqP G ∧
      (∀ c : ℝ, 0 < c → U * signMat (Uᵀ * (c • G) * V) * Vᵀ = U * signMat (Uᵀ * G * V) * Vᵀ)) ∧
    (∀ {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ),
      Uᵀ * U = 1 → Vᵀ * V = 1 → (∀ i : Fin d, 0 < σ i) →
      U * signMat (Uᵀ * (U * Matrix.diagonal σ * Vᵀ) * V) * Vᵀ = U * Vᵀ) ∧
    (rot45ᵀ * rot45 = 1 ∧ rot45 * rot45ᵀ = 1 ∧
      gradRot45 = rot45 * Matrix.diagonal ![(10 : ℝ), 1] * rot45ᵀ ∧
      gradRot45.det = 10 ∧ gradRot45.rank = 2 ∧
      signMat gradRot45 = !![1, 1; 1, 1] ∧
      (signMat gradRot45).det = 0 ∧ (signMat gradRot45).rank = 1 ∧
      signMat gradRot45 *ᵥ ![-1, (1 : ℝ)] = 0 ∧
      let Linv4 := rot45 * Matrix.diagonal (fun i => (Real.sqrt (![(10 : ℝ), 1] i))⁻¹) * rot45ᵀ
      Linv4 * gradRot45 * Linv4 = 1 ∧
      rot45 * signMat (rot45ᵀ * gradRot45 * rot45) * rot45ᵀ = 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2)

theorem kfac_newton_soap_o42_witness :
    (let p : Fin 4 → ℝ := fun _ => 1 / 4
     let a : Fin 4 → Fin 2 → ℝ := ![![2, 0], ![-2, 0], ![0, 1], ![0, -1]]
     let g : Fin 4 → Fin 2 → ℝ := ![![2, 0], ![-2, 0], ![0, 1], ![0, -1]]
     (∑ s : Fin 4, p s = 1) ∧
     (∑ s : Fin 4, p s • a s = 0) ∧
     (∑ s : Fin 4, p s • g s = 0) ∧
     (kfacEmp p a g - kfacFact p a g).trace = 9 / 4 ∧
     0 < frobSqP (kfacEmp p a g - kfacFact p a g)) ∧
    ((let f' : ℝ → ℝ := fun x => x + x ^ 2 / 2
      let f'' : ℝ → ℝ := fun x => 1 + x
      let x1 : ℝ := (1 / 4 : ℝ) - f' (1 / 4) / f'' (1 / 4)
      (∀ t : ℝ, HasDerivAt f' (f'' t) t) ∧
      x1 = 1 / 40 ∧ |x1| ≤ 1 * (1 / 4 : ℝ) ^ 2)) ∧
    (let Hinv1 := dampedInv (1 : Matrix (Fin 2) (Fin 2) ℝ) ![(10 : ℝ), 1] 1
     let Hinv4 := dampedInv (1 : Matrix (Fin 2) (Fin 2) ℝ) ![(10 : ℝ), 1] 4
     dotProduct (Hinv4 *ᵥ ![1, 1]) (Hinv4 *ᵥ ![1, 1]) <
     dotProduct (Hinv1 *ᵥ ![1, 1]) (Hinv1 *ᵥ ![1, 1])) ∧
    (gradRot45.rank = 2 ∧ (signMat gradRot45).rank = 1 ∧
      rot45 * signMat (rot45ᵀ * gradRot45 * rot45) * rot45ᵀ = 1)

```

### `O43` — O43 (`O-6` | Level-2 Deepening): Euler–Maruyama OU Variance Bias, Double-Well Kramers/Metropolis — Detailed-Balance Barrier Bounds & Heavy-Tailed Gradient Clipping Stabilization
*File*: `TheoryLab/NNSubRiemannian/O43EulerMaruyamaKramersHeavyTail.lean` (1575 lines | 4 theorems, 0 lemmas, 26 defs)

```lean
theorem euler_maruyama_ou_exact_moments_and_bias
    {lam σ v0 m0 : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) :
    (∀ η, emMean lam η m0 0 = m0 ∧
        ∀ k, emMean lam η m0 (k + 1) = (1 - η * lam) * emMean lam η m0 k) ∧
    (∀ t, HasDerivAt (ouMean lam m0) (-lam * ouMean lam m0 t) t) ∧
    (∀ t, HasDerivAt (ouVar lam σ v0) (-2 * lam * ouVar lam σ v0 t + σ ^ 2) t) ∧
    (∀ η, η * lam ≠ 2 →
        (1 - η * lam) ^ 2 * vInfEM lam σ η + η * σ ^ 2 = vInfEM lam σ η ∧
        ∀ k, emVar lam σ η v0 k =
          vInfEM lam σ η + ((1 - η * lam) ^ 2) ^ k * (v0 - vInfEM lam σ η)) ∧
    (∀ η, 0 < η →
        (|(1 - η * lam) ^ 2| < 1 ↔ η * lam < 2) ∧
        ((∀ w0, Tendsto (emVar lam σ η w0) atTop (𝓝 (vInfEM lam σ η))) ↔ η * lam < 2)) ∧
    (∀ η, 0 < η → η * lam = 2 →
        (∀ k, emVar lam σ η v0 k = v0 + (k : ℝ) * (η * σ ^ 2)) ∧
        Tendsto (emVar lam σ η v0) atTop atTop) ∧
    (∀ η, 2 < η * lam → 0 ≤ v0 → Tendsto (emVar lam σ η v0) atTop atTop) ∧
    (∀ η, 0 < η → η * lam < 2 →
        vInfEM lam σ η - vGibbs lam σ = σ ^ 2 * η / (2 * (2 - η * lam)) ∧
        0 < vInfEM lam σ η - vGibbs lam σ ∧
        (vInfEM lam σ η - vGibbs lam σ) / vGibbs lam σ = emRelBias lam η ∧
        (1 ≤ emRelBias lam η ↔ 1 ≤ η * lam)) ∧
    Tendsto (emRelBias lam) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (vInfEM lam σ) (𝓝[>] 0) (𝓝 (vGibbs lam σ)) ∧
    Tendsto (emRelBias lam) (𝓝[<] (2 / lam)) atTop ∧
    Tendsto (vInfEM lam σ) (𝓝[<] (2 / lam)) atTop ∧
    (∀ η, 0 < η → η * lam ≤ 1 →
        emRelBias lam η ≤ η * lam ∧
        vInfEM lam σ η - vGibbs lam σ ≤ (σ ^ 2 / 2) * η ∧
        ∀ k : ℕ,
          |emMean lam η m0 k - ouMean lam m0 (k * η)| ≤
            |m0| * (lam ^ 2 * (k * η) / 2) * η ∧
          |emVar lam σ η v0 k - ouVar lam σ v0 (k * η)| ≤
            (σ ^ 2 / 2 + |v0 - vGibbs lam σ| * lam ^ 2 * (k * η)) * η)

theorem kramers_double_well_gibbs_and_detailed_balance
    {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T)
    (hQ_nn : ∀ x y, 0 ≤ Q x y)
    (hQ_row : ∀ x, ∑ y : Fin n, Q x y = 1)
    (S : Finset (Fin n)) (x0 : Fin n) (hx0 : x0 ∈ S)
    {Emin Eb : ℝ} (hEmin : E x0 ≤ Emin) :
    (∀ x : ℝ, HasDerivAt doubleWell (x ^ 3 - x) x) ∧
    (∀ x : ℝ, HasDerivAt (fun u : ℝ => u ^ 3 - u) (3 * x ^ 2 - 1) x) ∧
    (∀ x : ℝ, x ^ 3 - x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1) ∧
    (∀ x, 0 ≤ doubleWell x ∧ (doubleWell x = 0 ↔ x = 1 ∨ x = -1)) ∧
    doubleWell 0 = 1 / 4 ∧
    (3 * (1 : ℝ) ^ 2 - 1 = 2 ∧ 3 * (-1 : ℝ) ^ 2 - 1 = 2 ∧ 3 * (0 : ℝ) ^ 2 - 1 = -1) ∧
    gibbsUnnorm doubleWell T 1 / gibbsUnnorm doubleWell T 0 = Real.exp (1 / (4 * T)) ∧
    gibbsUnnorm doubleWell T (-1) / gibbsUnnorm doubleWell T 0 = Real.exp (1 / (4 * T)) ∧
    (let π := boltzmannDist E T
     let P := mhStep π Q
     (∀ x, 0 < π x) ∧
     ∑ x : Fin n, π x = 1 ∧
     (∀ x y, 0 ≤ P x y) ∧
     (∀ x, ∑ y : Fin n, P x y = 1) ∧
     (∀ x y, π x * P x y = π y * P y x) ∧
     (∀ y, ∑ x : Fin n, π x * P x y = π y) ∧
     (∀ (hQ_sym : ∀ x y, Q x y = Q y x),
       (∀ x y, x ≠ y → Q x y ≠ 0 →
         P x y = Q x y * min 1 (Real.exp (-(E y - E x) / T))) ∧
       (∀ (hBar : ∀ x ∈ S, ∀ y ∈ Sᶜ, 0 < Q x y → Eb ≤ max (E x) (E y)),
         let Qcross := ∑ x ∈ S, ∑ y ∈ Sᶜ, Q x y
         cutFlux π P S = cutFlux π P Sᶜ ∧
         0 ≤ conductance π P S ∧
         conductance π P S ≤ 1 ∧
         conductance π P S ≤ Qcross * Real.exp (-(Eb - Emin) / T) ∧
         stayProb π P S 0 = 1 ∧
         (∀ t : ℕ, 1 - (t : ℝ) * conductance π P S ≤ stayProb π P S t) ∧
         (∀ t η, η ≤ 1 - stayProb π P S t → 0 < Qcross →
           η * Real.exp ((Eb - Emin) / T) / Qcross ≤ (t : ℝ)) ∧
         (0 < conductance π P S → 0 < Qcross →
           let K := Nat.floor (conductance π P S)⁻¹
           Real.exp ((Eb - Emin) / T) / (2 * Qcross) ≤
             ∑ t ∈ Finset.range K, stayProb π P S t))))

theorem heavy_tail_clipping_bias_variance_stabilization
    {n : ℕ} (p g : Fin n → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin n, p i = 1)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    {α : ℝ} (hα : 0 < α) :
    (∀ x : ℝ, |scalarClip C0 x| ≤ min |x| C0 ∧
        |scalarClip C0 x - x| ≤ if C0 < |x| then |x| else 0) ∧
    (∑ i : Fin n, p i * (scalarClip C0 (g i)) ^ 2) -
        (∑ i : Fin n, p i * scalarClip C0 (g i)) ^ 2 ≤ C0 ^ 2 ∧
    |(∑ i : Fin n, p i * scalarClip C0 (g i)) - (∑ i : Fin n, p i * g i)| ≤
        (∑ i : Fin n, if C0 < |g i| then p i * |g i| else 0) ∧
    (∀ R : ℝ, 1 ≤ R → ∫ x in (1 : ℝ)..R, paretoPdf α x = 1 - R ^ (-α)) ∧
    Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, paretoPdf α x) atTop (𝓝 1) ∧
    (∀ q R : ℝ, 1 ≤ R →
        paretoTruncMom α q R =
          if q = α then α * Real.log R else (α / (α - q)) * (1 - R ^ (q - α))) ∧
    (∀ q : ℝ, (∃ L : ℝ, Tendsto (paretoTruncMom α q) atTop (𝓝 L)) ↔ q < α) ∧
    (∀ q : ℝ, q < α → Tendsto (paretoTruncMom α q) atTop (𝓝 (α / (α - q)))) ∧
    (∀ q : ℝ, α ≤ q → Tendsto (paretoTruncMom α q) atTop atTop) ∧
    (1 < α → α ≤ 2 →
        Tendsto (paretoTruncMom α 1) atTop (𝓝 (paretoMean α)) ∧
        Tendsto (fun R : ℝ => paretoTruncMom α 2 R - (paretoTruncMom α 1 R) ^ 2) atTop atTop) ∧
    (1 < α →
        (∀ C : ℝ, 1 ≤ C →
          (∫ x in (1 : ℝ)..C, x * paretoPdf α x) + C * C ^ (-α) = paretoClipMean α C ∧
          paretoMean α - paretoClipMean α C = paretoBias α C ∧
          0 < paretoBias α C ∧
          paretoBias α C ≤ paretoMean α * C ^ (1 - α) ∧
          (∫ x in (1 : ℝ)..C, x ^ 2 * paretoPdf α x) + C ^ 2 * C ^ (-α) = paretoClipM2 α C ∧
          paretoClipM2 α C ≤ C ^ 2 ∧
          paretoClipM2 α C - (paretoClipMean α C) ^ 2 ≤ C ^ 2) ∧
        (1 < paretoMean α ∧
          ∀ C : ℝ, 1 ≤ C → C ≠ paretoMean α →
            (paretoClipM2 α (paretoMean α) - 2 * paretoMean α * paretoClipMean α (paretoMean α) +
              (paretoMean α) ^ 2) <
            (paretoClipM2 α C - 2 * paretoMean α * paretoClipMean α C + (paretoMean α) ^ 2)) ∧
        (α < 2 → ∀ N : ℝ, 1 ≤ N →
          (∀ C : ℝ, 1 ≤ C → paretoClipM2 α C ≤ (2 / (2 - α)) * C ^ (2 - α)) ∧
          (∀ C : ℝ, 0 < C →
            HasDerivAt (paretoBatchMSEProxy α N)
              (2 * C ^ (1 - 2 * α) * (C ^ α / N - 1 / (α - 1))) C) ∧
          1 < paretoOptClip α N ∧
          (∀ C : ℝ, 1 ≤ C → C ≠ paretoOptClip α N →
            paretoBatchMSEProxy α N (paretoOptClip α N) < paretoBatchMSEProxy α N C) ∧
          (∀ c : ℝ, 0 < c → paretoOptClip α (c * N) = c ^ (1 / α) * paretoOptClip α N) ∧
          Tendsto (paretoBatchMSEProxy α N) atTop atTop))

theorem sde_kramers_heavytail_o43_witness :
    vGibbs 2 2 = 1 ∧
    vInfEM 2 2 (1 / 2) = 2 ∧
    emRelBias 2 (1 / 2) = 1 ∧
    vInfEM 2 2 (1 / 4) = 4 / 3 ∧
    emVar 2 2 (1 / 2) 0 1 = 2 ∧
    Tendsto (emVar 2 2 1 0) atTop atTop ∧
    gibbsUnnorm doubleWell (1 / 8) 1 / gibbsUnnorm doubleWell (1 / 8) 0 = Real.exp 2 ∧
    (7 : ℝ) < Real.exp 2 ∧
    (let E : Fin 3 → ℝ := ![0, 1 / 4, 0]
     let Q : Matrix (Fin 3) (Fin 3) ℝ := ![![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2]]
     let π := boltzmannDist E (1 / 8)
     let P := mhStep π Q
     let S : Finset (Fin 3) := {0}
     (∀ x y, π x * P x y = π y * P y x) ∧
     (∀ y, ∑ x : Fin 3, π x * P x y = π y) ∧
     conductance π P S = (1 / 2) * Real.exp (-2) ∧
     (7 : ℝ) < ∑ t ∈ Finset.range (Nat.floor (conductance π P S)⁻¹), stayProb π P S t) ∧
    paretoMean (3 / 2) = 3 ∧
    paretoClipMean (3 / 2) 4 = 2 ∧
    paretoBias (3 / 2) 4 = 1 ∧
    paretoClipM2 (3 / 2) 4 = 5 ∧
    paretoBatchMSEProxy (3 / 2) 1 1 = 5 ∧
    paretoBatchMSEProxy (3 / 2) 1 4 = 6 ∧
    paretoBatchMSEProxy (3 / 2) 1 (paretoOptClip (3 / 2) 1) < 5 ∧
    paretoOptClip (3 / 2) 8 = 4 * paretoOptClip (3 / 2) 1

```

### `O44` — O44 (`O-9` | Level-2 Deepening toward `✅ SOLID`): Hessian-Lipschitz Coupled Saddle Escape, — Heterogeneous Non-Scalar Matrix Local-SGD Bias & Random-Delay Async-SGD Moment Separati
*File*: `TheoryLab/NNSubRiemannian/O44HessianLipEscapeHeteroLocalSGDAndRandomDelay.lean` (790 lines | 4 theorems, 0 lemmas, 9 defs)

```lean
theorem pgd_hessian_lipschitz_coupling_escape :
    (∀ (n : ℕ) (η γ ρ S r0 : ℝ) (lam : Fin n → ℝ)
      (x x' δ : ℕ → Fin (n + 1) → ℝ),
      0 < η → 0 < γ → 0 ≤ ρ → 0 < S → 0 < r0 →
      ρ * S ≤ γ / 4 →
      (∀ j : Fin n, 0 ≤ lam j ∧ η * lam j ≤ 1) →
      (x' 0 0 - x 0 0 = r0) →
      (∀ j : Fin n, x' 0 j.succ - x 0 j.succ = 0) →
      (∀ t : ℕ, x' (t + 1) 0 - x (t + 1) 0 =
        (1 + η * γ) * (x' t 0 - x t 0) - η * δ t 0) →
      (∀ t : ℕ, ∀ j : Fin n, x' (t + 1) j.succ - x (t + 1) j.succ =
        (1 - η * lam j) * (x' t j.succ - x t j.succ) - η * δ t j.succ) →
      (∀ t : ℕ,
        supNormVec (Nat.succ_pos n) (fun i => x t i - x 0 i) ≤ S →
        supNormVec (Nat.succ_pos n) (fun i => x' t i - x 0 i) ≤ S →
        supNormVec (Nat.succ_pos n) (δ t) ≤
          ρ * S * supNormVec (Nat.succ_pos n) (fun i => x' t i - x t i)) →
      ∀ T : ℕ, 2 * S < (1 + η * γ / 2) ^ T * r0 →
        (∃ t ≤ T, S < supNormVec (Nat.succ_pos n) (fun i => x t i - x 0 i) ∨
          S < supNormVec (Nat.succ_pos n) (fun i => x' t i - x 0 i))) ∧
    (∀ (η γ S r0 : ℝ), 0 < η → 0 < γ → 0 < S → 0 < r0 →
      let T : ℕ := Nat.ceil (Real.log (2 * S / r0) / Real.log (1 + η * γ / 2)) + 1
      2 * S < (1 + η * γ / 2) ^ T * r0) ∧
    (∀ (m : ℕ) (η S : ℝ) (f : ℕ → ℝ) (g : ℕ → Fin m → ℝ) (x : ℕ → Fin m → ℝ) (T : ℕ),
      0 < η → 0 < S → 0 < T →
      (∀ t < T, ∀ i : Fin m, x (t + 1) i = x t i - η * g t i) →
      (∀ t < T, f (t + 1) ≤ f t - (η / 2) * ∑ i : Fin m, (g t i) ^ 2) →
      S ^ 2 < ∑ i : Fin m, (x T i - x 0 i) ^ 2 →
      S ^ 2 / (2 * η * (T : ℝ)) < f 0 - f T) ∧
    (∀ (γ lam ρ : ℝ), 0 ≤ ρ →
      let δ := fun (z z' : Fin 2 → ℝ) (i : Fin 2) =>
        match i with
        | ⟨0, _⟩ => (ρ / 2) * ((z' 0 ^ 2 + z' 1 ^ 2) - (z 0 ^ 2 + z 1 ^ 2))
        | ⟨1, _⟩ => ρ * (z' 0 * z' 1 - z 0 * z 1)
      ∀ (z z' : Fin 2 → ℝ) (S : ℝ),
        supNormVec (by norm_num) z ≤ S → supNormVec (by norm_num) z' ≤ S →
        ∀ i : Fin 2, |δ z z' i| ≤ 2 * ρ * S * supNormVec (by norm_num) (fun k => z' k - z k))

theorem heterogeneous_matrix_local_sgd_exact_bias {M n : ℕ} (hM : 0 < M)
    (η : ℝ) (Hmat : Fin M → Matrix (Fin n) (Fin n) ℝ) (xOpt : Fin M → Fin n → ℝ) :
    let Hsum : Matrix (Fin n) (Fin n) ℝ := ∑ m : Fin M, Hmat m
    let rhsSum : Fin n → ℝ := ∑ m : Fin M, Matrix.mulVec (Hmat m) (xOpt m)
    (∀ (m : Fin M) (H : ℕ) (x0 : Fin n → ℝ),
      (localStep η (Hmat m) (xOpt m))^[H] x0 - xOpt m =
        Matrix.mulVec ((1 - η • Hmat m) ^ H) (x0 - xOpt m)) ∧
    (∀ (H : ℕ) (x0 : Fin n → ℝ),
      ((M : ℝ)⁻¹ • ∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[H] x0 = x0) ↔
        Matrix.mulVec (effOp η Hmat H) x0 =
          ∑ m : Fin M, Matrix.mulVec (1 - (1 - η • Hmat m) ^ H) (xOpt m)) ∧
    (η ≠ 0 → ∀ x0 : Fin n → ℝ,
      ((M : ℝ)⁻¹ • ∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[1] x0 = x0) ↔
        Matrix.mulVec Hsum x0 = rhsSum) ∧
    (η ≠ 0 → ∀ (x0 xStar : Fin n → ℝ),
      Matrix.mulVec Hsum xStar = rhsSum →
      ((M : ℝ)⁻¹ • ∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[2] x0 = x0) →
      Matrix.mulVec Hsum (x0 - xStar) =
        (η / 2) • ∑ m : Fin M, Matrix.mulVec (Hmat m * Hmat m) (x0 - xOpt m)) ∧
    (∀ (m : Fin M) (i j : Fin n),
      Tendsto (fun H : ℕ => ((1 - η • Hmat m) ^ H) i j) atTop (𝓝 0) →
      Tendsto (fun H : ℕ => (1 - (1 - η • Hmat m) ^ H) i j) atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j))) ∧
    ((∀ (m : Fin M) (i j : Fin n),
        Tendsto (fun H : ℕ => ((1 - η • Hmat m) ^ H) i j) atTop (𝓝 0)) →
      ∀ (x0 : Fin n → ℝ) (i : Fin n),
        Tendsto (fun H : ℕ => (∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[H] x0 i) / (M : ℝ))
          atTop (𝓝 ((∑ m : Fin M, xOpt m i) / (M : ℝ))))

theorem random_delay_async_sgd_moment_stability :
    (∀ (a q noiseVar S C : ℝ), 0 < a → 0 ≤ q → q ≤ 1 → 0 < noiseVar →
      S = asyncVarStep a q noiseVar S S C →
      C = asyncCovStep a q S C →
      (S * (a * (2 - a - q * a ^ 2) / (1 + q * a)) = noiseVar) ∧
      (0 ≤ S → q * a ^ 2 + a < 2 ∧ S = asyncSteadyVar a q noiseVar)) ∧
    (∀ q : ℝ, 0 < q → q ≤ 1 →
      let aStar := asyncMSThresh q
      q * aStar ^ 2 + aStar = 2 ∧ 1 ≤ aStar ∧ aStar < 2 ∧
      (∀ a : ℝ, 0 < a → (q * a ^ 2 + a < 2 ↔ a < aStar))) ∧
    (asyncMSThresh 1 = 1 ∧
      ∀ q₁ q₂ : ℝ, 0 < q₁ → q₁ < q₂ → q₂ ≤ 1 → asyncMSThresh q₂ < asyncMSThresh q₁) ∧
    (∀ (a q₁ q₂ noiseVar : ℝ), 0 < a → 0 < noiseVar →
      0 ≤ q₁ → q₁ < q₂ → q₂ ≤ 1 → q₂ * a ^ 2 + a < 2 →
      asyncSteadyVar a q₁ noiseVar < asyncSteadyVar a q₂ noiseVar) ∧
    (∀ (a q noiseVar : ℝ) (S d : ℕ → ℝ),
      0 < a → a < 1 → 0 ≤ q → q ≤ 1 → q * a ^ 2 + a < 1 → 0 ≤ noiseVar →
      (∀ t : ℕ, 0 ≤ S t) → (∀ t : ℕ, 0 ≤ d t) →
      (∀ t : ℕ, S (t + 2) = (1 - a * (2 - a - q + q * a)) * S (t + 1) -
        q * a * (1 - a) * S t + q * a * d (t + 1) + noiseVar) →
      (∀ t : ℕ, d (t + 2) = (1 - q) * a ^ 2 * S (t + 1) + q * a ^ 2 * S t + noiseVar) →
      let c := (1 - a) / a
      let ρ := max (1 - a) (q * a ^ 2 / (1 - a))
      let V := fun t => S t + c * d t
      0 < ρ ∧ ρ < 1 ∧
      (∀ t : ℕ, V (t + 2) ≤ ρ * V (t + 1) + noiseVar / a) ∧
      (∀ t : ℕ, V (t + 1) ≤ ρ ^ t * V 1 + noiseVar / (a * (1 - ρ)))) ∧
    (let M := asyncMeanMat (8 / 5) (1 / 2)
     let Vm := fun v : Fin 2 → ℝ => 25 * v 0 ^ 2 - 4 * v 0 * v 1 + 20 * v 1 ^ 2
     (∀ v : Fin 2 → ℝ, 0 ≤ Vm v ∧ (Vm v = 0 ↔ v = 0)) ∧
     (∀ v : Fin 2 → ℝ, Vm (Matrix.mulVec M v) ≤ (9 / 10) * Vm v) ∧
     (2 - (8 / 5 : ℝ) - (1 / 2) * (8 / 5) ^ 2 < 0) ∧
     (∀ (noiseVar S C : ℝ), 0 < noiseVar → 0 ≤ S →
       ¬(S = asyncVarStep (8 / 5) (1 / 2) noiseVar S S C ∧
         C = asyncCovStep (8 / 5) (1 / 2) S C)))

theorem saddle_localsgd_async_o44_witness :
    ((1 : ℝ) * (1 / 4) ≤ 1 / 4 ∧ 2 * (1 / 4 : ℝ) < (1 + (1 / 4) * 1 / 2) ^ 18 * (1 / 16)) ∧
    (let Hmat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
       ![Matrix.diagonal ![2, 1], Matrix.diagonal ![1, 2]]
     let xOpt : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
     Matrix.mulVec (∑ m : Fin 2, Hmat m) ![2 / 3, 0] =
       ∑ m : Fin 2, Matrix.mulVec (Hmat m) (xOpt m) ∧
     ((2 : ℝ)⁻¹ • ∑ m : Fin 2, (localStep (1 / 2) (Hmat m) (xOpt m))^[1] ![2 / 3, 0] = ![2 / 3, 0]) ∧
     ((2 : ℝ)⁻¹ • ∑ m : Fin 2, (localStep (1 / 2) (Hmat m) (xOpt m))^[2] ![4 / 7, 0] = ![4 / 7, 0]) ∧
     (4 / 7 : ℝ) ≠ 2 / 3 ∧
     (1 / 2 : ℝ) ≠ 2 / 3) ∧
    (asyncMSThresh (1 / 2) = Real.sqrt 5 - 1 ∧
     asyncSteadyVar (1 / 2) (1 / 2) 1 = 20 / 11 ∧
     asyncSteadyVar (1 / 2) 0 1 = 4 / 3 ∧
     (4 / 3 : ℝ) < 20 / 11)

```

### `O45` — O45 (`O-10` | New Level-2 Frontier: Online Convex Optimization, FTRL & Universal Regret): — BTL/FTRL Master Lemma, `O(√T)` vs. `O(log T)` Dichotomy, — Data-Adaptive AdaGrad-Norm & 
*File*: `TheoryLab/NNSubRiemannian/O45OnlineConvexOptFTRLAndAdaGrad.lean` (1354 lines | 4 theorems, 1 lemmas, 5 defs)

```lean
theorem ftrl_be_the_leader_and_linear_regret.{u} :
    (∀ {X : Type u} {K : Set X} (f : ℕ → X → ℝ) (x : ℕ → X),
      (∀ t : ℕ, x (t + 1) ∈ K) →
      (∀ t : ℕ, ∀ u ∈ K,
        ∑ s ∈ Finset.range (t + 1), f s (x (t + 1)) ≤ ∑ s ∈ Finset.range (t + 1), f s u) →
      ∀ T : ℕ, ∀ u ∈ K,
        ∑ t ∈ Finset.range T, f t (x (t + 1)) ≤ ∑ t ∈ Finset.range T, f t u) ∧
    (∀ {X : Type u} {K : Set X} (R : X → ℝ) (f : ℕ → X → ℝ) (x : ℕ → X),
      (∀ t : ℕ, x t ∈ K) →
      (∀ u ∈ K, R (x 0) ≤ R u) →
      (∀ t : ℕ, ∀ u ∈ K,
        R (x (t + 1)) + ∑ s ∈ Finset.range (t + 1), f s (x (t + 1)) ≤
          R u + ∑ s ∈ Finset.range (t + 1), f s u) →
      ∀ T : ℕ, ∀ u ∈ K,
        ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
          (R u - R (x 0)) + ∑ t ∈ Finset.range T, (f t (x t) - f t (x (t + 1)))) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {K : Set E} (_hK : Convex ℝ K) (η : ℝ) (_hη : 0 < η) (g x : ℕ → E)
      (_hx_mem : ∀ t : ℕ, x t ∈ K)
      (_hx_min : ∀ t : ℕ, ∀ z ∈ K,
        (1 / (2 * η)) * ‖x t‖ ^ 2 + ∑ s ∈ Finset.range t, ⟪g s, x t⟫ ≤
          (1 / (2 * η)) * ‖z‖ ^ 2 + ∑ s ∈ Finset.range t, ⟪g s, z⟫)
      (T : ℕ) (u : E) (_hu : u ∈ K),
      ∑ t ∈ Finset.range T, ⟪g t, x t - u⟫ ≤
        ‖u‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ∧
      (∀ D G : ℝ, 0 < D → 0 < G → 1 ≤ T → ‖u‖ ≤ D → (∀ t < T, ‖g t‖ ≤ G) →
        η = D / (G * Real.sqrt (T : ℝ)) →
        ∑ t ∈ Finset.range T, ⟪g t, x t - u⟫ ≤ D * G * Real.sqrt (T : ℝ))) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (η : ℝ) (_hη : 0 < η) (g : ℕ → E) (T : ℕ) (u : E),
      let S : ℕ → E := fun t => ∑ s ∈ Finset.range t, g s
      let w : ℕ → E := fun t => (-η) • S t
      (∀ t : ℕ, w (t + 1) = w t - η • g t) ∧
      ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ =
        ‖u‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 -
          ‖u + η • S T‖ ^ 2 / (2 * η)) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {K : Set E} (α G : ℝ) (_hα : 0 < α) (_hG : 0 ≤ G)
      (f : ℕ → E → ℝ) (g x : ℕ → E)
      (_hbtl_min : ∀ t : ℕ, ∀ u ∈ K,
        ∑ s ∈ Finset.range t, f s (x t) ≤ ∑ s ∈ Finset.range t, f s u)
      (_hH_strong : ∀ t : ℕ,
        ((t : ℝ) * α / 2) * ‖x (t + 1) - x t‖ ^ 2 ≤
          ∑ s ∈ Finset.range t, f s (x (t + 1)) - ∑ s ∈ Finset.range t, f s (x t))
      (_hft_sc : ∀ t : ℕ,
        f t (x t) - f t (x (t + 1)) ≤ ⟪g t, x t - x (t + 1)⟫ - (α / 2) * ‖x (t + 1) - x t‖ ^ 2)
      (_hgrad_bdd : ∀ t : ℕ, ‖g t‖ ≤ G)
      (T : ℕ) (_hT : 1 ≤ T) (u : E) (_hu : u ∈ K),
      ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
        (G ^ 2 / (2 * α)) * (1 + Real.log (T : ℝ))) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (μ B : ℝ) (_hμ : 0 < μ) (_hB : 0 ≤ B) (y : ℕ → E) (T : ℕ) (_hT : 1 ≤ T) (u : E),
      (∀ t < T, ‖y t‖ ≤ B) →
      let x : ℕ → E := fun t => if t = 0 then 0 else ((t : ℝ)⁻¹) • ∑ s ∈ Finset.range t, y s
      ∑ t ∈ Finset.range T, ((μ / 2) * ‖x t - y t‖ ^ 2 - (μ / 2) * ‖u - y t‖ ^ 2) ≤
        2 * μ * B ^ 2 * (1 + Real.log (T : ℝ)))

theorem adagrad_norm_universal_regret_and_log_sum.{u} :
    (∀ (ε : ℝ) (_hε : 0 ≤ ε) (a : ℕ → ℝ) (_ha : ∀ t : ℕ, 0 ≤ a t) (T : ℕ),
      let S : ℕ → ℝ := fun t => ε + ∑ s ∈ Finset.range t, a s
      Real.sqrt (S T) - Real.sqrt ε ≤ ∑ t ∈ Finset.range T, a t / Real.sqrt (S (t + 1)) ∧
      ∑ t ∈ Finset.range T, a t / Real.sqrt (S (t + 1)) ≤ 2 * (Real.sqrt (S T) - Real.sqrt ε)) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (D c ε : ℝ) (_hD : 0 ≤ D) (_hc : 0 < c) (_hε : 0 ≤ ε)
      (g w : ℕ → E) (u : E)
      (_hdom : ∀ t : ℕ, ‖w t - u‖ ≤ D)
      (_hstep : ∀ t : ℕ,
        let S : ℕ → ℝ := fun k => ε + ∑ s ∈ Finset.range k, ‖g s‖ ^ 2
        let η : ℝ := if S (t + 1) = 0 then 0 else c / Real.sqrt (S (t + 1))
        ‖w (t + 1) - u‖ ≤ ‖(w t - η • g t) - u‖)
      (T : ℕ),
      ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ ≤
        (D ^ 2 / (2 * c) + c) * Real.sqrt (ε + ∑ t ∈ Finset.range T, ‖g t‖ ^ 2) -
          c * Real.sqrt ε ∧
      (0 < D → c = D / Real.sqrt 2 →
        ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ ≤
          Real.sqrt 2 * D * Real.sqrt (ε + ∑ t ∈ Finset.range T, ‖g t‖ ^ 2))) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (R ε : ℝ) (_hR : 0 < R) (_hε : 0 ≤ ε) (g : ℕ → E) (u : E) (_hu : ‖u‖ ≤ R) (T : ℕ),
      let S : ℕ → ℝ := fun k => ε + ∑ s ∈ Finset.range k, ‖g s‖ ^ 2
      let c : ℝ := (2 * R) / Real.sqrt 2
      let w : ℕ → E := fun k => Nat.rec 0 (fun t wt =>
        ballProj R (wt - (if S (t + 1) = 0 then 0 else c / Real.sqrt (S (t + 1))) • g t)) k
      ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ ≤
        2 * Real.sqrt 2 * R * Real.sqrt (ε + ∑ t ∈ Finset.range T, ‖g t‖ ^ 2)) ∧
    (∀ (ε : ℝ) (_hε : 0 < ε) (a : ℕ → ℝ) (_ha : ∀ t : ℕ, 0 ≤ a t) (T : ℕ),
      let S : ℕ → ℝ := fun t => ε + ∑ s ∈ Finset.range t, a s
      ∑ t ∈ Finset.range T, a t / S (t + 1) ≤ Real.log (S T / ε)) ∧
    (∀ (d : ℕ) (ε G : ℝ) (_hε : 0 < ε) (_hG : 0 ≤ G)
      (g : ℕ → Fin d → ℝ) (T : ℕ) (_hg : ∀ t < T, ∀ j : Fin d, |g t j| ≤ G),
      ∑ j : Fin d, ∑ t ∈ Finset.range T,
          (g t j) ^ 2 / (ε + ∑ s ∈ Finset.range (t + 1), (g s j) ^ 2) ≤
        (d : ℝ) * Real.log (1 + (T : ℝ) * G ^ 2 / ε) ∧
      ∑ j : Fin d, Real.sqrt (ε + ∑ t ∈ Finset.range T, (g t j) ^ 2) ≤
        Real.sqrt (d : ℝ) *
          Real.sqrt ((d : ℝ) * ε + ∑ j : Fin d, ∑ t ∈ Finset.range T, (g t j) ^ 2))

theorem ftl_linear_failure_and_minimax_sqrt_lower_bound :
    (∀ (T : ℕ) (_hT : 1 ≤ T),
      (∀ t : ℕ, |altGrad t| ≤ 1 ∧ |altFTL t| ≤ 1) ∧
      (∀ t : ℕ, ∀ z : ℝ, |z| ≤ 1 →
        ∑ s ∈ Finset.range (t + 1), altGrad s * altFTL (t + 1) ≤
          ∑ s ∈ Finset.range (t + 1), altGrad s * z) ∧
      ∑ t ∈ Finset.range T, altGrad t * (altFTL t - 0) = (T : ℝ) - 1 ∧
      ∑ t ∈ Finset.range T, altGrad t * (altFTL t - (-1 : ℝ) ^ T) = (T : ℝ) - 1 / 2) ∧
    (∀ (T : ℕ) (_hT : 1 ≤ T) (x : ℕ → ℝ),
      (∀ t : ℕ, |x t| ≤ 1) →
      (∀ t : ℕ, ∀ z : ℝ, |z| ≤ 1 →
        (Real.sqrt (T : ℝ) / 2) * (x t) ^ 2 + ∑ s ∈ Finset.range t, altGrad s * x t ≤
          (Real.sqrt (T : ℝ) / 2) * z ^ 2 + ∑ s ∈ Finset.range t, altGrad s * z) →
      ∀ u : ℝ, |u| ≤ 1 →
        ∑ t ∈ Finset.range T, altGrad t * (x t - u) ≤ Real.sqrt (T : ℝ)) ∧
    (∀ (T : ℕ) (_hT : 1 ≤ T) (D G : ℝ) (_hD : 0 ≤ D) (_hG : 0 ≤ G)
      (A : Fin T → (Fin T → Bool) → ℝ),
      (∀ t : Fin T, ∀ σ τ : Fin T → Bool,
        (∀ s : Fin T, s < t → σ s = τ s) → A t σ = A t τ) →
      ∃ σ : Fin T → Bool, ∃ u : ℝ, |u| ≤ D ∧
        D * G * Real.sqrt ((T : ℝ) / 3) ≤
          ∑ t : Fin T, (G * radSign (σ t)) * (A t σ - u))

theorem oco_ftrl_adagrad_o45_witness :
    (∑ t ∈ Finset.range 10, altGrad t * (altFTL t - 0) = 9 ∧
      (∀ x : ℕ → ℝ, (∀ t, |x t| ≤ 1) →
        (∀ t, ∀ z : ℝ, |z| ≤ 1 →
          (Real.sqrt 10 / 2) * (x t) ^ 2 + ∑ s ∈ Finset.range t, altGrad s * x t ≤
            (Real.sqrt 10 / 2) * z ^ 2 + ∑ s ∈ Finset.range t, altGrad s * z) →
        ∀ u : ℝ, |u| ≤ 1 → ∑ t ∈ Finset.range 10, altGrad t * (x t - u) ≤ Real.sqrt 10) ∧
      Real.sqrt 10 < 4) ∧
    (∀ (T : ℕ) (_hT : 1 ≤ T) (u : ℝ) (_hu : |u| ≤ 1),
      let g : ℕ → ℝ := fun t => if t = 0 then 1 else 0
      let S : ℕ → ℝ := fun k => ∑ s ∈ Finset.range k, (g s) ^ 2
      let c : ℝ := 2 / Real.sqrt 2
      let w : ℕ → ℝ := fun k => Nat.rec 0 (fun t wt =>
        ballProj 1 (wt - (if S (t + 1) = 0 then 0 else c / Real.sqrt (S (t + 1))) * g t)) k
      ∑ t ∈ Finset.range T, g t * (w t - u) ≤ 2 * Real.sqrt 2) ∧
    (∀ (y : ℕ → ℝ) (u : ℝ), (∀ t < 10, |y t| ≤ 1) →
      let x : ℕ → ℝ := fun t => if t = 0 then 0 else ((t : ℝ)⁻¹) * ∑ s ∈ Finset.range t, y s
      ∑ t ∈ Finset.range 10, ((x t - y t) ^ 2 - (u - y t) ^ 2) ≤ 4 * (1 + Real.log 10)) ∧
    (∀ (A : Fin 12 → (Fin 12 → Bool) → ℝ),
      (∀ t : Fin 12, ∀ σ τ : Fin 12 → Bool,
        (∀ s : Fin 12, s < t → σ s = τ s) → A t σ = A t τ) →
      ∃ σ : Fin 12 → Bool, ∃ u : ℝ, |u| ≤ 1 ∧
        2 ≤ ∑ t : Fin 12, radSign (σ t) * (A t σ - u))

```

### `O46` — O46 (`O-11` | NEW Level-2 Frontier: Acceleration, Composite FISTA & Black-Box Complexity Lower Bounds)
*File*: `TheoryLab/NNSubRiemannian/O46NesterovAccelerationFISTAAndLowerBound.lean` (1486 lines | 4 theorems, 9 lemmas, 8 defs)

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

### `O47` — O47 (`O-12` | NEW Level-2 Frontier: Monotone Operators, Splitting, ADMM & Primal–Dual Optimization)
*File*: `TheoryLab/NNSubRiemannian/O47MonotoneOperatorsSplittingAndADMM.lean` (1402 lines | 5 theorems, 1 lemmas, 20 defs)

```lean
theorem firm_nonexpansive_and_minty_moreau :
    (∀ T : E → E,
      (IsFirmlyNonexpansive T ↔ IsNonexpansive (reflOp T)) ∧
      (IsFirmlyNonexpansive T ↔ IsAveraged (1 / 2 : ℝ) T) ∧
      (IsFirmlyNonexpansive T ↔
        ∀ x y : E, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) ∧
      (IsFirmlyNonexpansive T → IsNonexpansive T ∧ IsFirmlyNonexpansive (fun x => x - T x))) ∧
    (∀ (γ : ℝ) (A : E → E → Prop) (J : E → E),
      0 < γ → IsMonotoneSet A → IsScaledResolvent γ A J →
        IsFirmlyNonexpansive J ∧ IsNonexpansive (reflOp J) ∧
        (∀ J' : E → E, IsScaledResolvent γ A J' → J' = J)) ∧
    (∀ (A : E → E → Prop) (J Jinv : E → E),
      IsMonotoneSet A → IsResolvent A J → IsResolvent (IsInverseOp A) Jinv →
        ∀ x : E, J x + Jinv x = x) ∧
    (∀ f : E → ℝ, IsMonotoneSet (IsSubgrad f)) ∧
    (∀ (f : E → ℝ) (x p : E),
      IsConvexFun f →
        (IsSubgrad f p (x - p) ↔
          ∀ y : E, f p + (1 / 2 : ℝ) * ‖p - x‖ ^ 2 ≤ f y + (1 / 2 : ℝ) * ‖y - x‖ ^ 2)) ∧
    (∀ (f fstar : E → ℝ) (p pstar : E → E),
      (∀ g : E, IsLUB (Set.range fun y : E => inner ℝ y g - f y) (fstar g)) →
      IsProx f p → IsProx fstar pstar →
        ∀ x : E, x = p x + pstar x)

theorem krasnoselskii_mann_and_douglas_rachford :
    (∀ (T : E → E) (α : ℝ) (x : ℕ → E) (xstar : E),
      IsNonexpansive T → 0 < α → α < 1 → T xstar = xstar →
      (∀ t, x (t + 1) = (1 - α) • x t + α • T (x t)) →
        (∀ t, ‖x (t + 1) - xstar‖ ^ 2 ≤
          ‖x t - xstar‖ ^ 2 - α * (1 - α) * ‖T (x t) - x t‖ ^ 2) ∧
        (∀ t, ‖T (x (t + 1)) - x (t + 1)‖ ≤ ‖T (x t) - x t‖) ∧
        (∀ N, ∑ t ∈ Finset.range N, ‖T (x t) - x t‖ ^ 2 ≤
          ‖x 0 - xstar‖ ^ 2 / (α * (1 - α))) ∧
        (∀ N : ℕ, 1 ≤ N →
          ‖T (x (N - 1)) - x (N - 1)‖ ^ 2 ≤
            ‖x 0 - xstar‖ ^ 2 / (α * (1 - α) * (N : ℝ))) ∧
        Tendsto (fun t => ‖T (x t) - x t‖) atTop (nhds 0)) ∧
    (∀ (x0 : E), x0 ≠ 0 →
      let R : E → E := fun x => -x
      IsNonexpansive R ∧ R 0 = 0 ∧
      (∀ t, ‖R^[t + 1] x0 - R^[t] x0‖ = 2 * ‖x0‖) ∧
      ((1 - (1 / 2 : ℝ)) • x0 + (1 / 2 : ℝ) • R x0 = 0)) ∧
    (∀ (γ : ℝ) (A B : E → E → Prop) (JA JB : E → E) (z : ℕ → E) (zstar : E),
      0 < γ → IsMonotoneSet A → IsMonotoneSet B →
      IsScaledResolvent γ A JA → IsScaledResolvent γ B JB →
      drOp JA JB zstar = zstar →
      (∀ t, z (t + 1) = drOp JA JB (z t)) →
        (∀ w : E, drOp JA JB w = w ↔ B (JA w) (-(γ⁻¹ • (w - JA w)))) ∧
        (∃ u : E, A (JA zstar) u ∧ B (JA zstar) (-u)) ∧
        prOp JA JB zstar = zstar ∧
        (∀ x u : E, A x u → B x (-u) → drOp JA JB (x + γ • u) = x + γ • u) ∧
        (∀ N : ℕ, 1 ≤ N →
          let xN := JA (z (N - 1))
          let yN := JB ((2 : ℝ) • xN - z (N - 1))
          let uN := γ⁻¹ • (z (N - 1) - xN)
          let vN := γ⁻¹ • ((2 : ℝ) • xN - z (N - 1) - yN)
          A xN uN ∧ B yN vN ∧
          ‖yN - xN‖ ^ 2 ≤ 4 * ‖z 0 - zstar‖ ^ 2 / (N : ℝ) ∧
          uN + vN = γ⁻¹ • (xN - yN)) ∧
        Tendsto (fun t =>
          ‖JB ((2 : ℝ) • JA (z t) - z t) - JA (z t)‖) atTop (nhds 0)) ∧
    (∀ (γ μ L : ℝ) (A B : E → E → Prop) (JA JB : E → E) (zstar : E),
      0 < γ → 0 < μ → μ ≤ L →
      IsStronglyMonotoneSet μ A → IsLipschitzSet L A → IsMonotoneSet B →
      IsScaledResolvent γ A JA → IsScaledResolvent γ B JB →
      drOp JA JB zstar = zstar →
        let ρPR := Real.sqrt (1 - 4 * γ * μ / (1 + γ * L) ^ 2)
        let ρDR := (1 + ρPR) / 2
        0 ≤ ρPR ∧ ρPR < 1 ∧ ρDR < 1 ∧
        (∀ x y : E, ‖prOp JA JB x - prOp JA JB y‖ ≤ ρPR * ‖x - y‖) ∧
        (∀ x y : E, ‖drOp JA JB x - drOp JA JB y‖ ≤ ρDR * ‖x - y‖) ∧
        (∀ (z0 : E) (t : ℕ),
          ‖(prOp JA JB)^[t] z0 - zstar‖ ≤ ρPR ^ t * ‖z0 - zstar‖ ∧
          ‖(drOp JA JB)^[t] z0 - zstar‖ ≤ ρDR ^ t * ‖z0 - zstar‖))

theorem admm_optimality_of_argmin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (M : E →ₗ[ℝ] F) (y d : F) (ρ : ℝ) (u : E)
    (hconv : IsConvexFun f) (hρ : 0 ≤ ρ)
    (hmin : ∀ w : E,
      f u + inner ℝ y (M u) + (ρ / 2) * ‖M u - d‖ ^ 2 ≤
        f w + inner ℝ y (M w) + (ρ / 2) * ‖M w - d‖ ^ 2) :
    ∀ w : E, f u - f w ≤ -inner ℝ (y + ρ • (M u - d)) (M (u - w))

theorem admm_exact_descent_and_ergodic_rate
    (A : E₁ →ₗ[ℝ] F) (B : E₂ →ₗ[ℝ] F) (c : F)
    (f : E₁ → ℝ) (g : E₂ → ℝ) (ρ : ℝ)
    (xstar : E₁) (zstar : E₂) (ystar : F)
    (x : ℕ → E₁) (z : ℕ → E₂) (y : ℕ → F)
    (hρ : 0 < ρ)
    (hf : IsConvexFun f) (hg : IsConvexFun g)
    (hfeas_star : A xstar + B zstar = c)
    (hX_star : ∀ u : E₁, f xstar - f u ≤ -inner ℝ ystar (A (xstar - u)))
    (hZ_star : ∀ v : E₂, g zstar - g v ≤ -inner ℝ ystar (B (zstar - v)))
    (hXopt : ∀ k u, f (x (k + 1)) - f u ≤
      -inner ℝ (y k + ρ • (A (x (k + 1)) + B (z k) - c)) (A (x (k + 1) - u)))
    (hZopt : ∀ k v, g (z (k + 1)) - g v ≤
      -inner ℝ (y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)) (B (z (k + 1) - v)))
    (hYupd : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)) :
    let r : ℕ → F := fun k => A (x k) + B (z k) - c
    let s : ℕ → F := fun k => ρ • B (z (k + 1) - z k)
    let V : F → ℕ → ℝ := fun yref k => ρ⁻¹ * ‖y k - yref‖ ^ 2 + ρ * ‖B (z k - zstar)‖ ^ 2
    (∀ k : ℕ, V ystar (k + 2) ≤
      V ystar (k + 1) - ρ * ‖r (k + 2)‖ ^ 2 - ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2) ∧
    (∀ T : ℕ, ∑ k ∈ Finset.range T,
      (ρ * ‖r (k + 2)‖ ^ 2 + ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2) ≤ V ystar 1) ∧
    (∀ T : ℕ, 1 ≤ T → ∃ k < T,
      ‖r (k + 2)‖ ^ 2 + ‖B (z (k + 2) - z (k + 1))‖ ^ 2 ≤ V ystar 1 / (ρ * (T : ℝ))) ∧
    Tendsto (fun k => ‖r k‖) atTop (nhds 0) ∧
    Tendsto (fun k => ‖s k‖) atTop (nhds 0) ∧
    (∀ T : ℕ, 1 ≤ T →
      let xbar := (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, x (k + 2)
      let zbar := (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, z (k + 2)
      let rbar := A xbar + B zbar - c
      let gap := f xbar + g zbar - (f xstar + g zstar)
      let Cfeas := ρ⁻¹ * (‖y 1 - ystar‖ + 1) ^ 2 + ρ * ‖B (z 1 - zstar)‖ ^ 2
      (0 ≤ gap + inner ℝ ystar rbar ∧ gap + inner ℝ ystar rbar ≤ V ystar 1 / (2 * (T : ℝ))) ∧
      ‖rbar‖ ≤ Cfeas / (2 * (T : ℝ)) ∧
      gap ≤ (ρ⁻¹ * ‖y 1‖ ^ 2 + ρ * ‖B (z 1 - zstar)‖ ^ 2) / (2 * (T : ℝ)) ∧
      -(‖ystar‖ * (Cfeas / (2 * (T : ℝ)))) ≤ gap)

theorem monotone_splitting_o47_witness :
    (let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
     let Thalf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun x => (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • rot90 x
     IsNonexpansive rot90 ∧
     (∀ t : ℕ, ‖rot90^[t + 1] x0 - rot90^[t] x0‖ = Real.sqrt 2) ∧
     (∀ t : ℕ, ‖Thalf^[t] x0‖ ^ 2 = (1 / 2 : ℝ) ^ t)) ∧
    ((∀ u x : ℝ, IsInverseOp absSubgrad u x ↔ boxNormal u x) ∧
     IsMonotoneSet absSubgrad ∧
     IsResolvent absSubgrad softThresh1 ∧
     IsResolvent boxNormal clip1 ∧
     (∀ x : ℝ, softThresh1 x + clip1 x = x) ∧
     (softThresh1 (3 / 2) = 1 / 2 ∧ clip1 (3 / 2) = 1) ∧
     (softThresh1 (-1 / 2) = 0 ∧ clip1 (-1 / 2) = -1 / 2)) ∧
    (let A : ℝ → ℝ → Prop := fun x u => u = 2 * x
     let B : ℝ → ℝ → Prop := fun _ u => u = 0
     let JA : ℝ → ℝ := fun x => x / 2
     let JB : ℝ → ℝ := id
     IsStronglyMonotoneSet 2 A ∧ IsLipschitzSet 2 A ∧
     IsScaledResolvent (1 / 2 : ℝ) A JA ∧ IsScaledResolvent (1 / 2 : ℝ) B JB ∧
     (∀ x : ℝ, prOp JA JB x = 0) ∧
     (∀ x : ℝ, drOp JA JB x = x / 2)) ∧
    (let x : ℕ → ℝ := fun k => if k = 0 then 0 else 1 / 2
     let z : ℕ → ℝ := fun k => if k = 0 then 0 else -1 / 2 + (1 / 2 : ℝ) ^ (k + 1)
     let y : ℕ → ℝ := fun k => if k = 0 then 0 else -1 / 2 + (1 / 2 : ℝ) ^ (k + 1)
     let V : ℕ → ℝ := fun k => (y k - (-1 / 2)) ^ 2 + (-(z k - (-1 / 2))) ^ 2
     (∀ k : ℕ, 1 ≤ k → V k = 2 * (1 / 4 : ℝ) ^ (k + 1)) ∧
     V 1 = 1 / 8 ∧ V 2 = 1 / 32 ∧
     V 2 ≤ V 1 - (x 2 - z 2 - 1) ^ 2 - (-(z 2 - z 1)) ^ 2)

```

### `O48` — O48 (`O-13` | NEW Level-2 Frontier: Constrained Optimization, KKT, Self-Concordant Barriers & Frank–Wolfe)
*File*: `TheoryLab/NNSubRiemannian/O48KKTSelfConcordanceAndFrankWolfe.lean` (1296 lines | 4 theorems, 7 lemmas, 6 defs)

```lean
theorem kkt_saddle_and_penalty_dichotomy :
    (∀ {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ) (xStar : X) (lamStar : Fin m → ℝ),
      IsKKTSaddle f g xStar lamStar ↔
        (∀ i, g i xStar ≤ 0) ∧ (∀ i, 0 ≤ lamStar i) ∧
        (∀ x lam, (∀ i, 0 ≤ lam i) →
          lagrangian f g xStar lam ≤ lagrangian f g xStar lamStar ∧
          lagrangian f g xStar lamStar ≤ lagrangian f g x lamStar)) ∧
    (∀ {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ) (xStar : X) (lamStar : Fin m → ℝ),
      IsKKTSaddle f g xStar lamStar →
      (∀ x, (∀ i, g i x ≤ 0) → f xStar ≤ f x) ∧
      (∀ x lam, (∀ i, g i x ≤ 0) → (∀ i, 0 ≤ lam i) →
        lagrangian f g xStar lam ≤ f xStar ∧ f xStar ≤ f x)) ∧
    (∀ {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ) (xStar : X) (lamStar : Fin m → ℝ)
      (rho : ℝ),
      IsKKTSaddle f g xStar lamStar →
      (∀ i, lamStar i ≤ rho) →
      (∀ x, exactL1Penalty f g rho xStar ≤ exactL1Penalty f g rho x) ∧
      ((∀ i, lamStar i < rho) →
        ∀ x, (∀ y, exactL1Penalty f g rho x ≤ exactL1Penalty f g rho y) →
          (∀ i, g i x ≤ 0) ∧ f x = f xStar)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
      (f : E → ℝ) (g : Fin m → E → ℝ) (xStar v : E) (df : ℝ) (dg : Fin m → ℝ),
      (∀ i, g i xStar ≤ 0) →
      HasDerivAt (fun t : ℝ => f (xStar + t • v)) df 0 →
      (∀ i, HasDerivAt (fun t : ℝ => g i (xStar + t • v)) (dg i) 0) →
      df < 0 →
      ∀ rho : ℝ, ¬ ∀ x : E, quadL2Penalty f g rho xStar ≤ quadL2Penalty f g rho x) ∧
    (∀ {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ) (xStar xRho : X)
      (lamStar : Fin m → ℝ) (rho : ℝ),
      0 < rho →
      IsKKTSaddle f g xStar lamStar →
      quadL2Penalty f g rho xRho ≤ quadL2Penalty f g rho xStar →
      ∑ i : Fin m, (max 0 (g i xRho)) ^ 2 ≤ 4 * (∑ i : Fin m, (lamStar i) ^ 2) / rho ^ 2) ∧
    (∀ a μ rho : ℝ, 0 < a → 0 ≤ μ → 0 < rho →
      (∀ r : ℝ, r < a → ∀ M : ℝ, ∃ x : ℝ, 0 ≤ x ∧
        exactL1Penalty (fun t => -a * t) (fun _ : Fin 1 => fun t => t) r x < M) ∧
      (let xRho := a / (μ + rho)
       0 < xRho ∧
       (∀ x : ℝ,
         quadL2Penalty (fun t => (μ / 2) * t ^ 2 - a * t) (fun _ : Fin 1 => fun t => t) rho xRho ≤
         quadL2Penalty (fun t => (μ / 2) * t ^ 2 - a * t) (fun _ : Fin 1 => fun t => t) rho x)))

theorem self_concordant_barriers_and_newton :
    IsSelfConcordant1D (fun x => -Real.log x) (fun x => -(x⁻¹)) (fun x => (x ^ 2)⁻¹)
      (fun x => -2 * (x ^ 3)⁻¹) (Set.Ioi 0) ∧
    (∀ {f f' f'' f''' g g' g'' g''' : ℝ → ℝ} {I : Set ℝ},
      IsSelfConcordant1D f f' f'' f''' I →
      IsSelfConcordant1D g g' g'' g''' I →
      IsSelfConcordant1D (fun x => f x + g x) (fun x => f' x + g' x)
        (fun x => f'' x + g'' x) (fun x => f''' x + g''' x) I) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
      (a : Fin m → E) (b : Fin m → ℝ) (x y : E),
      (∀ i, 0 < b i - inner ℝ (a i) x) →
      (∑ i : Fin m, (inner ℝ (a i) (y - x) / (b i - inner ℝ (a i) x)) ^ 2) < 1 →
      ∀ i, 0 < b i - inner ℝ (a i) y) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
      (a : Fin m → E) (b : Fin m → ℝ) (x v : E) (I : Set ℝ),
      (∀ t ∈ I, ∀ i, 0 < b i - inner ℝ (a i) (x + t • v)) →
      (∃ i, inner ℝ (a i) v ≠ 0) →
      IsSelfConcordant1D
        (fun t => -∑ i : Fin m, Real.log (b i - inner ℝ (a i) (x + t • v)))
        (fun t => ∑ i : Fin m, inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v)))
        (fun t => ∑ i : Fin m, (inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v))) ^ 2)
        (fun t => 2 * ∑ i : Fin m, (inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v))) ^ 3) I) ∧
    (∀ (f f' f'' f''' : ℝ → ℝ),
      0 < f'' 0 →
      let lam := |f' 0| / Real.sqrt (f'' 0)
      let xPlus := -(1 / (1 + lam)) * (f' 0 / f'' 0)
      IsSelfConcordant1D f f' f'' f''' (Set.uIcc 0 xPlus) →
      f xPlus ≤ f 0 - scOmega lam) ∧
    (∀ (f f' f'' f''' : ℝ → ℝ),
      0 < f'' 0 →
      let lam := |f' 0| / Real.sqrt (f'' 0)
      let d := -f' 0 / f'' 0
      lam < 1 →
      IsSelfConcordant1D f f' f'' f''' (Set.uIcc 0 d) →
      let lamPlus := |f' d| / Real.sqrt (f'' d)
      lamPlus ≤ lam ^ 2 * (1 + lam) / (1 - lam) ∧
      lam ^ 2 * (1 + lam) / (1 - lam) ≤ (lam / (1 - lam)) ^ 2 ∧
      (0 < lam → lam < (3 - Real.sqrt 5) / 2 → lamPlus < lam)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
      (f : E → ℝ) (gradF : E → E) (a : Fin m → E) (b : Fin m → ℝ)
      (xMu x : E) (μ : ℝ),
      0 < μ →
      (∀ i, 0 < b i - inner ℝ (a i) xMu) →
      (∀ i, inner ℝ (a i) x ≤ b i) →
      f xMu + inner ℝ (gradF xMu) (x - xMu) ≤ f x →
      gradF xMu + μ • ∑ i : Fin m, (1 / (b i - inner ℝ (a i) xMu)) • a i = 0 →
      f xMu - f x ≤ (m : ℝ) * μ)

theorem frank_wolfe_rate_sparsity_and_lower_bound :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (gradF : E → E) (C : Set E) (x s xStar : E),
      xStar ∈ C →
      f x + inner ℝ (gradF x) (xStar - x) ≤ f xStar →
      (∀ y ∈ C, inner ℝ (gradF x) (x - y) ≤ inner ℝ (gradF x) (x - s)) →
      f x - f xStar ≤ inner ℝ (gradF x) (x - s)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (gradF : E → E) (C : Set E) (x s : ℕ → E) (xStar : E) (L D : ℝ),
      0 ≤ L → 0 ≤ D → xStar ∈ C →
      (∀ t, x t ∈ C ∧ s t ∈ C) →
      (∀ u ∈ C, ∀ v ∈ C, ‖u - v‖ ≤ D) →
      (∀ u v, f v ≤ f u + inner ℝ (gradF u) (v - u) + (L / 2) * ‖v - u‖ ^ 2) →
      (∀ u, f u + inner ℝ (gradF u) (xStar - u) ≤ f xStar) →
      (∀ t, ∀ y ∈ C, inner ℝ (gradF (x t)) (x t - y) ≤ inner ℝ (gradF (x t)) (x t - s t)) →
      (∀ t, x (t + 1) = (1 - 2 / ((t : ℝ) + 2)) • x t + (2 / ((t : ℝ) + 2)) • s t) →
      ∀ T : ℕ, 1 ≤ T → f (x T) - f xStar ≤ 2 * L * D ^ 2 / ((T : ℝ) + 2)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (x s : ℕ → E) (γ : ℕ → ℝ),
      (∀ t, 0 ≤ γ t ∧ γ t ≤ 1) →
      (∀ t, x (t + 1) = (1 - γ t) • x t + γ t • s t) →
      ∀ T : ℕ, ∃ (supp : Finset E) (w : E → ℝ),
        supp.card ≤ T + 1 ∧
        (∀ v ∈ supp, 0 ≤ w v) ∧
        (∑ v ∈ supp, w v = 1) ∧
        (∑ v ∈ supp, w v • v = x T)) ∧
    (∀ (d k : ℕ) (S : Finset (Fin d)) (x : Fin d → ℝ),
      S.card = k → 1 ≤ k → k ≤ d →
      (∀ i, 0 ≤ x i) → (∑ i : Fin d, x i = 1) →
      (∀ i, i ∉ S → x i = 0) →
      ((d : ℝ) - (k : ℝ)) / (2 * (d : ℝ) * (k : ℝ)) ≤
        (1 / 2 : ℝ) * ∑ i : Fin d, (x i - 1 / (d : ℝ)) ^ 2 ∧
      (∀ T : ℕ, k ≤ T + 1 → 2 * (T + 1) ≤ d →
        1 / (4 * ((T : ℝ) + 1)) ≤ (1 / 2 : ℝ) * ∑ i : Fin d, (x i - 1 / (d : ℝ)) ^ 2))

theorem kkt_sc_fw_o48_witness :
    ((∀ x : ℝ, exactL1Penalty (fun t => -2 * t) (fun _ : Fin 1 => fun t => t) 3 0 ≤
        exactL1Penalty (fun t => -2 * t) (fun _ : Fin 1 => fun t => t) 3 x) ∧
     exactL1Penalty (fun t => -2 * t) (fun _ : Fin 1 => fun t => t) 1 10 = -10 ∧
     (∀ rho : ℝ, 0 < rho →
       quadL2Penalty (fun t => -2 * t) (fun _ : Fin 1 => fun t => t) rho (2 / rho) = -2 / rho ∧
       -2 / rho < 0)) ∧
    (|-2 * ((1 / 2 : ℝ) ^ 3)⁻¹| = 2 * ((1 / 2 : ℝ) ^ 2)⁻¹ * Real.sqrt ((1 / 2 : ℝ) ^ 2)⁻¹ ∧
     ((-Real.log 1 + 2 * 1) - (-Real.log (1 / 2) + 2 * (1 / 2)) = scOmega 1) ∧
     ((1 / 4 : ℝ) ^ 2 * (1 + 1 / 4) / (1 - 1 / 4) < 1 / 4)) ∧
    (∀ (S : Finset (Fin 8)) (x : Fin 8 → ℝ),
      S.card ≤ 4 → 1 ≤ S.card →
      (∀ i, 0 ≤ x i) → (∑ i : Fin 8, x i = 1) → (∀ i, i ∉ S → x i = 0) →
      (1 / 16 : ℝ) ≤ (1 / 2 : ℝ) * ∑ i : Fin 8, (x i - 1 / 8) ^ 2 ∧
      (2 * (1 : ℝ) * 2 / ((3 : ℝ) + 2) = 4 / 5))

```

### `O50` — O50 (`O-14` | NEW Level-2 Frontier: Conic/LP Duality, Zero-Sum Minimax, Submodular `(1 - 1/e)` & Adversarial `ℓ_p`–`ℓ_q` Duality)
*File*: `TheoryLab/NNSubRiemannian/O50FarkasMinimaxSubmodularAndAdversarial.lean` (1770 lines | 4 theorems, 16 lemmas, 6 defs)

```lean
theorem minimax_and_lp_duality :
    (∀ {m n : ℕ}, 0 < m → 0 < n → ∀ (A : Fin m → Fin n → ℝ),
      ∃ (xstar : Fin n → ℝ) (ystar : Fin m → ℝ) (v : ℝ),
        inSimplex xstar ∧ inSimplex ystar ∧
        (∀ i : Fin m, v ≤ ∑ j : Fin n, A i j * xstar j) ∧
        (∀ j : Fin n, ∑ i : Fin m, ystar i * A i j ≤ v) ∧
        (∀ x : Fin n → ℝ, inSimplex x → ∃ i : Fin m, ∑ j : Fin n, A i j * x j ≤ v) ∧
        (∀ y : Fin m → ℝ, inSimplex y → ∃ j : Fin n, v ≤ ∑ i : Fin m, y i * A i j) ∧
        (∀ (x' : Fin n → ℝ) (y' : Fin m → ℝ) (v' : ℝ),
          inSimplex x' → inSimplex y' →
          (∀ i, v' ≤ ∑ j, A i j * x' j) →
          (∀ j, ∑ i, y' i * A i j ≤ v') → v' = v)) ∧
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
        (x : Fin n → ℝ) (y : Fin m → ℝ),
      (∀ j, 0 ≤ x j) → (∀ i, b i ≤ ∑ j, A i j * x j) →
      (∀ i, 0 ≤ y i) → (∀ j, ∑ i, A i j * y i ≤ c j) →
      (∑ j, c j * x j - ∑ i, b i * y i =
        ∑ i, y i * (∑ j, A i j * x j - b i) +
        ∑ j, x j * (c j - ∑ i, A i j * y i)) ∧
      (∑ i, b i * y i ≤ ∑ j, c j * x j) ∧
      (∑ j, c j * x j = ∑ i, b i * y i ↔
        (∀ i, y i * (∑ j, A i j * x j - b i) = 0) ∧
        (∀ j, x j * (c j - ∑ i, A i j * y i) = 0))) ∧
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ),
      let K : (Fin n ⊕ Fin m ⊕ Unit) → (Fin n ⊕ Fin m ⊕ Unit) → ℝ := fun p q =>
        match p, q with
        | Sum.inl j, Sum.inr (Sum.inl i) => -A i j
        | Sum.inl j, Sum.inr (Sum.inr ()) => c j
        | Sum.inr (Sum.inl i), Sum.inl j => A i j
        | Sum.inr (Sum.inl i), Sum.inr (Sum.inr ()) => -b i
        | Sum.inr (Sum.inr ()), Sum.inl j => -c j
        | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl i) => b i
        | _, _ => 0
      (∀ p q, K p q = -K q p) ∧
      (∀ w : Fin n ⊕ Fin m ⊕ Unit → ℝ,
        (∀ p, 0 ≤ w p) → (∀ p, 0 ≤ ∑ q, K p q * w q) →
        (∀ p, 0 < w p + ∑ q, K p q * w q) →
        0 < w (Sum.inr (Sum.inr ())) →
        let t := w (Sum.inr (Sum.inr ()))
        let xstar : Fin n → ℝ := fun j => w (Sum.inl j) / t
        let ystar : Fin m → ℝ := fun i => w (Sum.inr (Sum.inl i)) / t
        (∀ j, 0 ≤ xstar j) ∧ (∀ i, b i ≤ ∑ j, A i j * xstar j) ∧
        (∀ i, 0 ≤ ystar i) ∧ (∀ j, ∑ i, A i j * ystar i ≤ c j) ∧
        (∑ j, c j * xstar j = ∑ i, b i * ystar i) ∧
        (∀ i, 0 < ystar i + (∑ j, A i j * xstar j - b i)) ∧
        (∀ j, 0 < xstar j + (c j - ∑ i, A i j * ystar i)))) ∧
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ),
      (∃ x₀ : Fin n → ℝ, (∀ j, 0 ≤ x₀ j) ∧ ∀ i, b i ≤ ∑ j, A i j * x₀ j) →
      (∃ y₀ : Fin m → ℝ, (∀ i, 0 ≤ y₀ i) ∧ ∀ j, ∑ i, A i j * y₀ i ≤ c j) →
      ∃ (xstar : Fin n → ℝ) (ystar : Fin m → ℝ),
        (∀ j, 0 ≤ xstar j) ∧ (∀ i, b i ≤ ∑ j, A i j * xstar j) ∧
        (∀ i, 0 ≤ ystar i) ∧ (∀ j, ∑ i, A i j * ystar i ≤ c j) ∧
        (∑ j, c j * xstar j = ∑ i, b i * ystar i) ∧
        (∀ i, 0 < ystar i + (∑ j, A i j * xstar j - b i)) ∧
        (∀ j, 0 < xstar j + (c j - ∑ i, A i j * ystar i)))

theorem submodular_greedy_and_curvature_bound {Ω : Type*} [DecidableEq Ω]
    (f : Finset Ω → ℝ) (hf : IsNormMonoSubmod f) {k : ℕ} (hk : 0 < k)
    (Sstar : Finset Ω) (hcard : Sstar.card ≤ k) :
    (∀ (S : ℕ → Finset Ω), S 0 = ∅ → (∀ t, S t ⊆ S (t + 1)) →
      (∀ t < k, ∀ e : Ω, f (insert e (S t)) - f (S t) ≤ f (S (t + 1)) - f (S t)) →
      (1 - (1 - 1 / (k : ℝ)) ^ k) * f Sstar ≤ f (S k) ∧
      (1 - Real.exp (-1)) * f Sstar ≤ f (S k)) ∧
    (∀ {c : ℝ}, 0 < c → c ≤ 1 →
      (∀ (S : Finset Ω) (e : Ω), e ∉ S → (1 - c) * f {e} ≤ f (insert e S) - f S) →
      ∀ (S : ℕ → Finset Ω) (e : ℕ → Ω), S 0 = ∅ →
        (∀ j, S (j + 1) = insert (e j) (S j)) → (∀ j, e j ∉ S j) →
        (∀ t < k, ∀ x : Ω, f (insert x (S t)) - f (S t) ≤ f (S (t + 1)) - f (S t)) →
        Disjoint (S k) Sstar →
        (1 / c) * (1 - (1 - c / (k : ℝ)) ^ k) * f Sstar ≤ f (S k) ∧
        (1 / c) * (1 - Real.exp (-c)) * f Sstar ≤ f (S k)) ∧
    ((∀ (S : Finset Ω) (x : Ω), x ∉ S → f (insert x S) - f S = f {x}) →
      ∀ (S : ℕ → Finset Ω) (e : ℕ → Ω), S 0 = ∅ →
        (∀ j, S (j + 1) = insert (e j) (S j)) → (∀ j, e j ∉ S j) →
        (∀ t < k, ∀ x : Ω, f (insert x (S t)) - f (S t) ≤ f (S (t + 1)) - f (S t)) →
        f Sstar ≤ f (S k))

theorem adversarial_lp_lq_duality :
    (∀ {n : ℕ} (w : Fin n → ℝ) {ε : ℝ}, 0 ≤ ε →
      (∀ δ : Fin n → ℝ, linfNorm δ ≤ ε → ∑ j, w j * δ j ≤ ε * l1Norm w) ∧
      (∃ δ : Fin n → ℝ, linfNorm δ ≤ ε ∧ ∑ j, w j * δ j = ε * l1Norm w)) ∧
    (∀ {n : ℕ} (w : Fin n → ℝ) {ε : ℝ}, 0 ≤ ε →
      (∀ δ : Fin n → ℝ, l2Norm δ ≤ ε → ∑ j, w j * δ j ≤ ε * l2Norm w) ∧
      (∃ δ : Fin n → ℝ, l2Norm δ ≤ ε ∧ ∑ j, w j * δ j = ε * l2Norm w)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (w : Fin n → ℝ) {ε : ℝ}, 0 ≤ ε →
      (∀ δ : Fin n → ℝ, l1Norm δ ≤ ε → ∑ j, w j * δ j ≤ ε * linfNorm w) ∧
      (∃ δ : Fin n → ℝ, l1Norm δ ≤ ε ∧ ∑ j, w j * δ j = ε * linfNorm w)) ∧
    (∀ {n : ℕ} (ℓ : ℝ → ℝ), Antitone ℓ → ∀ (w x : Fin n → ℝ) (b y ε : ℝ),
      (y = 1 ∨ y = -1) → 0 ≤ ε →
      IsGreatest ((fun δ : Fin n → ℝ => ℓ (y * (∑ j, w j * (x j + δ j) + b))) ''
          {δ | linfNorm δ ≤ ε})
        (ℓ (y * (∑ j, w j * x j + b) - ε * l1Norm w)) ∧
      IsGreatest ((fun δ : Fin n → ℝ => ℓ (y * (∑ j, w j * (x j + δ j) + b))) ''
          {δ | l2Norm δ ≤ ε})
        (ℓ (y * (∑ j, w j * x j + b) - ε * l2Norm w)) ∧
      (0 < n →
        IsGreatest ((fun δ : Fin n → ℝ => ℓ (y * (∑ j, w j * (x j + δ j) + b))) ''
            {δ | l1Norm δ ≤ ε})
          (ℓ (y * (∑ j, w j * x j + b) - ε * linfNorm w))))

theorem duality_submodular_adv_o50_witness :
    (let A : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![-1, 1]]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     inSimplex p ∧
     (∀ i : Fin 2, (0 : ℝ) ≤ ∑ j : Fin 2, A i j * p j) ∧
     (∀ j : Fin 2, ∑ i : Fin 2, p i * A i j ≤ 0) ∧
     (∀ (x' y' : Fin 2 → ℝ) (v' : ℝ), inSimplex x' → inSimplex y' →
       (∀ i, v' ≤ ∑ j, A i j * x' j) → (∀ j, ∑ i, y' i * A i j ≤ v') → v' = 0)) ∧
    (let cov : Fin 3 → Finset (Fin 4) := ![{0, 2}, {0, 1}, {2, 3}]
     let f : Finset (Fin 3) → ℝ := fun S => ((S.biUnion cov).card : ℝ) / 4
     IsNormMonoSubmod f ∧
     f ({0, 1} : Finset (Fin 3)) = 3 / 4 ∧
     f ({1, 2} : Finset (Fin 3)) = 1 ∧
     f ({0, 1} : Finset (Fin 3)) = (1 - (1 - 1 / (2 : ℝ)) ^ 2) * f ({1, 2} : Finset (Fin 3))) ∧
    (∀ d : ℕ, 0 < d →
      let w : Fin d → ℝ := fun _ => 1
      l1Norm w = (d : ℝ) ∧ l2Norm w = Real.sqrt (d : ℝ) ∧ linfNorm w = 1 ∧
      l1Norm w = Real.sqrt (d : ℝ) * l2Norm w ∧
      (2 ≤ d → l2Norm w < l1Norm w))

```

### `O51` — O51 (`O-15` | NEW Level-2 Frontier: Optimal Control, Discrete LQR/DARE, Kalman Duality & `H_∞` Riccati)
*File*: `TheoryLab/NNSubRiemannian/O51LQRRiccatiKalmanAndPontryagin.lean` (1559 lines | 3 theorems, 29 lemmas, 15 defs)

```lean
theorem kalman_lqr_duality_and_joseph :
    (∀ {n p : ℕ} (Pcov : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
       (R_v : Matrix (Fin p) (Fin p) ℝ), IsPSD Pcov → IsPD R_v →
       let L := kalmanGain Pcov C R_v
       let SK := kalmanS Pcov C R_v
       (∀ G : Matrix (Fin n) (Fin p) ℝ,
         josephCov Pcov C R_v G = josephCov Pcov C R_v L + (G - L) * SK * (G - L)ᵀ ∧
         LoewnerLe (josephCov Pcov C R_v L) (josephCov Pcov C R_v G) ∧
         (josephCov Pcov C R_v G = josephCov Pcov C R_v L ↔ G = L)) ∧
       josephCov Pcov C R_v L = Pcov - Pcov * Cᵀ * SK⁻¹ * C * Pcov ∧
       (IsPD Pcov → IsPD (josephCov Pcov C R_v L) ∧
         (josephCov Pcov C R_v L)⁻¹ = Pcov⁻¹ + Cᵀ * R_v⁻¹ * C)) ∧
    (∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
       (Q_w : Matrix (Fin n) (Fin n) ℝ) (R_v : Matrix (Fin p) (Fin p) ℝ)
       (Pcov : Matrix (Fin n) (Fin n) ℝ), IsPSD Pcov → IsPD R_v →
       kalmanStep A C Q_w R_v Pcov = riccatiStep Aᵀ Cᵀ Q_w R_v Pcov ∧
       (A * kalmanGain Pcov C R_v)ᵀ = lqrGain Aᵀ Cᵀ R_v Pcov) ∧
    (∀ (q r : ℝ), 0 < q → 0 < r →
      let pStar := (q + Real.sqrt (q ^ 2 + 4 * q * r)) / 2
      let kStar := pStar / (pStar + r)
      0 < pStar ∧
      pStar = q + pStar * r / (r + pStar) ∧
      (∀ p : ℝ, 0 < p → p = q + p * r / (r + p) → p = pStar) ∧
      0 < kStar ∧ kStar < 1 ∧
      kStar = (q / r + Real.sqrt ((q / r) ^ 2 + 4 * (q / r))) /
        (2 + q / r + Real.sqrt ((q / r) ^ 2 + 4 * (q / r)))) ∧
    Tendsto (fun s : ℝ => (s + Real.sqrt (s ^ 2 + 4 * s)) / (2 + s + Real.sqrt (s ^ 2 + 4 * s)))
      atTop (nhds 1) ∧
    Tendsto (fun s : ℝ => (s + Real.sqrt (s ^ 2 + 4 * s)) / (2 + s + Real.sqrt (s ^ 2 + 4 * s)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

theorem continuous_care_pontryagin_and_hinfty :
    (∀ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
       (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ),
       Q.IsSymm → R.IsSymm →
       let H := lqrHam A B Q R
       Hᵀ * sympJ n + sympJ n * H = 0 ∧
       (∀ lam : ℝ, (lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - H).det =
         ((-lam) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - H).det) ∧
       (∀ P : Matrix (Fin n) (Fin n) ℝ,
         Aᵀ * P + P * A - P * (B * R⁻¹ * Bᵀ) * P + Q = 0 →
         H * (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 P 0 :
           Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
           Matrix.fromBlocks (A - B * R⁻¹ * Bᵀ * P) 0 (P * (A - B * R⁻¹ * Bᵀ * P)) 0)) ∧
    (∀ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
       (Q P : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ),
       Q.IsSymm → IsPD R → P.IsSymm →
       Aᵀ * P + P * A - P * (B * R⁻¹ * Bᵀ) * P + Q = 0 →
       let K := R⁻¹ * Bᵀ * P
       ∀ (T : ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
         0 ≤ T →
         (∀ t ∈ Set.uIcc 0 T, ∀ i, HasDerivAt (fun s => x s i) ((A *ᵥ x t + B *ᵥ u t) i) t) →
         IntervalIntegrable (fun t => dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t))
           MeasureTheory.volume 0 T →
         IntervalIntegrable (fun t => dotProduct (u t + K *ᵥ x t) (R *ᵥ (u t + K *ᵥ x t)))
           MeasureTheory.volume 0 T →
         (∫ t in (0 : ℝ)..T, (dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t))) =
           dotProduct (x 0) (P *ᵥ x 0) - dotProduct (x T) (P *ᵥ x T) +
           ∫ t in (0 : ℝ)..T, dotProduct (u t + K *ᵥ x t) (R *ᵥ (u t + K *ᵥ x t)) ∧
         dotProduct (x 0) (P *ᵥ x 0) - dotProduct (x T) (P *ᵥ x T) ≤
           ∫ t in (0 : ℝ)..T, (dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t))) ∧
    (∀ {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
       (D : Matrix (Fin n) (Fin q) ℝ) (Q P : Matrix (Fin n) (Fin n) ℝ)
       (R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ),
       0 < γ → IsPD R → P.IsSymm →
       Aᵀ * P + P * A - P * (B * R⁻¹ * Bᵀ - (γ ^ 2)⁻¹ • (D * Dᵀ)) * P + Q = 0 →
       let K := R⁻¹ * Bᵀ * P
       let Kw := (γ ^ 2)⁻¹ • (Dᵀ * P)
       ∀ (T : ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (w : ℝ → Fin q → ℝ),
         0 ≤ T →
         (∀ t ∈ Set.uIcc 0 T, ∀ i,
           HasDerivAt (fun s => x s i) ((A *ᵥ x t + B *ᵥ u t + D *ᵥ w t) i) t) →
         (∀ t ∈ Set.uIcc 0 T,
           dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t) - γ ^ 2 * dotProduct (w t) (w t) +
             2 * dotProduct (x t) (P *ᵥ (A *ᵥ x t + B *ᵥ u t + D *ᵥ w t)) =
           dotProduct (u t + K *ᵥ x t) (R *ᵥ (u t + K *ᵥ x t)) -
             γ ^ 2 * dotProduct (w t - Kw *ᵥ x t) (w t - Kw *ᵥ x t)) ∧
         (∀ (hu : ∀ t ∈ Set.uIcc 0 T, u t = -(K *ᵥ x t)),
           IntervalIntegrable (fun t => dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t))
             MeasureTheory.volume 0 T →
           IntervalIntegrable (fun t => dotProduct (w t) (w t)) MeasureTheory.volume 0 T →
           IntervalIntegrable (fun t => dotProduct (w t - Kw *ᵥ x t) (w t - Kw *ᵥ x t))
             MeasureTheory.volume 0 T →
           (∫ t in (0 : ℝ)..T, (dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t))) +
             dotProduct (x T) (P *ᵥ x T) ≤
             dotProduct (x 0) (P *ᵥ x 0) + γ ^ 2 * ∫ t in (0 : ℝ)..T, dotProduct (w t) (w t))) ∧
    (∀ γ : ℝ, 0 < γ →
      ((∃ p : ℝ, 0 < p ∧ -p ^ 2 * (1 - (γ ^ 2)⁻¹) + 1 = 0) ↔ 1 < γ) ∧
      (1 < γ → ∀ p : ℝ, 0 < p → -p ^ 2 * (1 - (γ ^ 2)⁻¹) + 1 = 0 →
        p = 1 / Real.sqrt (1 - (γ ^ 2)⁻¹)))

theorem lqr_kalman_hinfty_o51_witness :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
     let B : Matrix (Fin 2) (Fin 1) ℝ := ![![0], ![1]]
     let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
     let R : Matrix (Fin 1) (Fin 1) ℝ := 1
     let P2 : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 5 / 2]]
     riccatiSeq A B Q R 0 1 = 1 ∧
     riccatiSeq A B Q R 0 2 = P2 ∧
     LoewnerLt 1 P2 ∧
     lqrCost A B Q R 0 ![0, 1] (fun _ => ![0]) 2 = 3 ∧
     dotProduct (![0, 1] : Fin 2 → ℝ) (P2 *ᵥ ![0, 1]) = 5 / 2 ∧
     lqrCost A B Q R 0 ![0, 1] (fun t => if t = 0 then ![-(1 / 2)] else ![0]) 2 = 5 / 2) ∧
    (let φ : ℝ := (1 + Real.sqrt 5) / 2
     let K : ℝ := φ / (1 + φ)
     φ = 1 + φ - φ ^ 2 / (1 + φ) ∧
     K = 1 / φ ∧
     0 < 1 - K ∧ 1 - K < 1 ∧
     (1 / φ)⁻¹ = φ ∧
     φ⁻¹ + 1 = φ) ∧
    (let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
       lqrHam (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1
     Hᵀ * sympJ 1 + sympJ 1 * H = 0 ∧
     H * (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 0 :
       Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
       Matrix.fromBlocks (-1) 0 (-1) 0 ∧
     -((Real.sqrt 2) ^ 2) * (1 - ((Real.sqrt 2) ^ 2)⁻¹) + 1 = 0 ∧
     ∀ p : ℝ, -p ^ 2 * (1 - ((1 : ℝ) ^ 2)⁻¹) + 1 ≠ 0)

```

### `O52` — O52 (`O-16` | NEW Level-2 Frontier: Mechanism Design, Gale–Shapley Stable Matching, DRO Dualities & Rado–Edmonds Matroid `iff`)
*File*: `TheoryLab/NNSubRiemannian/O52MechanismStableMatchingDROAndMatroid.lean` (1487 lines | 4 theorems, 1 lemmas, 21 defs)

```lean
theorem vcg_myerson_and_bulow_klemperer :
    (∀ {n : ℕ} {Ω : Type*} (v : Fin n → Ω → ℝ) (i : Fin n) (t b : Ω → ℝ)
        (ωT ωB ωP : Ω),
      (∀ ω, totalWelfare (updateVal v i t) ω ≤ totalWelfare (updateVal v i t) ωT) →
      (∀ ω, otherWelfare v i ω ≤ otherWelfare v i ωP) →
      0 ≤ t ωP →
      let hP := otherWelfare v i ωP
      t ωB - vcgPay (updateVal v i b) i ωB hP ≤ t ωT - vcgPay (updateVal v i t) i ωT hP ∧
      0 ≤ t ωT - vcgPay (updateVal v i t) i ωT hP ∧
      0 ≤ vcgPay (updateVal v i t) i ωT hP) ∧
    (∀ (t b M : ℝ),
      (if b ≥ M then t - M else 0) ≤ (if t ≥ M then t - M else 0) ∧
      0 ≤ (if t ≥ M then t - M else 0)) ∧
    (∀ {B : ℝ} (x p : ℝ → ℝ), 0 ≤ B →
      IntervalIntegrable x MeasureTheory.volume 0 B →
      (IsDSIC1D x p B ↔
        MonotoneOn x (Set.Icc 0 B) ∧
        ∀ v ∈ Set.Icc 0 B, p v = p 0 + v * x v - ∫ t in (0 : ℝ)..v, x t)) ∧
    (∀ {B : ℝ} (x p₁ p₂ : ℝ → ℝ), 0 ≤ B →
      IntervalIntegrable x MeasureTheory.volume 0 B →
      IsDSIC1D x p₁ B → IsDSIC1D x p₂ B → p₁ 0 = p₂ 0 →
      ∀ v ∈ Set.Icc 0 B, p₁ v = p₂ v) ∧
    (∀ (r : ℝ), r ∈ Set.Icc 0 1 →
      (∫ v in r..1, (2 * v - 1)) = r * (1 - r) ∧ r * (1 - r) ≤ 1 / 4 ∧
      (r * (1 - r) = 1 / 4 ↔ r = 1 / 2)) ∧
    (∀ (n : ℕ), 1 ≤ n →
      (n : ℝ) * (∫ v in (1 / 2 : ℝ)..1, (2 * v - 1) * v ^ (n - 1)) = myersonRevOpt n ∧
      ((n : ℝ) + 1) * (∫ v in (0 : ℝ)..1, (2 * v - 1) * v ^ n) = vickreyRevNoRes n ∧
      myersonRevOpt n < vickreyRevNoRes n)

theorem gale_shapley_stable_matching {n : ℕ} (mRank wRank : Fin n → Fin n → Fin n)
    (hm : ∀ m, Function.Bijective (mRank m))
    (hw : ∀ w, Function.Bijective (wRank w)) :
    ∃ σ : Equiv.Perm (Fin n),
      IsStableMatching mRank wRank σ ∧
      (∀ τ : Equiv.Perm (Fin n), IsStableMatching mRank wRank τ →
        (∀ m : Fin n, mRank m (σ m) ≤ mRank m (τ m)) ∧
        (∀ w : Fin n, wRank w (τ.symm w) ≤ wRank w (σ.symm w)))

theorem dro_chi2_tv_and_wasserstein_duality {n : ℕ} (hn : 0 < n) :
    (∀ (ℓ p : Fin n → ℝ) (ρ : ℝ), 0 ≤ ρ → (∑ i, p i = 1) → chi2Unif p ≤ ρ →
      ∑ i, p i * ℓ i ≤ empMean ℓ + Real.sqrt (ρ * empVar ℓ)) ∧
    (∀ (ℓ p : Fin n → ℝ) (ρ lam η : ℝ), 0 < lam → (∑ i, p i = 1) → chi2Unif p ≤ ρ →
      ∑ i, p i * ℓ i ≤ empMean ℓ + lam * ρ + (1 / (4 * lam * (n : ℝ))) * ∑ i, (ℓ i - η) ^ 2) ∧
    (∀ (ℓ : Fin n → ℝ) (ρ : ℝ), 0 ≤ ρ → 0 < empVar ℓ →
      (∀ i, Real.sqrt (ρ / empVar ℓ) * (empMean ℓ - ℓ i) ≤ 1) →
      let pStar : Fin n → ℝ := fun i => (1 / (n : ℝ)) * (1 + Real.sqrt (ρ / empVar ℓ) * (ℓ i - empMean ℓ))
      (∀ i, 0 ≤ pStar i) ∧ (∑ i, pStar i = 1) ∧ chi2Unif pStar = ρ ∧
      ∑ i, pStar i * ℓ i = empMean ℓ + Real.sqrt (ρ * empVar ℓ)) ∧
    (∀ (ℓ p q : Fin n → ℝ) (ρ Lmin Lmax : ℝ),
      (∑ i, p i = 1) → (∑ i, q i = 1) → finTV p q ≤ ρ →
      (∀ i, Lmin ≤ ℓ i ∧ ℓ i ≤ Lmax) →
      ∑ i, p i * ℓ i ≤ ∑ i, q i * ℓ i + ρ * (Lmax - Lmin)) ∧
    (∀ (ℓ q : Fin n → ℝ) (ρ : ℝ) (iMin iMax : Fin n),
      0 ≤ ρ → (∀ i, 0 ≤ q i) → (∑ i, q i = 1) → ρ ≤ q iMin → iMin ≠ iMax →
      let pStar : Fin n → ℝ := fun i =>
        if i = iMax then q i + ρ else if i = iMin then q i - ρ else q i
      (∀ i, 0 ≤ pStar i) ∧ (∑ i, pStar i = 1) ∧ finTV pStar q = ρ ∧
      ∑ i, pStar i * ℓ i = ∑ i, q i * ℓ i + ρ * (ℓ iMax - ℓ iMin)) ∧
    (∀ (d : Fin n → Fin n → ℝ) (f p q : Fin n → ℝ) (π : Fin n → Fin n → ℝ) (L ε : ℝ),
      0 ≤ L → (∀ x y, 0 ≤ π x y) →
      (∀ x, ∑ y, π x y = p x) → (∀ y, ∑ x, π x y = q y) →
      (∀ x y, |f x - f y| ≤ L * d x y) →
      (∑ x, ∑ y, π x y * d x y ≤ ε) →
      ∑ x, p x * f x - ∑ y, q y * f y ≤ L * ε)

theorem rado_edmonds_matroid_greedy_iff_and_o52_witness :
    (∀ {n : ℕ} (I : Finset (Fin n) → Prop), IsHereditary I →
      (HasExchange I ↔
        ∀ (w : Fin n → ℝ) (ord : Equiv.Perm (Fin n)),
          (∀ e, 0 ≤ w e) →
          (∀ i j : Fin n, i ≤ j → w (ord j) ≤ w (ord i)) →
          ∀ B : Finset (Fin n), I B → ∑ e ∈ B, w e ≤ ∑ e ∈ greedySet I ord, w e)) ∧
    (myersonRevOpt 1 = 1 / 4 ∧ vickreyRevNoRes 1 = 1 / 3 ∧ myersonRevOpt 1 < vickreyRevNoRes 1 ∧
     myersonRevOpt 2 = 5 / 12 ∧ vickreyRevNoRes 2 = 1 / 2 ∧ myersonRevOpt 2 < vickreyRevNoRes 2 ∧
     (let mR : Fin 2 → Fin 2 → Fin 2 := ![id, Equiv.swap 0 1]
      let wR : Fin 2 → Fin 2 → Fin 2 := ![Equiv.swap 0 1, id]
      IsStableMatching mR wR (Equiv.refl _) ∧ IsStableMatching mR wR (Equiv.swap 0 1)) ∧
     (let ℓ : Fin 3 → ℝ := ![0, 1, 2]; let p : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
      empMean ℓ = 1 ∧ empVar ℓ = 2 / 3 ∧ chi2Unif p = 1 / 6 ∧
      ∑ i, p i * ℓ i = 4 / 3 ∧ empMean ℓ + Real.sqrt ((1 / 6) * empVar ℓ) = 4 / 3) ∧
     (let I : Finset (Fin 3) → Prop := fun S => S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {1, 2}
      let w : Fin 3 → ℝ := ![3 / 2, 1, 1]
      IsHereditary I ∧ ¬ HasExchange I ∧
      greedySet I (Equiv.refl _) = {0} ∧
      ∑ e ∈ greedySet I (Equiv.refl _), w e = 3 / 2 ∧
      ∑ e ∈ ({1, 2} : Finset (Fin 3)), w e = 2))

```

### `O53` — O53 (`O-17` | NEW Level-2 Frontier: EXP3 Adversarial Bandits, SVRG Variance Reduction, Zeroth-Order Smoothing & Prophet / Secretary Online Selection)
*File*: `TheoryLab/NNSubRiemannian/O53EXP3SVRGZerothOrderAndProphet.lean` (1504 lines | 6 theorems, 2 lemmas, 12 defs)

```lean
theorem exp3_adversarial_bandit_regret {K : ℕ} (hK : 1 ≤ K) :
    (∀ (T : ℕ) (η : ℝ), 0 < η → ∀ (ℓ : ℕ → Fin K → ℝ),
      (∀ t i, 0 ≤ ℓ t i) → (∀ t i, ℓ t i ≤ 1) →
      ∀ iStar : Fin K,
        exp3Loss η ℓ T 0 - (∑ t ∈ Finset.range T, ℓ t iStar) ≤
          Real.log (K : ℝ) / η + η * (K : ℝ) * (T : ℝ) / 2) ∧
    (2 ≤ K → ∀ (T : ℕ), 1 ≤ T → ∀ (ℓ : ℕ → Fin K → ℝ),
      (∀ t i, 0 ≤ ℓ t i) → (∀ t i, ℓ t i ≤ 1) →
      ∀ iStar : Fin K,
        let ηstar := Real.sqrt (2 * Real.log (K : ℝ) / ((K : ℝ) * (T : ℝ)))
        exp3Loss ηstar ℓ T 0 - (∑ t ∈ Finset.range T, ℓ t iStar) ≤
          Real.sqrt (2 * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ)))

theorem svrg_linear_convergence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → E → ℝ) (g : Fin n → E → E) (xstar : E) {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ)
    (hcoco : ∀ (i : Fin n) (x : E),
      ‖g i x - g i xstar‖ ^ 2 ≤ 2 * L * (f i x - f i xstar - inner ℝ (g i xstar) (x - xstar)))
    (hopt : ∑ i : Fin n, g i xstar = 0)
    (hsc : ∀ x : E,
      (μ / 2) * ‖x - xstar‖ ^ 2 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (f i x - f i xstar)) :
    let F : E → ℝ := fun x => (1 / (n : ℝ)) * ∑ i : Fin n, f i x
    let gF : E → E := fun x => (1 / (n : ℝ)) • ∑ i : Fin n, g i x
    let v : E → E → Fin n → E := fun x xtilde i => g i x - g i xtilde + gF xtilde
    (∀ x xtilde : E,
      (1 / (n : ℝ)) • ∑ i : Fin n, v x xtilde i = gF x ∧
      (1 / (n : ℝ)) * ∑ i : Fin n, ‖v x xtilde i‖ ^ 2 ≤
        4 * L * ((F x - F xstar) + (F xtilde - F xstar))) ∧
    (∀ (η : ℝ), 0 < η → η < 1 / (2 * L) → ∀ (m : ℕ), 1 ≤ m →
      ∀ (xtilde : E) (traj : ℕ → E) (h0 : traj 0 = xtilde)
        (hstep : ∀ k < m,
          ‖traj (k + 1) - xstar‖ ^ 2 ≤
            ‖traj k - xstar‖ ^ 2 - 2 * η * inner ℝ (gF (traj k)) (traj k - xstar) +
              η ^ 2 * ((1 / (n : ℝ)) * ∑ i : Fin n, ‖v (traj k) xtilde i‖ ^ 2))
        (hconv : ∀ k < m, F (traj k) - F xstar ≤ inner ℝ (gF (traj k)) (traj k - xstar)),
      (1 / (m : ℝ)) * ∑ k ∈ Finset.range m, (F (traj k) - F xstar) ≤
        (1 / (μ * η * (1 - 2 * L * η) * (m : ℝ)) + 2 * L * η / (1 - 2 * L * η)) *
          (F xtilde - F xstar)) ∧
    (∀ (m : ℕ), 50 * L / μ ≤ (m : ℝ) →
      1 / (μ * (1 / (10 * L)) * (1 - 2 * L * (1 / (10 * L))) * (m : ℝ)) +
        2 * L * (1 / (10 * L)) / (1 - 2 * L * (1 / (10 * L))) ≤ 1 / 2)

theorem zeroth_order_smoothing_bounds {d : ℕ} (μ : ℝ) (hμ : 0 < μ) :
    (∀ (f : (Fin d → ℝ) → ℝ) {L : ℝ}, 0 ≤ L →
      (∀ x y, |f x - f y| ≤ L * Real.sqrt (∑ j : Fin d, (x j - y j) ^ 2)) →
      ∀ x, |radSmooth f μ x - f x| ≤ μ * Real.sqrt (d : ℝ) * L) ∧
    (∀ (f : (Fin d → ℝ) → ℝ) (grad : Fin d → ℝ) (x : Fin d → ℝ) {L1 : ℝ}, 0 ≤ L1 →
      (∀ h : Fin d → ℝ,
        |f (fun j => x j + h j) - f x - ∑ j : Fin d, grad j * h j| ≤
          (L1 / 2) * ∑ j : Fin d, (h j) ^ 2) →
      (|radSmooth f μ x - f x| ≤ (L1 / 2) * (d : ℝ) * μ ^ 2) ∧
      (∑ j : Fin d, (radExp (fun r => zoGradFwd f μ x r j) - grad j) ^ 2 ≤
        ((L1 / 2) * (d : ℝ) * μ) ^ 2) ∧
      (radExp (fun r => ∑ j : Fin d, (zoGradFwd f μ x r j) ^ 2) ≤
        2 * (d : ℝ) * (∑ j : Fin d, (grad j) ^ 2) + (L1 ^ 2 / 2) * (d : ℝ) ^ 3 * μ ^ 2)) ∧
    (∀ (A : Fin d → Fin d → ℝ) (hA : ∀ i j, A j i = A i j) (b : Fin d → ℝ) (c : ℝ)
      (x : Fin d → ℝ) (j : Fin d),
      let q : (Fin d → ℝ) → ℝ := fun z =>
        (1 / 2) * (∑ i, ∑ k, z i * A i k * z k) + (∑ i, b i * z i) + c
      radExp (fun r => zoGradCent q μ x r j) = (∑ k, A j k * x k) + b j)

theorem samuel_cahn_prophet_inequality {n : ℕ} (m : Fin n → ℕ)
    (p : ∀ i, Fin (m i) → ℝ) (x : ∀ i, Fin (m i) → ℝ)
    (hp_nn : ∀ i s, 0 ≤ p i s) (hp_sum : ∀ i, ∑ s : Fin (m i), p i s = 1)
    (hx_nn : ∀ i s, 0 ≤ x i s) :
    let exMax : ℝ := ∑ ω : ∀ i : Fin n, Fin (m i),
      (∏ i : Fin n, p i (ω i)) * (Finset.univ.fold max (0 : ℝ) fun i => x i (ω i))
    let τ : ℝ := exMax / 2
    exMax / 2 ≤ prophetAlgVal m p x τ

theorem secretary_unimodality_and_inv_e {n : ℕ} (hn : 2 ≤ n) :
    (∀ r : ℕ, 1 ≤ r → r < n →
      (secProb n r ≤ secProb n (r + 1) ↔
        1 ≤ ∑ k ∈ Finset.Icc (r + 1) n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ))) ∧
    (∀ r : ℕ, 2 ≤ r → r ≤ n →
      (∑ k ∈ Finset.Icc r n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ 1 →
      1 < ∑ k ∈ Finset.Icc (r - 1) n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) →
      1 / Real.exp 1 - 1 / (n : ℝ) ≤ secProb n r)

theorem prophet_secretary_and_o53_witness :
    (∀ (ℓ : ℕ → Fin 2 → ℝ), (∀ t i, 0 ≤ ℓ t i) → (∀ t i, ℓ t i ≤ 1) → ∀ iStar : Fin 2,
      exp3Loss (Real.sqrt (2 * Real.log 2 / 16)) ℓ 8 0 - ∑ t ∈ Finset.range 8, ℓ t iStar ≤
        4 * Real.sqrt (2 * Real.log 2)) ∧
    (1 / ((1 : ℝ) * (1 / (10 * 10)) * (1 - 2 * 10 * (1 / (10 * 10))) * 500) +
      2 * 10 * (1 / (10 * 10)) / (1 - 2 * 10 * (1 / (10 * 10))) = 1 / 2) ∧
    (let A : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 2]]
     let b : Fin 2 → ℝ := ![-1, 0]
     let q : (Fin 2 → ℝ) → ℝ := fun z =>
       (1 / 2) * (∑ i, ∑ k, z i * A i k * z k) + (∑ i, b i * z i)
     radExp (fun r => zoGradCent q 1 ![3, 4] r 0) = 9) ∧
    (let p : ∀ _ : Fin 2, Fin 2 → ℝ := ![fun _ => 1 / 2, ![1 / 10, 9 / 10]]
     let x : ∀ _ : Fin 2, Fin 2 → ℝ := ![fun _ => 1, ![10, 0]]
     prophetAlgVal (fun _ => 2) p x (19 / 20) = 1) ∧
    (secProb 3 2 = 1 / 2 ∧ secProb 4 2 = 11 / 24)

```

### `O54` — O54 (`O-18` | NEW Level-2 Frontier: Conjugate Gradient & `A45` Chebyshev Rate, Randomized Kaczmarz & Alternating Projections, Huber / Median / Geometric-Median Breakdown & Blackwel
*File*: `TheoryLab/NNSubRiemannian/O54KaczmarzCGHuberAndBlackwell.lean` (2460 lines | 5 theorems, 0 lemmas, 10 defs)

```lean
theorem conjugate_gradient_krylov_and_chebyshev {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hAsym : A.IsSymm)
    (hApd : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < aNormSq A v)
    (b x₀ xstar : Fin n → ℝ) (hxstar : A.mulVec xstar = b) :
    let hAh : A.IsHermitian

theorem randomized_kaczmarz_and_alt_proj :
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (xstar x₀ : Fin n → ℝ) (lam_min : ℝ),
      0 < m →
      (∀ i : Fin m, 0 < dotProduct (A i) (A i)) →
      (∀ i : Fin m, dotProduct (A i) xstar = b i) →
      let rowSpace := Submodule.span ℝ (Set.range A);
      let frobSq := ∑ i : Fin m, dotProduct (A i) (A i);
      let p : Fin m → ℝ := fun i => dotProduct (A i) (A i) / frobSq;
      x₀ - xstar ∈ rowSpace →
      0 ≤ lam_min →
      (∀ v ∈ rowSpace, lam_min * dotProduct v v ≤ ∑ i : Fin m, (dotProduct (A i) v) ^ 2) →
      (∀ i : Fin m, ∀ x : Fin n → ℝ,
        dotProduct (kaczStep A b i x - xstar) (kaczStep A b i x - xstar) =
          dotProduct (x - xstar) (x - xstar) -
            (dotProduct (A i) (x - xstar)) ^ 2 / dotProduct (A i) (A i)) ∧
      0 ≤ 1 - lam_min / frobSq ∧
      (∀ T : ℕ, rkExpect A b p xstar T x₀ ≤
        (1 - lam_min / frobSq) ^ T * dotProduct (x₀ - xstar) (x₀ - xstar))) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (M N : Submodule ℝ E) (PM PN PI : E →ₗ[ℝ] E) (cF : ℝ),
      (∀ x, PM x ∈ M ∧ ∀ y ∈ M, ⟪x - PM x, y⟫ = 0) →
      (∀ x, PN x ∈ N ∧ ∀ y ∈ N, ⟪x - PN x, y⟫ = 0) →
      (∀ x, PI x ∈ M ⊓ N ∧ ∀ y ∈ M ⊓ N, ⟪x - PI x, y⟫ = 0) →
      0 ≤ cF → cF ≤ 1 →
      (∀ u ∈ M, ∀ v ∈ N, PI u = 0 → PI v = 0 → |⟪u, v⟫| ≤ cF * ‖u‖ * ‖v‖) →
      (∀ x : E, ∀ t : ℕ, 1 ≤ t →
        ‖(PN ∘ PM)^[t] x - PI x‖ ≤ cF ^ (2 * t - 1) * ‖x - PI x‖) ∧
      (∀ u ∈ M, ∀ t : ℕ,
        ‖(PM ∘ PN)^[t] u - PI u‖ ≤ cF ^ (2 * t) * ‖u - PI u‖))

theorem huber_median_and_geometric_median_breakdown :
    (∀ {δ : ℝ}, 0 < δ →
      (∀ t : ℝ, HasDerivAt (huber δ) (huberGrad δ t) t) ∧
      ConvexOn ℝ Set.univ (huber δ) ∧
      (∀ s t : ℝ, |huber δ s - huber δ t| ≤ δ * |s - t|) ∧
      (∀ s t : ℝ, |huberGrad δ s - huberGrad δ t| ≤ |s - t|) ∧
      (∀ t : ℝ, |huberGrad δ t| ≤ δ) ∧
      (∀ t : ℝ, 0 ≤ huber δ t ∧ (huber δ t = 0 ↔ t = 0))) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (x : Fin n → ℝ) (i₀ : Fin n) (M : ℝ),
      ∃ x' : Fin n → ℝ, (∀ i, i ≠ i₀ → x' i = x i) ∧
        M < |(∑ i : Fin n, x' i) / (n : ℝ)|) ∧
    (∀ {n : ℕ}, 0 < n →
      (∀ x : Fin n → ℝ, ∃ m, IsSampleMedian x m) ∧
      (∀ (x x' : Fin n → ℝ) (G : Finset (Fin n)) (R : ℝ),
        0 ≤ R → (∀ i ∈ G, |x i| ≤ R) → (∀ i ∈ G, x' i = x i) →
        n - G.card < (n + 1) / 2 →
        ∀ m, IsSampleMedian x' m → |m| ≤ R) ∧
      (∀ (x : Fin n → ℝ) (M : ℝ), ∃ (x' : Fin n → ℝ) (G : Finset (Fin n)),
        n - G.card = (n + 1) / 2 ∧ (∀ i ∈ G, x' i = x i) ∧
        ∃ m, IsSampleMedian x' m ∧ M < m)) ∧
    (∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      {n : ℕ} (x : Fin n → E) (G : Finset (Fin n)) (c m : E) (R : ℝ),
      0 ≤ R → n < 2 * G.card →
      (∀ i ∈ G, ‖x i - c‖ ≤ R) →
      (∑ i : Fin n, ‖m - x i‖ ≤ ∑ i : Fin n, ‖c - x i‖) →
      ‖m - c‖ ≤ (2 * (G.card : ℝ) / (2 * (G.card : ℝ) - (n : ℝ))) * R)

theorem blackwell_approachability_and_regret_matching :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (S : Set E) (proj : E → E) (v : ℕ → E) (D : ℝ),
      (∀ z, proj z ∈ S ∧ ∀ s ∈ S, ⟪z - proj z, s - proj z⟫ ≤ 0) →
      0 ≤ D →
      (∀ t : ℕ, ∀ s ∈ S, ‖v t - s‖ ≤ D) →
      (∀ t : ℕ, 1 ≤ t →
        let m_t := (t : ℝ)⁻¹ • ∑ r ∈ Finset.range t, v r
        ∃ s_t ∈ S, ⟪m_t - proj m_t, v t⟫ ≤ ⟪m_t - proj m_t, s_t⟫) →
      ∀ T : ℕ, 1 ≤ T →
        let m_T := (T : ℝ)⁻¹ • ∑ r ∈ Finset.range T, v r
        ‖m_T - proj m_T‖ ≤ D / Real.sqrt (T : ℝ)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (S : Set E) (proj : E → E) (v : ℕ → E) (D : ℝ),
      (0 : E) ∈ S →
      (∀ s ∈ S, ∀ c : ℝ, 0 ≤ c → c • s ∈ S) →
      (∀ z, proj z ∈ S ∧ ∀ s ∈ S, ⟪z - proj z, s - proj z⟫ ≤ 0) →
      0 ≤ D →
      (∀ t : ℕ, ‖v t‖ ≤ D) →
      (∀ t : ℕ,
        let S_t := ∑ r ∈ Finset.range t, v r
        ∃ s_t ∈ S, ⟪S_t - proj S_t, v t⟫ ≤ ⟪S_t - proj S_t, s_t⟫) →
      ∀ T : ℕ, 1 ≤ T →
        let m_T := (T : ℝ)⁻¹ • ∑ r ∈ Finset.range T, v r
        ‖m_T - proj m_T‖ ≤ D / Real.sqrt (T : ℝ)) ∧
    (∀ {d : ℕ} (hd : 0 < d) (ℓ : ℕ → Fin d → ℝ) (p : ℕ → Fin d → ℝ) (L : ℝ),
      0 ≤ L →
      (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ L) →
      (∀ t, (∀ i, 0 ≤ p t i) ∧ (∑ i : Fin d, p t i = 1) ∧
        (let R : Fin d → ℝ := fun i =>
          max 0 (∑ r ∈ Finset.range t, ((∑ j : Fin d, p r j * ℓ r j) - ℓ r i))
         0 < ∑ i : Fin d, R i → ∀ i, p t i = R i / ∑ j : Fin d, R j)) →
      ∀ T : ℕ, 1 ≤ T → ∀ iStar : Fin d,
        ((∑ r ∈ Finset.range T, ∑ j : Fin d, p r j * ℓ r j) -
          ∑ r ∈ Finset.range T, ℓ r iStar) / (T : ℝ) ≤
            L * Real.sqrt ((d : ℝ) / (T : ℝ)))

theorem kaczmarz_cg_huber_blackwell_o54_witness :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
     let b : Fin 2 → ℝ := ![1, 4]
     let xstar : Fin 2 → ℝ := ![1, 1]
     (cgIter A b 0 2).x = xstar ∧
     2 * ((Real.sqrt (4 / 1) - 1) / (Real.sqrt (4 / 1) + 1)) ^ 1 = (2 : ℝ) / 3 ∧
     Real.sqrt (aNormSq A ((cgIter A b 0 1).x - xstar)) <
       (2 / 3) * Real.sqrt (aNormSq A (0 - xstar))) ∧
    (let A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
     (∀ T : ℕ, rkExpect A ![1, 1] (fun _ => 1 / 2) ![1, 1] T 0 ≤ (1 / 2 : ℝ) ^ T * 2) ∧
     (∀ t : ℕ, 1 ≤ t →
       let M : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
         Submodule.span ℝ {(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]}
       let N : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
         Submodule.span ℝ {(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, Real.sqrt 3 / 2]}
       let e1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
       let eN : EuclideanSpace ℝ (Fin 2) :=
         (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, Real.sqrt 3 / 2]
       let PM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
         { toFun

```

### `O55` — O55 (`O-19` | NEW Level-2 Frontier: Sherman–Morrison–Woodbury & BFGS Quasi-Newton, Sinkhorn–Knopp Hilbert Contraction & Existence [Closing `M42` Gap!], Nesterov–Polyak (2006) Cubic
*File*: `TheoryLab/NNSubRiemannian/O55SMWBFGSSinkhornCubicEllipsoid.lean` (1412 lines | 5 theorems, 0 lemmas, 3 defs)

```lean
theorem sherman_morrison_woodbury_and_bfgs :
    (∀ {K : Type*} [Field K] {n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
       (U : Matrix (Fin n) (Fin k) K) (C : Matrix (Fin k) (Fin k) K)
       (V : Matrix (Fin k) (Fin n) K),
      IsUnit A → IsUnit C → IsUnit (C⁻¹ + V * A⁻¹ * U) →
      let W := A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹
      (A + U * C * V) * W = 1 ∧ W * (A + U * C * V) = 1 ∧ (A + U * C * V)⁻¹ = W) ∧
    (∀ {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (u v : Fin n → K),
      IsUnit A → 1 + v ⬝ᵥ A⁻¹.mulVec u ≠ 0 →
      let S := A⁻¹ - (1 + v ⬝ᵥ A⁻¹.mulVec u)⁻¹ • Matrix.vecMulVec (A⁻¹.mulVec u) (A⁻¹ᵀ.mulVec v)
      (A + Matrix.vecMulVec u v) * S = 1 ∧ (A + Matrix.vecMulVec u v)⁻¹ = S ∧
      (A + Matrix.vecMulVec u v).det = A.det * (1 + v ⬝ᵥ A⁻¹.mulVec u)) ∧
    (∀ {n : ℕ} (B H : Matrix (Fin n) (Fin n) ℝ) (s y : Fin n → ℝ),
      B.IsSymm → H.IsSymm → B * H = 1 →
      (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ B.mulVec x) →
      (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ H.mulVec x) →
      0 < y ⬝ᵥ s → s ≠ 0 →
      let Bp := bfgsDirectUpdate B s y
      let Hp := bfgsInvUpdate H s y
      Bp.IsSymm ∧ Hp.IsSymm ∧
      Bp.mulVec s = y ∧ Hp.mulVec y = s ∧
      Bp * Hp = 1 ∧ Hp * Bp = 1 ∧
      (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ Hp.mulVec x) ∧
      (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ Bp.mulVec x) ∧
      Bp.det = B.det * (y ⬝ᵥ s) / (s ⬝ᵥ B.mulVec s)) ∧
    (∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s y : Fin n → ℝ),
      (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ B.mulVec x) → B.mulVec s = y → s ≠ 0 → 0 < y ⬝ᵥ s) ∧
    (∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      (∀ i : Fin n, 0 < hB.eigenvalues i) →
      (n : ℝ) ≤ B.trace - Real.log B.det ∧ (B.trace - Real.log B.det = (n : ℝ) ↔ B = 1))

theorem sinkhorn_knopp_hilbert_convergence {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (K : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ)
    (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hsa : ∑ i, a i = 1) (hsb : ∑ j, b j = 1) :
    let S : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun v j => b j / (Kᵀ.mulVec (fun i => a i / K.mulVec v i) j)
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ v w : Fin n → ℝ, (∀ j, 0 < v j) → (∀ j, 0 < w j) →
        TheoryLab.NNSubRiemannian.D55.hilbertDist hn (S v) (S w) ≤
          ρ * TheoryLab.NNSubRiemannian.D55.hilbertDist hn v w) ∧
      ∃ (u : Fin m → ℝ) (v : Fin n → ℝ),
        (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ ∑ j, v j = 1 ∧
        (∀ i, ∑ j, u i * K i j * v j = a i) ∧
        (∀ j, ∑ i, u i * K i j * v j = b j) ∧
        (∀ (u' : Fin m → ℝ) (v' : Fin n → ℝ), (∀ i, 0 < u' i) → (∀ j, 0 < v' j) →
          (∀ i, ∑ j, u' i * K i j * v' j = a i) → (∀ j, ∑ i, u' i * K i j * v' j = b j) →
          ∃ c : ℝ, 0 < c ∧ u' = c • u ∧ v' = c⁻¹ • v) ∧
        (∀ (v0 : Fin n → ℝ), (∀ j, 0 < v0 j) → ∀ t : ℕ,
          TheoryLab.NNSubRiemannian.D55.hilbertDist hn (S^[t] v0) v ≤
            ρ ^ t * TheoryLab.NNSubRiemannian.D55.hilbertDist hn v0 v)

theorem nesterov_polyak_cubic_newton {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ (g s : E) (H : E →ₗ[ℝ] E) (M : ℝ),
      0 < M →
      (∀ u v : E, inner ℝ u (H v) = inner ℝ (H u) v) →
      g + H s + (M / 2 * ‖s‖) • s = 0 →
      (∀ d : E, 0 ≤ inner ℝ d (H d) + (M / 2 * ‖s‖) * ‖d‖ ^ 2) →
      let m := fun h : E => inner ℝ g h + (1 / 2 : ℝ) * inner ℝ h (H h) + (M / 6) * ‖h‖ ^ 3
      (∀ h : E, m s ≤ m h) ∧ m s ≤ -(M / 12) * ‖s‖ ^ 3) ∧
    (∀ (f : E → ℝ) (x : ℕ → E) (g : ℕ → E) (H : ℕ → (E →ₗ[ℝ] E)) (M fStar : ℝ) (T : ℕ),
      0 < M → 1 ≤ T → (∀ k, fStar ≤ f (x k)) →
      (∀ k, ∀ u v : E, inner ℝ u (H k v) = inner ℝ (H k u) v) →
      (∀ k, let s := x (k + 1) - x k
        g k + H k s + (M / 2 * ‖s‖) • s = 0 ∧
        (∀ d : E, 0 ≤ inner ℝ d (H k d) + (M / 2 * ‖s‖) * ‖d‖ ^ 2) ∧
        f (x (k + 1)) ≤ f (x k) + inner ℝ (g k) s + (1 / 2 : ℝ) * inner ℝ s (H k s) + (M / 6) * ‖s‖ ^ 3 ∧
        ‖g (k + 1) - (g k + H k s)‖ ≤ (M / 2) * ‖s‖ ^ 2 ∧
        (∀ d : E, inner ℝ d (H k d) - inner ℝ d (H (k + 1) d) ≤ M * ‖s‖ * ‖d‖ ^ 2)) →
      (∀ k, f (x (k + 1)) ≤ f (x k) - (M / 12) * ‖x (k + 1) - x k‖ ^ 3) ∧
      (∀ k, ‖g (k + 1)‖ ≤ M * ‖x (k + 1) - x k‖ ^ 2 ∧
        ∀ d : E, -(3 * M / 2) * ‖x (k + 1) - x k‖ * ‖d‖ ^ 2 ≤ inner ℝ d (H (k + 1) d)) ∧
      ∃ k ∈ Finset.range T,
        ‖x (k + 1) - x k‖ ^ 3 ≤ 12 * (f (x 0) - fStar) / (M * (T : ℝ)))

theorem khachiyan_ellipsoid_method :
    (∀ (n : ℕ) (hn : 2 ≤ n) (y : Fin n → ℝ),
      let e0 : Fin n := ⟨0, by omega⟩
      (∑ i : Fin n, y i ^ 2) ≤ 1 → y e0 ≤ 0 →
      ((n + 1 : ℝ) / n) ^ 2 * (y e0 + 1 / (n + 1 : ℝ)) ^ 2 +
        ((n ^ 2 - 1 : ℝ) / n ^ 2) * ∑ i ∈ Finset.univ.erase e0, y i ^ 2 ≤ 1) ∧
    (∀ (n : ℕ), 2 ≤ n →
      let ratio := (n ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ n * (((n : ℝ) - 1) / (n + 1))
      0 < ratio ∧
      ratio ≤ Real.exp (-1 / (n : ℝ)) ∧
      Real.sqrt ratio ≤ Real.exp (-1 / (2 * (n : ℝ)))) ∧
    (∀ (n T : ℕ) (R r : ℝ), 2 ≤ n → 0 < r → r < R →
      2 * (n : ℝ) ^ 2 * Real.log (R / r) < (T : ℝ) →
      R ^ n * Real.exp (-(T : ℝ) / (2 * (n : ℝ))) < r ^ n) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let e0 : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
      let A' : Matrix (Fin n) (Fin n) ℝ :=
        ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) • (1 - (2 / ((n : ℝ) + 1)) • Matrix.vecMulVec e0 e0)
      A'.det = (n ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ n * (((n : ℝ) - 1) / (n + 1)))

theorem smw_bfgs_sinkhorn_cubic_khachiyan_o55_witness :
    (let B : Matrix (Fin 2) (Fin 2) ℝ := 1
     let s : Fin 2 → ℝ := ![1, 0]
     let y : Fin 2 → ℝ := ![2, 1]
     (bfgsDirectUpdate B s y).mulVec s = y ∧
     (bfgsDirectUpdate B s y).det = 2 ∧
     (bfgsDirectUpdate B s y).trace = 7 / 2) ∧
    (let K : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
     (∀ i : Fin 2, ∑ j : Fin 2, (1 / 3 : ℝ) * K i j * (1 / 2 : ℝ) = 1 / 2) ∧
     (∀ j : Fin 2, ∑ i : Fin 2, (1 / 3 : ℝ) * K i j * (1 / 2 : ℝ) = 1 / 2)) ∧
    ((-1 / 2 : ℝ) * 1 + (1 / 6 : ℝ) * 1 ^ 3 = -1 / 3 ∧ (-1 / 3 : ℝ) ≤ -1 / 12) ∧
    (((2 ^ 2 / ((2 : ℝ) ^ 2 - 1)) ^ 2 * (((2 : ℝ) - 1) / (2 + 1)) : ℝ) = 16 / 27 ∧
      (16 / 27 : ℝ) ≤ Real.exp (-1 / 2))

```

### `O56` — O56 (`O-20` — **250th Lean File Milestone**, Completing Tier-20 Quartet `{M-20, A-20, D-20, O-20}`!)
*File*: `TheoryLab/NNSubRiemannian/O56SelfConcBregmanPDHGAndAssignment.lean` (1994 lines | 5 theorems, 0 lemmas, 12 defs)

```lean
theorem multidim_self_concordant_newton_and_barrier :
    (∀ {n : ℕ} (H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
      (D3 : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
      (x v : Fin n → ℝ) (φv' φv'' : ℝ → ℝ),
      IsSPD (H x) →
      quadNorm (H x) v < 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsSPD (H (x + t • v)) ∧
        φv'' t = v ⬝ᵥ (H (x + t • v)).mulVec v ∧
        HasDerivAt φv' (φv'' t) t ∧
        HasDerivAt φv'' (D3 (x + t • v) v v) t ∧
        (∀ w : Fin n → ℝ,
          HasDerivAt (fun s => w ⬝ᵥ (H (x + s • v)).mulVec w) (D3 (x + t • v) v w) t ∧
          |D3 (x + t • v) v w| ≤ 2 * quadNorm (H (x + t • v)) v * (w ⬝ᵥ (H (x + t • v)).mulVec w))) →
      let r := quadNorm (H x) v
      ∀ w : Fin n → ℝ,
        (1 - r) ^ 2 * (w ⬝ᵥ (H x).mulVec w) ≤ w ⬝ᵥ (H (x + v)).mulVec w ∧
        w ⬝ᵥ (H (x + v)).mulVec w ≤ (1 / (1 - r) ^ 2) * (w ⬝ᵥ (H x).mulVec w)) ∧
    (∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
      (φ φ' φ'' φ''' : ℝ → ℝ),
      IsSPD H →
      let lam := newtonDec H g
      let tStar := 1 / (1 + lam)
      φ' 0 = -(lam ^ 2) → φ'' 0 = lam ^ 2 →
      O48.IsSelfConcordant1D φ φ' φ'' φ''' (Set.Icc 0 tStar) →
      ContinuousOn φ' (Set.Icc 0 tStar) → ContinuousOn φ'' (Set.Icc 0 tStar) →
      φ tStar - φ 0 ≤ -O48.scOmega lam ∧
      φ tStar - φ 0 ≤ -(lam ^ 2 / (2 * (1 + lam)))) ∧
    (∀ {n : ℕ} (H0 H1 : Matrix (Fin n) (Fin n) ℝ) (Ht : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (g0 g1 : Fin n → ℝ),
      IsSPD H0 → IsSPD H1 →
      let lam0 := newtonDec H0 g0
      let d := -(H0⁻¹.mulVec g0)
      lam0 < 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (Ht t).IsSymm ∧
        ∀ w : Fin n → ℝ,
          (1 - t * lam0) ^ 2 * (w ⬝ᵥ H0.mulVec w) ≤ w ⬝ᵥ (Ht t).mulVec w ∧
          w ⬝ᵥ (Ht t).mulVec w ≤ (1 / (1 - t * lam0) ^ 2) * (w ⬝ᵥ H0.mulVec w)) →
      (∀ w : Fin n → ℝ,
        (1 - lam0) ^ 2 * (w ⬝ᵥ H0.mulVec w) ≤ w ⬝ᵥ H1.mulVec w) →
      (∀ w : Fin n → ℝ,
        ContinuousOn (fun t => w ⬝ᵥ (Ht t - H0).mulVec d) (Set.Icc 0 1) ∧
        w ⬝ᵥ g1 = ∫ t in (0 : ℝ)..1, w ⬝ᵥ (Ht t - H0).mulVec d) →
      newtonDec H1 g1 ≤ (lam0 / (1 - lam0)) ^ 2 ∧
      (0 < lam0 → lam0 < (3 - Real.sqrt 5) / 2 → (lam0 / (1 - lam0)) ^ 2 < lam0)) ∧
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ),
      (∀ i : Fin m, A i ⬝ᵥ x < b i) →
      (∀ v w : Fin n → ℝ,
        HasDerivAt (fun t : ℝ => polyBarrier A b (x + t • v)) (polyBarrierGrad A b x ⬝ᵥ v) 0 ∧
        |polyBarrierD3 A b x v w| ≤
          2 * quadNorm (polyBarrierHess A b x) v * (w ⬝ᵥ (polyBarrierHess A b x).mulVec w)) ∧
      ((∀ v : Fin n → ℝ, v ≠ 0 → ∃ i : Fin m, A i ⬝ᵥ v ≠ 0) →
        IsSPD (polyBarrierHess A b x)) ∧
      ((∀ v : Fin n → ℝ, v ≠ 0 → ∃ i : Fin m, A i ⬝ᵥ v ≠ 0) →
        polyBarrierGrad A b x = 0 →
        ∀ y : Fin n → ℝ, (∀ i : Fin m, A i ⬝ᵥ y < b i) → y ≠ x →
          polyBarrier A b x < polyBarrier A b y))

theorem bregman_omd_and_exponentiated_gradient :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : E → ℝ) (g : E → E) (x y z : E),
      bregman φ g x z + bregman φ g z y - bregman φ g x y = ⟪g y - g z, x - z⟫) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : E → ℝ) (g : E → E) (C : Set E) (u xPlus y : E),
      (0 ≤ ⟪g xPlus - g y, u - xPlus⟫) →
      bregman φ g u xPlus + bregman φ g xPlus y ≤ bregman φ g u y) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : E → ℝ) (g : E → E) (pNorm dNorm : E → ℝ) (C : Set E)
      (grad : ℕ → E) (x : ℕ → E) (u : E) (μ η : ℝ) (T : ℕ),
      0 < μ → 0 < η → u ∈ C →
      (∀ a : E, pNorm (-a) = pNorm a) →
      (∀ a b : E, ⟪a, b⟫ ≤ dNorm a * pNorm b) →
      (∀ a b : E, (μ / 2) * (pNorm (a - b)) ^ 2 ≤ bregman φ g a b) →
      (∀ a b : E, 0 ≤ bregman φ g a b) →
      (∀ t : ℕ, x (t + 1) ∈ C ∧
        0 ≤ ⟪g (x (t + 1)) - (g (x t) - η • grad t), u - x (t + 1)⟫) →
      ∑ t ∈ Finset.range T, ⟪grad t, x t - u⟫ ≤
        bregman φ g u (x 0) / η + (η / (2 * μ)) * ∑ t ∈ Finset.range T, (dNorm (grad t)) ^ 2) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : E → ℝ) (g : E → E) (pNorm dNorm : E → ℝ) (C : Set E)
      (f : E → ℝ) (grad : ℕ → E) (x : ℕ → E) (u : E) (μ D0 G : ℝ) (T : ℕ),
      0 < μ → 0 < D0 → 0 < G → 1 ≤ T → u ∈ C →
      (∀ a : E, pNorm (-a) = pNorm a) →
      (∀ a : E, 0 ≤ dNorm a) →
      (∀ a b : E, ⟪a, b⟫ ≤ dNorm a * pNorm b) →
      (∀ a b : E, (μ / 2) * (pNorm (a - b)) ^ 2 ≤ bregman φ g a b) →
      (∀ a b : E, 0 ≤ bregman φ g a b) →
      bregman φ g u (x 0) ≤ D0 →
      (∀ t < T, dNorm (grad t) ≤ G ∧ f (x t) - f u ≤ ⟪grad t, x t - u⟫) →
      let η := Real.sqrt (2 * μ * D0 / ((T : ℝ) * G ^ 2))
      (∀ t : ℕ, 0 ≤ ⟪g (x (t + 1)) - (g (x t) - η • grad t), u - x (t + 1)⟫) →
      (∑ t ∈ Finset.range T, (f (x t) - f u)) / (T : ℝ) ≤
        G * Real.sqrt (2 * D0 / (μ * (T : ℝ)))) ∧
    (∀ {d T : ℕ} (grad : ℕ → Fin d → ℝ) (u : Fin d → ℝ) (G η : ℝ),
      0 < d → D40.IsSimplex u → 0 ≤ G → 0 < η →
      (∀ t < T, ∀ i : Fin d, |grad t i| ≤ G) →
      ∑ t ∈ Finset.range T, ∑ i : Fin d, grad t i * (egSeq grad η t i - u i) ≤
        Real.log (d : ℝ) / η + (η / 2) * (T : ℝ) * G ^ 2) ∧
    (∀ {d T : ℕ} (grad : ℕ → Fin d → ℝ) (u : Fin d → ℝ) (G : ℝ),
      2 ≤ d → 1 ≤ T → D40.IsSimplex u → 0 < G →
      (∀ t < T, ∀ i : Fin d, |grad t i| ≤ G) →
      let ηStar := Real.sqrt (2 * Real.log (d : ℝ) / ((T : ℝ) * G ^ 2))
      ∑ t ∈ Finset.range T, ∑ i : Fin d, grad t i * (egSeq grad ηStar t i - u i) ≤
        G * Real.sqrt (2 * (T : ℝ) * Real.log (d : ℝ)) ∧
      G * Real.sqrt (2 * (T : ℝ) * Real.log (d : ℝ)) <
        G * Real.sqrt (2 * (d : ℝ) * (T : ℝ)))

theorem chambolle_pock_pdhg_and_saddle_gap :
    (∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (K : E →ₗ[ℝ] F) (τ σ L : ℝ),
      0 < τ → 0 < σ → 0 ≤ L → (∀ x : E, ‖K x‖ ≤ L * ‖x‖) →
      ∀ (x : E) (y : F),
        (1 - Real.sqrt (τ * σ) * L) * (‖x‖ ^ 2 / (2 * τ) + ‖y‖ ^ 2 / (2 * σ)) ≤
          pdhgMetric τ σ K x y) ∧
    (∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (K : E →ₗ[ℝ] F) (τ σ L : ℝ) (x0 : E),
      0 < τ → 0 < σ → 0 < L → 1 < τ * σ * L ^ 2 → x0 ≠ 0 → ‖K x0‖ = L * ‖x0‖ →
      ∃ y0 : F, pdhgMetric τ σ K x0 y0 < 0) ∧
    (∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (g : E → ℝ) (fConj : F → ℝ) (K : E →ₗ[ℝ] F) (Kstar : F →ₗ[ℝ] E)
      (x : ℕ → E) (y : ℕ → F) (τ σ L : ℝ) (T : ℕ),
      0 < τ → 0 < σ → 0 ≤ L → τ * σ * L ^ 2 ≤ 1 → 1 ≤ T →
      (∀ u v, ⟪K u, v⟫ = ⟪u, Kstar v⟫) →
      (∀ u, ‖K u‖ ≤ L * ‖u‖) →
      ConvexOn ℝ Set.univ g → ConvexOn ℝ Set.univ fConj →
      (∀ k < T, ∀ v : F,
        fConj (y (k + 1)) - fConj v ≤
          ⟪(1 / σ) • (y k - y (k + 1)) + K (if k = 0 then x 0 else (2 : ℝ) • x k - x (k - 1)),
            y (k + 1) - v⟫) →
      (∀ k < T, ∀ u : E,
        g (x (k + 1)) - g u ≤
          ⟪(1 / τ) • (x k - x (k + 1)) - Kstar (y (k + 1)), x (k + 1) - u⟫) →
      ∀ (u : E) (v : F),
        (∑ k ∈ Finset.range T, (saddleLag g fConj K (x (k + 1)) v -
            saddleLag g fConj K u (y (k + 1)))) ≤
          ‖x 0 - u‖ ^ 2 / (2 * τ) + ‖y 0 - v‖ ^ 2 / (2 * σ) -
            ‖x T - u‖ ^ 2 / (2 * τ) - (1 - τ * σ * L ^ 2) * (‖y T - v‖ ^ 2 / (2 * σ)) ∧
        saddleLag g fConj K ((1 / (T : ℝ)) • ∑ k ∈ Finset.range T, x (k + 1)) v -
          saddleLag g fConj K u ((1 / (T : ℝ)) • ∑ k ∈ Finset.range T, y (k + 1)) ≤
          (‖x 0 - u‖ ^ 2 / (2 * τ) + ‖y 0 - v‖ ^ 2 / (2 * σ)) / (T : ℝ)) ∧
    (∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (g : E → ℝ) (fConj : F → ℝ) (K : E →ₗ[ℝ] F) (Kstar : F →ₗ[ℝ] E)
      (x : ℕ → E) (y : ℕ → F) (xStar : E) (yStar : F)
      (τ σ L μg μf θ : ℝ) (T : ℕ),
      0 < τ → 0 < σ → 0 ≤ L → 0 < μg → 0 < μf →
      0 < θ → θ < 1 →
      1 ≤ θ * (1 + τ * μg) → 1 ≤ θ * (1 + σ * μf) → τ * σ * L ^ 2 ≤ 1 →
      1 ≤ T →
      (∀ u v, ⟪K u, v⟫ = ⟪u, Kstar v⟫) →
      (∀ u, ‖K u‖ ≤ L * ‖u‖) →
      (∀ u v, saddleLag g fConj K xStar v ≤ saddleLag g fConj K u yStar) →
      (∀ k < T,
        fConj (y (k + 1)) - fConj yStar + (μf / 2) * ‖y (k + 1) - yStar‖ ^ 2 ≤
          ⟪(1 / σ) • (y k - y (k + 1)) +
            K (if k = 0 then x 0 else x k + θ • (x k - x (k - 1))),
            y (k + 1) - yStar⟫) →
      (∀ k < T,
        g (x (k + 1)) - g xStar + (μg / 2) * ‖x (k + 1) - xStar‖ ^ 2 ≤
          ⟪(1 / τ) • (x k - x (k + 1)) - Kstar (y (k + 1)), x (k + 1) - xStar⟫) →
      (1 + τ * μg) * (‖x T - xStar‖ ^ 2 / (2 * τ)) +
        (1 + σ * μf - τ * σ * L ^ 2) * (‖y T - yStar‖ ^ 2 / (2 * σ)) ≤
        θ ^ (T - 1) * (‖x 0 - xStar‖ ^ 2 / (2 * τ) + ‖y 0 - yStar‖ ^ 2 / (2 * σ)))

theorem monge_kantorovich_assignment_and_birkhoff :
    (∀ {n : ℕ} (C P : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ),
      M53.IsDoublyStoch P → (∀ i j : Fin n, u i + v j ≤ C i j) →
      (∑ i : Fin n, u i) + (∑ j : Fin n, v j) ≤ assignCost C P ∧
      (assignCost C P = (∑ i : Fin n, u i) + (∑ j : Fin n, v j) ↔
        ∀ i j : Fin n, 0 < P i j → C i j = u i + v j)) ∧
    (∀ {n : ℕ} (C P : Matrix (Fin n) (Fin n) ℝ),
      1 ≤ n → M53.IsDoublyStoch P →
      ∃ σ : Equiv.Perm (Fin n), assignCost C (M53.permMat σ) ≤ assignCost C P) ∧
    (∀ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ),
      1 ≤ n →
      ∃ σStar : Equiv.Perm (Fin n),
        ∀ P : Matrix (Fin n) (Fin n) ℝ, M53.IsDoublyStoch P →
          assignCost C (M53.permMat σStar) ≤ assignCost C P) ∧
    (∀ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
      (S T : Finset (Fin n)) (δ : ℝ),
      (∀ i j : Fin n, u i + v j ≤ C i j) →
      (∀ i ∈ S, ∀ j : Fin n, u i + v j = C i j → j ∈ T) →
      0 < δ →
      (∀ i ∈ S, ∀ j ∉ T, δ ≤ C i j - u i - v j) →
      let u' : Fin n → ℝ := fun i => if i ∈ S then u i + δ else u i
      let v' : Fin n → ℝ := fun j => if j ∈ T then v j - δ else v j
      (∀ i j : Fin n, u' i + v' j ≤ C i j) ∧
      (∀ i j : Fin n, (i ∈ S ↔ j ∈ T) → (u' i + v' j = C i j ↔ u i + v j = C i j)) ∧
      ((∑ i : Fin n, u' i) + (∑ j : Fin n, v' j)) -
        ((∑ i : Fin n, u i) + (∑ j : Fin n, v j)) =
        δ * ((S.card : ℝ) - (T.card : ℝ)) ∧
      (T.card < S.card →
        (∑ i : Fin n, u i) + (∑ j : Fin n, v j) <
          (∑ i : Fin n, u' i) + (∑ j : Fin n, v' j)))

theorem selfconc_bregman_pdhg_assign_o56_witness :
    (let A : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
     let b : Fin 4 → ℝ := ![1, 1, 1, 1]
     polyBarrier A b ![0, 0] = 0 ∧
     polyBarrierGrad A b ![0, 0] = 0 ∧
     polyBarrierHess A b ![0, 0] = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
     IsSPD (polyBarrierHess A b ![0, 0]) ∧
     polyBarrier A b ![0, 0] < polyBarrier A b ![1 / 2, 0]) ∧
    (Real.sqrt (2 * (100 : ℝ) * Real.log 8) < Real.sqrt (2 * (8 : ℝ) * 100)) ∧
    ((∀ x y : ℝ, (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) ≤ pdhgMetric (1 / 2) (1 / 2) LinearMap.id x y) ∧
     pdhgMetric 2 2 LinearMap.id (1 : ℝ) (1 : ℝ) = -1 / 2) ∧
    (let C : Matrix (Fin 3) (Fin 3) ℝ := ![![4, 1, 3], ![2, 0, 5], ![3, 2, 2]]
     let u : Fin 3 → ℝ := ![1, 0, 1]
     let v : Fin 3 → ℝ := ![2, 0, 1]
     let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     (∀ i j : Fin 3, u i + v j ≤ C i j) ∧
     (∑ i : Fin 3, u i) + (∑ j : Fin 3, v j) = 5 ∧
     assignCost C (M53.permMat σ) = 5 ∧
     ∀ P : Matrix (Fin 3) (Fin 3) ℝ, M53.IsDoublyStoch P →
       assignCost C (M53.permMat σ) ≤ assignCost C P)

```

### `O57` — O57 (`O-21` — Completing Tier-21 `{M-21, A-21, D-21, O-21}`, 254th Lean File!)
*File*: `TheoryLab/NNSubRiemannian/O57MoreauBellmanShapleyMyerson.lean` (3976 lines | 5 theorems, 0 lemmas, 19 defs)

```lean
theorem moreau_yosida_and_proximal_point (f : E → ℝ) (γ : ℝ) (p : E → E)
    (hγ : 0 < γ) (hconv : IsConvexFun f) (hprox : IsProx (fun y => γ * f y) p) :
    ((∀ x : E, IsSubgrad f (p x) (γ⁻¹ • (x - p x))) ∧
      IsFirmlyNonexpansive p ∧
      IsNonexpansive p ∧
      (∀ p' : E → E, IsProx (fun y => γ * f y) p' → p' = p)) ∧
    (∀ x : E,
      (∀ y : E, moreauEnv f γ p x + (1 / (2 * γ)) * ‖y - p x‖ ^ 2 ≤
        f y + (1 / (2 * γ)) * ‖y - x‖ ^ 2) ∧
      IsGLB (Set.range fun y : E => f y + (1 / (2 * γ)) * ‖y - x‖ ^ 2) (moreauEnv f γ p x) ∧
      moreauEnv f γ p x ≤ f x) ∧
    (∀ x : E,
      let g : E → E := fun z => γ⁻¹ • (z - p z)
      (∀ y : E, moreauEnv f γ p x + inner ℝ (g x) (y - x) +
        (1 / (2 * γ)) * ‖(p y - y) - (p x - x)‖ ^ 2 ≤ moreauEnv f γ p y) ∧
      (∀ y : E, moreauEnv f γ p y ≤
        moreauEnv f γ p x + inner ℝ (g x) (y - x) + (1 / (2 * γ)) * ‖y - x‖ ^ 2) ∧
      (∀ y : E, ‖g x - g y‖ ≤ γ⁻¹ * ‖x - y‖) ∧
      HasFDerivAt (moreauEnv f γ p) (innerSL ℝ (g x)) x) ∧
    (IsConvexFun (moreauEnv f γ p) ∧
      (∀ xStar : E,
        (IsMinOn f Set.univ xStar ↔ IsMinOn (moreauEnv f γ p) Set.univ xStar) ∧
        (IsMinOn f Set.univ xStar → p xStar = xStar ∧ moreauEnv f γ p xStar = f xStar))) ∧
    (∀ (x : ℕ → E) (xStar : E),
      (∀ k : ℕ, x (k + 1) = p (x k)) →
      IsMinOn f Set.univ xStar →
      (∀ k : ℕ, 2 * γ * (f (x (k + 1)) - f xStar) + ‖x (k + 1) - xStar‖ ^ 2 +
        ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2) ∧
      (∀ k : ℕ, f (x (k + 1)) + (1 / (2 * γ)) * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k)) ∧
      (∀ k : ℕ, ‖x (k + 2) - x (k + 1)‖ ≤ ‖x (k + 1) - x k‖) ∧
      Tendsto (fun k : ℕ => ‖x (k + 1) - x k‖) atTop (nhds 0) ∧
      (∀ T : ℕ, 1 ≤ T → ‖x T - x (T - 1)‖ ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 / (T : ℝ)) ∧
      (∀ T : ℕ, 1 ≤ T → f (x T) - f xStar ≤ ‖x 0 - xStar‖ ^ 2 / (2 * γ * (T : ℝ)))) ∧
    (∀ (μ : ℝ) (x : ℕ → E) (xStar : E),
      0 < μ → IsStronglyConvexFun μ f →
      (∀ k : ℕ, x (k + 1) = p (x k)) →
      IsMinOn f Set.univ xStar →
      ∀ T : ℕ, ‖x T - xStar‖ ^ 2 ≤ ((1 + γ * μ)⁻¹) ^ (2 * T) * ‖x 0 - xStar‖ ^ 2)

theorem bellman_value_policy_iteration_and_discounted_mdp
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (r : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ)
    (hP_nn : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s', P s a s' = 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ((∀ U V : S → ℝ, supNormS (bellmanOpt r P γ U - bellmanOpt r P γ V) ≤ γ * supNormS (U - V)) ∧
      (∀ U V : S → ℝ, (∀ s, U s ≤ V s) → ∀ s, bellmanOpt r P γ U s ≤ bellmanOpt r P γ V s) ∧
      (∀ (π : S → A → ℝ), (∀ s a, 0 ≤ π s a) → (∀ s, ∑ a, π s a = 1) →
        (∀ U V : S → ℝ,
          supNormS (bellmanPol r P γ π U - bellmanPol r P γ π V) ≤ γ * supNormS (U - V)) ∧
        (∀ U V : S → ℝ, (∀ s, U s ≤ V s) →
          ∀ s, bellmanPol r P γ π U s ≤ bellmanPol r P γ π V s))) ∧
    (∃ Vstar : S → ℝ,
      bellmanOpt r P γ Vstar = Vstar ∧
      (∀ V : S → ℝ, bellmanOpt r P γ V = V → V = Vstar) ∧
      (∃ dStar : S → A,
        (∀ s, bellmanQ r P γ Vstar s (dStar s) = bellmanOpt r P γ Vstar s) ∧
        bellmanPol r P γ (detPolicy dStar) Vstar = Vstar) ∧
      (∀ (π : S → A → ℝ) (Vpi : S → ℝ),
        (∀ s a, 0 ≤ π s a) → (∀ s, ∑ a, π s a = 1) →
        bellmanPol r P γ π Vpi = Vpi → ∀ s, Vpi s ≤ Vstar s) ∧
      (∀ V₀ : S → ℝ, ∀ k : ℕ,
        supNormS ((bellmanOpt r P γ)^[k] V₀ - Vstar) ≤ γ ^ k * supNormS (V₀ - Vstar)) ∧
      (∀ V₀ : S → ℝ, Tendsto (fun k => (bellmanOpt r P γ)^[k] V₀) atTop (nhds Vstar))) ∧
    (∀ (Vstar : S → ℝ), bellmanOpt r P γ Vstar = Vstar →
      let evalPol (d : S → A) : S → ℝ :=
        Classical.choose ((bellmanPol_contract r P γ hP_nn hP_sum hγ0 hγ1 (detPolicy d)
          (fun s a => by unfold detPolicy; split_ifs <;> norm_num)
          (fun s => by simp [detPolicy])).exists_fixedPoint 0 (edist_ne_top _ _))
      (∀ (d d' : S → A),
        (∀ s, bellmanQ r P γ (evalPol d) s (d' s) = bellmanOpt r P γ (evalPol d) s) →
        (∀ s, evalPol d s ≤ evalPol d' s) ∧
        (evalPol d = evalPol d' ↔ evalPol d = Vstar) ∧
        (evalPol d ≠ Vstar → ∑ s, evalPol d s < ∑ s, evalPol d' s)) ∧
      (∀ d : ℕ → S → A,
        (∀ k s, bellmanQ r P γ (evalPol (d k)) s (d (k + 1) s) =
          bellmanOpt r P γ (evalPol (d k)) s) →
        ∃ k : ℕ, k ≤ Nat.card (S → A) ∧ evalPol (d k) = Vstar)) ∧
    (∀ (π π' : S → A → ℝ) (μ : S → ℝ) (Vpi Vpi' : S → ℝ),
      (∀ s a, 0 ≤ π s a) → (∀ s, ∑ a, π s a = 1) →
      (∀ s a, 0 ≤ π' s a) → (∀ s, ∑ a, π' s a = 1) →
      (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 →
      bellmanPol r P γ π Vpi = Vpi →
      bellmanPol r P γ π' Vpi' = Vpi' →
      ∃! d : S → ℝ,
        (∀ s', d s' = μ s' + γ * ∑ s, d s * ∑ a, π' s a * P s a s') ∧
        (∀ s, 0 ≤ d s) ∧
        (∑ s, d s = (1 - γ)⁻¹) ∧
        (∑ s, μ s * Vpi' s = ∑ s, d s * ∑ a, π' s a * r s a) ∧
        (∑ s, μ s * (Vpi' s - Vpi s) =
          ∑ s, d s * ∑ a, π' s a * (bellmanQ r P γ Vpi s a - Vpi s)))

theorem shapley_value_and_bondareva_shapley_core {n : ℕ} :
    ((∀ v : Finset (Fin n) → ℝ, ∀ i : Fin n,
        shapleyVal v i = (∑ σ : Equiv.Perm (Fin n), permMarg v σ i) / (n.factorial : ℝ)) ∧
      (∀ v : Finset (Fin n) → ℝ, 1 ≤ n → v ∅ = 0 → ∑ i : Fin n, shapleyVal v i = v Finset.univ) ∧
      (∀ (v : Finset (Fin n) → ℝ) (i j : Fin n),
        (∀ S : Finset (Fin n), i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) →
        shapleyVal v i = shapleyVal v j) ∧
      (∀ (v : Finset (Fin n) → ℝ) (i : Fin n),
        (∀ S : Finset (Fin n), i ∉ S → v (insert i S) = v S) →
        shapleyVal v i = 0) ∧
      (∀ (v w : Finset (Fin n) → ℝ) (i : Fin n),
        shapleyVal (fun S => v S + w S) i = shapleyVal v i + shapleyVal w i)) ∧
    (∀ φ : (Finset (Fin n) → ℝ) → Fin n → ℝ,
      1 ≤ n →
      (∀ v, v ∅ = 0 → ∑ i : Fin n, φ v i = v Finset.univ) →
      (∀ v i j, v ∅ = 0 →
        (∀ S, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → φ v i = φ v j) →
      (∀ v i, v ∅ = 0 → (∀ S, i ∉ S → v (insert i S) = v S) → φ v i = 0) →
      (∀ v w, v ∅ = 0 → w ∅ = 0 → ∀ i, φ (fun S => v S + w S) i = φ v i + φ w i) →
      ∀ v, v ∅ = 0 → ∀ i : Fin n, φ v i = shapleyVal v i) ∧
    (∀ v : Finset (Fin n) → ℝ, v ∅ = 0 → IsSupermodularGame v →
      (∀ σ : Equiv.Perm (Fin n), InCore v (permMarg v σ)) ∧
      (1 ≤ n → InCore v (shapleyVal v))) ∧
    (∀ v : Finset (Fin n) → ℝ, v ∅ = 0 →
      ((∃ x : Fin n → ℝ, InCore v x) ↔ IsBalancedGame v))

theorem myerson_regular_bulow_klemperer_and_hungarian_full :
    (∀ {B : ℝ} (F f x p : ℝ → ℝ),
      0 < B → ContinuousOn f (Set.Icc 0 B) → (∀ v ∈ Set.Icc 0 B, 0 < f v) →
      (∀ v ∈ Set.Icc 0 B, F v = ∫ t in (0 : ℝ)..v, f t) → F B = 1 →
      O52.IsDSIC1D x p B → p 0 = 0 → IntervalIntegrable x MeasureTheory.volume 0 B →
      ∫ v in (0 : ℝ)..B, p v * f v = ∫ v in (0 : ℝ)..B, virtualVal F f v * x v * f v) ∧
    (∀ {B : ℝ} {n : ℕ} (F f : ℝ → ℝ) (rStar : ℝ),
      0 < B → 1 ≤ n →
      ContinuousOn f (Set.Icc 0 B) → (∀ v ∈ Set.Icc 0 B, 0 < f v) →
      (∀ v ∈ Set.Icc 0 B, F v = ∫ t in (0 : ℝ)..v, f t) → F B = 1 →
      MonotoneOn (virtualVal F f) (Set.Icc 0 B) →
      rStar ∈ Set.Icc 0 B →
      (∀ v ∈ Set.Icc 0 rStar, virtualVal F f v ≤ 0) →
      (∀ v ∈ Set.Icc rStar B, 0 ≤ virtualVal F f v) →
      (∀ (x p : ℝ → ℝ),
        O52.IsDSIC1D x p B → p 0 ≤ 0 →
        IntervalIntegrable x MeasureTheory.volume 0 B →
        (∀ v ∈ Set.Icc 0 B, 0 ≤ x v ∧ x v ≤ 1) →
        (∀ r ∈ Set.Icc 0 B, (n : ℝ) * ∫ v in r..B, x v * f v ≤ 1 - (F r) ^ n) →
        (n : ℝ) * ∫ v in (0 : ℝ)..B, p v * f v ≤
          (n : ℝ) * ∫ v in rStar..B, virtualVal F f v * (F v) ^ (n - 1) * f v)) ∧
    (∀ {B : ℝ} {n : ℕ} (F f : ℝ → ℝ) (rStar : ℝ),
      0 < B → 1 ≤ n →
      ContinuousOn f (Set.Icc 0 B) → (∀ v ∈ Set.Icc 0 B, 0 < f v) →
      (∀ v ∈ Set.Icc 0 B, F v = ∫ t in (0 : ℝ)..v, f t) → F B = 1 →
      MonotoneOn (virtualVal F f) (Set.Icc 0 B) →
      rStar ∈ Set.Icc 0 B →
      (n : ℝ) * ∫ v in rStar..B, virtualVal F f v * (F v) ^ (n - 1) * f v ≤
        ((n : ℝ) + 1) * ∫ v in (0 : ℝ)..B, virtualVal F f v * (F v) ^ n * f v) ∧
    (∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * ∫ v in (1 / 2 : ℝ)..1, virtualVal id (fun _ => 1) v * v ^ (n - 1) * 1 =
        O52.myersonRevOpt n ∧
      ((n : ℝ) + 1) * ∫ v in (0 : ℝ)..1, virtualVal id (fun _ => 1) v * v ^ n * 1 =
        O52.vickreyRevNoRes n) ∧
    (∀ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ),
      ∃ (σStar : Equiv.Perm (Fin n)) (uStar vStar : Fin n → ℝ),
        (∀ i j : Fin n, uStar i + vStar j ≤ C i j) ∧
        (∀ i : Fin n, uStar i + vStar (σStar i) = C i (σStar i)) ∧
        (∑ i : Fin n, uStar i) + (∑ j : Fin n, vStar j) =
          O56.assignCost C (M53.permMat σStar) ∧
        (∀ P : Matrix (Fin n) (Fin n) ℝ, M53.IsDoublyStoch P →
          O56.assignCost C (M53.permMat σStar) ≤ O56.assignCost C P))

theorem moreau_bellman_shapley_myerson_o57_witness :
    (moreauEnv (fun x : ℝ => x ^ 2 / 2) 1 (fun x => x / 2) 2 = 1 ∧
      IsProx (fun x : ℝ => 1 * (x ^ 2 / 2)) (fun x => x / 2) ∧
      ((1 + 1 * (1 : ℝ))⁻¹) ^ (2 * 3) = (1 / 64 : ℝ)) ∧
    (let maj3 : Finset (Fin 3) → ℝ := fun S => if 2 ≤ S.card then 1 else 0;
      (∀ i : Fin 3, shapleyVal maj3 i = 1 / 3) ∧
      ¬ IsBalancedGame maj3 ∧
      ¬ (∃ x : Fin 3 → ℝ, InCore maj3 x)) ∧
    (O52.myersonRevOpt 1 = 1 / 4 ∧ O52.vickreyRevNoRes 1 = 1 / 3 ∧
      O52.myersonRevOpt 2 = 5 / 12 ∧ O52.vickreyRevNoRes 2 = 1 / 2 ∧
      O52.myersonRevOpt 1 < O52.vickreyRevNoRes 1 ∧
      O52.myersonRevOpt 2 < O52.vickreyRevNoRes 2) ∧
    (let C : Matrix (Fin 3) (Fin 3) ℝ := ![![4, 1, 3], ![2, 0, 5], ![3, 2, 2]];
      ∃ (σ : Equiv.Perm (Fin 3)) (u v : Fin 3 → ℝ),
        (∀ i j : Fin 3, u i + v j ≤ C i j) ∧
        (∑ i : Fin 3, u i) + (∑ j : Fin 3, v j) = O56.assignCost C (M53.permMat σ) ∧
        O56.assignCost C (M53.permMat σ) = 5)

```
