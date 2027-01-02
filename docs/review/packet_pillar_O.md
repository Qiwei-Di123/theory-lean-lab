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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `9b27312`, committed `2027-01-02 13:44:24 +0000`)
- **Generated**: `2027-01-02 13:49 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 380 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `380` Lean files (`416,074` lines), **`2847`** public `theorem` declarations, **`2107`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=62 (Architecture) | `O`=70 (Optimizers) | `D`=63 (Dynamics & Generalization) | `M`=59 (Macro Effective Theory) | Base=95

---
## All 70 Modules in Pillar `O` — Exact Lean Theorem Signatures (Proof Bodies Stripped)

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

### `O25` — O37 (`O-8` | Level-2 Frontier: RL Policy-Gradient, Trust-Region Monotonic Improvement & Reward Hacking): — Exact Performance-Difference Lemma, KL-Mirror Symmetric Ascent & Goodhart
*File*: `TheoryLab/NNSubRiemannian/O25RLPolicyGradAndGoodhart.lean` (701 lines | 5 theorems, 3 lemmas, 6 defs)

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

### `O26` — O38 (`O-7` | Level-2 Frontier): Fisher-Rao Natural Gradient Invariance, Gauss-Newton vs. Hessian PSD Gap & K-FAC
*File*: `TheoryLab/NNSubRiemannian/O26NaturalGradGaussNewtonAndKFAC.lean` (272 lines | 4 theorems, 0 lemmas, 3 defs)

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

### `O27` — O39 (`O-6` | Level-2 Frontier: SDE / Fokker-Planck & Continuous-vs-Discrete Stochastic Dynamics): — Anisotropic Discrete-SGD Stationary Covariance, Continuous OU Fokker-Planck PDE 
*File*: `TheoryLab/NNSubRiemannian/O27AnisotropicSGDDiffusion.lean` (1512 lines | 7 theorems, 0 lemmas, 18 defs)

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

### `O28` — O40 (`O-9` | Level-2 Frontier: Non-Convex Saddle Escape, Perturbed GD & Distributed Optimization): — Strict-Saddle Perturbed-GD Escape, Local-SGD / DiLoCo Client-Drift Tradeoff, — 
*File*: `TheoryLab/NNSubRiemannian/O28SaddleEscapeDiLoCoAndAsyncSGD.lean` (1425 lines | 6 theorems, 0 lemmas, 14 defs)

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

### `O29` — O41 (`O-8` | Level-2 Deepening toward `SOLID`: RL, Post-Training & Preference Optimization Geometry): — Off-Policy Importance-Sampling `χ²` / ESS Horizon Blowup, PPO Clipped Surrog
*File*: `TheoryLab/NNSubRiemannian/O29OffPolicyISPPOPolicyGradAndRLOO.lean` (691 lines | 4 theorems, 5 lemmas, 9 defs)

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

### `O30` — O42 (`O-7` | Level-2 Deepening toward `SOLID`: Second-Order, Natural Gradient, K-FAC & Spectral — Preconditioning): — Empirical K-FAC Kronecker-Expectation Error & Van Loan–Pitsian
*File*: `TheoryLab/NNSubRiemannian/O30KFACNewtonSOAPAndRankCollapse.lean` (1026 lines | 4 theorems, 1 lemmas, 10 defs)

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

### `O31` — O43 (`O-6` | Level-2 Deepening): Euler–Maruyama OU Variance Bias, Double-Well Kramers/Metropolis — Detailed-Balance Barrier Bounds & Heavy-Tailed Gradient Clipping Stabilization
*File*: `TheoryLab/NNSubRiemannian/O31EulerMaruyamaKramersHeavyTail.lean` (1575 lines | 4 theorems, 0 lemmas, 26 defs)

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

### `O32` — O44 (`O-9` | Level-2 Deepening toward `✅ SOLID`): Hessian-Lipschitz Coupled Saddle Escape, — Heterogeneous Non-Scalar Matrix Local-SGD Bias & Random-Delay Async-SGD Moment Separati
*File*: `TheoryLab/NNSubRiemannian/O32HessianLipEscapeHeteroLocalSGDAndRandomDelay.lean` (790 lines | 4 theorems, 0 lemmas, 9 defs)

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

### `O33` — O45 (`O-10` | New Level-2 Frontier: Online Convex Optimization, FTRL & Universal Regret): — BTL/FTRL Master Lemma, `O(√T)` vs. `O(log T)` Dichotomy, — Data-Adaptive AdaGrad-Norm & 
*File*: `TheoryLab/NNSubRiemannian/O33OnlineConvexOptFTRLAndAdaGrad.lean` (1354 lines | 4 theorems, 1 lemmas, 5 defs)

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

### `O34` — O46 (`O-11` | NEW Level-2 Frontier: Acceleration, Composite FISTA & Black-Box Complexity Lower Bounds)
*File*: `TheoryLab/NNSubRiemannian/O34NesterovAccelerationFISTAAndLowerBound.lean` (1486 lines | 4 theorems, 9 lemmas, 8 defs)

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

### `O35` — O47 (`O-12` | NEW Level-2 Frontier: Monotone Operators, Splitting, ADMM & Primal–Dual Optimization)
*File*: `TheoryLab/NNSubRiemannian/O35MonotoneOperatorsSplittingAndADMM.lean` (1402 lines | 5 theorems, 1 lemmas, 20 defs)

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

### `O36` — O48 (`O-13` | NEW Level-2 Frontier: Constrained Optimization, KKT, Self-Concordant Barriers & Frank–Wolfe)
*File*: `TheoryLab/NNSubRiemannian/O36KKTSelfConcordanceAndFrankWolfe.lean` (1296 lines | 4 theorems, 7 lemmas, 6 defs)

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

### `O37` — O37 (P0 Flagship #2, Stage 1): Anisotropic Label-Noise Fiber Drift & Holonomy Activation
*File*: `TheoryLab/NNSubRiemannian/O37AnisotropicFiberDrift.lean` (9041 lines | 16 theorems, 106 lemmas, 32 defs)

```lean
theorem lyap_sol_unique_of_spd {N : ℕ} {K SigmaM Q₁ Q₂ : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K)
    (h₁ : K * Q₁ + Q₁ * K = SigmaM)
    (h₂ : K * Q₂ + Q₂ * K = SigmaM) :
    Q₁ = Q₂

theorem lyap_sol_symm_of_spd {N : ℕ} {K SigmaM Q : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K) (hSigmaM : O39.IsSymmMat SigmaM)
    (hQ : K * Q + Q * K = SigmaM) :
    O39.IsSymmMat Q

theorem lyap_commutator_eq_zero_iff {N : ℕ} {K SigmaM Q : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K) (hQ : K * Q + Q * K = SigmaM) :
    K * Q - Q * K = 0 ↔ K * SigmaM - SigmaM * K = 0

theorem anisotropic_fiber_drift_decomp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (z : E)
    {K SigmaM Q : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K) (hSigmaM : O39.IsSymmMat SigmaM)
    (hQ : K * Q + Q * K = SigmaM) :
    O39.IsSymmMat Q ∧
    anisoDrift Φ z K Q = symmDrift Φ z SigmaM + skewDrift Φ z K Q

theorem vertProj_gradient_trace_ntkMatrix
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {z : E}
    (hΦ : ContDiffAt ℝ 2 Φ z) :
    vertProj Φ z (gradient (fun x => Matrix.trace (ntkMatrix Φ x)) z) =
      (2 : ℝ) • ∑ i : Fin N, vertCouplingPlus Φ z (basisVec i) (basisVec i)

theorem isotropic_fiber_drift_eq_neg_quarter_trace_grad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (z : E) (σSq : ℝ)
    (hΦ : ContDiffAt ℝ 2 Φ z)
    (hsurj : Function.Surjective (fderiv ℝ Φ z))
    {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : ntkMatrix Φ z * Q + Q * ntkMatrix Φ z = σSq • (1 : Matrix (Fin N) (Fin N) ℝ)) :
    let K := ntkMatrix Φ z
    Q = (σSq / 2) • K⁻¹ ∧
    K * Q - Q * K = 0 ∧
    anisoDrift Φ z K Q =
      -(σSq / 4) • vertProj Φ z (gradient (fun x => Matrix.trace (ntkMatrix Φ x)) z)

theorem anisotropic_skew_activation_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := basisVec 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := basisVec 1
    let b₂ : EuclideanSpace ℝ (Fin 3) := basisVec 2
    let θ₀ : EuclideanSpace ℝ (Fin 3) := 0
    let K := ntkMatrix gatedWitnessPhi θ₀
    let SigmaM : Matrix (Fin 2) (Fin 2) ℝ := ![![8, 5], ![5, 4]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![1, 2]]
    let SigmaIso : Matrix (Fin 2) (Fin 2) ℝ := (6 : ℝ) • 1
    let Qiso : Matrix (Fin 2) (Fin 2) ℝ := ![![3 / 4, 0], ![0, 3]]
    ContDiff ℝ 2 gatedWitnessPhi ∧
    Function.Surjective (fderiv ℝ gatedWitnessPhi θ₀) ∧
    O39.IsSPDMat K ∧
    K = ![![4, 0], ![0, 1]] ∧
    O39.IsSPDMat SigmaM ∧
    K * Q + Q * K = SigmaM ∧
    K * Q - Q * K = ![![0, 3], ![-3, 0]] ∧
    vertCouplingMinus gatedWitnessPhi θ₀ e₀ e₁ = (2⁻¹ : ℝ) • b₂ ∧
    skewDrift gatedWitnessPhi θ₀ K Q = (-(3 / 2 : ℝ)) • b₂ ∧
    symmDrift gatedWitnessPhi θ₀ SigmaM = (-(21 / 2 : ℝ)) • b₂ ∧
    anisoDrift gatedWitnessPhi θ₀ K Q = (-(12 : ℝ)) • b₂ ∧
    vertProj gatedWitnessPhi θ₀ (gradient (fun x => Matrix.trace (ntkMatrix gatedWitnessPhi x)) θ₀) =
      (4 : ℝ) • b₂ ∧
    K * Qiso + Qiso * K = SigmaIso ∧
    anisoDrift gatedWitnessPhi θ₀ K Qiso = (-(6 : ℝ)) • b₂ ∧
    anisoDrift gatedWitnessPhi θ₀ K Q ≠ anisoDrift gatedWitnessPhi θ₀ K Qiso ∧
    anisoDrift gatedWitnessPhi θ₀ K Q ≠ symmDrift gatedWitnessPhi θ₀ SigmaM

theorem shadowParam_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ m g : E) (η β : ℝ) (hβ : β ≠ 1) :
    let m' := β • m + (1 - β) • g
    let θ' := θ - η • m'
    shadowParam θ' m' η β = shadowParam θ m η β - η • g

theorem lyapInv_solves {N : ℕ} {K Y : Matrix (Fin N) (Fin N) ℝ} (hK : O39.IsSPDMat K) :
    K * lyapInv K Y + lyapInv K Y * K = Y

theorem lyapInv_frobNorm_le {N : ℕ} {K Y : Matrix (Fin N) (Fin N) ℝ} {κ : ℝ}
    (hK : O39.IsSPDMat K) (hκ_pos : 0 < κ)
    (hκ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K *ᵥ v)) :
    frobNorm (lyapInv K Y) ≤ (2 * κ)⁻¹ * frobNorm Y

theorem lyapInv_sub_frobNorm_le {N : ℕ} {K₁ K₂ Y : Matrix (Fin N) (Fin N) ℝ} {κ : ℝ}
    (hK₁ : O39.IsSPDMat K₁) (hK₂ : O39.IsSPDMat K₂) (hκ_pos : 0 < κ)
    (hκ₁ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K₁ *ᵥ v))
    (hκ₂ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K₂ *ᵥ v)) :
    frobNorm (lyapInv K₁ Y - lyapInv K₂ Y) ≤
      (2 * κ ^ 2)⁻¹ * frobNorm (K₁ - K₂) * frobNorm Y

theorem norm_matVec_one_sub_eta_K_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} {κ L η : ℝ}
    (hK : O39.IsSPDMat K) (hκ_pos : 0 < κ) (hη0 : 0 ≤ η) (hηL : η * L ≤ 1)
    (hκ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K *ᵥ v))
    (hL : ∀ v : Fin N → ℝ, dotProduct v (K *ᵥ v) ≤ L * dotProduct v v)
    (v : EuclideanSpace ℝ (Fin N)) :
    ‖matVec (1 - η • K) v‖ ≤ (1 - η * κ) * ‖v‖

theorem vertProj_formula_of_spd
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {p : E}
    (hΦ : DifferentiableAt ℝ Φ p) (hK : O39.IsSPDMat (ntkMatrix Φ p)) (v : E) :
    vertProj Φ p v = v - horizField Φ (matVec (ntkMatrix Φ p)⁻¹ (fderiv ℝ Φ p v)) p

theorem fderiv_proj_eq_vertProj_and_fderiv2_horiz_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {projP : E → E} {y : EuclideanSpace ℝ (Fin N)} {z : E}
    (hΦ : ContDiffAt ℝ 2 Φ z) (hsurj : Function.Surjective (fderiv ℝ Φ z))
    (hprojP : ContDiffAt ℝ 2 projP z) (hprojPz : projP z = z)
    (hfiber : ∀ᶠ θ in nhds z, Φ (projP θ) = y)
    (horth : ∀ᶠ θ in nhds z, ∀ v ∈ vertSpace Φ (projP θ), inner ℝ (projP θ - θ) v = 0) :
    (∀ u : E, fderiv ℝ projP z u = vertProj Φ z u) ∧
    (∀ u w : E, u ∈ (vertSpace Φ z)ᗮ → w ∈ (vertSpace Φ z)ᗮ →
      fderiv ℝ (fderiv ℝ projP) z w u = 0)

theorem momentum_sgd_fiber_tracking {P N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : MeasureTheory.Measure Ω₀}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ}
    {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ CB Cξ β : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    (sh : ShockSpec ν SigmaM CB Cξ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ CT : ℝ, 0 < CT ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      (MeasureTheory.Measure.pi fun _ : Fin ⌊T / η ^ 2⌋₊ => ν)
        {ω | ∃ k : ℕ, ∃ hk : k ≤ ⌊T / η ^ 2⌋₊,
          ‖(momTraj Φ y sh.B sh.ξ η β (z 0) 0 k (TheoryLab.Support.pref k hk ω)).1 -
            z ((k : ℝ) * η ^ 2)‖ > CT * Real.sqrt (η * Real.log η⁻¹)} ≤
        ENNReal.ofReal η

theorem rope_holonomy_tracking_witness :
    let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    (∀ z : ℝ, ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]) = ![![4, 0], ![0, 1]]) ∧
    (∀ (z : ℝ) (i j : Fin 2),
      vertCouplingPlus ropePhi (WithLp.toLp 2 ![0, 0, z]) (basisVec i) (basisVec j) = 0) ∧
    (∀ z : ℝ,
      vertCouplingMinus ropePhi (WithLp.toLp 2 ![0, 0, z]) (basisVec 0) (basisVec 1) = (-2 : ℝ) • e2) ∧
    (∀ z : ℝ,
      anisoDrift ropePhi (WithLp.toLp 2 ![0, 0, z])
        (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]))
        (lyapInv (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z])) ropeSigma) = (24 / 5 : ℝ) • e2) ∧
    (∀ z : ℝ,
      anisoDrift ropePhi (WithLp.toLp 2 ![0, 0, z])
        (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]))
        (lyapInv (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z])) ropeIsoSigma) = 0) ∧
    (∃ CT : ℝ, 0 < CT ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      (MeasureTheory.Measure.pi fun _ : Fin ⌊(1 : ℝ) / η ^ 2⌋₊ => ropeNu)
        {ω | ∃ k : ℕ, ∃ hk : k ≤ ⌊(1 : ℝ) / η ^ 2⌋₊,
          ‖(momTraj ropePhi 0 (fun _ => 1) ropeXi η (1 / 2) (ropeZ 0) 0 k
              (TheoryLab.Support.pref k hk ω)).1 -
            ropeZ ((k : ℝ) * η ^ 2)‖ > CT * Real.sqrt (η * Real.log η⁻¹)} ≤
        ENNReal.ofReal η)

```

### `O38` — O38 (`O-3` | `O01 × O05 × E08`): — Non-Commuting Curvature Under Stateful Adaptive Preconditioning (`RMSProp` / `Adam`)
*File*: `TheoryLab/NNSubRiemannian/O38NonCommutingAdam.lean` (846 lines | 6 theorems, 1 lemmas, 4 defs)

```lean
theorem flat_eigenmode_diag_precond_lower {d : ℕ} (hd : 0 < d)
    (H : Matrix (Fin d) (Fin d) ℝ) (D : Fin d → ℝ) (hD : ∀ i, 0 < D i)
    (uMax uMin : Fin d → ℝ) {lamMax lamMin c : ℝ}
    (hc : 0 < c) (hlamMin : 0 < lamMin)
    (hMax_eig : H.mulVec uMax = lamMax • uMax)
    (hMin_eig : H.mulVec uMin = lamMin • uMin)
    (hMax_flat : ∀ i, uMax i ^ 2 = c)
    (hMin_flat : ∀ i, uMin i ^ 2 = c) :
    let S := diagPrecond D H
    let wMax : Fin d → ℝ := fun i => Real.sqrt (D i) * uMax i
    let wMin : Fin d → ℝ := fun i => Real.sqrt (D i) * uMin i
    0 < dotProduct wMax wMax ∧
    0 < dotProduct wMin wMin ∧
    dotProduct wMax (S.mulVec wMax) / dotProduct wMax wMax =
      lamMax * ((d : ℝ) * c) / (c * ∑ i : Fin d, D i) ∧
    dotProduct wMin (S.mulVec wMin) / dotProduct wMin wMin =
      lamMin * ((d : ℝ) * c) / (c * ∑ i : Fin d, D i) ∧
    (dotProduct wMax (S.mulVec wMax) / dotProduct wMax wMax) /
      (dotProduct wMin (S.mulVec wMin) / dotProduct wMin wMin) = lamMax / lamMin

theorem rotated_2d_jacobi_cond_exact (θ : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) :
    let H := rot2Hess θ κ
    let h00 := H 0 0
    let h11 := H 1 1
    let ρ := H 0 1 / Real.sqrt (h00 * h11)
    let S := diagPrecond ![h00, h11] H
    let κEff := (1 + |ρ|) / (1 - |ρ|)
    0 < h00 ∧ 0 < h11 ∧
    S = ![![1, ρ], ![ρ, 1]] ∧
    |ρ| < 1 ∧
    S.mulVec ![1, 1] = (1 + ρ) • ![1, 1] ∧
    S.mulVec ![1, -1] = (1 - ρ) • ![1, -1] ∧
    1 + ((κ - 1) ^ 2 / (4 * κ)) * Real.sin (2 * θ) ^ 2 ≤ κEff ∧
    κEff ≤ κ

theorem rmsprop_noncommuting_global_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L η β₂ ε VMax : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η) (hη : η ≤ ε / L)
    (hβ0 : 0 ≤ β₂) (hβ1 : β₂ < 1) (hε : 0 < ε)
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ v₀ : Fin d → ℝ) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hVMax_v : ∀ i, v₀ i ≤ VMax)
    (hVMax_g : L * dotProduct x₀ (H.mulVec x₀) ≤ VMax) :
    let f : (Fin d → ℝ) → ℝ := fun x => (1 / 2 : ℝ) * dotProduct x (H.mulVec x)
    let traj : ℕ → (Fin d → ℝ) × (Fin d → ℝ) := fun t => (rmspropStep H η β₂ ε)^[t] (x₀, v₀)
    (∀ t i, 0 ≤ (traj t).2 i ∧ (traj t).2 i ≤ VMax) ∧
    (∀ t, f (traj (t + 1)).1 ≤ f (traj t).1) ∧
    (∀ t, f (traj t).1 ≤ (1 - η * μ / (Real.sqrt VMax + ε)) ^ t * f x₀)

theorem adam_ema_step_bound {β₁ β₂ ε : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hγ : β₁ ^ 2 < β₂) (hε : 0 < ε) (g : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    let mHat := adamEma β₁ g t / (1 - β₁ ^ t)
    let vHat := adamEma β₂ (fun s => g s ^ 2) t / (1 - β₂ ^ t)
    0 ≤ vHat ∧
    |mHat| / (Real.sqrt vHat + ε) ≤
      ((1 - β₁) / (1 - β₁ ^ t)) *
        Real.sqrt ((1 - β₂ ^ t) / ((1 - β₂) * (1 - β₁ ^ 2 / β₂)))

theorem rmsprop_rotated_flat_mode_stall {κ η β₂ ε c w vStar : ℝ}
    (hη : 0 ≤ η) (hβ0 : 0 ≤ β₂) (hβ1 : β₂ < 1) (hε : 0 < ε)
    (hw : 0 < w) (hgap : w < κ * c) (hv : 0 ≤ vStar) :
    let H := rot2Hess (Real.pi / 4) κ
    let st' := rmspropStep H η β₂ ε (![c + w, c - w], ![vStar, vStar])
    let w' := (st'.1 0 - st'.1 1) / 2
    w * (1 - η / (Real.sqrt (1 - β₂) * (κ * c - w) + ε)) ≤ w'

theorem o38_noncommuting_adam_witness :
    let H100 := rot2Hess (Real.pi / 4) 100
    (∀ D : Fin 2 → ℝ, (∀ i, 0 < D i) →
      let S := diagPrecond D H100
      let wMax : Fin 2 → ℝ := fun i => Real.sqrt (D i) * ![1, 1] i
      let wMin : Fin 2 → ℝ := fun i => Real.sqrt (D i) * ![1, -1] i
      (dotProduct wMax (S.mulVec wMax) / dotProduct wMax wMax) /
        (dotProduct wMin (S.mulVec wMin) / dotProduct wMin wMin) = 100) ∧
    (98 / 100 : ℝ) <
      ((rmspropStep H100 (1 / 2) (3 / 4) (1 / 100) (![2, 0], ![0, 0])).1 0 -
        (rmspropStep H100 (1 / 2) (3 / 4) (1 / 100) (![2, 0], ![0, 0])).1 1) / 2 ∧
    (rmspropStep ![![100, 0], ![0, 1]] (1 / 2) (3 / 4) (1 / 100) (![1, 1], ![0, 0])).1 1 <
      1 / 10 ∧
    (let H5 := rot2Hess (Real.pi / 4) 5
     ∀ t : ℕ,
       (1 / 2 : ℝ) * dotProduct ((rmspropStep H5 (1 / 500) (3 / 4) (1 / 100))^[t] (![1, 0], ![0, 0])).1
         (H5.mulVec ((rmspropStep H5 (1 / 500) (3 / 4) (1 / 100))^[t] (![1, 0], ![0, 0])).1) ≤
       (1 - (1 / 500 : ℝ) / (Real.sqrt 25 + 1 / 100)) ^ t * ((1 / 2 : ℝ) * dotProduct ![1, 0] (H5.mulVec ![1, 0])))

```

### `O39` — O39 (`O-2` | `O03 × E08`): — High-Dimensional Edge of Stability: Rotating Eigenspaces, Re-Stabilization Islands & Matrix Curvature
*File*: `TheoryLab/NNSubRiemannian/O39HighDimEoSRotatingCurvature.lean` (823 lines | 12 theorems, 4 lemmas, 9 defs)

```lean
theorem hasDerivAt_highDimEosLoss_x {d : ℕ} (x : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : Sᵀ = S) (i : Fin d) :
    HasDerivAt (fun t : ℝ => highDimEosLoss (Function.update x i (x i + t)) S)
      (S.mulVec x i) 0

theorem hasDerivAt_highDimEosLoss_S {d : ℕ} (x : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    HasDerivAt (fun t : ℝ => highDimEosLoss x (S + t • outer (fun k => if k = i then 1 else 0)
        (fun k => if k = j then 1 else 0)))
      ((1 / 2 : ℝ) * x i * x j) 0

theorem highDim_eos_sym_trace_and_energy_bounds {d : ℕ} {η : ℝ} (hη : 0 < η)
    (x₀ : Fin d → ℝ) (S₀ : Matrix (Fin d) (Fin d) ℝ) (hS₀ : S₀ᵀ = S₀) :
    let p : ℕ → (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ := fun t => (highDimEosStep η)^[t] (x₀, S₀)
    (∀ t, (p t).2ᵀ = (p t).2) ∧
    (∀ t, Matrix.trace (p (t + 1)).2 = Matrix.trace (p t).2 - (η / 2) * dotProduct (p t).1 (p t).1) ∧
    (∀ t, (p t).2 * (p (t + 1)).2 - (p (t + 1)).2 * (p t).2 =
      -(η / 2) • ((p t).2 * outer (p t).1 (p t).1 - outer (p t).1 (p t).1 * (p t).2)) ∧
    (∀ t, frobNorm ((p (t + 1)).2 - (p t).2) = (η / 2) * dotProduct (p t).1 (p t).1) ∧
    (∀ T : ℕ, (∀ v : Fin d → ℝ, 0 ≤ dotProduct v ((p T).2.mulVec v)) →
      (∑ t ∈ Finset.range T, dotProduct (p t).1 (p t).1 ≤ (2 / η) * Matrix.trace S₀) ∧
      (∑ t ∈ Finset.range T, frobNorm ((p (t + 1)).2 - (p t).2) ≤ Matrix.trace S₀))

theorem highDim_eos_rayleigh_and_crossing {d : ℕ} (_hd : 0 < d) {η : ℝ} (hη : 0 < η)
    (x₀ : Fin d → ℝ) (hx₀ : 0 < dotProduct x₀ x₀)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) (hS₀ : S₀ᵀ = S₀) :
    let p : ℕ → (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ := fun t => (highDimEosStep η)^[t] (x₀, S₀)
    (∀ (x : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ), Sᵀ = S →
      dotProduct (x - η • S.mulVec x) (x - η • S.mulVec x) - dotProduct x x =
        η * (η * dotProduct (S.mulVec x) (S.mulVec x) - 2 * dotProduct x (S.mulVec x))) ∧
    (∀ (x : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ), Sᵀ = S →
      (∀ v : Fin d → ℝ, (2 / η) * dotProduct v v ≤ dotProduct v (S.mulVec v)) →
      dotProduct x x ≤ dotProduct (x - η • S.mulVec x) (x - η • S.mulVec x)) ∧
    (∃ N : ℕ, (∃ v : Fin d → ℝ, dotProduct v ((p N).2.mulVec v) < (2 / η) * dotProduct v v) ∧
      (∀ t : ℕ, (∀ s ≤ t, ∀ v : Fin d → ℝ, (2 / η) * dotProduct v v ≤ dotProduct v ((p s).2.mulVec v)) →
        Matrix.trace (p t).2 ≤ Matrix.trace S₀ - (t : ℝ) * ((η / 2) * dotProduct x₀ x₀)))

theorem rotating_gd_corotating_reduction (ω η lam₁ lam₂ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℕ) :
    let x := rotGDIter ω η lam₁ lam₂ x₀
    let M := monoMat ω η lam₁ lam₂
    (rot2 ((t : ℝ) * ω))ᵀ.mulVec (x t) = (M ^ t).mulVec x₀ ∧
    dotProduct (x t) (x t) = dotProduct ((M ^ t).mulVec x₀) ((M ^ t).mulVec x₀)

theorem rotating_eos_quarter_turn_iff (η lam₁ lam₂ : ℝ) :
    let M := monoMat (Real.pi / 2) η lam₁ lam₂
    let μ := |(1 - η * lam₁) * (1 - η * lam₂)|
    let x := fun x₀ => rotGDIter (Real.pi / 2) η lam₁ lam₂ x₀
    M ^ 2 = -((1 - η * lam₁) * (1 - η * lam₂)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (∀ x₀ k, dotProduct (x x₀ (2 * k)) (x x₀ (2 * k)) = μ ^ (2 * k) * dotProduct x₀ x₀) ∧
    (μ < 1 → ∀ x₀, Tendsto (fun t => dotProduct (x x₀ t) (x x₀ t)) atTop (𝓝 0)) ∧
    (μ = 1 → ∀ x₀ k, dotProduct (x x₀ (2 * k)) (x x₀ (2 * k)) = dotProduct x₀ x₀ ∧
      x x₀ (4 * k) = x₀) ∧
    (1 < μ → ∀ x₀, 0 < dotProduct x₀ x₀ →
      Tendsto (fun k => dotProduct (x x₀ (2 * k)) (x x₀ (2 * k))) atTop atTop)

theorem rotating_eos_isotropic_invariant (ω η lam : ℝ) (x₀ : Fin 2 → ℝ) (t : ℕ) :
    dotProduct (rotGDIter ω η lam lam x₀ t) (rotGDIter ω η lam lam x₀ t) =
      (1 - η * lam) ^ (2 * t) * dotProduct x₀ x₀

theorem rotating_eos_kappa2_uniform_expansion {η : ℝ} (hη0 : 0 < η) (hη_lt : η < 3 / 2) :
    |(1 - η * 2) * (1 - η * 1)| < 1 ∧
    (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t =>
      dotProduct (rotGDIter (Real.pi / 2) η 2 1 x₀ t) (rotGDIter (Real.pi / 2) η 2 1 x₀ t))
      atTop (𝓝 0)) ∧
    (1 < η → Tendsto (fun t => |quadGDIter η 2 1 t|) atTop atTop)

theorem hasDerivAt_bilinearLoss_a {d r : ℕ} (y : Fin d → ℝ) (a : Fin r → ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) :
    HasDerivAt (fun t : ℝ => bilinearLoss y (Function.update a j (a j + t)) B)
      (Bᵀ.mulVec (B.mulVec a - y) j) 0

theorem hasDerivAt_bilinearLoss_B {d r : ℕ} (y : Fin d → ℝ) (a : Fin r → ℝ)
    (B : Matrix (Fin d) (Fin r) ℝ) (i : Fin d) (j : Fin r) :
    HasDerivAt (fun t : ℝ => bilinearLoss y a
        (B + t • outer (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)))
      ((B.mulVec a - y) i * a j) 0

theorem bilinear_highd_imbalance_cancellation {d r : ℕ} (η : ℝ) (y : Fin d → ℝ)
    (a : Fin r → ℝ) (B : Matrix (Fin d) (Fin r) ℝ) :
    let e := B.mulVec a - y
    let g := Bᵀ.mulVec e
    let a' := a - η • g
    let B' := B - η • outer e a
    B'ᵀ * B' - outer a' a' =
      (Bᵀ * B - outer a a) + η ^ 2 • (dotProduct e e • outer a a - outer g g)

theorem o39_highdim_eos_witness :
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![4, 1], ![1, 2]]
    let p := fun t => (highDimEosStep 1)^[t] (![1, 0], S₀)
    (S₀ * (p 1).2 - (p 1).2 * S₀ ≠ 0 ∧
      Matrix.trace (p 1).2 = 11 / 2 ∧
      ∃ N : ℕ, ∃ v : Fin 2 → ℝ, dotProduct v ((p N).2.mulVec v) < 2 * dotProduct v v) ∧
    (dotProduct (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] 2)
        (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] 2) = (3 / 8 : ℝ) ^ 2 ∧
      Tendsto (fun t => dotProduct (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] t)
        (rotGDIter (Real.pi / 2) (5 / 4) 2 1 ![1, 0] t)) atTop (𝓝 0) ∧
      Tendsto (fun t => |quadGDIter (5 / 4) 2 1 t|) atTop atTop) ∧
    (dotProduct (rotGDIter (Real.pi / 2) (1 / 2) 10 1 ![1, 0] 2)
        (rotGDIter (Real.pi / 2) (1 / 2) 10 1 ![1, 0] 2) = 4 ∧
      (∀ x₀ : Fin 2 → ℝ, rotGDIter (Real.pi / 2) 1 10 1 x₀ 2 = 0) ∧
      dotProduct (rotGDIter (Real.pi / 2) (21 / 20) 10 1 ![1, 0] 2)
        (rotGDIter (Real.pi / 2) (21 / 20) 10 1 ![1, 0] 2) = (19 / 40 : ℝ) ^ 2) ∧
    (∀ ω η : ℝ, ∀ t : ℕ,
      dotProduct (rotGDIter ω η 2 2 ![1, 0] t) (rotGDIter ω η 2 2 ![1, 0] t) =
        (1 - 2 * η) ^ (2 * t))

```

### `O40` — O40 (`O-5` | `E04 × E07 × O08`): — Self-Consistent `ε > 0` RMSNorm Leakage, Weight-Decay Bifurcation & Coupled `AdamW` Dynamics
*File*: `TheoryLab/NNSubRiemannian/O40SelfConsistentEpsRMSNormWD.lean` (1588 lines | 15 theorems, 0 lemmas, 4 defs)

```lean
theorem rmsNormEps_fderiv_exact {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (rmsNormEps (d := d) ε) v h = rmsNormEpsDeriv ε v h

theorem rmsNormEps_fderiv_selfAdjoint {d : ℕ} (ε : ℝ)
    (v h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (rmsNormEpsDeriv ε v h₁) h₂ = inner ℝ h₁ (rmsNormEpsDeriv ε v h₂)

theorem rmsNormEps_pullback_split {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (h : EuclideanSpace ℝ (Fin d)) :
    let r := ‖v‖
    let γ := (d : ℝ) * ε
    let s := r ^ 2 + γ
    let α := rmsNormEpsLeakage ε v
    let vHat := r⁻¹ • v
    let a := inner ℝ vHat h
    let hPerp := h - a • vHat
    let g := rmsNormEpsDeriv ε v h
    (inner ℝ v g = α * (Real.sqrt (d : ℝ) / Real.sqrt s) * r * a) ∧
    (‖g‖ ^ 2 = ((d : ℝ) / s) * (‖hPerp‖ ^ 2 + α ^ 2 * a ^ 2)) ∧
    (|inner ℝ v g| ≤ (|a| / Real.sqrt ε) * r) ∧
    (|inner ℝ v g| ≤ (γ * Real.sqrt (d : ℝ) * |a|) / r ^ 2)

theorem rmsnormEps_sgdw_tangential_step {d : ℕ} {ε η lam b : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (W h : EuclideanSpace ℝ (Fin d)) (horth : inner ℝ W h = 0) (hb : ‖h‖ = b) :
    let g := rmsNormEpsDeriv ε W h
    let W' := (1 - η * lam) • W + η • g
    ‖W'‖ ^ 2 = epsSgdwMap ((1 - η * lam) ^ 2) (η ^ 2 * (d : ℝ) * b ^ 2) ((d : ℝ) * ε) (‖W‖ ^ 2)

theorem rmsnormEps_sgdw_unique_eq_and_scaling {d : ℕ} {η lam b ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hb : 0 < b) (hε : 0 < ε) :
    let γ := (d : ℝ) * ε
    let q := (1 - η * lam) ^ 2
    let K := η ^ 2 * (d : ℝ) * b ^ 2
    let u₀ := rotEqRadius η lam ((d : ℝ) * b ^ 2) ^ 2
    let uStar := epsSgdwEqSq γ u₀
    (0 < uStar ∧ uStar * (uStar + γ) = u₀ ^ 2) ∧
    (∃! u : ℝ, 0 < u ∧ epsSgdwMap q K γ u = u) ∧
    (uStar < u₀ ∧ uStar < u₀ ^ 2 / γ ∧
      η * Real.sqrt (d : ℝ) / Real.sqrt (uStar + γ) < η / Real.sqrt ε) ∧
    (γ ≤ u₀ → u₀ / 2 ≤ uStar) ∧
    (u₀ ≤ γ → u₀ ^ 2 / (2 * γ) ≤ uStar)

theorem rmsnormEps_sgdw_global_contraction_and_chaos_cure {q K γ uStar : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hK : 0 < K) (hγ : 0 < γ)
    (huStar_pos : 0 < uStar) (hfix : epsSgdwMap q K γ uStar = uStar) :
    let ρ := max q ((1 - q) * uStar / γ - q)
    (∀ u : ℝ, 0 ≤ u →
      epsSgdwMap q K γ u - uStar = (u - uStar) * (q - (1 - q) * uStar / (u + γ))) ∧
    ((1 - q) * uStar < (1 + q) * γ →
      0 ≤ ρ ∧ ρ < 1 ∧
      (∀ u₀ : ℝ, 0 ≤ u₀ → ∀ n : ℕ,
        |(epsSgdwMap q K γ)^[n] u₀ - uStar| ≤ ρ ^ n * |u₀ - uStar|)) ∧
    (HasDerivAt (epsSgdwMap q K γ) (q - (1 - q) * uStar / (uStar + γ)) uStar ∧
      |q - (1 - q) * uStar / (uStar + γ)| < 1)

theorem rmsnormEps_radial_step_exact {d : ℕ} {η lam a₀ ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (h1m : 0 ≤ 1 - η * lam) (hη : 0 ≤ η) (ha₀ : 0 ≤ a₀)
    (W : EuclideanSpace ℝ (Fin d)) :
    let h := a₀ • W
    let W' := (1 - η * lam) • W + η • rmsNormEpsDeriv ε W h
    ‖W'‖ = epsRadialMap d η lam a₀ ε ‖W‖

theorem rmsnormEps_origin_collapse_subcritical {d : ℕ} {η lam a₀ ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (ha₀ : 0 < a₀) (hε_gt : (a₀ / lam) ^ 2 < ε) :
    let μ := (1 - η * lam) + η * a₀ / Real.sqrt ε
    (0 < μ ∧ μ < 1) ∧
    (∀ r₀ : ℝ, 0 ≤ r₀ →
      (∀ n : ℕ, (epsRadialMap d η lam a₀ ε)^[n] r₀ ≤ μ ^ n * r₀) ∧
      Tendsto (fun n : ℕ => (epsRadialMap d η lam a₀ ε)^[n] r₀) atTop (nhds 0))

theorem rmsnormEps_origin_collapse_critical {d : ℕ} {η lam a₀ ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (ha₀ : 0 < a₀) (hε_eq : ε = (a₀ / lam) ^ 2) :
    ∀ r₀ : ℝ, 0 < r₀ →
      (∀ n : ℕ, epsRadialMap d η lam a₀ ε ((epsRadialMap d η lam a₀ ε)^[n] r₀) <
        (epsRadialMap d η lam a₀ ε)^[n] r₀) ∧
      Tendsto (fun n : ℕ => (epsRadialMap d η lam a₀ ε)^[n] r₀) atTop (nhds 0)

theorem rmsnormEps_radial_supercritical_convergence {d : ℕ} {η lam a₀ ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (ha₀ : 0 < a₀) (hε_pos : 0 < ε)
    (hε_lt : ε < (a₀ / lam) ^ 2) (hstep_ok : η * (lam + 2 * a₀ / Real.sqrt ε) ≤ 1) :
    let rStar := Real.sqrt ((d : ℝ) * ((ε * a₀ / lam) ^ ((2 : ℝ) / 3) - ε))
    (0 < rStar ∧ epsRadialMap d η lam a₀ ε rStar = rStar) ∧
    (∀ r₀ : ℝ, 0 < r₀ →
      Tendsto (fun n : ℕ => (epsRadialMap d η lam a₀ ε)^[n] r₀) atTop (nhds rStar))

theorem rmsnormEps_sgdw_self_consistent_annulus {d : ℕ} {η lam ε b₀ B A : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1) (hε : 0 < ε)
    (hb₀ : 0 < b₀) (hB : b₀ ≤ B) (hA : 0 ≤ A)
    (W h : ℕ → EuclideanSpace ℝ (Fin d))
    (hstep : ∀ n, W (n + 1) = (1 - η * lam) • W n + η • rmsNormEpsDeriv ε (W n) (h n))
    (hrad : ∀ n, W n ≠ 0 → |inner ℝ (‖W n‖⁻¹ • W n) (h n)| ≤ A)
    (hperp_lo : ∀ n, W n ≠ 0 → b₀ ≤ ‖h n - inner ℝ (‖W n‖⁻¹ • W n) (h n) • (‖W n‖⁻¹ • W n)‖)
    (hperp_hi : ∀ n, ‖h n‖ ≤ Real.sqrt (B ^ 2 + A ^ 2)) :
    let αMax := Real.sqrt ((B ^ 2 + A ^ 2) / ε)
    let δMax := A / Real.sqrt ε
    let rHi := leakageAbsorbRadius η lam αMax δMax
    let rLo := η * b₀ * Real.sqrt (d : ℝ) / Real.sqrt (rHi ^ 2 + (d : ℝ) * ε)
    let ρ := (1 + (1 - η * lam) ^ 2) / 2
    0 < rLo ∧ rLo ≤ rHi ∧
    (∀ n, max (‖W n‖ ^ 2 - rHi ^ 2) 0 ≤ ρ ^ n * max (‖W 0‖ ^ 2 - rHi ^ 2) 0) ∧
    (∀ n, rLo ≤ ‖W n‖ → ‖W n‖ ≤ rHi →
      rLo ≤ ‖W (n + 1)‖ ∧ ‖W (n + 1)‖ ≤ rHi ∧
      rmsNormEpsLeakage ε (W n) ≤ (d : ℝ) * ε / (rLo ^ 2 + (d : ℝ) * ε) ∧
      η * Real.sqrt (d : ℝ) / Real.sqrt (rHi ^ 2 + (d : ℝ) * ε) ≤
        η * Real.sqrt (d : ℝ) / Real.sqrt (‖W n‖ ^ 2 + (d : ℝ) * ε) ∧
      η * Real.sqrt (d : ℝ) / Real.sqrt (‖W n‖ ^ 2 + (d : ℝ) * ε) ≤
        η * Real.sqrt (d : ℝ) / Real.sqrt (rLo ^ 2 + (d : ℝ) * ε))

theorem adamw_rmsnormEps_double_eps_equilibrium {d : ℕ} {η lam b εn εa : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hb : 0 < b) (hεn : 0 < εn) (hεa : 0 < εa) :
    let uAdam := normEqRadius η lam 1 ^ 2
    let vOf := fun u : ℝ => (d : ℝ) * b ^ 2 / (u + (d : ℝ) * εn)
    (∃! u : ℝ, 0 < u ∧ u = uAdam * (vOf u / (Real.sqrt (vOf u) + εa) ^ 2)) ∧
    (∀ u : ℝ, 0 < u → u = uAdam * (vOf u / (Real.sqrt (vOf u) + εa) ^ 2) →
      vOf u < b ^ 2 / εn ∧ u < uAdam ∧
      (b ≤ εa * Real.sqrt εn →
        Real.sqrt (vOf u) < εa ∧ u < uAdam * b ^ 2 / (εn * εa ^ 2))) ∧
    (∀ u : ℝ, 0 < u →
      (u = uAdam * (vOf u / (Real.sqrt (vOf u) + 0) ^ 2) ↔ u = uAdam))

theorem adamw_rmsnormEps_coupled_invariant_trap {d : ℕ} {η lam β₂ εn εa B : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hεn : 0 < εn) (hεa : 0 < εa) (hB : 0 ≤ B)
    (W h : ℕ → EuclideanSpace ℝ (Fin d)) (v : ℕ → ℝ)
    (hv0 : 0 ≤ v 0) (hh : ∀ n, ‖h n‖ ≤ B)
    (hvstep : ∀ n, v (n + 1) = β₂ * v n + (1 - β₂) * ‖rmsNormEpsDeriv εn (W n) (h n)‖ ^ 2)
    (hWstep : ∀ n, W (n + 1) = (1 - η * lam) • W n +
      (η / (Real.sqrt (v (n + 1)) + εa)) • rmsNormEpsDeriv εn (W n) (h n)) :
    let vCap := max (v 0) (B ^ 2 / εn)
    let rCap := max ‖W 0‖ (B / (lam * Real.sqrt εn * εa))
    ∀ n : ℕ, 0 ≤ v n ∧ v n ≤ vCap ∧ ‖W n‖ ≤ rCap

theorem rmsprop_zero_eps_adam_step1_cancel {d : ℕ} {η lam β₂ εn b : ℝ}
    (hd : 0 < d) (hεn : 0 < εn) (hβ₂1 : β₂ < 1) (hb : 0 < b)
    (W₀ h₀ : EuclideanSpace ℝ (Fin d)) (horth : inner ℝ W₀ h₀ = 0) (hnorm : ‖h₀‖ = b) :
    let g₀ := rmsNormEpsDeriv εn W₀ h₀
    let v₁ := (1 - β₂) * ‖g₀‖ ^ 2
    let W₁ := (1 - η * lam) • W₀ + (η / Real.sqrt v₁) • g₀
    ‖W₁‖ ^ 2 = (1 - η * lam) ^ 2 * ‖W₀‖ ^ 2 + η ^ 2 / (1 - β₂)

theorem o40_self_consistent_eps_witness :
    (let uStar := epsSgdwEqSq 1 1
     uStar = (Real.sqrt 5 - 1) / 2 ∧
     ∀ u₀ : ℝ, 0 ≤ u₀ → ∀ n : ℕ,
       |(epsSgdwMap 0 1 1)^[n] u₀ - uStar| ≤ uStar ^ n * |u₀ - uStar|) ∧
    (∀ r₀ : ℝ, 0 ≤ r₀ →
      (∀ n : ℕ, (epsRadialMap 1 (1 / 2) 1 1 4)^[n] r₀ ≤ (3 / 4) ^ n * r₀) ∧
      Tendsto (fun n : ℕ => (epsRadialMap 1 (1 / 2) 1 1 4)^[n] r₀) atTop (nhds 0)) ∧
    (∀ r₀ : ℝ, 0 < r₀ →
      Tendsto (fun n : ℕ => (epsRadialMap 1 (1 / 8) 1 1 (1 / 8))^[n] r₀) atTop
        (nhds (Real.sqrt (1 / 8)))) ∧
    (∃! u : ℝ, 0 < u ∧
      u = normEqRadius (1 / 2) 1 1 ^ 2 *
        ((1 * 1 ^ 2 / (u + 1 * (1 / 4))) / (Real.sqrt (1 * 1 ^ 2 / (u + 1 * (1 / 4))) + 3) ^ 2) ∧
      Real.sqrt (1 * 1 ^ 2 / (u + 1 * (1 / 4))) < 3) ∧
    (let u₀ := rotEqRadius (1 / 4) 1 (1 * 1 ^ 2) ^ 2
     u₀ / 2 ≤ epsSgdwEqSq (1 / 100) u₀ ∧
     u₀ ^ 2 / 20 ≤ epsSgdwEqSq 10 u₀ ∧ epsSgdwEqSq 10 u₀ < u₀ ^ 2 / 10)

```

### `O41` — O41 (`O-1` | `O02 × O07 × E08`): — Coupled Multi-Step `Muon` Trajectories: Spectral Stationarity, `O(m) × O(n)` Equivariance, — `κ`-Free Rates, Period-2 Limit Cycles & `√r` Speedup
*File*: `TheoryLab/NNSubRiemannian/O41MuonMultiStepTrajectories.lean` (655 lines | 11 theorems, 1 lemmas, 1 defs)

```lean
theorem spec_smooth_muon_descent_step {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {W G P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {η L_spec : ℝ} (hη : 0 ≤ η) (hpol : IsRectPolar G P S)
    (hsmooth : f (W - η • P) ≤ f W - η * frobInner G P + (L_spec / 2) * η ^ 2) :
    f (W - η • P) ≤ f W - η * Matrix.trace S + (L_spec / 2) * η ^ 2 ∧
    (∀ V : Matrix (Fin m) (Fin n) ℝ, SpecLe V 1 → frobInner G V ≤ Matrix.trace S) ∧
    (0 ≤ Matrix.trace S) ∧
    (0 ≤ η * Matrix.trace S)

theorem muon_nonconvex_stationarity_rate {T : ℕ} (hT : 0 < T)
    (fVal gNuc : ℕ → ℝ) {fStar η L_spec : ℝ}
    (hη : 0 < η) (hL : 0 < L_spec)
    (hf_lo : fStar ≤ fVal T)
    (hstep : ∀ t < T, fVal (t + 1) ≤ fVal t - η * gNuc t + (L_spec / 2) * η ^ 2) :
    (∑ t ∈ Finset.range T, gNuc t ≤ (fVal 0 - fStar) / η + (L_spec / 2) * η * (T : ℝ)) ∧
    (∃ t < T, gNuc t ≤ (fVal 0 - fStar) / (η * (T : ℝ)) + (L_spec / 2) * η) ∧
    (∀ Δ : ℝ, fVal 0 - fStar ≤ Δ → 0 < Δ →
      η = Real.sqrt (2 * Δ / (L_spec * (T : ℝ))) →
      ∃ t < T, gNuc t ≤ Real.sqrt (2 * L_spec * Δ / (T : ℝ)))

theorem isRectPolar_orth_conj {m n : ℕ}
    {G P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (_hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hV1 : V * Vᵀ = 1) (hV2 : Vᵀ * V = 1)
    (hpol : IsRectPolar G P S) :
    IsRectPolar (U * G * Vᵀ) (U * P * Vᵀ) (V * S * Vᵀ) ∧
    Matrix.trace (V * S * Vᵀ) = Matrix.trace S

theorem muonIter_orth_equivariant {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hV1 : V * Vᵀ = 1) (hV2 : Vᵀ * V = 1)
    (η : ℕ → ℝ) (W P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hg_eq : ∀ X, g (U * X * Vᵀ) = U * g X * Vᵀ)
    (hstep : ∀ t, W (t + 1) = W t - η t • P t ∧ IsRectPolar (g (W t)) (P t) (S t)) :
    let Wt : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => U * W t * Vᵀ
    let Pt : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => U * P t * Vᵀ
    let St : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => V * S t * Vᵀ
    ∀ t : ℕ, Wt (t + 1) = Wt t - η t • Pt t ∧ IsRectPolar (g (Wt t)) (Pt t) (St t) ∧
      Matrix.trace (St t) = Matrix.trace (S t)

theorem muon_aniso_const_hit_and_exp_decay {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (a r₀ : Fin n → ℝ) (ha : ∀ i, 0 < a i) {B : ℝ} (hB : 0 ≤ B)
    (hr₀ : ∀ i, |r₀ i| ≤ B) :
    let A : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal a * Uᵀ
    let traj (η : ℕ → ℝ) (t : ℕ) (i : Fin n) : ℝ :=
      Nat.rec (r₀ i) (fun k x => x - η k * realSign x) t
    let R (η : ℕ → ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
      U * Matrix.diagonal (traj η t) * Uᵀ
    let P (η : ℕ → ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
      U * Matrix.diagonal (fun i => realSign (traj η t i)) * Uᵀ
    let S (η : ℕ → ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
      U * Matrix.diagonal (fun i => a i * |traj η t i|) * Uᵀ
    (∀ η t, R η (t + 1) = R η t - η t • P η t ∧ IsRectPolar (A * R η t) (P η t) (S η t)) ∧
    (∀ η : ℝ, 0 < η → ∀ T : ℕ, B ≤ (T : ℝ) * η → SpecLe (R (fun _ => η) T) η) ∧
    (∀ t : ℕ, SpecLe (R (fun k => B * ((1 / 2 : ℝ) ^ (k + 1))) t) (B * (1 / 2 : ℝ) ^ t))

theorem gd_aniso_stability_lower {κ η rMin : ℝ} (hκ : 2 ≤ κ) (_hη0 : 0 ≤ η)
    (hstab : |1 - η * κ| ≤ 1) (T : ℕ) :
    (1 - 2 / κ) ^ T * |rMin| ≤ |(1 - η) ^ T * rMin|

theorem muon_const_step_period2_cycle {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℝ} (hPP : Pᵀ * P = 1) {c η : ℝ}
    (hc0 : 0 < c) (hcη : c < η) :
    let R : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t =>
      if Even t then c • P else (-(η - c)) • P
    let dir : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t =>
      if Even t then P else -P
    let S : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t =>
      (if Even t then c else (η - c)) • (1 : Matrix (Fin n) (Fin n) ℝ)
    (∀ t : ℕ, R (t + 1) = R t - η • dir t ∧ IsRectPolar (R t) (dir t) (S t)) ∧
    (∀ t : ℕ, η / 2 ≤ max c (η - c) ∧
      (R (t + 2) = R t))

theorem muonW_finite_time_spec_envelope {m n : ℕ} {η lam R₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1) (_hR₀ : 0 ≤ R₀)
    (W P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hW₀ : SpecLe (W 0) R₀)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t - η • P t)
    (hP : ∀ t, SpecLe (P t) 1) :
    ∀ t : ℕ, SpecLe (W t) ((1 - η * lam) ^ t * R₀ + (1 - (1 - η * lam) ^ t) / lam)

theorem muon_vs_normFrob_rank_speedup {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℝ} {r : ℕ} (hr : 0 < r)
    (hP_frob : frobInner P P = (r : ℝ))
    (hP_norm1 : ∃ v : Fin n → ℝ, dotProduct v v = 1 ∧ dotProduct (P.mulVec v) (P.mulVec v) = 1)
    {B η ε : ℝ} (_hB : 0 < B) (hη : 0 < η) (hε0 : 0 ≤ ε) :
    let W_nf (t : ℕ) : Matrix (Fin m) (Fin n) ℝ := ((t : ℝ) * (η / frobNorm P)) • P
    frobNorm P = Real.sqrt (r : ℝ) ∧
    (∀ T : ℕ, SpecLe (W_nf T - B • P) ε → Real.sqrt (r : ℝ) * (B - ε) / η ≤ (T : ℝ))

theorem muon_spiked_tail_amplification {n : ℕ} (hn : 2 ≤ n) {ε η : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) :
    let g : Fin n → ℝ := fun i => if i.val = 0 then 1 else ε
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal g
    IsRectPolar G 1 G ∧
    (∀ i : Fin n, i.val ≠ 0 →
      (η • (1 : Matrix (Fin n) (Fin n) ℝ)) i i = η ∧
      (η • ((frobNorm G)⁻¹ • G)) i i ≤ η * ε ∧
      1 / ε ≤ (η • (1 : Matrix (Fin n) (Fin n) ℝ)) i i / (η • ((frobNorm G)⁻¹ • G)) i i)

theorem o41_muon_multistep_witness :
    let q : ℝ := (Real.sqrt 2)⁻¹
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![q, -q], ![q, q]]
    let a : Fin 2 → ℝ := ![100, 1]
    let r₀ : Fin 2 → ℝ := ![1, 1]
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i : Fin 2 => if i.val = 0 then 1 else 1 / 100)
    (∀ η : ℝ, 0 ≤ η → |1 - η * 100| ≤ 1 → (4 / 5 : ℝ) ≤ |(1 - η) ^ 10 * 1|) ∧
    (SpecLe (U * Matrix.diagonal
      (fun i => Nat.rec (r₀ i) (fun k x => x - (1 / 2 : ℝ) ^ (k + 1) * realSign x) 10) * Uᵀ)
      (1 / 1024 : ℝ)) ∧
    (∀ t : ℕ, max (1 / 3 : ℝ) (1 - 1 / 3) = 2 / 3 ∧
      (if Even (t + 2) then (1 / 3 : ℝ) else -(1 - 1 / 3)) =
      (if Even t then (1 / 3 : ℝ) else -(1 - 1 / 3))) ∧
    (∀ T : ℕ, SpecLe (((T : ℝ) * ((1 / 4 : ℝ) / frobNorm (1 : Matrix (Fin 4) (Fin 4) ℝ))) •
        (1 : Matrix (Fin 4) (Fin 4) ℝ) - (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) (1 / 4) →
      (6 : ℝ) ≤ (T : ℝ)) ∧
    ((100 : ℝ) ≤ ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 /
      ((1 : ℝ) • ((frobNorm G)⁻¹ • G)) 1 1)

```

### `O42` — O42 (`O-3` | `O01 × O05 × E08 × O38`): — Coupled Stateful `(x_t, m_t, v_t)` Adam Global Linear Convergence, — Bias-Corrected Kingma–Ba Lyapunov, Warmup Boost & Cold-Start Instabili
*File*: `TheoryLab/NNSubRiemannian/O42NonCommutingAdamGlobal.lean` (1580 lines | 12 theorems, 8 lemmas, 9 defs)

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

### `O43` — O43 (`O-2` | `O03 × O39 × C01`): — General-Angle & Arbitrary-`d` Rotating-Eigenspace EoS Phase Diagrams — and Exact Multi-Step Coupled Bilinear EoS Self-Stabilization
*File*: `TheoryLab/NNSubRiemannian/O43RotatingAndBilinearEoS.lean` (1683 lines | 13 theorems, 2 lemmas, 11 defs)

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

### `O44` — O44 (`O-1` | `O07 × E08 × O41`): — Momentum-`Muon` Non-Convex Stationarity, Non-Aligned `[A, R₀] ≠ 0` Global Convergence — & Exact `2×2` Polar Stall-Cone / Symmetry-Breaking Phase 
*File*: `TheoryLab/NNSubRiemannian/O44NonAlignedAndMomentumMuon.lean` (1226 lines | 9 theorems, 14 lemmas, 12 defs)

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

### `O45` — O45 (`O-1` | `O02 × O07 × O15 × O41 × E07`): — Asymmetric Preconditioned Polar Operators, Noise-Whitening Uniqueness, — Anisotropic Shaped Weight Decay & One-Sided Fiber Balance Br
*File*: `TheoryLab/NNSubRiemannian/O45AsymmetricPolarAndShapedWD.lean` (2044 lines | 21 theorems, 6 lemmas, 3 defs)

```lean
theorem asymmetric_polar_universal_descent {m n : ℕ}
    (M P : Matrix (Fin m) (Fin n) ℝ) (Q S : Matrix (Fin n) (Fin n) ℝ)
    (d_a d_b : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hda : ∀ i, 0 < d_a i) (hdb : ∀ i, 0 < d_b i)
    (hpol : IsRectPolar (M * orthDiag Q d_a) P S) :
    let H_b := orthDiag Q d_b
    frobInner M (P * H_b) = ∑ i : Fin n, (d_b i / d_a i) * (Qᵀ * S * Q) i i ∧
    (∀ c_lo : ℝ, (∀ i, c_lo ≤ d_b i / d_a i) → c_lo * Matrix.trace S ≤ frobInner M (P * H_b)) ∧
    (∀ c_hi : ℝ, (∀ i, d_b i / d_a i ≤ c_hi) → frobInner M (P * H_b) ≤ c_hi * Matrix.trace S) ∧
    0 ≤ frobInner M (P * H_b) ∧
    (M ≠ 0 → 0 < frobInner M (P * H_b))

theorem symmetric_polar_monotone_1x2 {r x₁ y₁ x₂ y₂ : ℝ} (_hr : 0 < r)
    (h1 : (r * x₁) ^ 2 + y₁ ^ 2 > 0) (h2 : (r * x₂) ^ 2 + y₂ ^ 2 > 0) :
    let d1 := asymPolar2 r r x₁ y₁
    let d2 := asymPolar2 r r x₂ y₂
    0 ≤ (x₂ - x₁) * (d2.1 - d1.1) + (y₂ - y₁) * (d2.2 - d1.2)

theorem asymmetric_polar_symm_jac_det {r_a r_b x y : ℝ}
    (hra : 0 < r_a) (_hrb : 0 < r_b) (hρsq : 0 < (r_a * x) ^ 2 + y ^ 2) :
    let u := r_a * x
    let ρ := Real.sqrt (u ^ 2 + y ^ 2)
    let j11 := r_a * r_b * y ^ 2 / ρ ^ 3
    let j12 := -(r_b * u * y) / ρ ^ 3
    let j21 := -(r_a * u * y) / ρ ^ 3
    let j22 := u ^ 2 / ρ ^ 3
    HasDerivAt (fun t => (asymPolar2 r_a r_b t y).1) j11 x ∧
    HasDerivAt (fun t => (asymPolar2 r_a r_b x t).1) j12 y ∧
    HasDerivAt (fun t => (asymPolar2 r_a r_b t y).2) j21 x ∧
    HasDerivAt (fun t => (asymPolar2 r_a r_b x t).2) j22 y ∧
    j11 * j22 - ((j12 + j21) / 2) ^ 2 = -((r_a - r_b) ^ 2 / 4) * (u ^ 2 * y ^ 2 / ρ ^ 6) ∧
    (j11 * j22 - ((j12 + j21) / 2) ^ 2 < 0 ↔ r_a ≠ r_b ∧ x ≠ 0 ∧ y ≠ 0)

theorem asymmetric_polar_equilibration_and_three_line_intersection
    {κ a b x y ρ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≠ 1) (hx : x ≠ 0) (hy : y ≠ 0) (hρ : 0 < ρ) :
    let xdot := -(κ ^ (1 - a - b) * x) / ρ
    let ydot := -y / ρ
    xdot / x - ydot / y = (1 - κ ^ (1 - (a + b))) / ρ ∧
    (xdot / x - ydot / y = 0 ↔ a + b = 1) ∧
    ((a = 1 / 2 ∧ a = b ∧ a + b = 1) ↔ (a = 1 / 2 ∧ b = 1 / 2))

theorem right_precond_noise_whitening_unique {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) {τ a : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc : ∀ i, 0 < c i) (hτ : 0 < τ) :
    let C := orthDiag Q c
    let H_a := orthDiag Q (fun i => c i ^ (-a))
    H_a * (τ • C) * H_a = τ • orthDiag Q (fun i => c i ^ (1 - 2 * a)) ∧
    (a = 1 / 2 → H_a * (τ • C) * H_a = τ • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    ((∃ i j : Fin n, c i ≠ c j) →
      (H_a * (τ • C) * H_a = τ • (1 : Matrix (Fin n) (Fin n) ℝ) ↔ a = 1 / 2))

theorem anisotropic_shaped_wd_inverse_ball {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W O : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {η lam s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hr : ∀ i, 0 < r i) (hη : 0 < η) (hlam : 0 < lam) (hs : 0 ≤ s)
    (hO : ∀ t, SpecLe (O t) 1)
    (hstep : ∀ t, W (t + 1) =
      W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)) - (η * s) • (O t * orthDiag Q r)) :
    let R := orthDiag Q r
    let q : Fin n → (Fin n → ℝ) := fun i j => Q j i
    (∀ i : Fin n, η * lam * r i ^ 2 ≤ 1 → ∀ t : ℕ,
      vecNorm2 ((W t).mulVec (q i)) ≤
        (1 - η * lam * r i ^ 2) ^ t * vecNorm2 ((W 0).mulVec (q i)) +
        (s / (lam * r i)) * (1 - (1 - η * lam * r i ^ 2) ^ t)) ∧
    (∀ i : Fin n, η * lam * r i ^ 2 ≤ 1 →
      vecNorm2 ((W 0 * R).mulVec (q i)) ≤ s / lam →
      ∀ t : ℕ, vecNorm2 ((W t * R).mulVec (q i)) ≤ s / lam) ∧
    ((∀ i : Fin n, η * lam * r i ^ 2 ≤ 1) →
      (∀ i : Fin n, vecNorm2 ((W 0 * R).mulVec (q i)) ≤ s / lam) →
      ∀ t : ℕ, frobInner (W t * R) (W t * R) ≤ (n : ℝ) * (s / lam) ^ 2)

theorem anisotropic_shaped_wd_divergence {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {η lam : ℝ} (hQ2 : Qᵀ * Q = 1)
    (hstep : ∀ t, W (t + 1) = W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)))
    (i : Fin n) (hdiv : 2 < η * lam * r i ^ 2) :
    let q : Fin n → ℝ := fun j => Q j i
    1 < |1 - η * lam * r i ^ 2| ∧
    ∀ t : ℕ,
      (W t).mulVec q = (1 - η * lam * r i ^ 2) ^ t • ((W 0).mulVec q) ∧
      vecNorm2 ((W t).mulVec q) = |1 - η * lam * r i ^ 2| ^ t * vecNorm2 ((W 0).mulVec q)

theorem anisotropic_shaped_wd_tendsto_atTop {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {η lam : ℝ} (hQ2 : Qᵀ * Q = 1)
    (hstep : ∀ t, W (t + 1) = W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)))
    (i : Fin n) (hdiv : 2 < η * lam * r i ^ 2)
    (hinit : (W 0).mulVec (fun j => Q j i) ≠ 0) :
    Filter.Tendsto (fun t : ℕ => vecNorm2 ((W t).mulVec (fun j => Q j i)))
      Filter.atTop Filter.atTop

theorem shaped_wd_operator_norm_exceeds_one_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
    let O₀ : Matrix (Fin 1) (Fin 2) ℝ := !![0, -1]
    let O₁ : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 0]
    let X₀ : Matrix (Fin 1) (Fin 2) ℝ := 0
    let X₁ := X₀ * (1 - A) - O₀ * A
    let X₂ := X₁ * (1 - A) - O₁ * A
    SpecLe O₀ 1 ∧ SpecLe O₁ 1 ∧
    X₂ = !![1, (1 / 4 : ℝ)] ∧
    frobInner X₂ X₂ = 17 / 16 ∧ (1 : ℝ) < frobInner X₂ X₂

theorem shaped_wd_stationary_variance_cancellation {η lam r s v : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hr : 0 < r) (hstab : η * lam * r ^ 2 < 2) :
    (η ^ 2 * s ^ 2 * r ^ 2 * v) / (1 - (1 - η * lam * r ^ 2) ^ 2) =
      (η * s ^ 2 * v) / (lam * (2 - η * lam * r ^ 2))

theorem asymmetric_polar_weighted_monotonicity {m n : ℕ}
    (M₁ M₂ P₁ P₂ : Matrix (Fin m) (Fin n) ℝ) (Q S₁ S₂ : Matrix (Fin n) (Fin n) ℝ)
    (d_a d_b : Fin n → ℝ)
    (hQ2 : Qᵀ * Q = 1) (hdb : ∀ i, 0 < d_b i)
    (hpol₁ : IsRectPolar (M₁ * orthDiag Q d_a) P₁ S₁)
    (hpol₂ : IsRectPolar (M₂ * orthDiag Q d_a) P₂ S₂) :
    let R := orthDiag Q d_b
    let Tinv := orthDiag Q (fun i => d_a i / d_b i)
    0 ≤ frobInner (M₁ - M₂) ((P₁ * R - P₂ * R) * Tinv)

theorem asymmetric_polar_frob_monotone_iff {m n : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin n) (Fin n) ℝ) (d_a d_b : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hda : ∀ i, 0 < d_a i) (hdb : ∀ i, 0 < d_b i) :
    let H := orthDiag Q d_a
    let R := orthDiag Q d_b
    ((∃ α : ℝ, 0 < α ∧ ∀ i, d_b i / d_a i = α) →
      ∀ (M₁ M₂ P₁ P₂ : Matrix (Fin m) (Fin n) ℝ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ),
        IsRectPolar (M₁ * H) P₁ S₁ → IsRectPolar (M₂ * H) P₂ S₂ →
        0 ≤ frobInner (M₁ - M₂) (P₁ * R - P₂ * R)) ∧
    ((∃ i₀ j₀ : Fin n, d_b i₀ / d_a i₀ ≠ d_b j₀ / d_a j₀) →
      ∃ (M₁ M₂ P₁ P₂ : Matrix (Fin m) (Fin n) ℝ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ),
        IsRectPolar (M₁ * H) P₁ S₁ ∧ IsRectPolar (M₂ * H) P₂ S₂ ∧
        frobInner (M₁ - M₂) (P₁ * R - P₂ * R) < 0)

theorem asymmetric_polar_kantorovich_alignment {m n : ℕ}
    (M P P_R : Matrix (Fin m) (Fin n) ℝ) (Q S S_R : Matrix (Fin n) (Fin n) ℝ)
    (d_a d_b : Fin n → ℝ) {ℓ u : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hda : ∀ i, 0 < d_a i) (hdb : ∀ i, 0 < d_b i)
    (hℓ : 0 < ℓ) (hbound : ∀ i, ℓ ≤ d_b i / d_a i ∧ d_b i / d_a i ≤ u)
    (hpol : IsRectPolar (M * orthDiag Q d_a) P S)
    (hpolR : IsRectPolar (M * orthDiag Q d_b) P_R S_R) :
    let R := orthDiag Q d_b
    (2 * Real.sqrt (ℓ * u) / (ℓ + u)) * Matrix.trace S_R ≤ frobInner M (P * R) ∧
    frobInner M (P * R) ≤ Matrix.trace S_R

theorem deterministic_asymmetric_polar_conjugacy {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (E P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {η a b : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hpol : ∀ t, IsRectPolar (E t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t, E (t + 1) = E t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let Y : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => E t * orthDiag Q (fun i => c i ^ b)
    (∀ t, Y (t + 1) = Y t - η • P t) ∧
    (∀ t, IsRectPolar (Y t * orthDiag Q (fun i => c i ^ (1 - a - b))) (P t) (S t))

theorem ordinary_muon_breaks_general_balance_2x2 {η : ℝ} :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, (1 : ℝ)]
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let W₁' := S + η • U
    let W₂' := S + η • U
    imbalance S S = 0 ∧
    IsPolarDecomp (horizStep1 S U) U (Matrix.diagonal ![1, (2 : ℝ)]) ∧
    IsPolarDecomp (horizStep2 S U) U S ∧
    imbalance W₁' W₂' = !![0, -(2 * η); -(2 * η), 0] ∧
    (η ≠ 0 → imbalance W₁' W₂' ≠ 0)

theorem one_sided_right_precond_breaks_balance_2x2 {r₁ r₂ η : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![r₁, r₂]
    let W₁' := W₁ + η • (U * R)
    let W₂' := W₂ + η • (U * R)
    IsPolarDecomp (horizStep1 W₂ U * R) U R ∧
    IsPolarDecomp (horizStep2 W₁ U * R) U R ∧
    imbalance W₁ W₂ = 0 ∧
    imbalance W₁' W₂' = Matrix.diagonal ![-(r₁ ^ 2 - r₂ ^ 2) * η ^ 2, (r₁ ^ 2 - r₂ ^ 2) * η ^ 2] ∧
    (r₁ ≠ r₂ → η ≠ 0 → imbalance W₁' W₂' ≠ 0)

theorem asymmetric_polar_kantorovich_sharp_witness {m n : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin n) (Fin n) ℝ) (d_a d_b : Fin n → ℝ)
    {i_lo i_hi : Fin n} (hne : i_lo ≠ i_hi)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hda : ∀ i, 0 < d_a i) (hdb : ∀ i, 0 < d_b i) :
    let H := orthDiag Q d_a
    let Hinv := orthDiag Q (fun i => (d_a i)⁻¹)
    let R := orthDiag Q d_b
    let ℓ := d_b i_lo / d_a i_lo
    let u := d_b i_hi / d_a i_hi
    let c_lo := Real.sqrt (u / (ℓ + u))
    let c_hi := Real.sqrt (ℓ / (ℓ + u))
    let z : Fin n → ℝ := fun k => c_lo * Q k i_lo + c_hi * Q k i_hi
    let w : Fin m → ℝ := fun i => if i = ⟨0, hm⟩ then 1 else 0
    let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j => w i * z j) * Hinv
    let P : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j => w i * z j)
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => z i * z j)
    let Tz : Fin n → ℝ := fun k => (c_lo * ℓ) * Q k i_lo + (c_hi * u) * Q k i_hi
    let ρ := Real.sqrt (ℓ * u)
    let P_R : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j => w i * (Tz j / ρ))
    let S_R : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => Tz i * Tz j / ρ)
    IsRectPolar (M * H) P S ∧
    IsRectPolar (M * R) P_R S_R ∧
    Matrix.trace S_R = ρ ∧
    frobInner M (P * R) = (2 * Real.sqrt (ℓ * u) / (ℓ + u)) * Matrix.trace S_R

theorem shaped_wd_frob_ball_not_invariant_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 1 / 4]
    let As : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 1 / 2]
    let X₀ : Matrix (Fin 1) (Fin 2) ℝ := !![0, Real.sqrt 2]
    let O₀ : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 0]
    let X₁ := X₀ * (1 - A) - O₀ * As
    As * As = A ∧
    SpecLe O₀ 1 ∧
    frobInner X₀ X₀ = 2 ∧
    frobInner X₁ X₁ = 17 / 8 ∧
    (2 : ℝ) < frobInner X₁ X₁

theorem shaped_wd_martingale_variance_recursion {η lam r s v : ℝ} (E : ℕ → ℝ)
    (hη : 0 < η) (hlam : 0 < lam) (hr : 0 < r)
    (hd2 : η * lam * r ^ 2 < 2)
    (hstep : ∀ t, E (t + 1) = (1 - η * lam * r ^ 2) ^ 2 * E t + (η * s * r) ^ 2 * v) :
    let d := η * lam * r ^ 2
    let E_star := η * s ^ 2 * v / (lam * (2 - d))
    (∀ t, E t - E_star = ((1 - d) ^ 2) ^ t * (E 0 - E_star)) ∧
    Filter.Tendsto E Filter.atTop (nhds E_star)

theorem two_sided_right_precond_balance_necessary_iff {n : ℕ}
    (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ) :
    (∀ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 → Uᵀ * U = 1 →
      U * (R₁ * R₁) * Uᵀ = R₂ * R₂) ↔
    ∃ c : ℝ, R₁ * R₁ = c • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      R₂ * R₂ = c • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem o45_asymmetric_polar_and_shaped_wd_witness :
    let d1 := asymPolar2 (1 / 16) (1 / 2) 64 3
    let d2 := asymPolar2 (1 / 16) (1 / 2) 96 8
    d1 = (2 / 5, 3 / 5) ∧
    d2 = (3 / 10, 4 / 5) ∧
    (96 - 64 : ℝ) * (d2.1 - d1.1) + (8 - 3 : ℝ) * (d2.2 - d1.2) = -11 / 5 ∧
    (96 - 64 : ℝ) * (d2.1 - d1.1) + (8 - 3 : ℝ) * (d2.2 - d1.2) < 0 ∧
    imbalance ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 10 : ℝ) • (!![0, 1; -1, 0] * Matrix.diagonal ![(2 : ℝ), 1]))
              ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 10 : ℝ) • (!![0, 1; -1, 0] * Matrix.diagonal ![(2 : ℝ), 1])) =
      Matrix.diagonal ![(-3 / 100 : ℝ), 3 / 100] ∧
    (1 : ℝ) < |(1 : ℝ) - 3|

```

### `O46` — O46 (`O-5` | `O40 × O42 × E04`): — Exact `AdamW` Implicit Regularizer, Global Nonlinear Stateful `(w_t, m_t, v_t)` Convergence — & Rotational Symmetry Breaking on Real `ε_n > 0` `R
*File*: `TheoryLab/NNSubRiemannian/O46AdamWRmsNormEpsNonlinear.lean` (2455 lines | 16 theorems, 26 lemmas, 17 defs)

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

theorem o46_adamw_rmsnorm_eps_witness :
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

### `O46` — O46 (`O46-R` | `O41 × O44 × O45 × E07` | Motivated by `P01`): — Wide Asymmetric Polar Descent: Nonconvex Coercive Even Lyapunov Potential, Asymptotic Sign Reversal, — Sharp Top-`m`
*File*: `TheoryLab/NNSubRiemannian/O46WideAsymmetricPolarTwoCycle.lean` (1695 lines | 7 theorems, 0 lemmas, 0 defs)

```lean
theorem wide_polar_lyapunov_descent_and_sign_reversal {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam k : Fin n → ℝ)
    (Z P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {η s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s)
    (hpol : ∀ t, IsRectPolar (Z t * orthDiag Q (fun i => Real.sqrt (k i))) (P t) (S t))
    (hstep : ∀ t, Z (t + 1) =
      Z t * (1 - orthDiag Q lam) - (η * s) • (P t * orthDiag Q (fun i => Real.sqrt (k i)))) :
    let Λs := orthDiag Q (fun i => Real.sqrt (lam i))
    let V : ℕ → ℝ := fun t =>
      frobInner (Z t) (Z t) - (1 / 2) * frobInner (Z t * Λs) (Z t * Λs) -
      (η * s) * Matrix.trace (S t)
    (∀ t : ℕ, V (t + 1) - V t ≤
      -(1 / 2) * frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs)) ∧
    (∀ t : ℕ, -((η * s) ^ 2 / 2) * ∑ i : Fin n, (k i / (2 - lam i)) ≤ V t) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs) ≤
        2 * (V 0 + ((η * s) ^ 2 / 2) * ∑ i : Fin n, (k i / (2 - lam i)))) ∧
    Filter.Tendsto (fun t : ℕ => frobInner (Z t + Z (t + 1)) (Z t + Z (t + 1)))
      Filter.atTop (nhds 0)

theorem wide_polar_two_cycle_classification_and_top_m_minimum {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam k : Fin n → ℝ)
    {η s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s) :
    let Λ := orthDiag Q lam
    let Λs := orthDiag Q (fun i => Real.sqrt (lam i))
    let Ks := orthDiag Q (fun i => Real.sqrt (k i))
    let B := orthDiag Q (fun i => 2 - lam i)
    let Binv := orthDiag Q (fun i => (2 - lam i)⁻¹)
    (∀ (Z P : Matrix (Fin m) (Fin n) ℝ),
      Z * (1 - Λ) - (η * s) • (P * Ks) = -Z ↔ Z * B = (η * s) • (P * Ks)) ∧
    (∀ (S : Finset (Fin n)) (P_S : Matrix (Fin m) (Fin n) ℝ),
      SpecLe P_S 1 →
      P_Sᵀ * P_S = orthDiag Q (fun i => if i ∈ S then (1 : ℝ) else 0) →
      let Z_S := (η * s) • (P_S * Ks * Binv)
      let S_mat := (η * s) • orthDiag Q (fun i => if i ∈ S then k i / (2 - lam i) else 0)
      IsRectPolar (Z_S * Ks) P_S S_mat ∧
      Z_S * (1 - Λ) - (η * s) • (P_S * Ks) = -Z_S ∧
      frobInner Z_S Z_S - (1 / 2) * frobInner (Z_S * Λs) (Z_S * Λs) - (η * s) * Matrix.trace S_mat =
        -((η * s) ^ 2 / 2) * ∑ i ∈ S, (k i / (2 - lam i)))

theorem wide_polar_1xn_saddle_and_local_contraction {n : ℕ} (hn : 0 < n)
    (lam k : Fin n → ℝ)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1) (hk : ∀ i, 0 < k i)
    (htop : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → k i / (2 - lam i) < k ⟨0, hn⟩ / (2 - lam ⟨0, hn⟩)) :
    let b : Fin n → ℝ := fun i => 2 - lam i
    let μ : Fin n → ℝ := fun i => k i / b i
    (∀ j : Fin n, j ≠ ⟨0, hn⟩ → 1 < 1 + b ⟨0, hn⟩ * (μ ⟨0, hn⟩ / μ j - 1)) ∧
    (∀ i : Fin n, i ≠ ⟨0, hn⟩ → |1 + b i * (μ i / μ ⟨0, hn⟩ - 1)| < 1)

theorem wide_polar_1xn_global_top_mode_convergence {n : ℕ} (hn : 0 < n)
    (lam k : Fin n → ℝ) (Y : ℕ → (Fin n → ℝ)) {η s : ℝ}
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s)
    (htop : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → k i / (2 - lam i) < k ⟨0, hn⟩ / (2 - lam ⟨0, hn⟩))
    (hY0_ne : ∀ t : ℕ, Y t ⟨0, hn⟩ ≠ 0)
    (hstep : ∀ t i, Y (t + 1) i =
      (1 - lam i) * Y t i - (η * s) * (k i * Y t i / vecNorm2 (fun j => k j * Y t j))) :
    let b : Fin n → ℝ := fun i => 2 - lam i
    let μ : Fin n → ℝ := fun i => k i / b i
    let α : ℕ → ℝ := fun t => (η * s) / vecNorm2 (fun j => k j * Y t j)
    Filter.Tendsto α Filter.atTop (nhds (1 / μ ⟨0, hn⟩)) ∧
    (∀ i : Fin n, i ≠ ⟨0, hn⟩ → Filter.Tendsto (fun t => Y t i) Filter.atTop (nhds 0)) ∧
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Filter.Tendsto (fun t => (-1 : ℝ) ^ t * Y t ⟨0, hn⟩) Filter.atTop
        (nhds (σ * (η * s / b ⟨0, hn⟩))))

theorem wide_polar_lyapunov_nonconvex_1d {b k c : ℝ} (hb : 0 < b) (hk : 0 < k) (hc : 0 < c) :
    let V : ℝ → ℝ := fun z => (b / 2) * z ^ 2 - c * Real.sqrt k * |z|
    let z := c * Real.sqrt k / (2 * b)
    V z = V (-z) ∧
    (1 / 2 : ℝ) * V z + (1 / 2 : ℝ) * V (-z) < V ((1 / 2 : ℝ) * z + (1 / 2 : ℝ) * (-z))

theorem wide_polar_sharp_top_m_floor_and_classification {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam k : Fin n → ℝ)
    (Z P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {η s : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1) (hk : ∀ i, 0 < k i)
    (hη : 0 < η) (hs : 0 < s)
    (hpol : IsRectPolar (Z * orthDiag Q (fun i => Real.sqrt (k i))) P S) :
    let Λ := orthDiag Q lam
    let Λs := orthDiag Q (fun i => Real.sqrt (lam i))
    let Ks := orthDiag Q (fun i => Real.sqrt (k i))
    let μ : Fin n → ℝ := fun i => k i / (2 - lam i)
    let M := orthDiag Q μ
    let V := frobInner Z Z - (1 / 2) * frobInner (Z * Λs) (Z * Λs) - (η * s) * Matrix.trace S
    (∀ (T : Finset (Fin n)) (τ : ℝ), T.card = m → 0 ≤ τ →
      (∀ i ∈ T, τ ≤ μ i) → (∀ i ∉ T, μ i ≤ τ) →
      -((η * s) ^ 2 / 2) * ∑ i ∈ T, μ i ≤ V) ∧
    (Z * (1 - Λ) - (η * s) • (P * Ks) = -Z →
      S = (η * s) • (Pᵀ * P * M) ∧ (Pᵀ * P) * M = M * (Pᵀ * P))

theorem wide_polar_1xn_zero_hit_counterexample :
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let k : Fin 2 → ℝ := ![2, 1]
    let Y₀ : Fin 2 → ℝ := ![Real.sqrt 15 / 2, 1]
    let step : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y i =>
      (1 - lam i) * y i - (k i * y i / vecNorm2 (fun j => k j * y j))
    let Y : ℕ → Fin 2 → ℝ := Nat.rec Y₀ (fun _ prev => step prev)
    Y 0 0 ≠ 0 ∧
    vecNorm2 (fun j => k j * Y 0 j) = 4 ∧
    Y 1 0 = 0 ∧
    Y 1 1 = 1 / 4 ∧
    (∀ t ≥ 1, Y t 0 = 0)

```

### `O46` — O46-R Final Closure (`O46WidePolarMatrixAe.lean` | Reuses Immutable ID `O46`): — Unconditional General `m × n` Lebesgue-a.e. Principal-Subspace Convergence — for Wide Asymmetric Po
*File*: `TheoryLab/NNSubRiemannian/O46WidePolarMatrixAe.lean` (1473 lines | 1 theorems, 19 lemmas, 11 defs)

```lean
theorem quasiMeasurePreserving_polarStepMat {m n : ℕ} (hmn : m ≤ n)
    (lam k : Fin n → ℝ) (c : ℝ) (hlam1 : ∀ j, lam j < 1) :
    Measure.QuasiMeasurePreserving (polarStepMat (m

```

### `O46` — O46-R Final Closure (`O46WidePolarMatrixAeConv.lean` | Reuses Immutable ID `O46`): — Non-Principal Saddle Exclusion (`O(m)` Quotient + Cone-Tonelli + Finite Cayley Cover) — and Unc
*File*: `TheoryLab/NNSubRiemannian/O46WidePolarMatrixAeConv.lean` (3121 lines | 2 theorems, 1 lemmas, 1 defs)

```lean
theorem nonprincipal_saddle_set_volume_zero {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (lam k : Fin n → ℝ) {c : ℝ}
    (hlam0 : ∀ j, 0 < lam j) (hlam1 : ∀ j, lam j < 1)
    (hk : ∀ j, 0 < k j) (hc : 0 < c)
    (hμ : StrictAnti (fun j => k j / (2 - lam j)))
    (S : Finset (Fin n)) (hScard : S.card = m) (hSne : S ≠ topSet m n) :
    let G := polarStepMat (m := m) (n := n) lam k c
    let μ : Fin n → ℝ := fun j => k j / (2 - lam j)
    ∃ W : Set (Mat m n),
      IsOpen W ∧
      (∀ P : Mat m n, O46WidePolarMatrixAe.toMat P * (O46WidePolarMatrixAe.toMat P)ᵀ = 1 →
        (O46WidePolarMatrixAe.toMat P)ᵀ * O46WidePolarMatrixAe.toMat P = Matrix.diagonal (fun j => if j ∈ S then (1 : ℝ) else 0) →
        (fun i j => c * P i j * μ j) ∈ W) ∧
      (volume : Measure (Mat m n)) (⋂ t : ℕ, G^[t] ⁻¹' W) = 0

theorem wide_polar_matrix_ae_principal_convergence {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (lam k : Fin n → ℝ) {η s : ℝ}
    (hlam0 : ∀ j, 0 < lam j) (hlam1 : ∀ j, lam j < 1)
    (hk : ∀ j, 0 < k j) (hη : 0 < η) (hs : 0 < s)
    (hμ : StrictAnti (fun j => k j / (2 - lam j))) :
    let c : ℝ := η * s
    let μ : Fin n → ℝ := fun j => k j / (2 - lam j)
    let G := polarStepMat (m := m) (n := n) lam k c
    let T := topSet m n
    ∀ᵐ Y₀ : Mat m n ∂(volume : Measure (Mat m n)),
      let U : ℕ → Mat m n := fun t => G^[t] (fun i j => Y₀ i j * k j)
      let Y : ℕ → Mat m n := fun t i j => U t i j / k j
      let P : ℕ → Mat m n := fun t => polarMat (U t)
      let Z : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t =>
        Matrix.of fun i j => U t i j / Real.sqrt (k j)
      let Λs : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j => Real.sqrt (lam j))
      let V : ℕ → ℝ := fun t =>
        frobInner (Z t) (Z t) - (1 / 2) * frobInner (Z t * Λs) (Z t * Λs) -
        c * Matrix.trace ((O46WidePolarMatrixAe.toMat (U t))ᵀ * (spdSqrt (O46WidePolarMatrixAe.toMat (U t) * (O46WidePolarMatrixAe.toMat (U t))ᵀ))⁻¹ * O46WidePolarMatrixAe.toMat (U t))
      (∀ t i j, Y (t + 1) i j = (1 - lam j) * Y t i j - c * P t i j) ∧
      (∀ t : ℕ, (O46WidePolarMatrixAe.toMat (U t) * (O46WidePolarMatrixAe.toMat (U t))ᵀ).det ≠ 0) ∧
      (∀ j : Fin n, m ≤ j.val → ∀ i : Fin m, Filter.Tendsto (fun t => Y t i j) Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun t => (O46WidePolarMatrixAe.toMat (P t))ᵀ * O46WidePolarMatrixAe.toMat (P t)) Filter.atTop
        (nhds (Matrix.diagonal (fun j : Fin n => if j ∈ T then (1 : ℝ) else 0))) ∧
      Filter.Tendsto (fun t => (O46WidePolarMatrixAe.toMat (Y t))ᵀ * O46WidePolarMatrixAe.toMat (Y t)) Filter.atTop
        (nhds (Matrix.diagonal (fun j : Fin n => if j.val < m then (c / (2 - lam j)) ^ 2 else 0))) ∧
      Filter.Tendsto V Filter.atTop (nhds (-(c ^ 2 / 2) * ∑ j ∈ T, μ j))

```

### `O46` — O46-R Closure (`O46WidePolarOneByNAe.lean` | Reuses Immutable ID `O46`): — Unconditional Lebesgue-a.e. Top-Mode Convergence for `1 × n` Wide Asymmetric Polar Descent
*File*: `TheoryLab/NNSubRiemannian/O46WidePolarOneByNAe.lean` (722 lines | 3 theorems, 0 lemmas, 0 defs)

```lean
theorem quasiMeasurePreserving_polarStepU {n : ℕ} (hn : 0 < n) (lam k : Fin n → ℝ) {c : ℝ}
    (hlam1 : ∀ j, lam j < 1) (hk : ∀ j, 0 < k j) (hc : 0 < c) :
    Measure.QuasiMeasurePreserving (polarStepU lam k c) (volume : Measure (Fin n → ℝ)) volume

theorem wide_polar_1xn_ae_top_mode_convergence {n : ℕ} (hn : 0 < n)
    (lam k : Fin n → ℝ) {η s : ℝ}
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s)
    (htop : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → k i / (2 - lam i) < k ⟨0, hn⟩ / (2 - lam ⟨0, hn⟩)) :
    let step : (Fin n → ℝ) → (Fin n → ℝ) := fun y i =>
      (1 - lam i) * y i - (η * s) * (k i * y i / O45AsymmetricPolar.vecNorm2 (fun j => k j * y j))
    let b : Fin n → ℝ := fun i => 2 - lam i
    let μ : Fin n → ℝ := fun i => k i / b i
    ∀ᵐ Y₀ ∂(volume : Measure (Fin n → ℝ)),
      let Y : ℕ → (Fin n → ℝ) := fun t => step^[t] Y₀
      let α : ℕ → ℝ := fun t => (η * s) / O45AsymmetricPolar.vecNorm2 (fun j => k j * Y t j)
      (∀ t : ℕ, Y t ⟨0, hn⟩ ≠ 0) ∧
      Filter.Tendsto α Filter.atTop (nhds (1 / μ ⟨0, hn⟩)) ∧
      (∀ i : Fin n, i ≠ ⟨0, hn⟩ → Filter.Tendsto (fun t => Y t i) Filter.atTop (nhds 0)) ∧
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        Filter.Tendsto (fun t => (-1 : ℝ) ^ t * Y t ⟨0, hn⟩) Filter.atTop
          (nhds (σ * (η * s / b ⟨0, hn⟩))))

theorem wide_polar_1xn_counterexample_on_null_sphere :
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let k : Fin 2 → ℝ := ![2, 1]
    let Y₀ : Fin 2 → ℝ := ![Real.sqrt 15 / 2, 1]
    let u₀ : Fin 2 → ℝ := fun j => k j * Y₀ j
    uNorm u₀ = 4 ∧
    phi lam k 1 0 (uNorm u₀) = 0 ∧
    (volume : Measure (Fin 2 → ℝ)) {u | u ≠ 0 ∧ phi lam k 1 0 (uNorm u) = 0} = 0

```

### `O47` — O47 (`O-1` | `O02 × O05 × O15 × O41 × O44 × O45`): — Non-Aligned `(a, b)` Asymmetric Polar Dynamics, Hidden Lyapunov No-Limit-Cycle Theorem, — Pareto Frontier `(1/2, b)` vs. `(b, b
*File*: `TheoryLab/NNSubRiemannian/O47AsymmetricPolarParetoAndCycles.lean` (1309 lines | 11 theorems, 0 lemmas, 2 defs)

```lean
theorem asymPolar_metric_coord_reduction {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {a b η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hpol : IsRectPolar (R * orthDiag Q (fun i => c i ^ (1 - a))) P S) :
    let Rtilde := R * orthDiag Q (fun i => c i ^ b)
    let R' := R - η • (P * orthDiag Q (fun i => c i ^ (-b)))
    R' * orthDiag Q (fun i => c i ^ b) = Rtilde - η • P ∧
    IsRectPolar (Rtilde * orthDiag Q (fun i => c i ^ (1 - (a + b)))) P S

theorem asymPolar_sum_invariance {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R₁ R₂ P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {a₁ b₁ a₂ b₂ η : ℝ} (_hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hsum : a₁ + b₁ = a₂ + b₂)
    (hinit : R₂ 0 = R₁ 0 * orthDiag Q (fun i => c i ^ (b₁ - b₂)))
    (hpol₁ : ∀ t, IsRectPolar (R₁ t * orthDiag Q (fun i => c i ^ (1 - a₁))) (P t) (S t))
    (hstep₁ : ∀ t, R₁ (t + 1) = R₁ t - η • (P t * orthDiag Q (fun i => c i ^ (-b₁))))
    (hstep₂ : ∀ t, R₂ (t + 1) = R₂ t - η • (P t * orthDiag Q (fun i => c i ^ (-b₂)))) :
    ∀ t : ℕ,
      R₂ t = R₁ t * orthDiag Q (fun i => c i ^ (b₁ - b₂)) ∧
      R₁ t * orthDiag Q (fun i => c i ^ b₁) = R₂ t * orthDiag Q (fun i => c i ^ b₂) ∧
      IsRectPolar (R₂ t * orthDiag Q (fun i => c i ^ (1 - a₂))) (P t) (S t)

theorem asymPolar_equilibration_line_isotropic_muon {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {a b η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hline : a + b = 1)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t, R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let Rtilde := fun t => R t * orthDiag Q (fun i => c i ^ b)
    (∀ t, Rtilde (t + 1) = Rtilde t - η • P t ∧ IsRectPolar (Rtilde t) (P t) (S t))

theorem asymPolar_lyapunov_one_step {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {a b η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hpol : IsRectPolar (R * orthDiag Q (fun i => c i ^ (1 - a))) P S) :
    asymLyap Q c a b (R - η • (P * orthDiag Q (fun i => c i ^ (-b)))) -
      asymLyap Q c a b R =
    -η * Matrix.trace S +
      (η ^ 2 / 2) * frobInner P (P * orthDiag Q (fun i => c i ^ (1 - (a + b))))

theorem asymPolar_lyapunov_and_loss_hasDerivAt {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {a b t : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hderiv : ∀ i j, HasDerivAt (fun s => R s i j) ((-(P * orthDiag Q (fun k => c k ^ (-b)))) i j) t)
    (hpol : IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) P S) :
    HasDerivAt (fun s => asymLyap Q c a b (R s)) (-(Matrix.trace S)) t ∧
    HasDerivAt (fun s => trueLoss Q c (R s))
      (-(frobInner (R t * orthDiag Q c) (P * orthDiag Q (fun i => c i ^ (-b))))) t ∧
    (R t ≠ 0 → -(Matrix.trace S) < 0 ∧
      -(frobInner (R t * orthDiag Q c) (P * orthDiag Q (fun i => c i ^ (-b)))) < 0)

theorem asymPolar_continuous_no_limit_cycle {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : ℝ → Matrix (Fin m) (Fin n) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {a b t₀ T : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i) (hT : 0 < T)
    (hderiv : ∀ t i j, HasDerivAt (fun s => R s i j) ((-(P t * orthDiag Q (fun k => c k ^ (-b)))) i j) t)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hper : R (t₀ + T) = R t₀) :
    ∀ t ∈ Set.Icc t₀ (t₀ + T), R t = 0

theorem asymPolar_nonaligned_global_exp_conv {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi)
    (R P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t,
      let κ := c_hi / c_lo
      let rMin : ℝ := (min m n : ℝ)
      let α : ℝ := 1 / (rMin * κ ^ |1 - (a + b)|)
      let q : ℝ := Real.sqrt (1 - α / 4)
      let w_min : ℝ := min (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let w_max : ℝ := max (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let η := (Real.sqrt (2 * w_min * asymLyap Q c a b (R 0)) / (2 * w_max * rMin)) * q ^ t
      R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let κ := c_hi / c_lo
    let rMin : ℝ := (min m n : ℝ)
    let α : ℝ := 1 / (rMin * κ ^ |1 - (a + b)|)
    ∀ t : ℕ,
      asymLyap Q c a b (R t) ≤ (1 - α / 4) ^ t * asymLyap Q c a b (R 0) ∧
      trueLoss Q c (R t) ≤ κ ^ |a - b| * (1 - α / 4) ^ t * trueLoss Q c (R 0)

theorem asymPolar_fixed_step_absorbing_ball {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi) (hη : 0 < η)
    (R P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t, R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let p := 1 - (a + b)
    let rMin : ℝ := (min m n : ℝ)
    let w_min : ℝ := min (c_lo ^ p) (c_hi ^ p)
    let w_max : ℝ := max (c_lo ^ p) (c_hi ^ p)
    let B' : ℝ := (η ^ 2 * rMin / 2) * (rMin * w_max ^ 2 / w_min + w_max)
    let δ : ℝ := (η ^ 2 / 2) * rMin * w_max
    (∀ t, asymLyap Q c a b (R t) > B' → asymLyap Q c a b (R (t + 1)) ≤ asymLyap Q c a b (R t) - δ) ∧
    (∀ t, asymLyap Q c a b (R t) ≤ B' → asymLyap Q c a b (R (t + 1)) ≤ B') ∧
    (∃ T ≤ Nat.ceil (asymLyap Q c a b (R 0) / δ), ∀ t ≥ T, asymLyap Q c a b (R t) ≤ B')

theorem asymPolar_exact_period2_cycle {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (u : Fin m → ℝ) (i₀ : Fin n) {a b η : ℝ}
    (_hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i) (hη : 0 < η)
    (hu : dotProduct u u = 1) :
    let q : Fin n → ℝ := fun j => Q j i₀
    let E : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun r s => u r * q s
    let R : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => ((-1 : ℝ) ^ t * (η / 2) * c i₀ ^ (-b)) • E
    let P : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => ((-1 : ℝ) ^ t) • E
    let S : ℕ → Matrix (Fin n) (Fin n) ℝ := fun _ => ((η / 2) * c i₀ ^ (1 - (a + b))) • Matrix.of fun r s => q r * q s
    (∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t)) ∧
    (∀ t, R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) ∧
    (∀ t, R (t + 2) = R t ∧ R 1 ≠ R 0) ∧
    (∀ t, asymLyap Q c a b (R t) = (η ^ 2 / 8) * c i₀ ^ (1 - (a + b)) ∧
          trueLoss Q c (R t) = (η ^ 2 / 8) * c i₀ ^ (1 - 2 * b))

theorem asymPolar_pareto_frontier_and_cap {κ b η lam rMin : ℝ}
    (hκ : 1 < κ) (_hb0 : 0 ≤ b) (hb1 : b < 1 / 2)
    (hη : 0 < η) (hlam : 0 < lam) (hrMin : 1 ≤ rMin) :
    let α₁ := 1 / (4 * rMin * κ ^ (1 / 2 - b))
    let α₂ := 1 / (4 * rMin * κ ^ (1 - 2 * b))
    (η * lam * κ ^ (2 * b) < 2 ↔ b < Real.log (2 / (η * lam)) / (2 * Real.log κ)) ∧
    (η * lam * κ ^ (2 * b) ≤ 1 ↔ b ≤ Real.log (1 / (η * lam)) / (2 * Real.log κ)) ∧
    (κ ^ (1 / 2 - b) < κ ^ (1 - 2 * b) ∧ κ ^ (1 - 2 * b) = (κ ^ (1 / 2 - b)) ^ 2) ∧
    (κ ^ (4 * b - 1) = κ ^ (2 * b) / κ ^ (1 - 2 * b) ∧ κ ^ (4 * b - 1) < κ ^ (2 * b)) ∧
    (1 < κ ^ (1 / 2 - b)) ∧
    (∀ t : ℕ, (1 / 2 - b) * Real.log κ / (α₁ - α₂) < (t : ℝ) →
      κ ^ (1 / 2 - b) * (1 - α₁) ^ t < (1 - α₂) ^ t) ∧
    (2 ≤ κ ^ (1 / 2 - b) → ∀ t : ℕ,
      8 * rMin * κ ^ (1 / 2 - b) * (1 / 2 - b) * Real.log κ < (t : ℝ) →
      κ ^ (1 / 2 - b) * (1 - α₁) ^ t < (1 - α₂) ^ t)

theorem o47_asymmetric_pareto_and_cycle_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let c : Fin 2 → ℝ := ![16, 1]
    let x : Matrix (Fin 1) (Fin 2) ℝ := ![![3 / 4, 4]]
    let P : Matrix (Fin 1) (Fin 2) ℝ := ![![3 / 5, 4 / 5]]
    let x_asym : Matrix (Fin 1) (Fin 2) ℝ := x - (4 : ℝ) • (P * orthDiag Q (fun i => c i ^ (-(0 : ℝ))))
    let x_sym : Matrix (Fin 1) (Fin 2) ℝ := x - (4 : ℝ) • (P * orthDiag Q (fun i => c i ^ (-(1 / 2 : ℝ))))
    (asymLyap Q c (1 / 2) 0 x_asym - asymLyap Q c (1 / 2) 0 x = -84 / 25 ∧
      trueLoss Q c x_asym - trueLoss Q c x = 48 / 5 ∧
      trueLoss Q c x_sym - trueLoss Q c x = -12) ∧
    (let c2 : Fin 2 → ℝ := ![4, 1]
      let R0 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
      R0 * orthDiag Q c2 ≠ orthDiag Q c2 * R0 ∧
      ∀ (P0 : Matrix (Fin 2) (Fin 2) ℝ) (S0 : Matrix (Fin 2) (Fin 2) ℝ),
        IsRectPolar (R0 * orthDiag Q (fun i => c2 i ^ (1 - (1 : ℝ)))) P0 S0 →
        IsRectPolar R0 P0 S0) ∧
    ((1 / 4 : ℝ) * 1 * (16 : ℝ) ^ (2 * (1 / 8 : ℝ)) = 1 / 2 ∧
      (16 : ℝ) ^ (1 / 2 - (1 / 8 : ℝ)) < (16 : ℝ) ^ (1 - 2 * (1 / 8 : ℝ)) ∧
      (16 : ℝ) ^ (1 - 2 * (1 / 8 : ℝ)) = 8 ∧
      (16 : ℝ) ^ (2 * (1 / 8 : ℝ)) / (16 : ℝ) ^ (4 * (1 / 8 : ℝ) - 1) = 8)

```

### `O48` — O48 (`C × O` | `C01 × C05 × E07 × O26 × O37 × O45`): — Gauge-Covariant Two-Sided Polar Balance Preservation on Multi-Layer Fibers — & General Impossibility of Independent One-Sided
*File*: `TheoryLab/NNSubRiemannian/O48GaugeCovariantFiberBalance.lean` (724 lines | 8 theorems, 1 lemmas, 5 defs)

```lean
theorem metricBalance_eq_imbalance_tilde {d_in r d_out : Type*}
    [Fintype d_in] [Fintype d_out] [Fintype r]
    (G G_inv : Matrix r r ℝ)
    (R_in_inv : Matrix d_in d_in ℝ) (R_out : Matrix d_out d_out ℝ)
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (hRin_sym : R_in_invᵀ = R_in_inv) (hRout_sym : R_outᵀ = R_out) :
    metricBalance G G_inv R_in_inv R_out W₁ W₂ =
      imbalance (covW1 G_inv R_in_inv W₁) (covW2 G R_out W₂)

theorem cov_endToEnd_and_gradient_pullback {d_in r d_out : Type*}
    [Fintype d_in] [Fintype d_out] [Fintype r] [DecidableEq d_in] [DecidableEq d_out] [DecidableEq r]
    (G G_inv : Matrix r r ℝ)
    (R_in R_in_inv : Matrix d_in d_in ℝ)
    (R_out R_out_inv : Matrix d_out d_out ℝ)
    (W₁ ΔW₁ : Matrix r d_in ℝ) (W₂ ΔW₂ : Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ)
    (hG_LR : G * G_inv = 1)
    (hRin_LR : R_in * R_in_inv = 1) (hRin_RL : R_in_inv * R_in = 1)
    (hRout_LR : R_out * R_out_inv = 1) (hRout_RL : R_out_inv * R_out = 1)
    (hRin_sym : R_inᵀ = R_in) (hRout_sym : R_outᵀ = R_out)
    (hRout_inv_sym : R_out_invᵀ = R_out_inv) :
    let Wt1 := covW1 G_inv R_in_inv W₁
    let Wt2 := covW2 G R_out W₂
    let dWt1 := covW1 G_inv R_in_inv ΔW₁
    let dWt2 := covW2 G R_out ΔW₂
    let Ut := covCostate R_in R_out_inv U
    Wt2 * Wt1 = R_out * (W₂ * W₁) * R_in_inv ∧
    frobInner U (W₂ * ΔW₁ + ΔW₂ * W₁) = frobInner Ut (Wt2 * dWt1 + dWt2 * Wt1) ∧
    horizStep1 Wt2 Ut = Gᵀ * horizStep1 W₂ U * R_in ∧
    horizStep2 Wt1 Ut = R_out_inv * horizStep2 W₁ U * G_invᵀ

theorem gauge_covariant_two_sided_polar_preserves_balance {r : Type*} [Fintype r] [DecidableEq r]
    {G G_inv R_in R_in_inv R_out R_out_inv W₁ W₂ Q₁ Q₂ U P₁ S₁ P₂ S₂ : Matrix r r ℝ}
    {r₀ η lam : ℝ} (hr₀ : 0 < r₀)
    (hG_LR : G * G_inv = 1) (hG_RL : G_inv * G = 1)
    (hRin_LR : R_in * R_in_inv = 1) (hRin_RL : R_in_inv * R_in = 1)
    (hRout_LR : R_out * R_out_inv = 1) (hRout_RL : R_out_inv * R_out = 1)
    (hRin_sym : R_inᵀ = R_in) (hRout_sym : R_outᵀ = R_out)
    (hQ₁ : Q₁ * Q₁ᵀ = 1) (hQ₁' : Q₁ᵀ * Q₁ = 1)
    (hQ₂ : Q₂ * Q₂ᵀ = 1) (hQ₂' : Q₂ᵀ * Q₂ = 1)
    (hbal₁ : covW1 G_inv R_in_inv W₁ = r₀ • Q₁)
    (hbal₂ : covW2 G R_out W₂ = r₀ • Q₂)
    (hU : IsUnit U)
    (hpol₁ : IsPolarDecomp (Gᵀ * horizStep1 W₂ U * R_in) P₁ S₁)
    (hpol₂ : IsPolarDecomp (R_out_inv * horizStep2 W₁ U * G_invᵀ) P₂ S₂) :
    let W₁' := (1 - η * lam) • W₁ + η • (G * P₁ * R_in)
    let W₂' := (1 - η * lam) • W₂ + η • (R_out_inv * P₂ * G_inv)
    metricBalance G G_inv R_in_inv R_out W₁ W₂ = 0 ∧
    metricBalance G G_inv R_in_inv R_out W₁' W₂' = 0

theorem gauge_covariant_horizFlow_preserves_metricBalance
    {d_in r d_out : Type*} [Fintype d_in] [Fintype d_out] [Fintype r]
    [DecidableEq d_in] [DecidableEq d_out] [DecidableEq r]
    (G G_inv : Matrix r r ℝ)
    (R_in R_in_inv : Matrix d_in d_in ℝ)
    (R_out R_out_inv : Matrix d_out d_out ℝ)
    (hG_LR : G * G_inv = 1) (hG_RL : G_inv * G = 1)
    (hRin_LR : R_in * R_in_inv = 1) (hRin_RL : R_in_inv * R_in = 1)
    (hRout_LR : R_out * R_out_inv = 1) (hRout_RL : R_out_inv * R_out = 1)
    (hRin_sym : R_inᵀ = R_in) (hRout_sym : R_outᵀ = R_out)
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ)
    (hW₁ : ∀ t i j, HasDerivAt (fun τ => W₁ τ i j)
      ((G * Gᵀ * horizStep1 (W₂ t) (U t) * (R_in * R_in)) i j) t)
    (hW₂ : ∀ t i j, HasDerivAt (fun τ => W₂ τ i j)
      (((R_out_inv * R_out_inv) * horizStep2 (W₁ t) (U t) * (G_invᵀ * G_inv)) i j) t)
    (t₁ t₂ : ℝ) :
    metricBalance G G_inv R_in_inv R_out (W₁ t₁) (W₂ t₁) =
      metricBalance G G_inv R_in_inv R_out (W₁ t₂) (W₂ t₂)

theorem independent_right_precond_imbalance_exact {n : Type*} [Fintype n] [DecidableEq n]
    {U R₁ R₂ : Matrix n n ℝ} {η lam : ℝ}
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hR₁ : IsSPD R₁) (hR₂ : IsSPD R₂) :
    let W₁ : Matrix n n ℝ := 1
    let W₂ : Matrix n n ℝ := 1
    let W₁' := (1 - η * lam) • W₁ + η • (U * R₁)
    let W₂' := (1 - η * lam) • W₂ + η • (U * R₂)
    IsPolarDecomp (horizStep1 W₂ U * R₁) U R₁ ∧
    IsPolarDecomp (horizStep2 W₁ U * R₂) U R₂ ∧
    imbalance W₁ W₂ = 0 ∧
    imbalance W₁' W₂' =
      (η * (1 - η * lam)) • ((U * (R₁ - R₂)) + ((R₁ - R₂) * Uᵀ)) +
        η ^ 2 • (U * (R₁ * R₁) * Uᵀ - R₂ * R₂) ∧
    (R₁ = R₂ → imbalance W₁' W₂' = η ^ 2 • (U * (R₁ * R₁) * Uᵀ - R₁ * R₁)) ∧
    (R₁ = R₂ → η ≠ 0 → (imbalance W₁' W₂' = 0 ↔ U * (R₁ * R₁) = (R₁ * R₁) * U))

theorem independent_diag_right_precond_iff_scalar {n : ℕ}
    {r₁ r₂ : Fin n → ℝ} {η lam : ℝ}
    (hr₁ : ∀ i, 0 < r₁ i) (hr₂ : ∀ i, 0 < r₂ i)
    (hη : 0 < η) (hηlam : η * lam < 1) :
    let R₁ := Matrix.diagonal r₁
    let R₂ := Matrix.diagonal r₂
    (∀ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 → Uᵀ * U = 1 →
      imbalance ((1 - η * lam) • (1 : Matrix (Fin n) (Fin n) ℝ) + η • (U * R₁))
        ((1 - η * lam) • (1 : Matrix (Fin n) (Fin n) ℝ) + η • (U * R₂)) = 0) ↔
    (r₁ = r₂ ∧ ∀ i j : Fin n, r₁ i = r₁ j)

theorem nonstationary_gauge_connection_drift {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (Wt : ℝ → Matrix m n ℝ) (Wt' : Matrix m n ℝ)
    (R R_inv : ℝ → Matrix n n ℝ) (R' : Matrix n n ℝ) (t : ℝ)
    (hWt : ∀ i k, HasDerivAt (fun τ => Wt τ i k) (Wt' i k) t)
    (hR : ∀ k j, HasDerivAt (fun τ => R τ k j) (R' k j) t)
    (hR_RL : R_inv t * R t = 1) :
    let W : ℝ → Matrix m n ℝ := fun τ => Wt τ * R τ
    let drift := W t * (R_inv t * R')
    (∀ i j, HasDerivAt (fun τ => W τ i j) ((Wt' * R t + drift) i j) t) ∧
    (∀ W_left : Matrix n m ℝ, W_left * W t = 1 → R' ≠ 0 → drift ≠ 0)

theorem o48_gauge_covariant_fiber_witness :
    (let G : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]
     let G_inv : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, -1 / 2; 0, 1]
     let R_in : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
     let R_in_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 3, 1]
     let R_out : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
     let R_out_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 2]
     let W₁ := G * R_in
     let W₂ := R_out_inv * G_inv
     let U : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
     ∃ P₁ S₁ P₂ S₂ : Matrix (Fin 2) (Fin 2) ℝ,
       IsPolarDecomp (Gᵀ * horizStep1 W₂ U * R_in) P₁ S₁ ∧
       IsPolarDecomp (R_out_inv * horizStep2 W₁ U * G_invᵀ) P₂ S₂ ∧
       metricBalance G G_inv R_in_inv R_out W₁ W₂ = 0 ∧
       metricBalance G G_inv R_in_inv R_out
         ((1 - (1 / 2 : ℝ) * (1 / 4)) • W₁ + (1 / 2 : ℝ) • (G * P₁ * R_in))
         ((1 - (1 / 2 : ℝ) * (1 / 4)) • W₂ + (1 / 2 : ℝ) • (R_out_inv * P₂ * G_inv)) = 0) ∧
    (¬ ∀ U : Matrix (Fin 2) (Fin 2) ℝ, U * Uᵀ = 1 → Uᵀ * U = 1 →
      imbalance ((1 - (1 / 2 : ℝ) * (1 / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 / 2 : ℝ) • (U * Matrix.diagonal ![2, 1]))
        ((1 - (1 / 2 : ℝ) * (1 / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 / 2 : ℝ) • (U * Matrix.diagonal ![2, 1])) = 0) ∧
    (let Wt : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
     let R : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun τ => (Real.exp τ) • 1
     HasDerivAt (fun τ => (Wt τ * R τ) 0 0) 1 0 ∧ (1 : ℝ) ≠ 0)

```

### `O49` — O49 (`O-4` | `O05 × D04 × O37`): — Non-Quadratic Critical Batch Size Under Trajectory-Dependent Sampling — (With/Without Replacement, Expected Smoothness, `PL` Phase Transitions & 
*File*: `TheoryLab/NNSubRiemannian/O49NonQuadraticCriticalBatch.lean` (1900 lines | 21 theorems, 26 lemmas, 21 defs)

```lean
theorem finset_mb_mean_and_var_with_repl {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (g : Fin n → E) :
    unifExpectWRVec (batchAvgWR (B

theorem finset_mb_mean_and_var_without_repl {n B : ℕ}
    (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (g : Fin n → E) :
    unifExpectWOVec (B

theorem wo_onestep_optimal_step_and_improvement {n B : ℕ}
    (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n) {L : ℝ} (hL : 0 < L)
    (g : Fin n → E) (hμ : 0 < ‖empMean g‖ ^ 2) :
    let gSq := ‖empMean g‖ ^ 2
    let σSq := empVar g
    let α := ((n : ℝ) - (B : ℝ)) / ((n : ℝ) - 1)
    let ηWO := (1 / L) * ((B : ℝ) / ((B : ℝ) + α * σSq / gSq))
    let ΔWO := (gSq / (2 * L)) * ((B : ℝ) / ((B : ℝ) + α * σSq / gSq))
    let ΔWR := (gSq / (2 * L)) * ((B : ℝ) / ((B : ℝ) + σSq / gSq))
    (∀ η : ℝ, batchDescent L gSq (α * σSq) η (B : ℝ) ≤ ΔWO ∧
      (batchDescent L gSq (α * σSq) η (B : ℝ) = ΔWO ↔ η = ηWO)) ∧
    ΔWR ≤ ΔWO ∧
    (2 ≤ B → 0 < σSq → ΔWR < ΔWO) ∧
    (B = n → ηWO = 1 / L ∧ ΔWO = gSq / (2 * L))

theorem individual_smooth_implies_expected_smoothness {n : ℕ} (hn : 0 < n)
    {Lmax FStar : ℝ} {Li : Fin n → ℝ} {fStarI : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hLi_nn : ∀ i : Fin n, 0 ≤ Li i) (hLi_le : ∀ i : Fin n, Li i ≤ Lmax)
    (hs : ∀ i : Fin n, IsLSmooth (Li i) (f i) (g i))
    (hlb : ∀ i : Fin n, ∀ y : E, fStarI i ≤ f i y) (x : E) :
    let F_x := (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
    let avgStar := (n : ℝ)⁻¹ * ∑ i : Fin n, fStarI i
    empVar (fun i => g i x) ≤
      2 * Lmax * (F_x - FStar) + 2 * Lmax * (FStar - avgStar) - ‖empMean (fun i => g i x)‖ ^ 2

theorem trajectory_nsr_two_sided_sandwich {n : ℕ} {L μ fStar ρ ρLo σSq σLoSq : ℝ}
    {F : E → ℝ} {gradF : E → E} {g : Fin n → E → E}
    (hs : IsLSmooth L F gradF) (hpl : IsMuPL μ fStar F gradF) (hL : 0 < L) (hμ : 0 < μ)
    (hvar_up : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖gradF x‖ ^ 2 + σSq)
    (hvar_lo : ∀ x : E, (ρLo - 1) * ‖gradF x‖ ^ 2 + σLoSq ≤ empVar (fun i => g i x))
    (hσ_nn : 0 ≤ σSq) (hσLo_nn : 0 ≤ σLoSq) (x : E) (hx : fStar < F x) :
    (ρLo - 1) + σLoSq / (2 * L * (F x - fStar)) ≤ empVar (fun i => g i x) / ‖gradF x‖ ^ 2 ∧
    empVar (fun i => g i x) / ‖gradF x‖ ^ 2 ≤ (ρ - 1) + σSq / (2 * μ * (F x - fStar))

theorem trajExpectWR_unroll_exact {n B : ℕ} (hn : 0 < n) (step : E → (Fin B → Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ x, unifExpectWR (fun idx => Δ (step x idx)) ≤ q * Δ x + d) :
    ∀ t x, trajExpectWR step Δ t x ≤ q ^ t * Δ x + d * ((1 - q ^ t) / (1 - q))
  | 0, x => by simp [trajExpectWR]
  | t + 1, x => by
    have h1q : (1 - q) ≠ 0

theorem trajExpectWR_unroll {n B : ℕ} (hn : 0 < n) (step : E → (Fin B → Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hd : 0 ≤ d)
    (hstep : ∀ x, unifExpectWR (fun idx => Δ (step x idx)) ≤ q * Δ x + d) (t : ℕ) (x : E) :
    trajExpectWR step Δ t x ≤ q ^ t * Δ x + d / (1 - q)

theorem trajExpectWO_unroll_exact {n B : ℕ} (hBn : B ≤ n) (step : E → Finset (Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ x, unifExpectWO (B

theorem trajExpectWO_unroll {n B : ℕ} (hBn : B ≤ n) (step : E → Finset (Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hd : 0 ≤ d)
    (hstep : ∀ x, unifExpectWO (B

theorem nonquad_onestep_descent_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x))) (η : ℝ) (x : E) :
    let gradF_x := empMean (fun i => g i x)
    unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR g η x idx)) ≤
      F x - η * (1 - L * η / 2) * ‖gradF_x‖ ^ 2 +
        (L * sampleCoeffWR B * η ^ 2 / 2) * empVar (fun i => g i x)

theorem nonquad_onestep_descent_wo {n B : ℕ} (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {L : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x))) (η : ℝ) (x : E) :
    let gradF_x := empMean (fun i => g i x)
    unifExpectWO (B

theorem nonquad_interp_global_linear_conv_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L μ fStar ρ : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 1 ≤ ρ)
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ fStar F (fun x => empMean (fun i => g i x)))
    (hsgc : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖empMean (fun i => g i x)‖ ^ 2)
    (t : ℕ) (x₀ : E) :
    let ηStar := 1 / (L * (1 + sampleCoeffWR B * (ρ - 1)))
    let qStar := 1 - μ * ηStar
    0 ≤ qStar ∧ qStar < 1 ∧
    trajExpectWR (B := B) (mbStepWR (B := B) g ηStar) (fun x => F x - fStar) t x₀ ≤ qStar ^ t * (F x₀ - fStar)

theorem nonquad_interp_global_linear_conv_wo {n B : ℕ}
    (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {L μ fStar ρ : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 1 ≤ ρ)
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ fStar F (fun x => empMean (fun i => g i x)))
    (hsgc : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖empMean (fun i => g i x)‖ ^ 2)
    (t : ℕ) (x₀ : E) :
    let ηStar := 1 / (L * (1 + sampleCoeffWO n B * (ρ - 1)))
    let qStar := 1 - μ * ηStar
    0 ≤ qStar ∧ qStar < 1 ∧
    trajExpectWO (B

theorem nonquad_wo_eval_dichotomy {n : ℕ} (h2 : 2 ≤ n) (ρ : ℝ) :
    (∀ B : ℕ, 1 ≤ B → B ≤ n →
      evalFactorWO n B ρ = (B : ℝ) + (((n : ℝ) - (B : ℝ)) / ((n : ℝ) - 1)) * (ρ - 1)) ∧
    (∀ B₁ B₂ : ℕ, 1 ≤ B₁ → 1 ≤ B₂ →
      evalFactorWO n B₁ ρ - evalFactorWO n B₂ ρ =
        ((B₁ : ℝ) - (B₂ : ℝ)) * (((n : ℝ) - ρ) / ((n : ℝ) - 1))) ∧
    (ρ < (n : ℝ) → ∀ B : ℕ, 2 ≤ B → B ≤ n → evalFactorWO n 1 ρ < evalFactorWO n B ρ) ∧
    (ρ = (n : ℝ) → ∀ B : ℕ, 1 ≤ B → B ≤ n → evalFactorWO n B ρ = (n : ℝ)) ∧
    ((n : ℝ) < ρ → ∀ B : ℕ, 1 ≤ B → B < n → evalFactorWO n n ρ < evalFactorWO n B ρ)

theorem nonquad_noninterp_target_phase_transition_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L μ fStar ρ σSq ε : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 1 ≤ ρ) (hσ : 0 < σSq) (hε : 0 < ε)
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ fStar F (fun x => empMean (fun i => g i x)))
    (hvar : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖empMean (fun i => g i x)‖ ^ 2 + σSq) :
    let Bcrit := σSq / (μ * ε) - (ρ - 1)
    let ηCurv := 1 / (L * (1 + sampleCoeffWR B * (ρ - 1)))
    let ηNoise := μ * ε * (B : ℝ) / (L * σSq)
    let ηAdm := min ηCurv ηNoise
    (ηCurv ≤ ηNoise ↔ Bcrit ≤ (B : ℝ)) ∧
    (σSq / ρ ≤ μ * ε → Bcrit ≤ 1 ∧ ηAdm = ηCurv) ∧
    (μ * ε < σSq / ρ → 1 < Bcrit) ∧
    ((B : ℝ) ≤ Bcrit → ηAdm = ηNoise ∧
      (B : ℝ) / (μ * ηAdm) = L * σSq / (μ ^ 2 * ε)) ∧
    (Bcrit ≤ (B : ℝ) → ηAdm = ηCurv ∧
      (B : ℝ) / (μ * ηAdm) = (L / μ) * ((B : ℝ) + (ρ - 1))) ∧
    (∀ (t : ℕ) (x₀ : E), 0 < F x₀ - fStar →
      Real.log (2 * (F x₀ - fStar) / ε) / (μ * ηAdm) ≤ (t : ℝ) →
      trajExpectWR (B := B) (mbStepWR (B := B) g ηAdm) (fun x => F x - fStar) t x₀ ≤ ε)

theorem nonquad_expected_smoothness_pl_conv_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L Lmax μ FStar : ℝ} {Li : Fin n → ℝ} {fStarI : Fin n → ℝ}
    {F : E → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (_hLmax : 0 < Lmax) (hμ : 0 < μ) (hμL : μ ≤ L) (hμLmax : μ ≤ Lmax)
    (hLi_nn : ∀ i, 0 ≤ Li i) (hLi_le : ∀ i, Li i ≤ Lmax)
    (hsI : ∀ i, IsLSmooth (Li i) (f i) (g i))
    (hlbI : ∀ i y, fStarI i ≤ f i y)
    (hF_def : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
    (hsF : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ FStar F (fun x => empMean (fun i => g i x)))
    (hσ_nn : 0 ≤ 2 * Lmax * (FStar - (n : ℝ)⁻¹ * ∑ i : Fin n, fStarI i))
    (t : ℕ) (x₀ : E) :
    let σInt := 2 * Lmax * (FStar - (n : ℝ)⁻¹ * ∑ i : Fin n, fStarI i)
    let c := sampleCoeffWR B
    let ηStar := (1 / L) * (1 / (1 + c * (Lmax / μ - 1)))
    let qStar := 1 - μ * ηStar
    0 ≤ qStar ∧ qStar < 1 ∧
    trajExpectWR (B

theorem nonconvexPLObj_strictly_nonconvex :
    deriv (deriv nonconvexPLObj) (Real.pi / 2) = -1 ∧
    deriv (deriv nonconvexPLObj) (Real.pi / 2) < 0

theorem nonconvexPLObj_smooth_and_pl :
    IsLSmooth 3 nonconvexPLObj nonconvexPLGrad ∧
    IsMuPL (1 / 27 : ℝ) 0 nonconvexPLObj nonconvexPLGrad

theorem nonconvex_pl_nsr_interp_vs_noisy :
    let gInterp : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then (1 / 2 : ℝ) * nonconvexPLGrad x else (3 / 2 : ℝ) * nonconvexPLGrad x
    let gNoisy : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then nonconvexPLGrad x - 1 else nonconvexPLGrad x + 1
    (∀ x : ℝ, empMean (fun i => gInterp i x) = nonconvexPLGrad x) ∧
    (∀ x : ℝ, empVar (fun i => gInterp i x) = (1 / 4 : ℝ) * (nonconvexPLGrad x) ^ 2) ∧
    (∀ (t : ℕ) (x₀ : ℝ),
      trajExpectWR (B

theorem interp2D_dynamic_nsr_jump_and_proxy_failure :
    let xFast : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let xSlow : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x => empMean (fun i => interp2DG i x)
    IsLSmooth 4 interp2DF gradF ∧
    IsMuPL 1 0 interp2DF gradF ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), empVar (fun i => interp2DG i x) ≤ 4 * ‖gradF x‖ ^ 2) ∧
    empVar (fun i => interp2DG i xFast) / ‖gradF xFast‖ ^ 2 = 1 / 4 ∧
    empVar (fun i => interp2DG i xSlow) / ‖gradF xSlow‖ ^ 2 = 4 ∧
    evalFactorWO 2 1 (5 / 4) < evalFactorWO 2 2 (5 / 4) ∧
    evalFactorWO 2 2 5 < evalFactorWO 2 1 5 ∧
    unifExpectWR (B

theorem o49_nonquad_critical_batch_witness :
    sampleCoeffWO 4 2 = 1 / 3 ∧
    sampleCoeffWO 4 2 < sampleCoeffWR 2 ∧
    ((1 : ℝ) / (1 * (1 / 100)) - (2 - 1) = 99) ∧
    ((1 : ℝ) / (1 * (1 / 10000)) - (2 - 1) = 9999) ∧
    (100 * ((1 : ℝ) / (1 * (1 / 100)) - (2 - 1)) < (1 : ℝ) / (1 * (1 / 10000)) - (2 - 1)) ∧
    deriv (deriv nonconvexPLObj) (Real.pi / 2) < 0

```

### `O50` — O50 (`O-4` | `O49 × D04 × O37`): — Stateful Random-Reshuffling (RR) Epochs: Exact Permutation-Prefix Variance, — Mishchenko–Khaled–Richtárik Non-Convex `μ`-PL `Õ(1/(K² n))` Converg
*File*: `TheoryLab/NNSubRiemannian/O50RandomReshufflingEpochs.lean` (1193 lines | 6 theorems, 11 lemmas, 5 defs)

```lean
theorem rr_prefix_variance_and_decomp {n k : ℕ} (h2 : 2 ≤ n) (hk : k ≤ n) (g : Fin n → E) :
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < k)
    let μ := empMean g
    permExpect (fun π : Equiv.Perm (Fin n) => ‖∑ j ∈ S, (g (π j) - μ)‖ ^ 2) =
      ((k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1)) * empVar g ∧
    permExpect (fun π : Equiv.Perm (Fin n) => ‖∑ j ∈ S, g (π j)‖ ^ 2) =
      (k : ℝ) ^ 2 * ‖μ‖ ^ 2 +
        ((k : ℝ) * ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1)) * empVar g

theorem rr_one_epoch_descent_pl {n : ℕ} (h2 : 2 ≤ n)
    {L μ fStar σSq η : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 ≤ σSq)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * L * (n : ℝ)))
    (fi : Fin n → E → ℝ) (grad : Fin n → E → E)
    (hsm : ∀ i, IsLSmooth L (fi i) (grad i))
    (hlip : ∀ i x y, ‖grad i y - grad i x‖ ≤ L * ‖y - x‖)
    (hpl : IsMuPL μ fStar (fun x => (∑ i : Fin n, fi i x) / (n : ℝ)) (avgGrad grad))
    (x0 : E) (hvar : empVar (fun i => grad i x0) ≤ σSq) :
    let f := fun x => (∑ i : Fin n, fi i x) / (n : ℝ)
    permExpect (fun π : Equiv.Perm (Fin n) => f (rrEpoch grad η π x0) - fStar) ≤
      (1 - μ * η * (n : ℝ) / 2) * (f x0 - fStar) +
        (4 / 9 : ℝ) * η ^ 3 * L ^ 2 * (n : ℝ) ^ 2 * σSq

theorem rr_multi_epoch_global_conv_pl {n : ℕ} (h2 : 2 ≤ n)
    {L μ fStar σSq η : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 ≤ σSq)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * L * (n : ℝ))) (hμ_le_L : μ ≤ L)
    (fi : Fin n → E → ℝ) (grad : Fin n → E → E)
    (hsm : ∀ i, IsLSmooth L (fi i) (grad i))
    (hlip : ∀ i x y, ‖grad i y - grad i x‖ ≤ L * ‖y - x‖)
    (hpl : IsMuPL μ fStar (fun x => (∑ i : Fin n, fi i x) / (n : ℝ)) (avgGrad grad))
    (hvar : ∀ x, empVar (fun i => grad i x) ≤ σSq)
    (K : ℕ) (x0 : E) :
    let f := fun x => (∑ i : Fin n, fi i x) / (n : ℝ)
    let r := 1 - μ * η * (n : ℝ) / 2
    let floor := (8 / 9 : ℝ) * η ^ 2 * L ^ 2 * (n : ℝ) * σSq / μ
    rrTrajExpect grad η (fun x => f x - fStar) K x0 ≤
      r ^ K * (f x0 - fStar) + (1 - r ^ K) * floor

theorem rr_tuned_rate_pl {n K : ℕ} (h2 : 2 ≤ n) (hK : 1 ≤ K)
    {L μ fStar σSq : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 ≤ σSq) (hμ_le_L : μ ≤ L)
    (fi : Fin n → E → ℝ) (grad : Fin n → E → E)
    (hsm : ∀ i, IsLSmooth L (fi i) (grad i))
    (hlip : ∀ i x y, ‖grad i y - grad i x‖ ≤ L * ‖y - x‖)
    (hpl : IsMuPL μ fStar (fun x => (∑ i : Fin n, fi i x) / (n : ℝ)) (avgGrad grad))
    (hvar : ∀ x, empVar (fun i => grad i x) ≤ σSq) (x0 : E)
    (hgap_nn : 0 ≤ (∑ i : Fin n, fi i x0) / (n : ℝ) - fStar) :
    let f := fun x => (∑ i : Fin n, fi i x) / (n : ℝ)
    let η := min (1 / (2 * L * (n : ℝ))) (2 * Real.log ((K : ℝ) ^ 2 * (n : ℝ)) / (μ * (n : ℝ) * (K : ℝ)))
    rrTrajExpect grad η (fun x => f x - fStar) K x0 ≤
      (Real.exp (-μ * (K : ℝ) / (4 * L)) + 1 / ((K : ℝ) ^ 2 * (n : ℝ))) * (f x0 - fStar) +
      (32 / 9 : ℝ) * L ^ 2 * σSq * (Real.log ((K : ℝ) ^ 2 * (n : ℝ))) ^ 2 /
        (μ ^ 3 * (K : ℝ) ^ 2 * (n : ℝ))

theorem rr_vs_wr_vs_cyclic_quadratic_witness {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    let grad : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then x - 1 else x + 1
    let loss : ℝ → ℝ := fun x => x ^ 2 / 2
    let rrVal := permExpect (fun π : Equiv.Perm (Fin 2) => loss (rrEpoch grad η π 0))
    let wrVal := (∑ s : Fin 2 → Fin 2, loss ((fun x i => x - η * grad i x)
      ((fun x i => x - η * grad i x) 0 (s 0)) (s 1))) / 4
    let xFix := -η / (2 - η)
    rrVal = η ^ 4 / 2 ∧
    wrVal = η ^ 2 * (1 - η + η ^ 2 / 2) ∧
    rrVal < wrVal ∧
    rrVal / wrVal = η ^ 2 / (2 - 2 * η + η ^ 2) ∧
    rrEpoch grad η (Equiv.refl (Fin 2)) xFix = xFix ∧
    rrVal < loss xFix

theorem nonconvex_pl_rr_epoch_witness (K : ℕ) (hK : 1 ≤ K) (x0 : ℝ) :
    let fi : Fin 2 → ℝ → ℝ := fun i x =>
      2 * nonconvexPLObj x + (if i = 0 then x else -x)
    let grad : Fin 2 → ℝ → ℝ := fun i x =>
      2 * nonconvexPLGrad x + (if i = 0 then 1 else -1)
    let f : ℝ → ℝ := fun x => (∑ i : Fin 2, fi i x) / 2
    let η := min (1 / (2 * 6 * (2 : ℝ))) (2 * Real.log ((K : ℝ) ^ 2 * 2) / ((2 / 27) * 2 * (K : ℝ)))
    (∃ x : ℝ, deriv (avgGrad grad) x < 0) ∧
    (∀ x : ℝ, empVar (fun i => grad i x) = 1) ∧
    rrTrajExpect grad η f K x0 ≤
      (Real.exp (-(2 / 27 : ℝ) * (K : ℝ) / (4 * 6)) + 1 / ((K : ℝ) ^ 2 * 2)) * f x0 +
      (32 / 9 : ℝ) * 6 ^ 2 * 1 * (Real.log ((K : ℝ) ^ 2 * 2)) ^ 2 /
        ((2 / 27 : ℝ) ^ 3 * (K : ℝ) ^ 2 * 2)

```

### `O51` — O51 (`O-1` | `O04 × O07 × E08 × O44 × O45 × O47`): — Finite-Iteration Newton–Schulz Non-Commuting Asymmetric Muon Convergence, — Universal Period-3 / Minimal Period-4 Cycle Impossi
*File*: `TheoryLab/NNSubRiemannian/O51FiniteNSAndAsymPolarCycles.lean` (1959 lines | 21 theorems, 2 lemmas, 1 defs)

```lean
theorem nsCubic_ratio_and_band {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (k : ℕ) :
    s ≤ nsCubic^[k] s ∧ nsCubic^[k] s ≤ 1

theorem nsFlat5_ratio_and_band {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (k : ℕ) :
    s ≤ nsFlat5^[k] s ∧ nsFlat5^[k] s ≤ 1

theorem nsJordan_exceeds_six_fifths : (6 : ℝ) / 5 < nsJordan (11 / 20)

theorem nsJordan_maps_half_121 {s : ℝ} (hlo : 1 / 2 ≤ s) (hhi : s ≤ 121 / 100) :
    17 / 25 ≤ nsJordan s ∧ nsJordan s ≤ 121 / 100

theorem nsJordan_ratio_and_band {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (k : ℕ) :
    (17 / 25 : ℝ) * s ≤ nsJordan^[k] s ∧ nsJordan^[k] s ≤ 121 / 100

theorem frobNormNS_cert_of_band {m n : ℕ} {a b c α β : ℝ} {k : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hband : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      α * s ≤ (nsScalar a b c)^[k] s ∧ (nsScalar a b c)^[k] s ≤ β)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    α * frobNorm G ≤ frobInner G (frobNormNS a b c k G) ∧
    frobNormSq (frobNormNS a b c k G) ≤ β ^ 2 * (min m n : ℝ) ∧
    SpecLe (frobNormNS a b c k G) β

theorem frobNormNS_jordan_cert {m n : ℕ} (k : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    (17 / 25 : ℝ) * frobNorm G ≤ frobInner G (frobNormNS (6889 / 2000) (-191 / 40) (4063 / 2000) k G) ∧
    frobNormSq (frobNormNS (6889 / 2000) (-191 / 40) (4063 / 2000) k G) ≤
      (121 / 100 : ℝ) ^ 2 * (min m n : ℝ) ∧
    SpecLe (frobNormNS (6889 / 2000) (-191 / 40) (4063 / 2000) k G) (121 / 100)

theorem frobNormNS_cubic_cert {m n : ℕ} (k : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm G ≤ frobInner G (frobNormNS (3 / 2) (-1 / 2) 0 k G) ∧
    frobNormSq (frobNormNS (3 / 2) (-1 / 2) 0 k G) ≤ (min m n : ℝ) ∧
    SpecLe (frobNormNS (3 / 2) (-1 / 2) 0 k G) 1

theorem frobNormNS_flat5_cert {m n : ℕ} (k : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm G ≤ frobInner G (frobNormNS (15 / 8) (-5 / 4) (3 / 8) k G) ∧
    frobNormSq (frobNormNS (15 / 8) (-5 / 4) (3 / 8) k G) ≤ (min m n : ℝ) ∧
    SpecLe (frobNormNS (15 / 8) (-5 / 4) (3 / 8) k G) 1

theorem finiteNS_asym_lyapunov_one_step {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R X : Matrix (Fin m) (Fin n) ℝ) {a b η : ℝ}
    (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i) :
    asymLyap Q c a b (R - η • (X * orthDiag Q (fun i => c i ^ (-b)))) - asymLyap Q c a b R =
      -η * frobInner (R * orthDiag Q (fun i => c i ^ (1 - a))) X +
      (η ^ 2 / 2) * frobInner X (X * orthDiag Q (fun i => c i ^ (1 - (a + b))))

theorem finiteNS_asym_global_exp_conv {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi α β : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi)
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hα_le_β : α ≤ β)
    (R X : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hinner : ∀ t, α * frobNorm (R t * orthDiag Q (fun i => c i ^ (1 - a))) ≤
      frobInner (R t * orthDiag Q (fun i => c i ^ (1 - a))) (X t))
    (hfn : ∀ t, frobNormSq (X t) ≤ β ^ 2 * (min m n : ℝ))
    (hstep : ∀ t,
      let κ := c_hi / c_lo
      let rMin : ℝ := (min m n : ℝ)
      let α_eff : ℝ := (α / β) ^ 2 / (rMin * κ ^ |1 - (a + b)|)
      let q : ℝ := Real.sqrt (1 - α_eff / 4)
      let w_min : ℝ := min (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let w_max : ℝ := max (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let η := (α * Real.sqrt (2 * w_min * asymLyap Q c a b (R 0)) /
        (2 * β ^ 2 * w_max * rMin)) * q ^ t
      R (t + 1) = R t - η • (X t * orthDiag Q (fun i => c i ^ (-b)))) :
    let κ := c_hi / c_lo
    let rMin : ℝ := (min m n : ℝ)
    let α_eff : ℝ := (α / β) ^ 2 / (rMin * κ ^ |1 - (a + b)|)
    ∀ t : ℕ,
      asymLyap Q c a b (R t) ≤ (1 - α_eff / 4) ^ t * asymLyap Q c a b (R 0) ∧
      trueLoss Q c (R t) ≤ κ ^ |a - b| * (1 - α_eff / 4) ^ t * trueLoss Q c (R 0)

theorem finiteNS_asym_jordan_global_exp_conv {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi)
    (R : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hstep : ∀ t,
      let κ := c_hi / c_lo
      let rMin : ℝ := (min m n : ℝ)
      let α_eff : ℝ := ((17 / 25 : ℝ) / (121 / 100)) ^ 2 / (rMin * κ ^ |1 - (a + b)|)
      let q : ℝ := Real.sqrt (1 - α_eff / 4)
      let w_min : ℝ := min (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let w_max : ℝ := max (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let η := ((17 / 25 : ℝ) * Real.sqrt (2 * w_min * asymLyap Q c a b (R 0)) /
        (2 * (121 / 100) ^ 2 * w_max * rMin)) * q ^ t
      let X := frobNormNS (6889 / 2000) (-191 / 40) (4063 / 2000) k
        (R t * orthDiag Q (fun i => c i ^ (1 - a)))
      R (t + 1) = R t - η • (X * orthDiag Q (fun i => c i ^ (-b)))) :
    let κ := c_hi / c_lo
    let rMin : ℝ := (min m n : ℝ)
    let α_eff : ℝ := ((17 / 25 : ℝ) / (121 / 100)) ^ 2 / (rMin * κ ^ |1 - (a + b)|)
    ∀ t : ℕ,
      asymLyap Q c a b (R t) ≤ (1 - α_eff / 4) ^ t * asymLyap Q c a b (R 0) ∧
      trueLoss Q c (R t) ≤ κ ^ |a - b| * (1 - α_eff / 4) ^ t * trueLoss Q c (R 0)

theorem finiteNS_fixed_step_absorbing_ball {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi α β η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi)
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hη : 0 < η)
    (R X : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hinner : ∀ t, α * frobNorm (R t * orthDiag Q (fun i => c i ^ (1 - a))) ≤
      frobInner (R t * orthDiag Q (fun i => c i ^ (1 - a))) (X t))
    (hfn : ∀ t, frobNormSq (X t) ≤ β ^ 2 * (min m n : ℝ))
    (hstep : ∀ t, R (t + 1) = R t - η • (X t * orthDiag Q (fun i => c i ^ (-b)))) :
    let rMin : ℝ := (min m n : ℝ)
    let w_min : ℝ := min (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
    let w_max : ℝ := max (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
    let B_abs : ℝ := (η ^ 2 * β ^ 2 * rMin / 2) *
      (β ^ 2 * rMin * w_max ^ 2 / (α ^ 2 * w_min) + w_max)
    (∃ T : ℕ, asymLyap Q c a b (R T) ≤ B_abs) ∧
    (∀ t : ℕ, asymLyap Q c a b (R t) ≤ B_abs → asymLyap Q c a b (R (t + 1)) ≤ B_abs)

theorem finiteNS_wd_spec_envelope {m n : ℕ}
    (W X : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {η lam s₀ β : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (_hβ : 0 ≤ β) (hW0 : SpecLe (W 0) s₀) (hX : ∀ t, SpecLe (X t) β)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t - η • X t) (t : ℕ) :
    SpecLe (W t) (β / lam + (1 - η * lam) ^ t * (s₀ - β / lam))

theorem asymPolar_no_period3_cycle {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA_sym : Aᵀ = A)
    {η : ℝ} (hη : 0 < η)
    (x u : Fin 3 → (Fin n → ℝ)) (r : Fin 3 → ℝ)
    (hr : ∀ t, 0 < r t)
    (hu_unit : ∀ t, dotProduct (u t) (u t) = 1)
    (hAx : ∀ t, A.mulVec (x t) = r t • u t)
    (hstep : ∀ t : Fin 3, x (t + 1) = x t - η • u t) : False

theorem asymPolar_no_minimal_period4_cycle {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA_sym : Aᵀ = A)
    {η : ℝ} (hη : 0 < η)
    (x u : Fin 4 → (Fin n → ℝ)) (r : Fin 4 → ℝ)
    (hr : ∀ t, 0 < r t)
    (hu_unit : ∀ t, dotProduct (u t) (u t) = 1)
    (hAx : ∀ t, A.mulVec (x t) = r t • u t)
    (hstep : ∀ t : Fin 4, x (t + 1) = x t - η • u t) :
    x 2 = x 0 ∧ x 3 = x 1 ∧ u 1 = -u 0

theorem asymPolar_metric_no_period3_or_min4 {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a b η : ℝ) (hη : 0 < η) :
    let A := orthDiag Q (fun i => c i ^ (1 - (a + b)))
    (∀ (x u : Fin 3 → (Fin n → ℝ)) (r : Fin 3 → ℝ),
      (∀ t, 0 < r t) → (∀ t, dotProduct (u t) (u t) = 1) →
      (∀ t, A.mulVec (x t) = r t • u t) →
      (∀ t, x (t + 1) = x t - η • u t) → False) ∧
    (∀ (x u : Fin 4 → (Fin n → ℝ)) (r : Fin 4 → ℝ),
      (∀ t, 0 < r t) → (∀ t, dotProduct (u t) (u t) = 1) →
      (∀ t, A.mulVec (x t) = r t • u t) →
      (∀ t, x (t + 1) = x t - η • u t) →
      x 2 = x 0 ∧ x 3 = x 1 ∧ u 1 = -u 0)

theorem asymPolar_mat2_det_pos_no_period_ge_3 {k : ℕ} [NeZero k]
    {c₀ c₁ a b η : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hη : 0 < η)
    (R : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ t, 0 < R t 0 0 * R t 1 1 - R t 0 1 * R t 1 0)
    (hstep : ∀ t : Fin k,
      let G := R t * Matrix.diagonal ![c₀ ^ (1 - (a + b)), c₁ ^ (1 - (a + b))]
      R (t + 1) = R t - η • ((rPlus G)⁻¹ • rotPart G)) :
    ∀ t : Fin k, R (t + 2) = R t

theorem asymPolar_mat2_det_pos_open_period2_trap
    {c₀ c₁ a b η : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hη : 0 < η)
    (R₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet0 : 0 < R₀ 0 0 * R₀ 1 1 - R₀ 0 1 * R₀ 1 0)
    (hsmall : rPlus (R₀ * Matrix.diagonal ![c₀ ^ (1 - (a + b)), c₁ ^ (1 - (a + b))]) <
      η * (c₀ ^ (1 - (a + b)) + c₁ ^ (1 - (a + b))) / 2) :
    let G₀ := R₀ * Matrix.diagonal ![c₀ ^ (1 - (a + b)), c₁ ^ (1 - (a + b))]
    let P₀ := (rPlus G₀)⁻¹ • rotPart G₀
    let R₁ := R₀ - η • P₀
    let G₁ := R₁ * Matrix.diagonal ![c₀ ^ (1 - (a + b)), c₁ ^ (1 - (a + b))]
    let P₁ := (rPlus G₁)⁻¹ • rotPart G₁
    P₁ = -P₀ ∧ R₁ - η • P₁ = R₀ ∧ R₁ ≠ R₀

theorem nonsym_coercive_period3_counterexample {η : ℝ} (hη : 0 < η) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![Real.sqrt 3 / 2, 1 / 2], ![-1 / 2, Real.sqrt 3 / 2]]
    let x : Fin 3 → (Fin 2 → ℝ) := ![
      ![η / Real.sqrt 3, 0],
      ![-η / (2 * Real.sqrt 3), η / 2],
      ![-η / (2 * Real.sqrt 3), -η / 2]]
    let u : Fin 3 → (Fin 2 → ℝ) := ![
      ![Real.sqrt 3 / 2, -1 / 2],
      ![0, 1],
      ![-Real.sqrt 3 / 2, -1 / 2]]
    let r : Fin 3 → ℝ := fun _ => η / Real.sqrt 3
    Aᵀ ≠ A ∧ Aᵀ * A = 1 ∧
    (∀ v : Fin 2 → ℝ, dotProduct v (A.mulVec v) = (Real.sqrt 3 / 2) * dotProduct v v) ∧
    (∀ t, 0 < r t) ∧ (∀ t, dotProduct (u t) (u t) = 1) ∧
    (∀ t, A.mulVec (x t) = r t • u t) ∧
    (∀ t : Fin 3, x (t + 1) = x t - η • u t)

theorem o51_finite_ns_and_asym_cycles_witness :
    ((6 : ℝ) / 5 < nsJordan (11 / 20)) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → (17 / 25 : ℝ) * s ≤ nsJordan^[5] s ∧ nsJordan^[5] s ≤ 121 / 100) ∧
    (let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
     let R₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![8 / 15, -2 / 15], ![8 / 15, 8 / 15]]
     let G₀ := R₀ * Matrix.diagonal ![(4 : ℝ) ^ (1 - ((1 / 2 : ℝ) + 0)), (1 : ℝ) ^ (1 - ((1 / 2 : ℝ) + 0))]
     let P₀ := (rPlus G₀)⁻¹ • rotPart G₀
     let R₁ := R₀ - (1 : ℝ) • P₀
     let G₁ := R₁ * Matrix.diagonal ![(4 : ℝ) ^ (1 - ((1 / 2 : ℝ) + 0)), (1 : ℝ) ^ (1 - ((1 / 2 : ℝ) + 0))]
     let P₁ := (rPlus G₁)⁻¹ • rotPart G₁
     R₀ * C ≠ C * R₀ ∧ R₀ᵀ ≠ R₀ ∧
     R₀ 0 0 * R₀ 1 1 - R₀ 0 1 * R₀ 1 0 = 16 / 45 ∧
     P₁ = -P₀ ∧ R₁ - (1 : ℝ) • P₁ = R₀ ∧ R₁ ≠ R₀) ∧
    (let R₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![8 / 15, -2 / 15], ![8 / 15, 8 / 15]]
     SpecLe ((1 - (1 : ℝ) * (1 / 2)) • R₀ -
       (1 : ℝ) • frobNormNS (6889 / 2000) (-191 / 40) (4063 / 2000) 5 R₀)
       (121 / 50 + (1 / 2) * (1 - 121 / 50))) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x u : Fin 3 → (Fin 2 → ℝ)) (r : Fin 3 → ℝ),
      Aᵀ ≠ A ∧ Aᵀ * A = 1 ∧
      (∀ t, 0 < r t) ∧ (∀ t, dotProduct (u t) (u t) = 1) ∧
      (∀ t, A.mulVec (x t) = r t • u t) ∧
      (∀ t : Fin 3, x (t + 1) = x t - (1 : ℝ) • u t))

```

### `O52` — O52 (`O-2` | `O03 × O39 × O43`): — General Non-Cyclic `O(d)` Rotating-Eigenspace EoS Bounds, — Unconditional `z > 0` Super-EoS Self-Stabilization (`u = η S - 2 - 2 η² z r`), — and 
*File*: `TheoryLab/NNSubRiemannian/O52GeneralRotAndBilinearEoS.lean` (1207 lines | 12 theorems, 1 lemmas, 3 defs)

```lean
theorem general_rot_eos_sufficient_of_max_lt_one {d : ℕ} {η ρ : ℝ} {lam : Fin d → ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hlam : ∀ i, |1 - η * lam i| ≤ ρ) :
    let M := genMonoMat η lam R
    (∀ k x₀, dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀) ≤
      ρ ^ (2 * k) * dotProduct x₀ x₀) ∧
    (∀ x₀, Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀))
      atTop (nhds 0))

theorem general_rot_eos_geom_mean_necessary {d : ℕ} (hd : 1 ≤ d) {η : ℝ} {lam : Fin d → ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) :
    let M := genMonoMat η lam R
    let μ := ∏ i : Fin d, |1 - η * lam i|
    (1 ≤ μ → ¬ (∀ x₀, Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀))
      atTop (nhds 0))) ∧
    (1 < μ → ∀ B : ℝ, 0 ≤ B → ∃ k : ℕ, ∃ i j : Fin d, B < |(M ^ k) i j|)

theorem frob_pow_lt_one_implies_tendsto_zero {d m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin d) (Fin d) ℝ)
    (hfrob : ∑ i : Fin d, ∑ j : Fin d, (M ^ m) i j ^ 2 < 1) (x₀ : Fin d → ℝ) :
    Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀)) atTop (nhds 0)

theorem blockDiag_rot_eos_iff {m : ℕ} (ω : Fin m → ℝ) (η : ℝ) (lam1 lam2 : Fin m → ℝ) :
    (∀ x₀ : Fin m → (Fin 2 → ℝ), ∀ j : Fin m,
      Tendsto (fun k => dotProduct (((monoMat (ω j) η (lam1 j) (lam2 j)) ^ k).mulVec (x₀ j))
        (((monoMat (ω j) η (lam1 j) (lam2 j)) ^ k).mulVec (x₀ j))) atTop (nhds 0)) ↔
    (∀ j : Fin m,
      |(1 - η * lam1 j) * (1 - η * lam2 j)| < 1 ∧
      |((1 - η * lam1 j) + (1 - η * lam2 j)) * Real.cos (ω j)| <
        1 + (1 - η * lam1 j) * (1 - η * lam2 j))

theorem noncyclic_so3_super_eos_witness :
    (∀ i j : Fin 3, denseSO3 i j ≠ 0) ∧
    (∀ i : Fin 3, 0 < (![(5 / 2 : ℝ), 3 / 4, 3 / 4] : Fin 3 → ℝ) i) ∧
    (∀ x₀ : Fin 3 → ℝ,
      Tendsto (fun k => dotProduct (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)
        (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)) atTop (nhds 0))

theorem noncyclic_geom_mean_not_sufficient_witness :
    let R : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]]
    let lam : Fin 3 → ℝ := ![5 / 2, 3 / 4, 3 / 4]
    let M := genMonoMat 1 lam R
    Rᵀ * R = 1 ∧ Matrix.det R = 1 ∧
    (∏ i : Fin 3, |1 - 1 * lam i|) = 3 / 32 ∧
    (∀ k : ℕ, dotProduct ((M ^ k).mulVec ![1, 0, 0]) ((M ^ k).mulVec ![1, 0, 0]) = (9 / 4 : ℝ) ^ k) ∧
    Tendsto (fun k => dotProduct ((M ^ k).mulVec ![1, 0, 0]) ((M ^ k).mulVec ![1, 0, 0]))
      atTop atTop

theorem bilinearVec_eos_u_exact_step {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) :
    let (a', b') := bilinearVecStep η z (a, b)
    let r := bilinearRes z a b
    let u := bilinearEoSU η z a b
    bilinearEoSU η z a' b' =
      (1 + 2 * η ^ 2 * z * r + η ^ 2 * r ^ 2) * u - 2 * (1 - η ^ 2 * z ^ 2) * (η ^ 2 * r ^ 2) ∧
    η * bilinearRes z a' b' = -(η * r) * (1 + u + η ^ 2 * z * r - η ^ 2 * r ^ 2) ∧
    1 + 2 * η ^ 2 * z * r + η ^ 2 * r ^ 2 = (η * r + η * z) ^ 2 + (1 - η ^ 2 * z ^ 2)

theorem bilinear_nonzero_target_u_nonpos_invariant {d : ℕ} {η z : ℝ}
    (hz_lt : |η * z| < 1) {a₀ b₀ : Fin d → ℝ}
    (hu₀ : bilinearEoSU η z a₀ b₀ ≤ 0) :
    ∀ t : ℕ, bilinearEoSU η z (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2 ≤ 0

theorem bilinear_nonzero_target_unconditional_eos_self_stab {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hηz : η * z ≤ 1 / 2)
    {a₀ b₀ : Fin d → ℝ}
    (hr₀ : |bilinearRes z a₀ b₀| ≤ z)
    (hu₀ : bilinearEoSU η z a₀ b₀ ≤ 0)
    (hS₀ : z ≤ bilinearSharp a₀ b₀) :
    let traj := bilinearVecIter η z a₀ b₀
    let r := fun t => bilinearRes z (traj t).1 (traj t).2
    let S := fun t => bilinearSharp (traj t).1 (traj t).2
    let C := fun t => bilinearImb (traj t).1 (traj t).2
    let P := fun t => bilinearAlpha (traj t).1 (traj t).2 * bilinearBeta (traj t).1 (traj t).2
    (∀ t, bilinearEoSU η z (traj t).1 (traj t).2 ≤ 0 ∧ |r t| ≤ z ∧ z ≤ S t ∧
      P (t + 1) ≤ P t ∧ |C (t + 1)| ≤ |C t|) ∧
    Tendsto r atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    (∃ P_inf : ℝ, 0 ≤ P_inf ∧ Tendsto P atTop (nhds P_inf) ∧
      Tendsto S atTop (nhds (2 * Real.sqrt (P_inf + z ^ 2))) ∧
      2 * Real.sqrt (P_inf + z ^ 2) ≤ 2 / η)

theorem bilinear_super_eos_no_nonzero_conv {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hsuper : 1 < η * z)
    {a₀ b₀ : Fin d → ℝ} :
    let traj := bilinearVecIter η z a₀ b₀
    let r := fun t => bilinearRes z (traj t).1 (traj t).2
    ¬ (Tendsto r atTop (nhds 0) ∧ ∃ T₀ : ℕ, ∀ t ≥ T₀, r t ≠ 0)

theorem bilinear_super_eos_exact_period2_cycle {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hsuper : 1 < η * z) (e : Fin d → ℝ) (he : dotProduct e e = 1) :
    let μ := η * z
    let Δ := Real.sqrt ((μ - 1) * (μ + 3))
    let u₁ := (μ + 1 + Δ) / 2
    let u₂ := (μ + 1 - Δ) / 2
    let a₁ := Real.sqrt (u₁ / η) • e
    let a₂ := Real.sqrt (u₂ / η) • e
    let g := fun u : ℝ => u * (1 + μ - u) ^ 2
    let gd := fun u : ℝ => (1 + μ - u) * (1 + μ - 3 * u)
    0 < u₂ ∧ u₂ < 1 ∧ 1 < u₁ ∧ μ < u₁ ∧ u₁ + u₂ = μ + 1 ∧ u₁ * u₂ = 1 ∧
    bilinearVecStep η z (a₁, a₁) = (a₂, a₂) ∧
    bilinearVecStep η z (a₂, a₂) = (a₁, a₁) ∧
    (∀ k, bilinearVecIter η z a₁ a₁ (2 * k) = (a₁, a₁) ∧
          bilinearVecIter η z a₁ a₁ (2 * k + 1) = (a₂, a₂)) ∧
    g u₁ = u₂ ∧ g u₂ = u₁ ∧
    gd u₁ * gd u₂ = 9 - 2 * (μ + 1) ^ 2 ∧
    (|gd u₁ * gd u₂| < 1 ↔ μ < Real.sqrt 5 - 1) ∧
    (μ < Real.sqrt 5 - 1 → (1 - (u₁ - μ) ^ 2) ^ 2 * (1 - (u₂ - μ) ^ 2) ^ 2 < 1)

theorem o52_general_rot_and_bilinear_eos_witness :
    (∀ x₀ : Fin 3 → ℝ,
      Tendsto (fun k => dotProduct (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)
        (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] denseSO3) ^ k).mulVec x₀)) atTop (nhds 0)) ∧
    (∃ (R : Matrix (Fin 3) (Fin 3) ℝ), Rᵀ * R = 1 ∧ Matrix.det R = 1 ∧
      (∏ i : Fin 3, |1 - 1 * (![(5 / 2 : ℝ), 3 / 4, 3 / 4] : Fin 3 → ℝ) i|) = 3 / 32 ∧
      Tendsto (fun k => dotProduct (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] R) ^ k).mulVec ![1, 0, 0])
        (((genMonoMat 1 ![5 / 2, 3 / 4, 3 / 4] R) ^ k).mulVec ![1, 0, 0])) atTop atTop) ∧
    (bilinearSharp ![1, 1] ![1 / 2, 1 / 2] = 5 / 2 ∧
      bilinearImb ![1, 1] ![1 / 2, 1 / 2] = 3 / 2 ∧
      Tendsto (fun t => bilinearRes (1 / 2)
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).1
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).2) atTop (nhds 0) ∧
      ∃ P_inf ≥ 0, Tendsto (fun t => bilinearSharp
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).1
        (bilinearVecIter 1 (1 / 2) ![1, 1] ![1 / 2, 1 / 2] t).2)
        atTop (nhds (2 * Real.sqrt (P_inf + (1 / 2) ^ 2))) ∧
        2 * Real.sqrt (P_inf + (1 / 2) ^ 2) ≤ 2) ∧
    (bilinearVecStep 3 (13 / 36) (![2 / 3, 0], ![2 / 3, 0]) = (![1 / 2, 0], ![1 / 2, 0]) ∧
      bilinearVecStep 3 (13 / 36) (![1 / 2, 0], ![1 / 2, 0]) = (![2 / 3, 0], ![2 / 3, 0]) ∧
      9 - 2 * ((3 : ℝ) * (13 / 36) + 1) ^ 2 = 23 / 72 ∧
      (1 - ((4 / 3 : ℝ) - 13 / 12) ^ 2) ^ 2 * (1 - ((3 / 4 : ℝ) - 13 / 12) ^ 2) ^ 2 = 25 / 36)

```

### `O53` — O53 (`O-3` | `O42 × O38`): — `ε = 0` SignGD Non-Commuting Absorbing Ball & Period-2 Cycle, — Reddi–Kale–Kumar (2018) Non-Delayed Adam Failure vs. `AMSGrad` Rescue, — and Global Non
*File*: `TheoryLab/NNSubRiemannian/O53StochasticAMSGradRKKAndSignGD.lean` (1524 lines | 8 theorems, 30 lemmas, 17 defs)

```lean
theorem signGD_noncommuting_absorbing_ball {d : ℕ} (hd : 0 < d)
    {H : Matrix (Fin d) (Fin d) ℝ} (hSym : Hᵀ = H)
    {μ L η : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) (hη : 0 < η)
    (hlo : ∀ x, μ * sqNorm x ≤ vdot x (H.mulVec x))
    (hhi : ∀ x, vdot x (H.mulVec x) ≤ L * sqNorm x)
    (x₀ : Fin d → ℝ) :
    let B := matL1 H
    let R := (L / (2 * μ ^ 2)) * η ^ 2 * B ^ 2 + (η ^ 2 / 2) * B
    (∀ x, quadLoss H x ≤ R → quadLoss H (signGDVecStep H η x) ≤ R) ∧
    (∃ T : ℕ, ∀ t ≥ T, quadLoss H (signGDVecIter H η x₀ t) ≤ R)

theorem signGD_noncommuting_period2_cycle {η : ℝ} (hη : 0 < η) :
    let x0 : Fin 2 → ℝ := ![η / 2, -(η / 2)]
    let x1 : Fin 2 → ℝ := ![-(η / 2), η / 2]
    H5ᵀ = H5 ∧
    (∀ k : ℕ, signGDVecIter H5 η x0 (2 * k) = x0 ∧
      signGDVecIter H5 η x0 (2 * k + 1) = x1) ∧
    (∀ t : ℕ, quadLoss H5 (signGDVecIter H5 η x0 t) = η ^ 2 / 4)

theorem rkk_adam_nondelayed_wrong_way_drift {ε η x₀ v₀ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hη : 0 < η) (hv1 : 1 ≤ v₀) (hv2 : v₀ ≤ 2) :
    let tr := adam1DNd rkkSeq (1 / 4) ε η x₀ v₀
    (∀ k : ℕ, 1 ≤ (tr (3 * k)).2 ∧ (tr (3 * k)).2 ≤ 2) ∧
    (∀ k : ℕ, η / 5 ≤ (tr (3 * (k + 1))).1 - (tr (3 * k)).1) ∧
    (∀ k : ℕ, x₀ + (η / 5) * (k : ℝ) ≤ (tr (3 * k)).1) ∧
    Tendsto (fun k : ℕ => (tr (3 * k)).1) atTop atTop

theorem rkk_adam_beta2_zero_all_C {C : ℕ} (hC : 3 ≤ C) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 ≤ ε) (hε_hi : ε < (C : ℝ) * ((C : ℝ) - 2)) :
    let net := ((C : ℝ) - 1) * (η * (1 / (1 + ε))) - η * ((C : ℝ) / ((C : ℝ) + ε))
    0 < net

theorem rkk_amsgrad_rescue {ε η x₀ v₀ : ℝ}
    (hε0 : 0 ≤ ε) (hη : 0 < η) (hv1 : 1 ≤ v₀) (hv2 : v₀ ≤ 2) :
    let tr := amsgrad1D rkkSeq (1 / 4) ε η x₀ v₀ v₀
    (∀ k : ℕ, 1 ≤ (tr (3 * k)).2.1 ∧ (tr (3 * k)).2.1 ≤ 2) ∧
    (∀ k : ℕ, (tr (3 * (k + 1))).1 - (tr (3 * k)).1 ≤ -(η / (3 + ε))) ∧
    (∀ k : ℕ, (tr (3 * k)).1 ≤ x₀ - (η / (3 + ε)) * (k : ℝ)) ∧
    Tendsto (fun k : ℕ => (tr (3 * k)).1) atTop atBot

theorem amsgrad_delayed_stochastic_nonconvex_conv {d n T : ℕ}
    (hn : 0 < n) (hT : 0 < T)
    (f : (Fin d → ℝ) → ℝ) (gradF : (Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    {fMin L G σ β₁ β₂ ε η : ℝ}
    (hL_nn : 0 ≤ L) (hG_nn : 0 ≤ G)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hε : 0 < ε) (hη : 0 < η)
    (hf_lo : ∀ x, fMin ≤ f x)
    (hL_desc : ∀ x y, f y ≤ f x + vdot (gradF x) (y - x) + (L / 2) * sqNorm (y - x))
    (hL_lip : ∀ x y, sqNorm (gradF y - gradF x) ≤ L ^ 2 * sqNorm (y - x))
    (hunbias : ∀ x i, ∑ j : Fin n, g j x i = (n : ℝ) * gradF x i)
    (hGb : ∀ j x i, |g j x i| ≤ G)
    (hvar : ∀ x, ∑ j : Fin n, sqNorm (g j x - gradF x) ≤ (n : ℝ) * σ ^ 2)
    (hη_L1 : L * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 8)
    (hη_L2 : L * (β₁ / (1 - β₁)) * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 2)
    (x₀ : Fin d → ℝ) :
    let pLo := 1 / (G + ε)
    let pHi := 1 / ε
    let α := β₁ / (1 - β₁)
    (1 / (T : ℝ)) * ∑ t : Fin T,
      expFinNT (fun ω : Fin T → Fin n => sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
      4 * (f x₀ - fMin) / (η * pLo * T) +
      4 * (d : ℝ) * (pHi - pLo) * (3 * α * G ^ 2 + L * α ^ 2 * η * pHi * G ^ 2) / (pLo * T) +
      4 * η * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * η * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2

theorem amsgrad_delayed_deterministic_conv {d T : ℕ} (hT : 0 < T)
    (f : (Fin d → ℝ) → ℝ) (gradF : (Fin d → ℝ) → (Fin d → ℝ))
    {fMin L G β₁ β₂ ε η : ℝ}
    (hL_nn : 0 ≤ L) (hG_nn : 0 ≤ G)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hε : 0 < ε) (hη : 0 < η)
    (hf_lo : ∀ x, fMin ≤ f x)
    (hL_desc : ∀ x y, f y ≤ f x + vdot (gradF x) (y - x) + (L / 2) * sqNorm (y - x))
    (hL_lip : ∀ x y, sqNorm (gradF y - gradF x) ≤ L ^ 2 * sqNorm (y - x))
    (hGb : ∀ x i, |gradF x i| ≤ G)
    (hη_L1 : L * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 8)
    (hη_L2 : L * (β₁ / (1 - β₁)) * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 2)
    (x₀ : Fin d → ℝ) :
    let pLo := 1 / (G + ε)
    let pHi := 1 / ε
    let α := β₁ / (1 - β₁)
    (1 / (T : ℝ)) * ∑ t : Fin T,
      sqNorm (gradF (amsRun (T

theorem o53_stoch_adam_rkk_signgd_witness :
    (∀ t : ℕ, quadLoss H5 (signGDVecIter H5 10 ![5, -5] t) = 25) ∧
    (∀ k : ℕ, (k : ℝ) / 5 ≤ (adam1DNd rkkSeq (1 / 4) (1 / 10) 1 0 1 (3 * k)).1) ∧
    (∀ k : ℕ, (amsgrad1D rkkSeq (1 / 4) (1 / 10) 1 0 1 1 (3 * k)).1 ≤ -(10 / 31 : ℝ) * k) ∧
    (0 < (3 - 1 : ℝ) * (1 * (1 / (1 + 1 / 10))) - 1 * (3 / (3 + 1 / 10))) ∧
    (∀ T : ℕ, 0 < T →
      let f : (Fin 2 → ℝ) → ℝ := fun x => 2 - Real.cos (x 0) - Real.cos (x 1)
      let gradF : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![Real.sin (x 0), Real.sin (x 1)]
      let g : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun j x =>
        ![Real.sin (x 0) + (if j = 0 then (1 / 2 : ℝ) else -1 / 2), Real.sin (x 1)]
      let x0 : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 2]
      f x0 = 2 ∧
      (1 / (T : ℝ)) * ∑ t : Fin T,
        expFinNT (fun ω : Fin T → Fin 2 => sqNorm (gradF (amsRun g (1 / 2) (1 / 2) 1 (1 / 50) x0 ω t.val).x)) ≤
        1082 / T + 1 / 10)

```

### `O54` — O54 (`O-2` | `O43 × O52`): — Full `2d`-Dimensional Nonlinear Period-2 Local Attraction Basin (`1 < η z < √5 - 1`), — Exact `(A_t, B_t)` 2-Variable Bilinear Reduction, and Global Ba
*File*: `TheoryLab/NNSubRiemannian/O54BilinearEoSBasinAndBalancedGlobal.lean` (881 lines | 5 theorems, 1 lemmas, 3 defs)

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

### `O55` — O55 (`O-2` | `O52 × O54`): — Complete Subcritical & Critical Balanced Self-Stabilization (`0 < η z ≤ 1`, `η S₀ < 4`), — Exact `A' B' = (1 - R²)² A B` Unbalanced Lyapunov Law, and `
*File*: `TheoryLab/NNSubRiemannian/O55BilinearCriticalAndUnbalanced.lean` (1106 lines | 8 theorems, 6 lemmas, 1 defs)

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

### `O56` — O56 (`O-4` | `O49 × O50`): — Optimal Importance Sampling & Non-Convex `μ`-PL `SVRG` Global Linear Convergence — (Exact Finite-Sum Variance Minimization, Zero Noise Floor & `O(n + n
*File*: `TheoryLab/NNSubRiemannian/O56ImportanceSamplingSVRG.lean` (1136 lines | 13 theorems, 21 lemmas, 16 defs)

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

### `O58` — O58 (`O-2` | `O52 × O54 × O55 × O57`): — Bilinear EoS Global Escape Threshold (`η z = 2`), Full 3-Branch Horseshoe, — Sub-Escape Period-3 Chaos, and 2D Unbalanced Triple-Exponentia
*File*: `TheoryLab/NNSubRiemannian/O58BilinearHorseshoeAndBlowup.lean` (1216 lines | 18 theorems, 12 lemmas, 1 defs)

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

### `O59` — O59 (`O-4` | `O56 × O49`): — Optimal Importance-Sampling `PAGE` (`O(n + √n L̄ / ε)` Non-Convex Stationary & — Single-Loop `μ`-PL Linear Convergence, `n^{1/6}` Separation vs. `SVRG`
*File*: `TheoryLab/NNSubRiemannian/O59ImportanceSamplingPAGE.lean` (1318 lines | 10 theorems, 26 lemmas, 11 defs)

```lean
theorem pageUpdate_error_var_exact {n b : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (hb : 1 ≤ b)
    (grad : Fin n → E → E) (x x' g : E) :
    let μ := empMean (fun i => grad i x') - empMean (fun i => grad i x)
    batchExpect (b

theorem page_nonconvex_stationary_rate {n b T : ℕ} {q : ℝ} {p : Fin n → ℝ}
    (hp : IsProbVec p) (hb : 1 ≤ b) (hT : 1 ≤ T) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f fStar η : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hlb : ∀ x : E, fStar ≤ f x)
    (hη_pos : 0 < η) (hden_pos : 0 < L_f + Real.sqrt ((1 - q) / (q * (b : ℝ))) * leff n p L)
    (hη_le : η ≤ pageOptEta L_f (leff n p L) q b) (x0 : E) :
    let gFull := fun y => empMean (fun i => grad i y)
    (T : ℝ)⁻¹ * pageSumExpect b q p grad η T (fun s => ‖gFull s.1‖ ^ 2) (x0, gFull x0) ≤
      2 * (f x0 - fStar) / (η * (T : ℝ))

theorem page_optimal_oracle_complexity {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f fStar ε : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hlb : ∀ x : E, fStar ≤ f x) (hLeff_pos : 0 < leff n p L) (hε : 0 < ε) (x0 : E)
    (hgap_pos : 0 < f x0 - fStar) :
    let b := Nat.ceil (Real.sqrt (n : ℝ))
    let q := (b : ℝ) / ((n : ℝ) + (b : ℝ))
    let L_eff := leff n p L
    let η := 1 / (L_f + L_eff)
    let T := Nat.ceil (2 * (L_f + L_eff) * (f x0 - fStar) / ε)
    let gFull := fun y => empMean (fun i => grad i y)
    1 ≤ b ∧ 0 < q ∧ q < 1 ∧ η ≤ pageOptEta L_f L_eff q b ∧
    pageOraclePerStep n b q ≤ 3 * (Real.sqrt (n : ℝ) + 1) ∧
    (T : ℝ)⁻¹ * pageSumExpect b q p grad η T (fun s => ‖gFull s.1‖ ^ 2) (x0, gFull x0) ≤ ε ∧
    (n : ℝ) + (T : ℝ) * pageOraclePerStep n b q ≤
      (n : ℝ) + 3 * (Real.sqrt (n : ℝ) + 1) * (2 * (L_f + L_eff) * (f x0 - fStar) / ε + 1)

theorem page_nonconvex_pl_global_linear_conv {n b : ℕ} {q : ℝ} {p : Fin n → ℝ}
    (hp : IsProbVec p) (hb : 1 ≤ b) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f μ fStar η : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hPL : IsMuPL μ fStar f (fun x => empMean (fun i => grad i x)))
    (hμ : 0 < μ) (hη_pos : 0 < η)
    (hden_pos : 0 < L_f + Real.sqrt (2 * (1 - q) / (q * (b : ℝ))) * leff n p L)
    (hη_le : η ≤ pagePLEta L_f (leff n p L) q b) (x0 : E) :
    let gFull := fun y => empMean (fun i => grad i y)
    let ρ := max (1 - η * μ) (1 - q / 2)
    1 / 2 ≤ ρ ∧ ρ < 1 ∧
    (∀ T : ℕ,
      pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0) ≤
        ρ ^ T * (f x0 - fStar)) ∧
    Tendsto (fun T : ℕ =>
      pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0)) atTop (𝓝 0)

theorem page_pl_optimal_oracle_complexity {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f μ fStar ε : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hPL : IsMuPL μ fStar f (fun x => empMean (fun i => grad i x)))
    (hμ : 0 < μ) (hLeff_pos : 0 < leff n p L) (hε : 0 < ε) (x0 : E)
    (hε_lt : ε < f x0 - fStar) :
    let b := Nat.ceil (Real.sqrt (n : ℝ))
    let q := (b : ℝ) / ((n : ℝ) + (b : ℝ))
    let L_eff := leff n p L
    let η := 1 / (L_f + Real.sqrt 2 * L_eff)
    let κ_eff := (L_f + Real.sqrt 2 * L_eff) / μ
    let T := Nat.ceil ((κ_eff + 2 * Real.sqrt (n : ℝ) + 2) * Real.log ((f x0 - fStar) / ε))
    let gFull := fun y => empMean (fun i => grad i y)
    pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0) ≤ ε ∧
    (n : ℝ) + (T : ℝ) * pageOraclePerStep n b q ≤
      (n : ℝ) + 3 * (Real.sqrt (n : ℝ) + 1) *
        ((κ_eff + 2 * Real.sqrt (n : ℝ) + 2) * Real.log ((f x0 - fStar) / ε) + 1)

theorem page_q_one_eq_gd {n b : ℕ} (p : Fin n → ℝ) (grad : Fin n → E → E)
    (L_f L_eff η : ℝ) (φ : E × E → ℝ) (s : E × E) :
    pageStepExpect b 1 p grad η φ s =
      φ (s.1 - η • s.2, empMean (fun i => grad i (s.1 - η • s.2))) ∧
    pageOptEta L_f L_eff 1 b = 1 / L_f ∧
    pagePLEta L_f L_eff 1 b = 1 / L_f

theorem page_optimal_importance_vs_uniform {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (L : Fin n → ℝ) (hL : ∀ i, 0 < L i) (hne : ∃ i j : Fin n, L i ≠ L j)
    {L_f q : ℝ} (hLf : 0 ≤ L_f) (hq0 : 0 < q) (hq1 : q < 1) :
    let pOpt := optProb L
    let pUnif := unifProb n
    leff n pOpt L < leff n pUnif L ∧
    pageOptEta L_f (leff n pUnif L) q b < pageOptEta L_f (leff n pOpt L) q b ∧
    pagePLEta L_f (leff n pUnif L) q b < pagePLEta L_f (leff n pOpt L) q b

theorem page_vs_svrg_complexity_separation {κ : ℝ} (hκ : 0 < κ) :
    (∀ n : ℕ, 2 ≤ n →
      Real.sqrt (n : ℝ) * κ < (n : ℝ) ^ ((2 : ℝ) / 3) * κ ∧
      ((n : ℝ) ^ ((2 : ℝ) / 3) * κ) / (Real.sqrt (n : ℝ) * κ) = (n : ℝ) ^ ((1 : ℝ) / 6)) ∧
    (∀ C : ℝ, ∃ n : ℕ, 2 ≤ n ∧ C * (Real.sqrt (n : ℝ) * κ) < (n : ℝ) ^ ((2 : ℝ) / 3) * κ)

theorem page_q_zero_nonconv_counterexample {η x0 : ℝ} (hη : 0 < η) (hx0 : x0 ≠ 0) :
    let f : ℝ → ℝ := fun x => x ^ 2 / 2
    let gComp : Fin 2 → ℝ → ℝ := ![fun x => 2 * x, fun _ => 0]
    let p : Fin 2 → ℝ := unifProb 2
    (∀ t : ℕ, η ^ 2 * x0 ^ 2 ≤
      pageIterExpect 1 0 p gComp η (t + 1) (fun s => (s.2 - s.1) ^ 2) (x0, x0)) ∧
    ¬ Tendsto (fun t : ℕ => pageIterExpect 1 0 p gComp η t (fun s => f s.1) (x0, x0))
        atTop (𝓝 0)

theorem o59_importance_page_witness :
    let f : ℝ → ℝ := fun x => 5 * nonconvexPLObj x
    let gComp : Fin 2 → ℝ → ℝ :=
      ![fun x => 9 * nonconvexPLGrad x + 1, fun x => nonconvexPLGrad x - 1]
    let Lnc : Fin 2 → ℝ := ![27, 3]
    let pOpt : Fin 2 → ℝ := optProb Lnc
    empVar (fun i => gComp i 0) = 1 ∧
    leff 2 pOpt Lnc = 15 ∧
    pagePLEta 15 (leff 2 (unifProb 2) Lnc) (1 / 2) 1 <
      pagePLEta 15 (leff 2 pOpt Lnc) (1 / 2) 1 ∧
    (∀ x0 : ℝ,
      (∀ T : ℕ, pageIterExpect 1 (1 / 2) pOpt gComp (1 / 37) T (fun s => f s.1)
          (x0, empMean (fun i => gComp i x0)) ≤ (994 / 999 : ℝ) ^ T * f x0) ∧
      Tendsto (fun T : ℕ => pageIterExpect 1 (1 / 2) pOpt gComp (1 / 37) T (fun s => f s.1)
          (x0, empMean (fun i => gComp i x0))) atTop (𝓝 0)) ∧
    (∀ x0 : ℝ, ∀ T : ℕ,
      pageIterExpect 1 1 pOpt gComp (1 / 15) T (fun s => f s.1)
        (x0, empMean (fun i => gComp i x0)) ≤ (80 / 81 : ℝ) ^ T * f x0) ∧
    (Real.sqrt (1000000 : ℝ) = 1000 ∧ (1000000 : ℝ) ^ ((2 : ℝ) / 3) = 10000 ∧
      ((1000000 : ℝ) ^ ((2 : ℝ) / 3) * 1) / (Real.sqrt (1000000 : ℝ) * 1) = 10) ∧
    ((∀ t : ℕ, (1 / 4 : ℝ) ≤
        pageIterExpect 1 0 (unifProb 2) ![fun x => 2 * x, fun _ => 0] (1 / 2) (t + 1)
          (fun s => (s.2 - s.1) ^ 2) (1, 1)) ∧
      ¬ Tendsto (fun t : ℕ =>
        pageIterExpect 1 0 (unifProb 2) ![fun x => 2 * x, fun _ => 0] (1 / 2) t
          (fun s => s.1 ^ 2 / 2) (1, 1)) atTop (𝓝 0))

```

### `O60` — O60 (`O-3` | `O53` upgrade): — Non-Delayed Bias-Corrected Stochastic `AMSGrad` Global Non-Convex Convergence, — `O(1/√T)` Tuned Rate, and Exact Bias-Corrected RKK 3-Cycle Separatio
*File*: `TheoryLab/NNSubRiemannian/O60BiasCorrectedAMSGrad.lean` (1246 lines | 5 theorems, 4 lemmas, 5 defs)

```lean
theorem bc_amsgrad_stochastic_nonconvex_conv {d n T : ℕ}
    (hn : 0 < n) (hT : 0 < T)
    (f : (Fin d → ℝ) → ℝ) (gradF : (Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    {fMin L G σ β₁ β₂ ε η : ℝ}
    (hL_nn : 0 ≤ L) (hG_nn : 0 ≤ G)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hε : 0 < ε) (hη : 0 < η)
    (hf_lo : ∀ x, fMin ≤ f x)
    (hL_desc : ∀ x y, f y ≤ f x + vdot (gradF x) (y - x) + (L / 2) * sqNorm (y - x))
    (hL_lip : ∀ x y, sqNorm (gradF y - gradF x) ≤ L ^ 2 * sqNorm (y - x))
    (hunbias : ∀ x i, ∑ j : Fin n, g j x i = (n : ℝ) * gradF x i)
    (hGb : ∀ j x i, |g j x i| ≤ G)
    (hvar : ∀ x, ∑ j : Fin n, sqNorm (g j x - gradF x) ≤ (n : ℝ) * σ ^ 2)
    (hη_L1 : L * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 8)
    (hη_L2 : L * (β₁ / (1 - β₁)) * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 2)
    (x₀ : Fin d → ℝ) :
    let pLo := 1 / (G + ε)
    let pHi := 1 / ε
    let α := β₁ / (1 - β₁)
    (1 / (T : ℝ)) * ∑ t : Fin T,
      expFinNT (fun ω : Fin T → Fin n => sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
      4 * (f x₀ - fMin) / (η * pLo * T) +
      4 * (d : ℝ) * (pHi - pLo) * ((1 + α) * G ^ 2 + 3 * L * (1 + α ^ 2) * η * pHi * G ^ 2) / (pLo * T) +
      4 * (d : ℝ) * pHi * G ^ 2 * (α + 3 * L * η * pHi * α) / (pLo * T) +
      4 * η * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * η * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2

theorem bc_amsgrad_sqrt_T_rate {d n T : ℕ}
    (hn : 0 < n) (hT : 0 < T)
    (f : (Fin d → ℝ) → ℝ) (gradF : (Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    {fMin L G σ β₁ β₂ ε ηMax : ℝ}
    (hL_nn : 0 ≤ L) (hG_nn : 0 ≤ G)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hε : 0 < ε) (hηMax : 0 < ηMax)
    (hf_lo : ∀ x, fMin ≤ f x)
    (hL_desc : ∀ x y, f y ≤ f x + vdot (gradF x) (y - x) + (L / 2) * sqNorm (y - x))
    (hL_lip : ∀ x y, sqNorm (gradF y - gradF x) ≤ L ^ 2 * sqNorm (y - x))
    (hunbias : ∀ x i, ∑ j : Fin n, g j x i = (n : ℝ) * gradF x i)
    (hGb : ∀ j x i, |g j x i| ≤ G)
    (hvar : ∀ x, ∑ j : Fin n, sqNorm (g j x - gradF x) ≤ (n : ℝ) * σ ^ 2)
    (hη_L1 : L * ηMax * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 8)
    (hη_L2 : L * (β₁ / (1 - β₁)) * ηMax * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 2)
    (x₀ : Fin d → ℝ) :
    let pLo := 1 / (G + ε)
    let pHi := 1 / ε
    let α := β₁ / (1 - β₁)
    let η := min ηMax (1 / Real.sqrt (T : ℝ))
    (1 / (T : ℝ)) * ∑ t : Fin T,
      expFinNT (fun ω : Fin T → Fin n => sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
      (4 * (f x₀ - fMin) * max (1 / ηMax) 1 / pLo +
       4 * (d : ℝ) * (pHi - pLo) * ((1 + α) * G ^ 2 + 3 * L * (1 + α ^ 2) * ηMax * pHi * G ^ 2) / pLo +
       4 * (d : ℝ) * pHi * G ^ 2 * (α + 3 * L * ηMax * pHi * α) / pLo +
       4 * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * ηMax * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2) /
      Real.sqrt (T : ℝ)

theorem rkk_bc_adam_wrong_way_drift :
    ∀ k : ℕ, (k : ℝ) / 10 ≤ (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k)).1

theorem rkk_bc_amsgrad_rescue :
    (∀ t ≥ 1, (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 t).2.2 = 9) ∧
    (∀ k : ℕ, (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k)).1 = -(10 / 31 : ℝ) * k)

theorem o60_bc_amsgrad_witness :
    (∀ k : ℕ, (k : ℝ) / 10 ≤ (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k)).1) ∧
    (∀ t ≥ 1, (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 t).2.2 = 9) ∧
    (∀ k : ℕ, (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k)).1 = -(10 / 31 : ℝ) * k) ∧
    (∀ T : ℕ, 0 < T →
      let f : (Fin 2 → ℝ) → ℝ := fun x => 2 - Real.cos (x 0) - Real.cos (x 1)
      let gradF : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![Real.sin (x 0), Real.sin (x 1)]
      let g : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun j x =>
        ![Real.sin (x 0) + (if j = 0 then (1 / 2 : ℝ) else -1 / 2), Real.sin (x 1)]
      let x0 : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 2]
      f x0 = 2 ∧
      (1 / (T : ℝ)) * ∑ t : Fin T,
        expFinNT (fun ω : Fin T → Fin 2 =>
          sqNorm (gradF (bcAmsRun g (1 / 2) (1 / 2) 1 (1 / 50) x0 ω t.val).x)) ≤
        1120 / T + 1 / 10)

```

### `O61` — O61 (`O-1` | `O44 × O51` upgrade): — Stochastic & Deterministic Momentum Finite-`NS_k` Non-Convex `Muon` Convergence (`O(T^{-1/4})`) — and Sharp `β = 0` Persistent-Bias Non-Converg
*File*: `TheoryLab/NNSubRiemannian/O61MomentumFiniteNSMuon.lean` (1870 lines | 11 theorems, 19 lemmas, 8 defs)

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

### `O62` — O62 (`O-5` × `O-3` | `O46 × O60`): — Kingma–Ba Bias-Corrected Stateful `AdamW`: Zero-Init-Bias Global Convergence on `RMSNorm_ε`, — `β₁ = β₂` Dimension-Free `(-1/λ, 1/λ)` Invarianc
*File*: `TheoryLab/NNSubRiemannian/O62BiasCorrectedAdamW.lean` (1015 lines | 8 theorems, 7 lemmas, 6 defs)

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

### `O63` — O63 (`O-5` × `O-3` | `O46 × O62`): — Last-Iterate Linear Convergence of Kingma–Ba Bias-Corrected Stateful `AdamW`: — `(ε_a λ)`-Strong Convexity of `Ψ_{λ,ε_a}`, Box-Local `μ`-PL & S
*File*: `TheoryLab/NNSubRiemannian/O63BiasCorrectedAdamWLastIterate.lean` (1281 lines | 6 theorems, 1 lemmas, 0 defs)

```lean
theorem adamwPsiDeriv_sub_linear_mono {lam εa x y : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) (hy : |y| < 1 / lam) (hxy : x ≤ y) :
    εa * lam * (y - x) ≤ adamwPsiDeriv lam εa y - adamwPsiDeriv lam εa x

theorem adamwPsi_strongly_convex_lower {lam εa x y : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) (hy : |y| < 1 / lam) :
    adamwPsi lam εa x + adamwPsiDeriv lam εa x * (y - x) + (εa * lam / 2) * (y - x) ^ 2 ≤
      adamwPsi lam εa y

theorem adamwObj_pl_and_qg_of_strongly_convex {d : ℕ}
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {lam εa μ : ℝ} {wStar : Fin d → ℝ}
    (hμ : 0 < μ)
    (hsc : ∀ w w', (∀ i, |w i| < 1 / lam) → (∀ i, |w' i| < 1 / lam) →
      adamwObj L lam εa w + vecDot (adamwObjGrad g lam εa w) (w' - w) +
        (μ / 2) * vecNormSq (w' - w) ≤ adamwObj L lam εa w')
    (hwStar : ∀ i, |wStar i| < 1 / lam)
    (hstat : adamwObjGrad g lam εa wStar = 0) :
    (∀ w, (∀ i, |w i| < 1 / lam) → adamwObj L lam εa wStar ≤ adamwObj L lam εa w) ∧
    (∀ w, (∀ i, |w i| < 1 / lam) →
      (μ / 2) * vecNormSq (w - wStar) ≤ adamwObj L lam εa w - adamwObj L lam εa wStar) ∧
    (∀ w, (∀ i, |w i| < 1 / lam) →
      2 * μ * (adamwObj L lam εa w - adamwObj L lam εa wStar) ≤
        vecNormSq (adamwObjGrad g lam εa w))

theorem bcAdamW_last_iterate_linear_conv {d : ℕ}
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {β₁ β₂ lam εa G Lg μ ΦStar η : ℝ} {w₀ : Fin d → ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hlam : 0 < lam) (hεa : 0 < εa) (hG : 0 ≤ G) (hLg : 0 ≤ Lg) (hμ : 0 < μ)
    (hL_nn : ∀ w, (∀ i, |w i| < 1 / lam) → 0 ≤ L w)
    (hΦ_ge : ∀ w, (∀ i, |w i| < 1 / lam) → ΦStar ≤ adamwObj L lam εa w)
    (hw₀ : ∀ i, |w₀ i| < 1 / lam)
    (hη_pos : 0 < η) :
    let Ecap := adamwObj L lam εa w₀ + 1
    let R := adamwBarrierRadius lam εa Ecap
    let R' := (R + 1 / lam) / 2
    let LPhi := Lg + εa * lam / (1 - lam * R') ^ 2
    let Bpsi := εa * lam * R / (1 - lam * R)
    let Gmax := max G Bpsi
    let cpsi := εa / (Gmax + εa) ^ 2
    let cs := εa ^ 3 / (Gmax + εa) ^ 2
    let Kδ := 1 / cpsi + 1
    let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
               48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
    let α := min ((1 - β₁) / 3) (min ((1 - β₂) / 3) 1)
    let ρ := max (1 - η * μ * cpsi / 2) (1 / (1 + α))
    (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
      L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w)) →
    (∀ w, (∀ i, |w i| ≤ R') → ∀ i, |g w i| ≤ G) →
    (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
      vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w)) →
    (∀ w, (∀ i, |w i| < R) →
      2 * μ * (adamwObj L lam εa w - ΦStar) ≤ vecNormSq (adamwObjGrad g lam εa w)) →
    η * (1 + G / εa) ≤ R' - R →
    η * LPhi ≤ min 1 (cs / 4) →
    4 * Cq * η ^ 2 ≤ min (cs / 4) Kδ →
    η * μ * cpsi ≤ 2 →
    let tr := bcAdamWTraj β₁ β₂ η lam εa g w₀
    let Am := 6 * η * Kδ / (εa ^ 2 * (1 - β₁))
    let Av := 6 * η * Kδ / (εa ^ 4 * (1 - β₂))
    0 < ρ ∧ ρ < 1 ∧
    (∀ t i, |(tr t).w i| < R) ∧
    (∀ t, adamwObj L lam εa (tr t).w - ΦStar ≤ ρ ^ t * (adamwObj L lam εa w₀ - ΦStar)) ∧
    (∀ t, vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w) ≤
      (1 / ((1 + α) * Am)) * ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar)) ∧
    (∀ t, vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w)) ≤
      (1 / ((1 + α) * Av)) * ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar)) ∧
    Tendsto (fun t => adamwObj L lam εa (tr t).w) atTop (𝓝 ΦStar)

theorem bcAdamW_non_pl_saddle_counterexample {β₁ β₂ η : ℝ} :
    let L : (Fin 1 → ℝ) → ℝ := fun w => 1 + Real.cos (w 0)
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => -Real.sin (w 0)
    let tr := bcAdamWTraj β₁ β₂ η (1 / 10) 1 g 0
    (∀ w, 0 ≤ L w) ∧
    (∀ t, (tr t).w = 0 ∧ adamwObj L (1 / 10) 1 (tr t).w = 2) ∧
    adamwObj L (1 / 10) 1 (fun _ => (2 : ℝ)) < 3 / 2

theorem o63_last_iterate_linear_witness :
    (let L : (Fin 2 → ℝ) → ℝ := fun w =>
        (1 / 2 : ℝ) * ((2 * w 0 + w 1 - 3) ^ 2 + (w 0 + w 1 - 1) ^ 2)
      let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w =>
        ![5 * w 0 + 3 * w 1 - 7, 3 * w 0 + 2 * w 1 - 4]
      ∃ (wStar : Fin 2 → ℝ) (η ρ : ℝ),
        (∀ i, |wStar i| < 2) ∧ adamwObjGrad g (1 / 2) 1 wStar = 0 ∧
        0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
        let tr := bcAdamWTraj (1 / 2) (3 / 4) η (1 / 2) 1 g 0
        (∀ t i, |(tr t).w i| < 2) ∧
        (∀ t, vecNormSq ((tr t).w - wStar) ≤
          4 * ρ ^ t * (adamwObj L (1 / 2) 1 0 - adamwObj L (1 / 2) 1 wStar)) ∧
        Tendsto (fun t => (tr t).w) atTop (𝓝 wStar)) ∧
    (let L : (Fin 1 → ℝ) → ℝ := fun w => 1 + (1 / 2 : ℝ) * w 0 ^ 2 + (1 / 2 : ℝ) * Real.sin (2 * w 0)
      let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => w 0 + Real.cos (2 * w 0)
      (deriv (fun z => z + Real.cos (2 * z)) (Real.pi / 4) = -1) ∧
      ∃ (wStar : Fin 1 → ℝ) (η ρ : ℝ),
        (∀ i, |wStar i| < 1) ∧ adamwObjGrad g 1 2 wStar = 0 ∧
        0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
        let tr := bcAdamWTraj (1 / 2) (3 / 4) η 1 2 g 0
        (∀ t, vecNormSq ((tr t).w - wStar) ≤
          2 * ρ ^ t * (adamwObj L 1 2 0 - adamwObj L 1 2 wStar)) ∧
        Tendsto (fun t => (tr t).w) atTop (𝓝 wStar)) ∧
    (∀ t, (bcAdamWTraj (1 / 2) (3 / 4) (1 / 10) (1 / 10) 1
        (fun w (_ : Fin 1) => -Real.sin (w 0)) 0 t).w = 0 ∧
      adamwObj (fun w : Fin 1 → ℝ => 1 + Real.cos (w 0)) (1 / 10) 1 (fun _ => (2 : ℝ)) < 3 / 2)

```

### `O64` — O64 (`O-5` × `O-3` | `O61 × O62 × O63`): — Stochastic Kingma–Ba Bias-Corrected `AdamW`: Unconditional `β₁ = β₂` Box Invariance, — `expProd` Last-Iterate Variance–Bias Decomposition
*File*: `TheoryLab/NNSubRiemannian/O64StochasticBiasCorrectedAdamW.lean` (1476 lines | 6 theorems, 4 lemmas, 1 defs)

```lean
theorem one_sub_bcGamma_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    1 - bcGamma β t ≤ (1 - β) + 1 / ((t : ℝ) + 1)

theorem bcAdamWStoch_equal_beta_box_invariant {d : ℕ} {Ω : Type*} {T : ℕ}
    {β η lam εa Gs R : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hεa : 0 < εa) (hGs : 0 ≤ Gs)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    {gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ} {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| ≤ R) (hR_gs : Gs / (lam * (Gs + εa)) ≤ R)
    (hg_bd : ∀ t w j, (∀ i, |w i| ≤ R) → ∀ i, |gSt t w j i| ≤ Gs)
    (ω : Fin T → Ω) :
    let tr := bcAdamWStochTraj β β η lam εa gSt w₀ ω
    ∀ t ≤ T, ∀ i,
      |(tr t).w i| ≤ R ∧
      |bcMHat β tr t i| ≤ Gs ∧
      0 ≤ bcVHat β tr t i ∧ bcVHat β tr t i ≤ Gs ^ 2

theorem bcAdamWStoch_last_iterate_rate {d T : ℕ} {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1)
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {ξ : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ}
    {β lam εa G Gs Lg μ ΦStar σ R η : ℝ} {w₀ : Fin d → ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hεa : 0 < εa)
    (hG : 0 ≤ G) (hGs : 0 ≤ Gs) (hLg : 0 ≤ Lg) (hμ : 0 < μ) (hσ : 0 ≤ σ)
    (hR_nn : 0 ≤ R) (hR_lt : R < 1 / lam)
    (hw₀ : ∀ i, |w₀ i| ≤ R) (hR_gs : Gs / (lam * (Gs + εa)) ≤ R)
    (hη_pos : 0 < η) (hη_lam : η * lam ≤ 1)
    (hΦ_ge : ∀ w, (∀ i, |w i| ≤ R) → ΦStar ≤ adamwObj L lam εa w)
    (hL_smooth : ∀ w w', (∀ i, |w i| ≤ R) → (∀ i, |w' i| ≤ R) →
      L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w))
    (hg_bound : ∀ w, (∀ i, |w i| ≤ R) → ∀ i, |g w i| ≤ G)
    (hg_lip : ∀ w w', (∀ i, |w i| ≤ R) → (∀ i, |w' i| ≤ R) →
      vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w))
    (hgs_bound : ∀ t w j, (∀ i, |w i| ≤ R) → ∀ i, |g w i + ξ t w j i| ≤ Gs)
    (hξ_mean : ∀ t w i, ∑ j : Ω, p j * ξ t w j i = 0)
    (hξ_var : ∀ t w, ∑ j : Ω, p j * vecNormSq (ξ t w j) ≤ σ ^ 2)
    (hPL : ∀ w, (∀ i, |w i| ≤ R) →
      2 * μ * (adamwObj L lam εa w - ΦStar) ≤ vecNormSq (adamwObjGrad g lam εa w)) :
    let LPhi := Lg + εa * lam / (1 - lam * R) ^ 2
    let Bpsi := εa * lam * R / (1 - lam * R)
    let Gmax := max G Bpsi
    let cpsi := εa / (Gmax + εa) ^ 2
    let cs := εa ^ 3 / (Gmax + εa) ^ 2
    let Kδ := 1 / cpsi + 1
    let rm := 4 * η * Kδ / εa ^ 2
    let rv := 4 * η * Kδ / εa ^ 4
    let Am := 2 * rm / (1 - β)
    let Av := 2 * rv / (1 - β)
    let Cq := (12 * Kδ / (εa ^ 2 * (1 - β) ^ 2) +
               96 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β) ^ 2)) * Lg ^ 2
    let ρ := max (1 - η * μ * cpsi / 2) (1 - (1 - β) / 2)
    let gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ := fun t w j => g w + ξ t w j
    let tr : (Fin T → Ω) → ℕ → AdamWState d := bcAdamWStochTraj β β η lam εa gSt w₀
    let errM : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcMHat β (tr ω) (n + 1) - g (tr ω n).w
    let errV : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcVHat β (tr ω) (n + 1) - vecSq (g (tr ω n).w)
    let qPrev : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 =>
        if h : n < T then bcAdamWExecDirAt β β lam εa n (tr ω n) (gSt n (tr ω n).w (ω ⟨n, h⟩))
        else 0
    let F : (Fin T → Ω) → ℕ → ℝ := fun ω t =>
      (adamwObj L lam εa (tr ω t).w - ΦStar) +
      Am * vecNormSq (errM ω t) + Av * vecNormSq (errV ω t) + 2 * Cq * η ^ 3 * vecNormSq (qPrev ω t)
    let Bnoise : ℕ → ℝ := fun s =>
      (Am + rm) * (1 - bcGamma β s) ^ 2 * σ ^ 2 +
      (Av + rv) * (2 * (1 - bcGamma β s) * σ ^ 4 +
        (1 - bcGamma β s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2)
    η * LPhi ≤ min 1 (cs / 4) →
    4 * Cq * η ^ 2 ≤ min (cs / 4) Kδ →
    η * μ * cpsi ≤ 2 →
    0 < ρ ∧ ρ < 1 ∧
    (∀ ω, ∀ t ≤ T, ∀ i, |(tr ω t).w i| ≤ R) ∧
    (∀ s < T, expProd p (fun ω => F ω (s + 1)) ≤ ρ * expProd p (fun ω => F ω s) + Bnoise s) ∧
    (∀ s ≤ T, expProd p (fun ω => F ω s) ≤
      ρ ^ s * (adamwObj L lam εa w₀ - ΦStar) +
      ∑ k ∈ Finset.range s, ρ ^ (s - 1 - k) * Bnoise k) ∧
    (∀ t₀ ≤ T, β ^ (t₀ + 1) ≤ 1 / 2 → η * μ * cpsi ≤ 1 - β →
      expProd p (fun ω => adamwObj L lam εa (tr ω T).w - ΦStar) ≤
        ρ ^ (T - t₀) * expProd p (fun ω => F ω t₀) +
        (96 * Kδ / (μ * cpsi * εa ^ 2)) * (1 - β) * σ ^ 2 +
        (96 * Kδ / (μ * cpsi * εa ^ 4)) * ((1 - β) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4))

theorem bcAdamWStoch_zero_beta_persistent_bias {η : ℝ} {T : ℕ}
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 1000) (hT : 5 / η ≤ (T : ℝ)) :
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let ξ : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ _ j _ => ![1, -3] j
    let gSt : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ w j i => w i + ξ 0 w j i
    let tr := bcAdamWStochTraj (T := T) 0 0 η 1 1 gSt 0
    expProd p (fun ω => (tr ω T).w 0) ≤ -(1 / 13 : ℝ) ∧
    (1 / 338 : ℝ) ≤ expProd p (fun ω => (1 / 2 : ℝ) * (tr ω T).w 0 ^ 2)

theorem bcAdamWStoch_symmetric_noise_fixed_point_shift :
    let Fdet : ℝ → ℝ := fun w => w + (w - 1) / (|w - 1| + 1)
    let Fsig : ℝ → ℝ := fun w => w + (w - 1) / (Real.sqrt ((w - 1) ^ 2 + 9) + 1)
    (∃ w0 ∈ Ioo (1 / 3 : ℝ) (1 / 2), Fdet w0 = 0) ∧
    (∃ ws ∈ Ioo (0 : ℝ) (1 / 4), Fsig ws = 0) ∧
    (∀ w0 ws : ℝ, w0 ∈ Ioo (1 / 3 : ℝ) (1 / 2) → ws ∈ Ioo (0 : ℝ) (1 / 4) →
      1 / 12 < w0 - ws)

theorem o64_stoch_bc_adamw_witness :
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let L : (Fin 1 → ℝ) → ℝ := fun w => (1 / 2 : ℝ) * w 0 ^ 2
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w i => w i
    let ξ : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ _ j _ => ![1, -3] j
    let gSt : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun t w j => g w + ξ t w j
    let trHalf := bcAdamWStochTraj (T := 100) (1 / 2) (1 / 2) (1 / 10000) 1 1 gSt 0
    let trZero := bcAdamWStochTraj (T := 5000) 0 0 (1 / 1000) 1 1 gSt 0
    (∀ ω, ∀ t ≤ 100, |(trHalf ω t).w 0| ≤ 4 / 5) ∧
    (expProd p (fun ω => (trZero ω 5000).w 0) ≤ -(1 / 13 : ℝ) ∧
      (1 / 338 : ℝ) ≤ expProd p (fun ω => L ((trZero ω 5000).w))) ∧
    (∃ w0 ∈ Ioo (1 / 3 : ℝ) (1 / 2), ∃ ws ∈ Ioo (0 : ℝ) (1 / 4),
      w0 + (w0 - 1) / (|w0 - 1| + 1) = 0 ∧
      ws + (ws - 1) / (Real.sqrt ((ws - 1) ^ 2 + 9) + 1) = 0 ∧
      1 / 12 < w0 - ws)

```

### `O65` — O65 (`O-5` × `O-3` | `O62 × O63 × O64`): — Unequal-`(β₁, β₂)` Stochastic Kingma–Ba Bias-Corrected `AdamW`: — Exact `β₁² ⋚ β₂` Step-Ratio Trichotomy, Sharp `M(κ, Gs, εa)` Box Invari
*File*: `TheoryLab/NNSubRiemannian/O65UnequalBetaStochBCAdamW.lean` (1538 lines | 8 theorems, 13 lemmas, 4 defs)

```lean
theorem ema_ratio_exact_cs {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (g : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (emaM β₁ g k / (1 - β₁ ^ k)) ^ 2 ≤
      (geomSum (β₁ ^ 2 / β₂) k / geomSum β₁ k) *
        (geomSum β₂ k / geomSum β₁ k) *
        (emaV β₂ g k / (1 - β₂ ^ k))

theorem bcAdamWStoch_beta_sq_lt_ratio_bound {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1)
    (hsq : β₁ ^ 2 < β₂)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (ω : Fin T → Ω) (t : ℕ) (ht : t ≤ T) (i : Fin d) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    0 ≤ bcVHat β₂ tr t i ∧ bcMHat β₁ tr t i ^ 2 ≤ bcRatioSup β₁ β₂ * bcVHat β₂ tr t i

theorem bcAdamW_ratio_eq_linear_div {β₁ β₂ : ℝ} (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1)
    (heq : β₂ = β₁ ^ 2) (t : ℕ) :
    let g : ℕ → ℝ := fun j => β₁ ^ j
    let mHat := emaM β₁ g (t + 1) / (1 - β₁ ^ (t + 1))
    let vHat := emaV β₂ g (t + 1) / (1 - β₂ ^ (t + 1))
    (∀ j, 0 < g j ∧ g j ≤ 1) ∧ 0 < vHat ∧
      ((1 - β₁) / (1 + β₁)) * ((t : ℝ) + 1) ≤ mHat ^ 2 / vHat

theorem bcAdamW_ratio_gt_exp_div {β₁ β₂ : ℝ} (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hgt : β₂ < β₁ ^ 2) (t : ℕ) :
    let g : ℕ → ℝ := fun j => if j = 0 then 1 else 0
    let mHat := emaM β₁ g (t + 1) / (1 - β₁ ^ (t + 1))
    let vHat := emaV β₂ g (t + 1) / (1 - β₂ ^ (t + 1))
    (∀ j, 0 ≤ g j ∧ g j ≤ 1) ∧ 0 < vHat ∧
      ((1 - β₁) ^ 2 / (1 - β₂)) * (β₁ ^ 2 / β₂) ^ t ≤ mHat ^ 2 / vHat

theorem bcAdamW_ratio_sub_sharp_impulse {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) :
    let r : ℕ → ℝ := fun t =>
      let g : ℕ → ℝ := fun j => if j = t then 1 else 0
      (emaM β₁ g (t + 1) / (1 - β₁ ^ (t + 1))) ^ 2 /
        (emaV β₂ g (t + 1) / (1 - β₂ ^ (t + 1)))
    (∀ t, r t = ((1 - β₁) ^ 2 / (1 - β₂)) * ((1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) ^ 2)) ∧
      Tendsto r atTop (𝓝 ((1 - β₁) ^ 2 / (1 - β₂)))

theorem bcAdamWStoch_unequal_beta_box_invariant {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa Gs R : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1) (hsq : β₁ ^ 2 < β₂)
    (hlam : 0 < lam) (hεa : 0 < εa) (hGs : 0 ≤ Gs)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    {gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ} {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| ≤ R)
    (hR_gs : Real.sqrt (bcRatioSup β₁ β₂) * Gs /
      (lam * (Gs + Real.sqrt (bcRatioSup β₁ β₂) * εa)) ≤ R)
    (hg_bd : ∀ t w j, (∀ i, |w i| ≤ R) → ∀ i, |gSt t w j i| ≤ Gs)
    (ω : Fin T → Ω) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    ∀ t ≤ T, ∀ i,
      |(tr t).w i| ≤ R ∧
      |bcMHat β₁ tr t i| ≤ Gs ∧
      0 ≤ bcVHat β₂ tr t i ∧ bcVHat β₂ tr t i ≤ Gs ^ 2

theorem bcAdamWStoch_unequal_beta_last_iterate_rate {d T : ℕ} {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1)
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {ξ : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ}
    {β₁ β₂ lam εa G Gs Lg μ ΦStar σ R η : ℝ} {w₀ : Fin d → ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1) (hsq : β₁ ^ 2 < β₂)
    (hlam : 0 < lam) (hεa : 0 < εa)
    (hG : 0 ≤ G) (hGs : 0 ≤ Gs) (hLg : 0 ≤ Lg) (hμ : 0 < μ)
    (hR_nn : 0 ≤ R) (hR_lt : R < 1 / lam)
    (hw₀ : ∀ i, |w₀ i| ≤ R)
    (hR_gs : Real.sqrt (bcRatioSup β₁ β₂) * Gs /
      (lam * (Gs + Real.sqrt (bcRatioSup β₁ β₂) * εa)) ≤ R)
    (hη_pos : 0 < η) (hη_lam : η * lam ≤ 1)
    (hΦ_ge : ∀ w, (∀ i, |w i| ≤ R) → ΦStar ≤ adamwObj L lam εa w)
    (hL_smooth : ∀ w w', (∀ i, |w i| ≤ R) → (∀ i, |w' i| ≤ R) →
      L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w))
    (hg_bound : ∀ w, (∀ i, |w i| ≤ R) → ∀ i, |g w i| ≤ G)
    (hg_lip : ∀ w w', (∀ i, |w i| ≤ R) → (∀ i, |w' i| ≤ R) →
      vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w))
    (hgs_bound : ∀ t w j, (∀ i, |w i| ≤ R) → ∀ i, |g w i + ξ t w j i| ≤ Gs)
    (hξ_mean : ∀ t w i, ∑ j : Ω, p j * ξ t w j i = 0)
    (hξ_var : ∀ t w, ∑ j : Ω, p j * vecNormSq (ξ t w j) ≤ σ ^ 2)
    (hPL : ∀ w, (∀ i, |w i| ≤ R) →
      2 * μ * (adamwObj L lam εa w - ΦStar) ≤ vecNormSq (adamwObjGrad g lam εa w)) :
    let LPhi := Lg + εa * lam / (1 - lam * R) ^ 2
    let Bpsi := εa * lam * R / (1 - lam * R)
    let Gmax := max G Bpsi
    let cpsi := εa / (Gmax + εa) ^ 2
    let cs := εa ^ 3 / (Gmax + εa) ^ 2
    let Kδ := 1 / cpsi + 1
    let rm := 4 * η * Kδ / εa ^ 2
    let rv := 4 * η * Kδ / εa ^ 4
    let Am := 2 * rm / (1 - β₁)
    let Av := 2 * rv / (1 - β₂)
    let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
               96 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
    let ρ := max (1 - η * μ * cpsi / 2) (max (1 - (1 - β₁) / 2) (1 - (1 - β₂) / 2))
    let gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ := fun t w j => g w + ξ t w j
    let tr : (Fin T → Ω) → ℕ → AdamWState d := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀
    let errM : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcMHat β₁ (tr ω) (n + 1) - g (tr ω n).w
    let errV : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcVHat β₂ (tr ω) (n + 1) - vecSq (g (tr ω n).w)
    let qPrev : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 =>
        if h : n < T then bcAdamWExecDirAt β₁ β₂ lam εa n (tr ω n) (gSt n (tr ω n).w (ω ⟨n, h⟩))
        else 0
    let F : (Fin T → Ω) → ℕ → ℝ := fun ω t =>
      (adamwObj L lam εa (tr ω t).w - ΦStar) +
      Am * vecNormSq (errM ω t) + Av * vecNormSq (errV ω t) + 2 * Cq * η ^ 3 * vecNormSq (qPrev ω t)
    let Bnoise : ℕ → ℝ := fun s =>
      (Am + rm) * (1 - bcGamma β₁ s) ^ 2 * σ ^ 2 +
      (Av + rv) * (2 * (1 - bcGamma β₂ s) * σ ^ 4 +
        (1 - bcGamma β₂ s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2)
    η * LPhi ≤ min 1 (cs / 4) →
    4 * Cq * η ^ 2 ≤ min (cs / 4) Kδ →
    η * μ * cpsi ≤ 2 →
    0 < ρ ∧ ρ < 1 ∧
    (∀ ω, ∀ t ≤ T, ∀ i, |(tr ω t).w i| ≤ R) ∧
    (∀ s < T, expProd p (fun ω => F ω (s + 1)) ≤ ρ * expProd p (fun ω => F ω s) + Bnoise s) ∧
    (∀ s ≤ T, expProd p (fun ω => F ω s) ≤
      ρ ^ s * (adamwObj L lam εa w₀ - ΦStar) +
      ∑ k ∈ Finset.range s, ρ ^ (s - 1 - k) * Bnoise k) ∧
    (∀ t₀ ≤ T, β₁ ^ (t₀ + 1) ≤ 1 / 2 → β₂ ^ (t₀ + 1) ≤ 1 / 2 →
      η * μ * cpsi ≤ min (1 - β₁) (1 - β₂) →
      expProd p (fun ω => adamwObj L lam εa (tr ω T).w - ΦStar) ≤
        ρ ^ (T - t₀) * expProd p (fun ω => F ω t₀) +
        (96 * Kδ / (μ * cpsi * εa ^ 2)) * (1 - β₁) * σ ^ 2 +
        (96 * Kδ / (μ * cpsi * εa ^ 4)) * ((1 - β₂) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4))

theorem o65_unequal_beta_stoch_bc_adamw_witness :
    let L : (Fin 1 → ℝ) → ℝ := fun w => (1 / 4 : ℝ) * (w 0) ^ 2
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => (1 / 2 : ℝ) * w 0
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let ξ : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ _ j _ => (![1 / 8, -3 / 8] : Fin 2 → ℝ) j
    let gSt : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun t w j => g w + ξ t w j
    let gDet : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ w _ => g w
    let β₁ : ℝ := 9 / 10
    let β₂ : ℝ := 999 / 1000
    let η : ℝ := 1 / 10 ^ 10
    (∀ ω : Fin 1000 → Fin 2, ∀ t ≤ 1000,
      |(bcAdamWStochTraj β₁ β₂ η 1 1 gSt 0 ω t).w 0| ≤ 11 / 12) ∧
    (expProd p (fun ω : Fin 1000 → Fin 2 =>
        adamwObj L 1 1 (bcAdamWStochTraj β₁ β₂ η 1 1 gDet (fun _ => 1 / 2) ω 1000).w) ≤
      (1 - η / 288) ^ 1000 * adamwObj L 1 1 (fun _ => 1 / 2)) ∧
    (∀ t : ℕ, ((1 : ℝ) / 19) * ((t : ℝ) + 1) ≤
      (emaM (9 / 10) (fun j => (9 / 10 : ℝ) ^ j) (t + 1) / (1 - (9 / 10 : ℝ) ^ (t + 1))) ^ 2 /
      (emaV (81 / 100) (fun j => (9 / 10 : ℝ) ^ j) (t + 1) / (1 - (81 / 100 : ℝ) ^ (t + 1)))) ∧
    (∀ t : ℕ, ((1 : ℝ) / 50) * ((81 : ℝ) / 50) ^ t ≤
      (emaM (9 / 10) (fun j => if j = 0 then (1 : ℝ) else 0) (t + 1) / (1 - (9 / 10 : ℝ) ^ (t + 1))) ^ 2 /
      (emaV (1 / 2) (fun j => if j = 0 then (1 : ℝ) else 0) (t + 1) / (1 - (1 / 2 : ℝ) ^ (t + 1)))) ∧
    Tendsto (fun t : ℕ =>
      let gs : ℕ → ℝ := fun j => if j = t then 1 else 0
      (emaM β₁ gs (t + 1) / (1 - β₁ ^ (t + 1))) ^ 2 /
        (emaV β₂ gs (t + 1) / (1 - β₂ ^ (t + 1)))) atTop (𝓝 10)

```

### `O66` — O66 (`O-5` × `O-3` | `O62 × O64 × O65 × M39`): — Unbounded-Gaussian (`stdGaussMeasure`) Kingma–Ba Bias-Corrected `AdamW`: — Zero-`Gs` `(-κ/λ, κ/λ)` Invariance vs. Positive-Probabil
*File*: `TheoryLab/NNSubRiemannian/O66GaussianUnboundedAdamW.lean` (1157 lines | 15 theorems, 11 lemmas, 4 defs)

```lean
theorem bcAdamW_unbounded_ratio_bound {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1)
    (hsq : β₁ ^ 2 < β₂) (hεa : 0 < εa)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (ω : Fin T → Ω) (t : ℕ) (ht : t + 1 ≤ T) (i : Fin d) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    |bcMHat β₁ tr (t + 1) i / (Real.sqrt (bcVHat β₂ tr (t + 1) i) + εa)| <
      Real.sqrt (bcRatioSup β₁ β₂)

theorem bcAdamW_unbounded_box_invariant {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1)
    (hsq : β₁ ^ 2 < β₂) (hlam : 0 < lam) (hεa : 0 < εa)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| < Real.sqrt (bcRatioSup β₁ β₂) / lam)
    (ω : Fin T → Ω) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    ∀ t ≤ T, ∀ i, |(tr t).w i| < Real.sqrt (bcRatioSup β₁ β₂) / lam

theorem bcAdamW_equal_beta_unbounded_barrier_invariant {d : ℕ} {Ω : Type*} {T : ℕ}
    {β η lam εa : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hεa : 0 < εa)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| < 1 / lam)
    (ω : Fin T → Ω) :
    let tr := bcAdamWStochTraj β β η lam εa gSt w₀ ω
    ∀ t ≤ T, ∀ i, |(tr t).w i| < 1 / lam

theorem stdGaussMeasure_rect_pos {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    0 < (stdGaussMeasure k).real (Set.univ.pi fun i => Set.Icc (a i) (b i))

theorem bcAdamW_unequal_beta_gauss_escape_pos_prob {σ : ℝ} (hσ : 0 < σ) :
    let gSt : ℕ → (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ x _ => σ * x
    let tr : (Fin 2 → ℝ) → ℕ → AdamWState 1 :=
      bcAdamWStochTraj (1 / 10) (99 / 100) 1 1 (1 / 100) gSt (fun _ => 1 / 2)
    0 < (stdGaussMeasure 2).real {z : Fin 2 → ℝ | 1 < |(tr z 2).w 0|}

theorem stdGaussMeasure_any_abs_gt_le {k : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    (stdGaussMeasure k).real {z : Fin k → ℝ | ∃ j : Fin k, M < |z j|} ≤
      2 * (k : ℝ) * Real.exp (-M ^ 2 / 2)

theorem bcAdamW_gauss_hp_box_invariant {d T : ℕ}
    {β₁ β₂ η lam εa G σ M R : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1) (hsq : β₁ ^ 2 < β₂)
    (hlam : 0 < lam) (hεa : 0 < εa) (hG : 0 ≤ G) (hσ : 0 ≤ σ) (hM : 0 ≤ M)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    {g : (Fin d → ℝ) → Fin d → ℝ} {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| ≤ R)
    (hg_bd : ∀ w, (∀ i, |w i| ≤ R) → ∀ i, |g w i| ≤ G)
    (hR_gs : Real.sqrt (bcRatioSup β₁ β₂) * (G + σ * M) /
      (lam * ((G + σ * M) + Real.sqrt (bcRatioSup β₁ β₂) * εa)) ≤ R) :
    let gSt : ℕ → (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ := fun _ w ξ i => g w i + σ * ξ i
    let unpack : (Fin (T * d) → ℝ) → Fin T → Fin d → ℝ := fun z t i => z (flatIdx t i)
    let tr := fun z => bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ (unpack z)
    1 - 2 * ((T * d : ℕ) : ℝ) * Real.exp (-M ^ 2 / 2) ≤
      (stdGaussMeasure (T * d)).real {z : Fin (T * d) → ℝ |
        ∀ t ≤ T, ∀ i,
          |(tr z t).w i| ≤ R ∧
          |bcMHat β₁ (tr z) t i| ≤ G + σ * M ∧
          0 ≤ bcVHat β₂ (tr z) t i ∧ bcVHat β₂ (tr z) t i ≤ (G + σ * M) ^ 2}

theorem gaussBeta0Step_le_div_sigma {a σ εa : ℝ} (hεa : 0 < εa) (ha0 : 0 ≤ a) (haε : a ≤ εa)
    (hσ : 0 < σ) :
    gaussBeta0Step a σ εa ≤ 8 / Real.sqrt (2 * Real.pi) * (a / σ)

theorem tendsto_sigma_mul_gaussBetaInfStep (a εa : ℝ) :
    Tendsto (fun σ : ℝ => σ * gaussBetaInfStep a σ εa) atTop (𝓝 a)

theorem gaussBetaInf_eq_exists_unique {wStar lam εa σ : ℝ}
    (hwS : 0 < wStar) (hlam : 0 < lam) (hεa : 0 < εa) (_hσ : 0 ≤ σ) :
    ∃! w : ℝ, w ∈ Set.Ioo 0 wStar ∧ lam * w = gaussBetaInfStep (wStar - w) σ εa

theorem gaussBetaInf_eq_strictAnti_in_sigma {wStar lam εa σ₁ σ₂ w₁ w₂ : ℝ}
    (hlam : 0 < lam) (hεa : 0 < εa) (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ < σ₂)
    (hw₁ : w₁ ∈ Set.Ioo 0 wStar) (hw₂ : w₂ ∈ Set.Ioo 0 wStar)
    (heq₁ : lam * w₁ = gaussBetaInfStep (wStar - w₁) σ₁ εa)
    (heq₂ : lam * w₂ = gaussBetaInfStep (wStar - w₂) σ₂ εa) :
    w₂ < w₁

theorem gaussBetaInf_eq_sandwich {wStar lam εa σ w : ℝ}
    (hwS : 0 < wStar) (hlam : 0 < lam) (hεa : 0 < εa) (hσ : 0 ≤ σ)
    (hw : w ∈ Set.Ioo 0 wStar)
    (heq : lam * w = gaussBetaInfStep (wStar - w) σ εa) :
    wStar / (1 + lam * (wStar + σ + εa)) ≤ w ∧ w ≤ wStar / (1 + lam * (σ + εa))

theorem bcAdamW_beta_window_tracking {β δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 ≤ δ)
    (g : ℕ → ℝ) (t : ℕ)
    (hlip : ∀ s < t, |g (s + 1) - g s| ≤ δ) :
    |emaM β g (t + 1) / (1 - β ^ (t + 1)) - g t| ≤ β / (1 - β) * δ

theorem bcAdamW_fixed_step_beta_to_one_freeze :
    let g : ℕ → ℝ := fun j => if j = 0 then 1 else 0
    (∀ β ∈ Set.Ico (0 : ℝ) 1, emaM β g 2 / (1 - β ^ 2) = β / (1 + β)) ∧
    Tendsto (fun β : ℝ => emaM β g 2 / (1 - β ^ 2)) (𝓝[<] 1) (𝓝 (1 / 2))

theorem o66_gaussian_unbounded_adamw_witness :
    (∀ (gSt : ℕ → (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ) (ω : Fin 5 → ℝ) (t : ℕ), t ≤ 5 →
      |(bcAdamWStochTraj (9 / 10) (9 / 10) 1 1 (1 / 100) gSt (fun _ => 1 / 2) ω t).w 0| < 1) ∧
    (0 < (stdGaussMeasure 2).real {z : Fin 2 → ℝ |
      1 < |(bcAdamWStochTraj (d

```
