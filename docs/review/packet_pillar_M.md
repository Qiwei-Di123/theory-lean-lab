# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: Macro Effective Theory Layer `M` Deep Audit
> **Primary Audit Criteria**:
> - Evaluate whether the post-NTK/post-Mean-Field macro layer (finite-width operators, representation closure, two-timescale, scaling laws, ICL, RMT) forms a unified first-principles foundation.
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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `8683304`, committed `2027-01-02 13:12:37 +0000`)
- **Generated**: `2027-01-02 13:19 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 380 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `380` Lean files (`415,891` lines), **`2847`** public `theorem` declarations, **`2107`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=62 (Architecture) | `O`=70 (Optimizers) | `D`=63 (Dynamics & Generalization) | `M`=59 (Macro Effective Theory) | Base=95

---
## All 59 Modules in Pillar `M` — Exact Lean Theorem Signatures (Proof Bodies Stripped)

### `M01` — M01 (Macroscopic Effective Theory 1): Finite-Width Intrinsic RMS-to-RMS Operator Geometry
*File*: `TheoryLab/NNSubRiemannian/M01ModularOperatorGeometry.lean` (344 lines | 6 theorems, 5 lemmas, 3 defs)

```lean
theorem rmsOpLe_iff_specLe {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (W : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} :
    RmsOpLe W c ↔ SpecLe W (c * Real.sqrt ((m : ℝ) / (n : ℝ)))

theorem euclidean_unit_isotropic_freezes {N : ℕ} (hN : 0 < N) :
    let c_frob : ℝ := 1 / Real.sqrt (N : ℝ)
    let M_frob : Matrix (Fin N) (Fin N) ℝ := c_frob • (1 : Matrix (Fin N) (Fin N) ℝ)
    let M_rms : Matrix (Fin N) (Fin N) ℝ := (1 : Matrix (Fin N) (Fin N) ℝ)
    (frobInner M_frob M_frob = 1) ∧
    (∀ x : Fin N → ℝ, rmsNormSq (M_frob.mulVec x) = (1 / (N : ℝ)) * rmsNormSq x) ∧
    (RmsOpLe M_rms 1 ∧ ∀ x : Fin N → ℝ, rmsNormSq (M_rms.mulVec x) = rmsNormSq x)

theorem twoLayer_ntk_vs_mup_exact {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    {a : Fin N → ℝ} {x : Fin d → ℝ} {η u : ℝ} (hη : 0 ≤ η)
    (ha : rmsNormSq a = 1) (hx : rmsNormSq x = 1) :
    let G : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun i j => a i * x j
    let s_ntk : ℝ := 1 / Real.sqrt (N : ℝ)
    let ΔW_ntk : Matrix (Fin N) (Fin d) ℝ := ((η / (d : ℝ)) * (s_ntk * u)) • G
    let s_mup : ℝ := 1 / (N : ℝ)
    let ΔW_mup : Matrix (Fin N) (Fin d) ℝ := (((N : ℝ) / (d : ℝ) * η) * (s_mup * u)) • G
    (rmsNormSq (ΔW_ntk.mulVec x) = η ^ 2 * u ^ 2 / (N : ℝ) ∧
     s_ntk * dotProduct a (ΔW_ntk.mulVec x) = η * u) ∧
    (rmsNormSq (ΔW_mup.mulVec x) = η ^ 2 * u ^ 2 ∧
     s_mup * dotProduct a (ΔW_mup.mulVec x) = η * u ∧
     RmsOpLe ΔW_mup (η * |u|))

theorem rmsOpLe_prod_sub {m r n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A ΔA : Matrix (Fin m) (Fin r) ℝ} {B ΔB : Matrix (Fin r) (Fin n) ℝ}
    {a δa b δb : ℝ}
    (hA : RmsOpLe A a) (hΔA : RmsOpLe ΔA δa) (hB : RmsOpLe B b) (hΔB : RmsOpLe ΔB δb) :
    RmsOpLe ((A + ΔA) * (B + ΔB) - A * B) (a * δb + δa * b + δa * δb)

theorem modular_deep_perturbation_bound {dims : ℕ → ℕ} (hdims : ∀ k, 0 < dims k)
    (W ΔW : ∀ k : ℕ, Matrix (Fin (dims (k + 1))) (Fin (dims k)) ℝ) {δ : ℝ}
    (hW : ∀ k, RmsOpLe (W k) 1) (hΔW : ∀ k, RmsOpLe (ΔW k) δ) :
    ∀ L : ℕ,
      RmsOpLe (modProd W L) 1 ∧
      RmsOpLe (modProd (fun k => W k + ΔW k) L - modProd W L) ((1 + δ) ^ L - 1) ∧
      (∀ η : ℝ, 0 ≤ η → 1 ≤ L → δ = η / (L : ℝ) →
        RmsOpLe (modProd (fun k => W k + ΔW k) L - modProd W L) (Real.exp η - 1))

theorem modular_m01_witnesses :
    (let a : Fin 100 → ℝ := fun _ => 1
     let x : Fin 4 → ℝ := fun _ => 1
     rmsNormSq a = 1 ∧ rmsNormSq x = 1) ∧
    ((1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / (100 : ℝ) = 1 / 100)

```

### `M02` — M02 (Macroscopic Effective Theory 2): Representation-Space / Gram-Matrix Order-Parameter Closure
*File*: `TheoryLab/NNSubRiemannian/M02RepresentationClosure.lean` (277 lines | 4 theorems, 1 lemmas, 3 defs)

```lean
theorem rep_gram_exact_closure_ode
    {m r d N : Type*} [Fintype m] [Fintype r] [Fintype d] [Fintype N]
    {W₁ : ℝ → Matrix r d ℝ} {W₂ : ℝ → Matrix m r ℝ} {U : Matrix m d ℝ} {X : Matrix d N ℝ} {t : ℝ}
    (hW₁ : ∀ i j, HasDerivAt (fun s => W₁ s i j) (((W₂ t)ᵀ * U) i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun s => W₂ s i j) ((U * (W₁ t)ᵀ) i j) t) :
    let P := W₂ t * W₁ t
    let M₁ := featGram (W₁ t)
    let M₂ := readoutGram (W₂ t)
    (∀ i j, HasDerivAt (fun s => (W₂ s * W₁ s) i j) ((M₂ * U + U * M₁) i j) t) ∧
    (∀ i j, HasDerivAt (fun s => featGram (W₁ s) i j) ((Uᵀ * P + Pᵀ * U) i j) t) ∧
    (∀ i j, HasDerivAt (fun s => readoutGram (W₂ s) i j) ((U * Pᵀ + P * Uᵀ) i j) t) ∧
    (∀ α β, HasDerivAt (fun s => dataRepKernel (W₁ s) X α β)
      ((Xᵀ * Uᵀ * (P * X) + (P * X)ᵀ * U * X) α β) t)

theorem nfa_agop_exact_identity
    {m r d : Type*} [Fintype m] [Fintype r] [Fintype d]
    (W₁ : Matrix r d ℝ) (W₂ : Matrix m r ℝ) :
    let P := W₂ * W₁
    let M₁ := featGram W₁
    let M₂ := readoutGram W₂
    let C := imbalance W₁ W₂
    (M₁ * M₁ - Pᵀ * P = W₁ᵀ * C * W₁) ∧
    (M₂ * M₂ - P * Pᵀ = -(W₂ * C * W₂ᵀ)) ∧
    (C = 0 → M₁ * M₁ = Pᵀ * P ∧ M₂ * M₂ = P * Pᵀ) ∧
    (Matrix.trace M₁ - Matrix.trace M₂ = Matrix.trace C)

theorem low_rank_data_subspace_invariance
    {m r d : Type*} [Fintype m] [Fintype r] [Fintype d]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {W₁ : ℝ → Matrix r d ℝ} {W₂ : ℝ → Matrix m r ℝ} {U : ℝ → Matrix m d ℝ} {v : d → ℝ}
    (hW₁ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (((W₂ t)ᵀ * U t) i j) t)
    (hUv : ∀ t ∈ s, (U t).mulVec v = 0)
    (hinit : (W₁ t₀).mulVec v = 0) :
    ∀ t ∈ s,
      (W₁ t).mulVec v = 0 ∧
      (featGram (W₁ t)).mulVec v = 0 ∧
      (W₂ t * W₁ t).mulVec v = 0

theorem repClosure_m02_witnesses :
    (let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
     featGram D * featGram D = (D * D)ᵀ * (D * D)) ∧
    (let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
     let W₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
     (featGram W₁ * featGram W₁ - (W₂ * W₁)ᵀ * (W₂ * W₁)) 0 0 = 12 ∧
     Matrix.trace (featGram W₁) - Matrix.trace (readoutGram W₂) = 3)

```

### `M03` — M03 (Macroscopic Effective Theory 3): Fast-Horizontal / Slow-Vertical Two-Timescale Fiber Dynamics
*File*: `TheoryLab/NNSubRiemannian/M03TwoTimescaleFiberDynamics.lean` (290 lines | 3 theorems, 0 lemmas, 0 defs)

```lean
theorem fast_slow_adiabatic_trapping_tube {r r' k : ℝ → ℝ} {k_min ε B : ℝ}
    (hk_min : 0 < k_min) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hk : ∀ t : ℝ, 0 ≤ t → k_min ≤ k t)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt r (r' t) t)
    (hpert : ∀ t : ℝ, 0 ≤ t → |r' t + k t * r t| ≤ ε * B) :
    let R := ε * B / k_min
    (∀ t : ℝ, 0 ≤ t → r t ^ 2 ≤ R ^ 2 + (r 0 ^ 2 - R ^ 2) * Real.exp (-k_min * t)) ∧
    (∀ t : ℝ, 0 ≤ t → r t ^ 2 ≤ r 0 ^ 2 * Real.exp (-k_min * t) + R ^ 2) ∧
    (|r 0| ≤ R → ∀ t : ℝ, 0 ≤ t → |r t| ≤ R)

theorem slow_manifold_effective_shadowing_bound {z zbar v g : ℝ → ℝ} {ε L R₀ : ℝ}
    (hε : 0 < ε) (hL : 0 < L)
    (hinit : z 0 = zbar 0)
    (hz : ∀ t : ℝ, 0 ≤ t → HasDerivAt z (ε * (v (z t) + g t)) t)
    (hzbar : ∀ t : ℝ, 0 ≤ t → HasDerivAt zbar (ε * v (zbar t)) t)
    (hlip : ∀ x y : ℝ, |v x - v y| ≤ L * |x - y|)
    (hg : ∀ t : ℝ, 0 ≤ t → |g t| ≤ R₀) :
    (∀ t : ℝ, 0 ≤ t →
      (z t - zbar t) ^ 2 ≤ (R₀ ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * ε * L * t) - 1)) ∧
    (∀ C_eff τ : ℝ, R₀ = ε * C_eff → 0 ≤ τ →
      (z (τ / ε) - zbar (τ / ε)) ^ 2 ≤
        ε ^ 2 * (C_eff ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * L * τ) - 1))

theorem twoTimescale_m03_witnesses :
    ((1 / 100 : ℝ) * 1 / 2 = 1 / 200) ∧
    ((1 / 100 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ 2 / (3 * (1 : ℝ) ^ 2)) = 1 / 120000)

```

### `M04` — M04 (Macroscopic Effective Theory 4): Structured Data Geometry — Neural Scaling Laws & Signal-vs-Noise Separation
*File*: `TheoryLab/NNSubRiemannian/M04StructuredDataScalingLaws.lean` (518 lines | 4 theorems, 1 lemmas, 1 defs)

```lean
theorem rpow_neg_tail_sum_le {b : ℝ} (hb : 1 < b) {K M : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc K M, ((k : ℝ) ^ (-b)) ≤
      (1 + 1 / (b - 1)) * ((K : ℝ) ^ (-(b - 1)))

theorem spectral_powerlaw_scaling_law {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    let γ : ℝ := (b - 1) / a
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (0 < γ ∧ 0 < c_lo ∧ 0 < c_hi) ∧
    (∀ t : ℝ, 1 ≤ t → ∀ M : ℕ, spectralLoss a b M t ≤ c_hi * t ^ (-γ)) ∧
    (∀ t : ℝ, 1 ≤ t → ∀ M : ℕ, 2 * Nat.ceil (t ^ (1 / a)) ≤ M →
      c_lo * t ^ (-γ) ≤ spectralLoss a b M t)

theorem spiked_signal_before_noise_window {lam_sig lam_noise ε δ : ℝ}
    (hsig : 0 < lam_sig) (hnoise : 0 < lam_noise)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsnr : Real.log (1 / ε) / Real.log (1 / (1 - δ)) ≤ 1 + lam_sig / lam_noise) :
    let t_star : ℝ := Real.log (1 / ε) / (2 * (lam_sig + lam_noise))
    0 < t_star ∧
    Real.exp (-2 * (lam_sig + lam_noise) * t_star) = ε ∧
    1 - Real.exp (-2 * lam_noise * t_star) ≤ δ

theorem scalingLaws_m04_witnesses :
    (((2 : ℝ) - 1) / 1 = 1) ∧
    (((2 : ℝ) - 1) / 2 = 1 / 2) ∧
    (Real.exp (-2 * ((9 : ℝ) + 1) * (1 / 20)) = Real.exp (-1) ∧
     1 - Real.exp (-2 * (1 : ℝ) * (1 / 20)) ≤ 1 / 10)

```

### `M05` — M05 (`M02 × A02`): Nonlinear Representation-Space Closure Residual & Feature-Kernel Alignment
*File*: `TheoryLab/NNSubRiemannian/M05NonlinearRepClosure.lean` (621 lines | 7 theorems, 0 lemmas, 9 defs)

```lean
theorem nonlinear_rep_gram_closure_decomp {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (a : Fin m → ℝ)
    {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : Fin N → ℝ} {t : ℝ}
    (hW : ∀ j k, HasDerivAt (fun s => W s j k) (nlHorizW σ a (W t) X u j k) t)
    (hσ : ∀ j α, DifferentiableAt ℝ σ (nlPreAct (W t) X j α)) :
    let Wt := W t
    let xdot : Fin N → Fin N → ℝ := fun γ α => ∑ k : Fin d, X k γ * X k α
    (∀ k₁ k₂, HasDerivAt (fun s => featGram (W s) k₁ k₂)
      (∑ α : Fin N, u α *
        (X k₁ α * nlInputGrad σ a Wt X α k₂ + nlInputGrad σ a Wt X α k₁ * X k₂ α)) t) ∧
    (∀ α β, HasDerivAt (fun s => nlFeatKernel σ (W s) X α β)
      (∑ γ : Fin N, u γ * (xdot γ α * nlEval σ a Wt X β + xdot γ β * nlEval σ a Wt X α) +
       ∑ γ : Fin N, u γ * (xdot γ α * nlClosureRes σ a Wt X α γ β +
         xdot γ β * nlClosureRes σ a Wt X β γ α)) t)

theorem nonlinear_closure_recovers_m02_linear {m d N : ℕ}
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (u : Fin N → ℝ) :
    let P : Matrix (Fin 1) (Fin d) ℝ := Matrix.of (fun _ => a) * W
    let U : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ k => ∑ α : Fin N, u α * X k α
    (∀ α γ β, nlClosureRes id a W X α γ β = 0) ∧
    (∀ k₁ k₂,
      (∑ α : Fin N, u α *
        (X k₁ α * nlInputGrad id a W X α k₂ + nlInputGrad id a W X α k₁ * X k₂ α)) =
      (Uᵀ * P + Pᵀ * U) k₁ k₂) ∧
    (∀ α β,
      (∑ γ : Fin N, u γ *
        ((∑ k : Fin d, X k γ * X k α) * nlEval id a W X β +
         (∑ k : Fin d, X k γ * X k β) * nlEval id a W X α)) =
      (Xᵀ * Uᵀ * (P * X) + (P * X)ᵀ * U * X) α β)

theorem closure_residual_curv_bounds :
    (∀ {m d N : ℕ} (c : ℝ) (a : Fin m → ℝ)
      (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) (α γ β : Fin N),
      let σc : ℝ → ℝ := fun z => z + (c / 2) * z ^ 2
      nlClosureRes σc a W X α γ β =
        c * ∑ j : Fin m, a j *
          (nlPreAct W X j α + nlPreAct W X j γ + c * nlPreAct W X j α * nlPreAct W X j γ) *
          σc (nlPreAct W X j β)) ∧
    (∀ {m d N : ℕ} (σ : ℝ → ℝ) (L₁ L₂ : ℝ) (a : Fin m → ℝ)
      (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) (α γ β : Fin N),
      Differentiable ℝ (deriv σ) →
      deriv σ 0 = 1 →
      (∀ ξ : ℝ, |deriv σ ξ| ≤ L₁) →
      (∀ ξ : ℝ, |deriv (deriv σ) ξ| ≤ L₂) →
      |nlClosureRes σ a W X α γ β| ≤
        L₁ * L₂ * ∑ j : Fin m, |a j| * (|nlPreAct W X j α| + |nlPreAct W X j γ|) *
          |σ (nlPreAct W X j β)|)

theorem nonlinear_nfa_agop_master_identity {m d N : ℕ} (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    featGram W * featGram W - nlAGOP σ a W X =
      Wᵀ * (nlImbalance a W +
        Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂))) * W

theorem nonlinear_nfa_exact_of_unit_deriv {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hunit : ∀ j α, deriv σ (nlPreAct W X j α) = 1) :
    featGram W * featGram W - nlAGOP σ a W X = Wᵀ * nlImbalance a W * W ∧
    (nlImbalance a W = 0 → featGram W * featGram W = nlAGOP σ a W X)

theorem single_neuron_phomog_nfa_alignment {d N : ℕ} (σ : ℝ → ℝ) (p : ℝ)
    (a : Fin 1 → ℝ) (W : Matrix (Fin 1) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    let δ : ℝ := p * a 0 ^ 2 - ∑ k : Fin d, W 0 k ^ 2
    let rank1 : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k₁ k₂ => W 0 k₁ * W 0 k₂
    featGram W * featGram W = (p * a 0 ^ 2 - δ) • rank1 ∧
    nlAGOP σ a W X = (a 0 ^ 2 * nlDerivCorr σ W X 0 0) • rank1 ∧
    featGram W * featGram W - nlAGOP σ a W X =
      (a 0 ^ 2 * (p - nlDerivCorr σ W X 0 0) - δ) • rank1

theorem nonlinearClosure_m05_witnesses :
    (let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
     let a : Fin 2 → ℝ := ![1, 0]
     let X : Matrix (Fin 2) (Fin 2) ℝ := 1
     let σ₁ : ℝ → ℝ := fun z => z + (1 / 2) * z ^ 2
     nlImbalance a W = 0 ∧
     nlClosureRes id a W X 0 0 0 = 0 ∧
     featGram W * featGram W = nlAGOP id a W X ∧
     nlClosureRes σ₁ a W X 0 0 0 = 9 / 2 ∧
     (featGram W * featGram W - nlAGOP σ₁ a W X) 0 0 = -3 / 2) ∧
    (let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![3, 4]]
     let a : Fin 1 → ℝ := ![5]
     let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![1, 1]]
     let relu : ℝ → ℝ := fun z => max z 0
     nlImbalance a W = 0 ∧
     featGram W * featGram W = nlAGOP relu a W X) ∧
    (let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
     let a : Fin 1 → ℝ := ![1]
     let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 0]]
     let sqAct : ℝ → ℝ := fun z => z ^ 2
     (2 * a 0 ^ 2 - ∑ k : Fin 2, W 0 k ^ 2 = 0) ∧
     (featGram W * featGram W) 0 0 = 2 ∧
     nlAGOP sqAct a W X 0 0 = 10 ∧
     (featGram W * featGram W - nlAGOP sqAct a W X) 0 0 = -8)

```

### `M06` — M06 (Cross-Pillar `M × D` | Fills `M-5` In-Context Learning & Compositional Hierarchy): — Linear/Softmax Attention as Implicit In-Context GD & Exponential Compositional Depth Separ
*File*: `TheoryLab/NNSubRiemannian/M06InContextAndHierarchy.lean` (1401 lines | 9 theorems, 2 lemmas, 16 defs)

```lean
theorem stacked_linear_attention_eq_k_step_precond_gd {d n : ℕ}
    (Q K : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (xq : Fin d → ℝ) (k : ℕ) :
    let w_k := (iclPrecondGD (Qᵀ * K) x y)^[k] 0
    (linAttnStep Q K)^[k] (embedPrompt x y xq 0) =
      embedPrompt x (fun i => y i - w_k ⬝ᵥ x i) xq (-(w_k ⬝ᵥ xq))

theorem softmax_attn_deriv_zero_eq_centered_icl_gd {d n : ℕ} (hn : 0 < n)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (xq : Fin d → ℝ) :
    let yBar : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, y i
    let xBar : Fin d → ℝ := fun j => (n : ℝ)⁻¹ * ∑ i : Fin n, x i j
    softmaxAttnOut 0 x y xq = yBar ∧
    HasDerivAt (fun β : ℝ => softmaxAttnOut β x y xq)
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (y i - yBar) * ((fun j => x i j - xBar j) ⬝ᵥ xq)) 0

theorem icl_optimal_preconditioner_general {d : ℕ}
    {SigmaM SigmaW M M_inv C : Matrix (Fin d) (Fin d) ℝ}
    (hSigSym : SigmaMᵀ = SigmaM) (hSigPD : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (SigmaM *ᵥ v))
    (hMSym : Mᵀ = M) (hMPD : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v))
    (hMMi : M * M_inv = 1) (hMiM : M_inv * M = 1) :
    let Pstar : Matrix (Fin d) (Fin d) ℝ := Cᵀ * M_inv
    (∀ P : Matrix (Fin d) (Fin d) ℝ,
      iclRisk SigmaM SigmaW M C P =
        iclRisk SigmaM SigmaW M C Pstar +
          (SigmaM * ((P - Pstar) * M * (P - Pstar)ᵀ)).trace) ∧
    (iclRisk SigmaM SigmaW M C Pstar = (SigmaM * (SigmaW - Cᵀ * M_inv * C)).trace) ∧
    (∀ P : Matrix (Fin d) (Fin d) ℝ, iclRisk SigmaM SigmaW M C Pstar ≤ iclRisk SigmaM SigmaW M C P) ∧
    (∀ P : Matrix (Fin d) (Fin d) ℝ,
      iclRisk SigmaM SigmaW M C P = iclRisk SigmaM SigmaW M C Pstar ↔ P = Pstar)

theorem icl_anisotropic_gaussian_preconditioner {d : ℕ}
    (lam tau : Fin d → ℝ) (σSq : ℝ)
    (hlam : ∀ j, 0 < lam j) (htau : ∀ j, 0 < tau j) (hσ : 0 ≤ σSq) :
    let SigmaM : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
    let SigmaW : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal tau
    let trSW : ℝ := ∑ k : Fin d, lam k * tau k
    let pStar : ℕ → Fin d → ℝ := fun n j =>
      (n : ℝ) * tau j / (((n : ℝ) + 1) * lam j * tau j + trSW + σSq)
    (∀ n : ℕ, 0 < n →
      let M : Matrix (Fin d) (Fin d) ℝ :=
        (((n : ℝ) + 1) / (n : ℝ)) • (SigmaM * SigmaW * SigmaM) +
          ((trSW + σSq) / (n : ℝ)) • SigmaM
      let C : Matrix (Fin d) (Fin d) ℝ := SigmaM * SigmaW
      ∀ P : Matrix (Fin d) (Fin d) ℝ,
        iclRisk SigmaM SigmaW M C (Matrix.diagonal (pStar n)) ≤ iclRisk SigmaM SigmaW M C P ∧
        (iclRisk SigmaM SigmaW M C P = iclRisk SigmaM SigmaW M C (Matrix.diagonal (pStar n)) ↔
          P = Matrix.diagonal (pStar n))) ∧
    (∀ j : Fin d, Tendsto (fun n : ℕ => pStar n j) atTop (nhds (lam j)⁻¹))

theorem walshChi_orthonormal {d : ℕ} (S T : Finset (Fin d)) :
    cubeMean (fun x => walshChi S x * walshChi T x) = if S = T then 1 else 0

theorem linear_orthogonal_to_compositional_parity {d : ℕ} {S : Finset (Fin d)}
    (hS : 2 ≤ S.card) (c : ℝ) (w : Fin d → ℝ) :
    cubeMean (fun x => (walshChi S x - (c + ∑ i : Fin d, w i * boolSign (x i))) ^ 2) =
      1 + c ^ 2 + ∑ i : Fin d, (w i) ^ 2

theorem kernel_rank_lower_bound_walsh {d r : ℕ}
    (ℐ : Finset (Finset (Fin d)))
    (φ : (Fin d → Bool) → Fin r → ℝ)
    (W : Finset (Fin d) → Fin r → ℝ) :
    (ℐ.card : ℝ) - (r : ℝ) ≤
      ∑ S ∈ ℐ, cubeMean (fun x => (walshChi S x - W S ⬝ᵥ φ x) ^ 2)

theorem two_layer_relu_exact_parity {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) :
    reluParityNet S x = walshChi S x

theorem iclAndHierarchy_m06_witnesses :
    (let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
     let K : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
     let x : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
     let y : Fin 2 → ℝ := ![1, 1]
     let xq : Fin 2 → ℝ := ![1, 1]
     let w₂ := (iclPrecondGD (Qᵀ * K) x y)^[2] 0
     ((linAttnStep Q K)^[2] (embedPrompt x y xq 0)) (Sum.inr ()) (Sum.inr ()) = -(w₂ ⬝ᵥ xq) ∧
     w₂ = ![3 / 4, 7 / 4] ∧
     ((linAttnStep Q K)^[2] (embedPrompt x y xq 0)) (Sum.inr ()) (Sum.inr ()) = -(5 / 2)) ∧
    (let SigmaM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![100, 1]
     let SigmaW : Matrix (Fin 2) (Fin 2) ℝ := 1
     let M_inf : Matrix (Fin 2) (Fin 2) ℝ := SigmaM * SigmaW * SigmaM
     let C_inf : Matrix (Fin 2) (Fin 2) ℝ := SigmaM * SigmaW
     iclRisk SigmaM SigmaW M_inf C_inf (Matrix.diagonal ![1 / 100, 1]) = 0 ∧
     ∀ η : ℝ, (980100 / 1000001 : ℝ) ≤
       iclRisk SigmaM SigmaW M_inf C_inf (η • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    ((∀ (r : ℕ), r ≤ 31 →
        ∀ (φ : (Fin 6 → Bool) → Fin r → ℝ) (W : Finset (Fin 6) → Fin r → ℝ),
          (1 / 2 : ℝ) < (64 : ℝ)⁻¹ *
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin 6))),
              cubeMean (fun x => (walshChi S x - W S ⬝ᵥ φ x) ^ 2)) ∧
     (∀ S : Finset (Fin 6),
        S.card ≤ 6 ∧ ∀ x : Fin 6 → Bool, reluParityNet S x = walshChi S x))

```

### `M07` — M07 (`M03 × D01 × C01` | Upgrades `M-3 → ✅`): High-Dimensional Hilbert/Matrix Fast-Slow Singular Perturbation & Adiabatic Fiber Reduction
*File*: `TheoryLab/NNSubRiemannian/M07HighDimTwoTimescale.lean` (292 lines | 5 theorems, 0 lemmas, 0 defs)

```lean
theorem hilbert_adiabatic_trapping_tube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r r' : ℝ → E} {F : ℝ → E → E} {k_min ε B : ℝ}
    (hk_min : 0 < k_min) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hcoerc : ∀ t : ℝ, 0 ≤ t → k_min * ‖r t‖ ^ 2 ≤ inner ℝ (r t) (F t (r t)))
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt r (r' t) t)
    (hpert : ∀ t : ℝ, 0 ≤ t → ‖r' t + F t (r t)‖ ≤ ε * B) :
    let R := ε * B / k_min
    (∀ t : ℝ, 0 ≤ t → ‖r t‖ ^ 2 ≤ R ^ 2 + (‖r 0‖ ^ 2 - R ^ 2) * Real.exp (-k_min * t)) ∧
    (∀ t : ℝ, 0 ≤ t → ‖r t‖ ^ 2 ≤ ‖r 0‖ ^ 2 * Real.exp (-k_min * t) + R ^ 2) ∧
    (‖r 0‖ ≤ R → ∀ t : ℝ, 0 ≤ t → ‖r t‖ ≤ R)

theorem hilbert_tikhonov_shadowing_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z zbar g : ℝ → E} {v : E → E} {ε L R₀ : ℝ}
    (hε : 0 < ε) (hL : 0 < L)
    (hinit : z 0 = zbar 0)
    (hz : ∀ t : ℝ, 0 ≤ t → HasDerivAt z (ε • (v (z t) + g t)) t)
    (hzbar : ∀ t : ℝ, 0 ≤ t → HasDerivAt zbar (ε • v (zbar t)) t)
    (hlip : ∀ x y : E, ‖v x - v y‖ ≤ L * ‖x - y‖)
    (hg : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ R₀) :
    (∀ t : ℝ, 0 ≤ t →
      ‖z t - zbar t‖ ^ 2 ≤ (R₀ ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * ε * L * t) - 1)) ∧
    (∀ C_eff τ : ℝ, R₀ = ε * C_eff → 0 ≤ τ →
      ‖z (τ / ε) - zbar (τ / ε)‖ ^ 2 ≤
        ε ^ 2 * (C_eff ^ 2 / (3 * L ^ 2)) * (Real.exp (3 * L * τ) - 1))

theorem perturbed_coercive_trapping_tube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r r' : ℝ → E} {F₀ Δ : ℝ → E → E} {k_min δ ε B : ℝ}
    (hδ : δ < k_min) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hcoerc : ∀ t : ℝ, 0 ≤ t → k_min * ‖r t‖ ^ 2 ≤ inner ℝ (r t) (F₀ t (r t)))
    (hΔ : ∀ t : ℝ, 0 ≤ t → ‖Δ t (r t)‖ ≤ δ * ‖r t‖)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt r (r' t) t)
    (hpert : ∀ t : ℝ, 0 ≤ t → ‖r' t + (F₀ t (r t) + Δ t (r t))‖ ≤ ε * B) :
    let R := ε * B / (k_min - δ)
    (∀ t : ℝ, 0 ≤ t → ‖r t‖ ^ 2 ≤ R ^ 2 + (‖r 0‖ ^ 2 - R ^ 2) * Real.exp (-(k_min - δ) * t)) ∧
    (‖r 0‖ ≤ R → ∀ t : ℝ, 0 ≤ t → ‖r t‖ ≤ R)

theorem matrix_imbalance_trapping_tube {r : ℕ}
    {C C' : ℝ → EuclideanSpace ℝ (Fin r × Fin r)} {lam ε B : ℝ}
    (hlam : 0 < lam) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt C (C' t) t)
    (hpert : ∀ t : ℝ, 0 ≤ t → ‖C' t + (2 * lam) • C t‖ ≤ ε * B) :
    let R_C := ε * B / (2 * lam)
    (∀ t : ℝ, 0 ≤ t → ‖C t‖ ^ 2 ≤ R_C ^ 2 + (‖C 0‖ ^ 2 - R_C ^ 2) * Real.exp (-(2 * lam) * t)) ∧
    (‖C 0‖ ≤ R_C → ∀ t : ℝ, 0 ≤ t → ‖C t‖ ≤ R_C)

theorem twoTimescale_highdim_m07_witness :
    (let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
      WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![2 * v 0 - v 1, v 0 + 2 * v 1]
     ∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ v (K v) = 2 * ‖v‖ ^ 2) ∧
    ((1 / 100 : ℝ) * 1 / 2 = 1 / 200) ∧
    ((1 / 100 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ 2 / (3 * (1 : ℝ) ^ 2)) = 1 / 120000)

```

### `M08` — M08 (`M04 × M06 × D05 × D04` | Deepens `M-4`, `M-5`): — Multi-Epoch Data Reuse Saturation Law & Meta-GD Learnability of In-Context Linear Attention
*File*: `TheoryLab/NNSubRiemannian/M08MultiEpochAndICLMetaGD.lean` (476 lines | 6 theorems, 2 lemmas, 4 defs)

```lean
theorem multiEpoch_effData_properties {D R_d : ℝ} (hD : 0 < D) (hRd : 0 < R_d) :
    effData D R_d 1 = D ∧
    effData D R_d (1 + R_d * Real.log 2) = D * (1 + R_d / 2) ∧
    (∀ R : ℝ, HasDerivAt (effData D R_d) (D * Real.exp (-(R - 1) / R_d)) R) ∧
    (∀ R : ℝ, 1 ≤ R → D ≤ effData D R_d R ∧ effData D R_d R < (1 + R_d) * D) ∧
    Tendsto (effData D R_d) atTop (𝓝 ((1 + R_d) * D))

theorem data_constrained_chinchilla_saturation {A B a b N D R_d : ℝ}
    (_hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 1 < b)
    (_hN : 0 < N) (hD : 0 < D) (hRd : 0 < R_d) :
    let floor := A * N ^ (-(b - 1)) + B * ((1 + R_d) * D) ^ (-(b - 1) / a)
    (0 < B * ((1 + R_d) * D) ^ (-(b - 1) / a)) ∧
    (∀ R : ℝ, 1 ≤ R →
      floor < dataConstrainedLoss A B a b N D R_d R ∧
      dataConstrainedLoss A B a b N D R_d R ≤
        A * N ^ (-(b - 1)) + B * D ^ (-(b - 1) / a)) ∧
    Tendsto (dataConstrainedLoss A B a b N D R_d) atTop (𝓝 floor)

theorem iclMetaLoss_quadratic_expansion {d : ℕ}
    (M C_T P H : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M) :
    iclMetaLoss M C_T (P + H) =
      iclMetaLoss M C_T P + frobInner (iclMetaGrad M C_T P) H + (1 / 2 : ℝ) * frobNormSq (H * M)

theorem icl_meta_gd_pl_smooth_convergence {d : ℕ}
    (M C_T P₀ P_star : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian)
    {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (heig : ∀ j : Fin d, μ ≤ hM.eigenvalues j ∧ hM.eigenvalues j ≤ L)
    (hη0 : 0 < η) (hηL : η ≤ 1 / L ^ 2)
    (hPstar : P_star * M = C_T) :
    let P : ℕ → Matrix (Fin d) (Fin d) ℝ :=
      Nat.rec P₀ fun _ Pk => Pk - η • iclMetaGrad M C_T Pk
    (∀ P : Matrix (Fin d) (Fin d) ℝ,
      2 * μ ^ 2 * iclMetaLoss M C_T P ≤ frobNormSq (iclMetaGrad M C_T P) ∧
      frobNormSq (iclMetaGrad M C_T P) ≤ 2 * L ^ 2 * iclMetaLoss M C_T P) ∧
    (∀ P : Matrix (Fin d) (Fin d) ℝ,
      iclMetaLoss M C_T (P - η • iclMetaGrad M C_T P) ≤
        (1 - η * μ ^ 2) ^ 2 * iclMetaLoss M C_T P) ∧
    (∀ n : ℕ,
      iclMetaLoss M C_T (P n) ≤ (1 - η * μ ^ 2) ^ (2 * n) * iclMetaLoss M C_T P₀ ∧
      frobNormSq (P n - P_star) ≤ (2 / μ ^ 2) * (1 - η * μ ^ 2) ^ (2 * n) * iclMetaLoss M C_T P₀) ∧
    Tendsto (fun n => iclMetaLoss M C_T (P n)) atTop (𝓝 0) ∧
    Tendsto (fun n => frobNormSq (P n - P_star)) atTop (𝓝 0)

theorem icl_meta_precond_onestep_exact {d : ℕ}
    (M M_inv C_T P : Matrix (Fin d) (Fin d) ℝ) (hinv : M_inv * M = 1) :
    let P' := P - (P * M - C_T) * M_inv
    P' = C_T * M_inv ∧ iclMetaLoss M C_T P' = 0

theorem multiEpoch_iclMetaGD_m08_witness :
    (effData 1000 4 1 = 1000 ∧
     3500 < effData 1000 4 5 ∧ effData 1000 4 5 < 3600 ∧
     ∀ R : ℝ, 1 ≤ R → effData 1000 4 R < 5000 ∧
       (1 / 5000 : ℝ) < dataConstrainedLoss 1 1 1 2 1000 1000 4 R) ∧
    (let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i => match i with | 0 => 1 | 1 => 10
     let C_T : Matrix (Fin 2) (Fin 2) ℝ := 1
     let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i => match i with | 0 => 0 | 1 => 1 / 10
     iclMetaLoss M C_T P₀ = 1 / 2 ∧
     iclMetaLoss M C_T (P₀ - (1 / 100 : ℝ) • iclMetaGrad M C_T P₀) = 9801 / 20000)

```

### `M09` — M09 (`M06 × M08 × D04 × D05` | Deepens `M-4`, `M-5`): — Finite-Context `Θ(1/n)` In-Context Learning Scaling Law & Multi-Epoch Marginal Efficiency Collapse
*File*: `TheoryLab/NNSubRiemannian/M09FiniteContextICLAndEpochFrontier.lean` (328 lines | 5 theorems, 0 lemmas, 1 defs)

```lean
theorem icl_optimal_risk_exact {d : ℕ} (lam tau : Fin d → ℝ) (σSq : ℝ)
    (hlam : ∀ j, 0 < lam j) (htau : ∀ j, 0 < tau j) (hσ : 0 ≤ σSq) {n : ℕ} (hn : 0 < n) :
    let SigmaM : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
    let SigmaW : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal tau
    let trSW : ℝ := ∑ k : Fin d, lam k * tau k
    let M : Matrix (Fin d) (Fin d) ℝ :=
      (((n : ℝ) + 1) / (n : ℝ)) • (SigmaM * SigmaW * SigmaM) +
        ((trSW + σSq) / (n : ℝ)) • SigmaM
    let C : Matrix (Fin d) (Fin d) ℝ := SigmaM * SigmaW
    let pStar : Fin d → ℝ := fun j =>
      (n : ℝ) * tau j / (((n : ℝ) + 1) * lam j * tau j + trSW + σSq)
    iclRisk SigmaM SigmaW M C (Matrix.diagonal pStar) = iclOptRisk lam tau σSq n

theorem icl_optimal_risk_scaling_and_monotone {d : ℕ} (hd : 0 < d)
    (lam tau : Fin d → ℝ) (σSq : ℝ)
    (hlam : ∀ j, 0 < lam j) (htau : ∀ j, 0 < tau j) (hσ : 0 ≤ σSq) :
    let trSW : ℝ := ∑ k : Fin d, lam k * tau k
    let c_lo : ℝ := ∑ j : Fin d,
      lam j * tau j * (lam j * tau j + trSW + σSq) / (2 * lam j * tau j + trSW + σSq)
    let c_hi : ℝ := ∑ j : Fin d, (lam j * tau j + trSW + σSq)
    0 < c_lo ∧
    (∀ n : ℕ, 0 < iclOptRisk lam tau σSq n) ∧
    (∀ n₁ n₂ : ℕ, n₁ < n₂ → iclOptRisk lam tau σSq n₂ < iclOptRisk lam tau σSq n₁) ∧
    (∀ n : ℕ, 1 ≤ n → c_lo / (n : ℝ) ≤ iclOptRisk lam tau σSq n ∧
      iclOptRisk lam tau σSq n ≤ c_hi / (n : ℝ)) ∧
    Tendsto (iclOptRisk lam tau σSq) atTop (𝓝 0)

theorem icl_isotropic_closed_form {d : ℕ} (lam tau σSq : ℝ) (n : ℕ) :
    iclOptRisk (fun _ : Fin d => lam) (fun _ : Fin d => tau) σSq n =
      (d : ℝ) * lam * tau * (((d : ℝ) + 1) * lam * tau + σSq) /
        (((n : ℝ) + (d : ℝ) + 1) * lam * tau + σSq)

theorem dataConstrainedLoss_epoch_efficiency {A B a b N D R_d : ℝ}
    (_hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 1 < b)
    (_hN : 0 < N) (hD : 0 < D) (hRd : 0 < R_d) :
    let α : ℝ := (b - 1) / a
    let dLdD1 : ℝ := B * α * D ^ (-α - 1)
    (∀ R : ℝ, 1 ≤ R →
      let dLdR : ℝ := B * α * (effData D R_d R) ^ (-α - 1) * (D * Real.exp (-(R - 1) / R_d))
      HasDerivAt (dataConstrainedLoss A B a b N D R_d) (-dLdR) R ∧
      (dLdR / D) / dLdD1 ≤ Real.exp (-(R - 1) / R_d) ∧
      (1 < R → (dLdR / D) / dLdD1 < Real.exp (-(R - 1) / R_d))) ∧
    HasDerivAt (fun D' => dataConstrainedLoss A B a b N D' R_d 1) (-dLdD1) D

theorem icl_epoch_m09_witness :
    (iclOptRisk (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => (1 : ℝ)) 0 1 = 10 / 3 ∧
     iclOptRisk (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => (1 : ℝ)) 0 5 = 2 ∧
     iclOptRisk (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => (1 : ℝ)) 0 15 = 1 ∧
     iclOptRisk (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => (1 : ℝ)) 0 95 = 1 / 5) ∧
    (let α := ((2 : ℝ) - 1) / 1
     let dLdR := 1 * α * (effData 100 4 5) ^ (-α - 1) * (100 * Real.exp (-(5 - 1) / 4))
     let dLdD1 := 1 * α * (100 : ℝ) ^ (-α - 1)
     (dLdR / 100) / dLdD1 < 1 / 2)

```

### `M10` — M10 (`M04 × M08 × M09 × A07` | Deepens `M-4`, `M-5`): — Fixed-FLOP `(N(R), R)` Multi-Epoch Chinchilla Frontier & Exact 2-Layer Induction-Head Copy Mechanism
*File*: `TheoryLab/NNSubRiemannian/M10FixedFlopFrontierAndInductionHead.lean` (572 lines | 5 theorems, 1 lemmas, 8 defs)

```lean
theorem fixedFlopLoss_deriv_and_kkt {A B a b C D R_d R : ℝ}
    (ha : 0 < a) (hb : 1 < b) (hC : 0 < C) (hD : 0 < D) (hRd : 0 < R_d) (hR : 1 ≤ R) :
    HasDerivAt (fixedFlopLoss A B a b C D R_d) (fixedFlopLossDeriv A B a b C D R_d R) R ∧
    (fixedFlopLossDeriv A B a b C D R_d R = 0 ↔
      a * A * (C / (R * D)) ^ (-(b - 1)) =
        B * (effData D R_d R) ^ (-(b - 1) / a) * epochElasticity D R_d R)

theorem epochElasticity_collapse_and_highR_harm {A B a b C D R_d : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 1 < b) (hC : 0 < C) (hD : 0 < D) (hRd : 0 < R_d) :
    epochElasticity D R_d 1 = 1 ∧
    (∀ R : ℝ, 1 ≤ R →
      0 < epochElasticity D R_d R ∧
      epochElasticity D R_d R ≤ R * Real.exp (-(R - 1) / R_d)) ∧
    Tendsto (epochElasticity D R_d) atTop (𝓝 0) ∧
    (∃ R_crit : ℝ, 1 ≤ R_crit ∧ ∀ R : ℝ, R_crit ≤ R →
      0 < fixedFlopLossDeriv A B a b C D R_d R)

theorem induction_head_exact_weight_and_copy {T V : ℕ}
    (tok : Fin T → Fin V) (i j : Fin T)
    (hji : j.val + 1 < i.val)
    (hmatch : tok j = tok i)
    (huniq : ∀ k : Fin T, k.val < i.val → tok k = tok i → k = j) (β : ℝ) :
    let tstar : Fin T := ⟨j.val + 1, by omega⟩
    let S := inductionLogits tok β
    let w := causalWeight S i tstar
    w = Real.exp β / (Real.exp β + (i.val : ℝ)) ∧
    1 - (i.val : ℝ) * Real.exp (-β) ≤ w ∧
    ∑ a : Fin V, (causalSoftmaxAttn S (tokValMat tok) i a - stdBasis (tok tstar) a) ^ 2 ≤
      2 * (1 - w) ^ 2

theorem oneLayer_content_head_fails_copy {T V : ℕ}
    (tok : Fin T → Fin V) (i j : Fin T)
    (hji : j.val + 1 < i.val)
    (hmatch : tok j = tok i)
    (huniq : ∀ k : Fin T, k.val < i.val → tok k = tok i → k = j)
    (hdiff : tok ⟨j.val + 1, by omega⟩ ≠ tok i) (β : ℝ) :
    let tstar : Fin T := ⟨j.val + 1, by omega⟩
    let S1 := contentLogits tok β
    causalWeight S1 i j = Real.exp β / (2 * Real.exp β + ((i.val : ℝ) - 1)) ∧
    causalWeight S1 i i = Real.exp β / (2 * Real.exp β + ((i.val : ℝ) - 1)) ∧
    causalWeight S1 i tstar = 1 / (2 * Real.exp β + ((i.val : ℝ) - 1))

theorem fixedFlop_induction_m10_witness :
    (fixedFlopLossDeriv 1 1 1 2 1000 10 4 1 = -9 / 100 ∧
     0 < fixedFlopLossDeriv 1 1 1 2 1000 10 4 25 ∧
     ∃ Rstar : ℝ, 1 < Rstar ∧ Rstar < 25 ∧
       fixedFlopLossDeriv 1 1 1 2 1000 10 4 Rstar = 0) ∧
    (let tok : Fin 5 → Fin 4 := ![0, 1, 2, 3, 0]
     let β : ℝ := Real.log 100
     causalWeight (inductionLogits tok β) 4 1 = 100 / 104 ∧
     causalWeight (contentLogits tok β) 4 0 = 100 / 203 ∧
     causalWeight (contentLogits tok β) 4 4 = 100 / 203 ∧
     causalWeight (contentLogits tok β) 4 1 = 1 / 203)

```

### `M11` — M11 (`M01 × M02 × M05 × A10` | Deepens `M-1`, `M-2`, `M-3`): — `μP` vs. `NTK` vs. `SP` `abc`-Parametrization Law, Active-Cone `NFA`/`AGOP` Loewner Dominance & `LoRA+` Asymmetric LR
*File*: `TheoryLab/NNSubRiemannian/M11MuPActiveNFAAndLoRAPlus.lean` (333 lines | 5 theorems, 0 lemmas, 10 defs)

```lean
theorem mup_abc_classification (p : ABCParams) :
    (p.initExp = 0 ∧ p.readoutExp = 0 ∧ p.featExp = 0) ↔
      (p.b_v = 1 / 2 - p.a ∧ p.c_v = 1 - p.a ∧ p.c_w = 0 ∧ p.c_v - p.b_v = 1 / 2)

theorem mup_vs_ntk_vs_sp_limits :
    (∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) ^ muPParams.initExp = 1 ∧ (n : ℝ) ^ muPParams.readoutExp = 1 ∧
        (n : ℝ) ^ muPParams.featExp = 1) ∧
      ((n : ℝ) ^ ntkParams.initExp = 1 ∧ (n : ℝ) ^ ntkParams.readoutExp = 1 ∧
        (n : ℝ) ^ ntkParams.featExp = (Real.sqrt (n : ℝ))⁻¹) ∧
      ((n : ℝ) ^ spParams.initExp = 1 ∧ (n : ℝ) ^ spParams.readoutExp = Real.sqrt (n : ℝ) ∧
        (n : ℝ) ^ spParams.featExp = (Real.sqrt (n : ℝ))⁻¹)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ ntkParams.featExp) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ spParams.readoutExp) atTop atTop

theorem activeCone_nfa_and_loewner_dominance {k m d : ℕ}
    (W₂ : Matrix (Fin k) (Fin m) ℝ) (s : Fin m → ℝ) (W₁ : Matrix (Fin m) (Fin d) ℝ) :
    (∀ c : ℝ, (∀ i, s i = 1) → W₂ᵀ * W₂ = c • (1 : Matrix (Fin m) (Fin m) ℝ) →
      agopMat (activeJac W₂ s W₁) = c • nfmMat W₁) ∧
    (∀ L₂ : ℝ, 0 ≤ L₂ → (∀ i, |s i| ≤ 1) →
      (∀ u : Fin m → ℝ, vecL2Sq (W₂.mulVec u) ≤ L₂ * vecL2Sq u) →
      ∀ v : Fin d → ℝ,
        0 ≤ vecDot v ((agopMat (activeJac W₂ s W₁)).mulVec v) ∧
        vecDot v ((agopMat (activeJac W₂ s W₁)).mulVec v) ≤
          L₂ * vecDot v ((nfmMat W₁).mulVec v))

theorem loraplus_asymmetric_lr_ratio {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {σA σB ηB ηA : ℝ} (hσA : 0 < σA) (hσB : 0 < σB)
    (B : Matrix (Fin n) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ)
    (hB : ∀ j k, B j k = σB)
    (hA_row : ∀ k : Fin r, ∑ i : Fin n, A k i = σA)
    (j : Fin n) :
    let dB : Matrix (Fin n) (Fin r) ℝ := fun _ _ => ηB
    let dA : Matrix (Fin r) (Fin n) ℝ := fun _ _ => ηA
    let x : Fin n → ℝ := fun _ => 1
    ((dB * A).mulVec x) j = (r : ℝ) * ηB * σA ∧
    ((B * dA).mulVec x) j = (r : ℝ) * σB * (n : ℝ) * ηA ∧
    ((r : ℝ) * ηB * σA = 1 → (r : ℝ) * σB * (n : ℝ) * ηA = 1 →
      ηB = ((r : ℝ) * σA)⁻¹ ∧ ηA = ((r : ℝ) * σB * (n : ℝ))⁻¹ ∧
      ηB / ηA = (σB / σA) * (n : ℝ))

theorem mup_nfa_loraplus_m11_witness :
    (((100 : ℝ) ^ muPParams.initExp = 1 ∧ (100 : ℝ) ^ muPParams.readoutExp = 1 ∧
        (100 : ℝ) ^ muPParams.featExp = 1) ∧
     ((100 : ℝ) ^ ntkParams.featExp = 1 / 10) ∧
     ((100 : ℝ) ^ spParams.readoutExp = 10)) ∧
    (let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
     let W₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
     let s_on : Fin 2 → ℝ := fun _ => 1
     let s_part : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 0
     let e1 : Fin 2 → ℝ := fun i => match i with | 0 => 0 | 1 => 1
     agopMat (activeJac W₂ s_on W₁) = (4 : ℝ) • nfmMat W₁ ∧
     vecDot e1 ((agopMat (activeJac W₂ s_part W₁)).mulVec e1) = 0 ∧
     0 < 4 * vecDot e1 ((nfmMat W₁).mulVec e1)) ∧
    (let B : Matrix (Fin 1024) (Fin 4) ℝ := fun _ _ => 1
     let A : Matrix (Fin 4) (Fin 1024) ℝ := fun _ _ => 1 / 1024
     let dB : Matrix (Fin 1024) (Fin 4) ℝ := fun _ _ => 1 / 4
     let dA : Matrix (Fin 4) (Fin 1024) ℝ := fun _ _ => 1 / 4096
     let x : Fin 1024 → ℝ := fun _ => 1
     ((1 / 4 : ℝ) / (1 / 4096 : ℝ) = 1024) ∧
     (∀ j : Fin 1024,
       ((dB * A).mulVec x) j = 1 ∧
       ((B * dA).mulVec x) j = 1))

```

### `M12` — M12 (`M04 × M10 × A07` | Deepens `M-4`, `A-5`): — Asymmetric Chinchilla `IsoFLOP` Power Laws & Sparse `MoE` Active-Parameter FLOP Scaling
*File*: `TheoryLab/NNSubRiemannian/M12IsoFLOPAndMoEScaling.lean` (247 lines | 3 theorems, 0 lemmas, 4 defs)

```lean
theorem chinchilla_isoflop_asymmetric_exact {α β A B C : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    let Nstar := chinchillaNStar α β A B C
    let Dstar := chinchillaDStar α β A B C
    (0 < Nstar ∧ 0 < Dstar ∧ 6 * Nstar * Dstar = C) ∧
    (α * A * Nstar ^ (-α) = β * B * Dstar ^ (-β)) ∧
    (β / (α + β) + α / (α + β) = 1 ∧ (β / (α + β) = 1 / 2 ↔ α = β)) ∧
    (∀ N : ℝ, 0 < N →
      let gN := -α * A * N ^ (-α - 1) + β * B * (C / 6) ^ (-β) * N ^ (β - 1)
      HasDerivAt (isoFlopLoss α β A B C) gN N ∧
      (N < Nstar → gN < 0) ∧
      (N = Nstar → gN = 0) ∧
      (Nstar < N → 0 < gN))

theorem sparse_moe_flop_savings {E k : ℕ} (hk : 1 ≤ k) (hkE : k < E)
    {N_shared N_exp D : ℝ} (hsh : 0 ≤ N_shared) (hexp : 0 < N_exp) (hD : 0 < D) :
    ((6 * (N_shared + N_exp) * D) / (6 * (N_shared + ((k : ℝ) / (E : ℝ)) * N_exp) * D) =
      moeFlopSavings E k N_shared N_exp) ∧
    (1 < moeFlopSavings E k N_shared N_exp) ∧
    (moeFlopSavings E k N_shared N_exp ≤ (E : ℝ) / (k : ℝ)) ∧
    (moeFlopSavings E k N_shared N_exp = (E : ℝ) / (k : ℝ) ↔ N_shared = 0)

theorem isoflop_moe_m12_witness :
    (((1 / 2 : ℝ) / (1 / 2 + 1 / 2) = 1 / 2) ∧
     ((1 / 2 : ℝ) / (1 / 3 + 1 / 2) = 3 / 5 ∧ (1 / 3 : ℝ) / (1 / 3 + 1 / 2) = 2 / 5)) ∧
    (moeFlopSavings 8 2 0 100 = 4 ∧
     moeFlopSavings 8 2 20 100 = 8 / 3 ∧
     1 < moeFlopSavings 8 2 20 100 ∧
     moeFlopSavings 8 2 20 100 < 4)

```

### `M13` — M13 (`M04 × M12 × A01 × A04 × A12` | Deepens `M-4`, `M-5`, `A-1`): — Inference-Aware Overtraining Scaling (Llama-3), Best-of-`N` Exact `KL` & `pass@k`, and Quantization Outlier Amp
*File*: `TheoryLab/NNSubRiemannian/M13OvertrainingBoNAndQuant.lean` (551 lines | 4 theorems, 0 lemmas, 8 defs)

```lean
theorem inference_aware_overtraining {α β A B C_tot I : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C_tot) (hI : 0 < I) :
    (∀ N : ℝ, N ≠ 0 → 6 * N * infTokens C_tot I N + 2 * N * I = C_tot) ∧
    (∀ N : ℝ, 0 < N → N < C_tot / (2 * I) →
      0 < infTokens C_tot I N ∧
      HasDerivAt (infAwareLoss α β A B C_tot I) (infAwareLossDeriv α β A B C_tot I N) N) ∧
    (∀ N₁ N₂ : ℝ, 0 < N₁ → N₁ < N₂ → N₂ < C_tot / (2 * I) →
      N₁ * infAwareLossDeriv α β A B C_tot I N₁ <
        N₂ * infAwareLossDeriv α β A B C_tot I N₂) ∧
    (∀ Nstar : ℝ, 0 < Nstar → Nstar < C_tot / (2 * I) →
      infAwareLossDeriv α β A B C_tot I Nstar = 0 →
      let Dstar := infTokens C_tot I Nstar
      (α * A * Nstar ^ (-α) = β * B * Dstar ^ (-β) * (1 + I / (3 * Dstar))) ∧
      (β * B * Dstar ^ (-β) < α * A * Nstar ^ (-α)) ∧
      (∀ N : ℝ, 0 < N → N < Nstar → infAwareLossDeriv α β A B C_tot I N < 0) ∧
      (∀ N : ℝ, Nstar < N → N < C_tot / (2 * I) → 0 < infAwareLossDeriv α β A B C_tot I N)) ∧
    (∀ N₀ D₀ Nstar : ℝ, 0 < N₀ → 0 < D₀ → 6 * N₀ * D₀ = C_tot →
      α * A * N₀ ^ (-α) = β * B * D₀ ^ (-β) →
      N₀ < C_tot / (2 * I) →
      0 < Nstar → Nstar < C_tot / (2 * I) →
      infAwareLossDeriv α β A B C_tot I Nstar = 0 →
      0 < infAwareLossDeriv α β A B C_tot I N₀ ∧
      Nstar < N₀ ∧
      D₀ ^ β / N₀ ^ α < (infTokens C_tot I Nstar) ^ β / Nstar ^ α)

theorem bon_kl_and_pass_at_k :
    (∀ (N : ℕ), 1 ≤ N →
      bonKLAntideriv N 1 = bonKL N ∧
      (∀ u : ℝ, 0 < u →
        HasDerivAt (bonKLAntideriv N)
          ((N : ℝ) * u ^ (N - 1) * Real.log ((N : ℝ) * u ^ (N - 1))) u) ∧
      (bonKL N < bonKL (N + 1))) ∧
    (bonKL 1 = 0 ∧ ∀ N : ℕ, 2 ≤ N → 0 < bonKL N ∧ bonKL N < Real.log (N : ℝ)) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 →
      passAtK p 0 = 0 ∧
      passAtK p 1 = p ∧
      (∀ k : ℕ, 1 ≤ k → 0 < passAtK p k ∧ passAtK p k < 1) ∧
      (∀ k : ℕ, passAtK p k < passAtK p (k + 1)) ∧
      (∀ k : ℕ,
        passAtK p (k + 2) - passAtK p (k + 1) = (1 - p) * (passAtK p (k + 1) - passAtK p k) ∧
        passAtK p (k + 2) - passAtK p (k + 1) < passAtK p (k + 1) - passAtK p k) ∧
      Tendsto (passAtK p) atTop (𝓝 1))

theorem quantization_outlier_amplification {b : ℕ} (hb : 2 ≤ b) {M m κ : ℝ}
    (hM : 0 < M) (hm : 0 < m) (hκ : 1 < κ) :
    (1 ≤ symQuantMax b) ∧
    (∀ x : ℝ, |symQuant b M x - x| ≤ M / (2 * (symQuantMax b : ℝ))) ∧
    (symQuantMax (b + 1) = 2 * symQuantMax b + 1 ∧
      M / (2 * (symQuantMax (b + 1) : ℝ)) < (M / (2 * (symQuantMax b : ℝ))) / 2) ∧
    ((κ * m) / (2 * (symQuantMax b : ℝ)) = κ * (m / (2 * (symQuantMax b : ℝ))) ∧
      m / (2 * (symQuantMax b : ℝ)) < (κ * m) / (2 * (symQuantMax b : ℝ)))

theorem overtraining_bon_quant_m13_witness :
    (0 < infAwareLossDeriv (1 / 2) (1 / 2) 1 1 600 3 10 ∧
      ∀ Nstar : ℝ, 0 < Nstar → Nstar < 600 / (2 * 3) →
        infAwareLossDeriv (1 / 2) (1 / 2) 1 1 600 3 Nstar = 0 →
        Nstar < 10 ∧ 1 < (infTokens 600 3 Nstar) ^ (1 / 2 : ℝ) / Nstar ^ (1 / 2 : ℝ)) ∧
    (bonKL 1 = 0 ∧ bonKL 2 = Real.log 2 - 1 / 2 ∧ 0 < bonKL 2 ∧ bonKL 2 < Real.log 2 ∧
      passAtK (1 / 2) 4 = 15 / 16) ∧
    (symQuantMax 8 = 127 ∧
      (100 : ℝ) / (2 * (symQuantMax 8 : ℝ)) = 50 / 127 ∧
      (1 : ℝ) / 3 < (100 : ℝ) / (2 * (symQuantMax 8 : ℝ)) ∧
      (1 : ℝ) / (2 * (symQuantMax 8 : ℝ)) = 1 / 254)

```

### `M14` — M14 (`M04 × M13 × A01 × A04 × D13` | Deepens `M-4`, `M-5`, `A-1`, `D-4`): — `GRPO` Group-Relative Advantage Invariance, Max-Entropy Ceiling & Exact Bernoulli `Pinsker` Inequality
*File*: `TheoryLab/NNSubRiemannian/M14GRPOEntropyAndPinsker.lean` (453 lines | 4 theorems, 0 lemmas, 6 defs)

```lean
theorem grpo_group_advantage_law {G : ℕ} (hG : 0 < G) (r : Fin G → ℝ) :
    ((∀ c₀ : ℝ, (∀ i, r i = c₀) →
        groupVar r = 0 ∧ groupStd r = 0 ∧ ∀ i, grpoAdv r i = 0)) ∧
    (0 < groupVar r →
      (∑ i : Fin G, grpoAdv r i = 0) ∧
      ((∑ i : Fin G, (grpoAdv r i) ^ 2) / (G : ℝ) = 1) ∧
      (∀ a b : ℝ, 0 < a → grpoAdv (fun i => a * r i + b) = grpoAdv r)) ∧
    (∀ (S : Finset (Fin G)), 0 < S.card → S.card < G →
      let rb : Fin G → ℝ := fun i => if i ∈ S then 1 else 0
      let c : ℝ := (S.card : ℝ)
      (∀ i ∈ S, grpoAdv rb i = Real.sqrt (((G : ℝ) - c) / c)) ∧
      (∀ i ∉ S, grpoAdv rb i = -Real.sqrt (c / ((G : ℝ) - c))))

theorem entropy_uniform_ceiling {K : ℕ} (hK : 0 < K) (p : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin K, p i = 1) :
    (shannonEnt_m14 p = Real.log (K : ℝ) - ∑ i : Fin K, p i * Real.log (p i / (1 / (K : ℝ)))) ∧
    (0 ≤ shannonEnt_m14 p ∧ shannonEnt_m14 p ≤ Real.log (K : ℝ)) ∧
    (shannonEnt_m14 (fun _ : Fin K => 1 / (K : ℝ)) = Real.log (K : ℝ)) ∧
    (shannonEnt_m14 p = Real.log (K : ℝ) ↔ ∀ i, p i = 1 / (K : ℝ))

theorem pinsker_kl_lower_bound {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ klBern p q

theorem grpo_entropy_pinsker_m14_witness :
    (let rb : Fin 4 → ℝ := fun i => if i ∈ ({⟨0, by norm_num⟩} : Finset (Fin 4)) then 1 else 0;
      grpoAdv rb ⟨0, by norm_num⟩ = Real.sqrt 3 ∧
      grpoAdv rb ⟨1, by norm_num⟩ = -Real.sqrt (1 / 3) ∧
      ∑ i : Fin 4, grpoAdv rb i = 0 ∧
      (∑ i : Fin 4, (grpoAdv rb i) ^ 2) / 4 = 1) ∧
    (shannonEnt_m14 (fun _ : Fin 4 => (1 : ℝ) / 4) = Real.log 4 ∧
      shannonEnt_m14 ![1 / 2, 1 / 4, 1 / 8, 1 / 8] < Real.log 4) ∧
    ((1 : ℝ) / 8 ≤ klBern (3 / 4) (1 / 2))

```

### `M15` — M24 (`M13 × M16 × M22 × M23 × D23 × O24 × A23` | Deepens `M-1`, `M-4`, `M-5` — closes Round 15): — Finite-Class `PAC` Generalization Sample Complexity, Sub-Gaussian `Best-of-N` Exp
*File*: `TheoryLab/NNSubRiemannian/M15PACSubGaussianBoNAndUnified.lean` (387 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem pac_finite_class_sample_complexity {H K n : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (hn : 1 ≤ n)
    (p : Fin K → ℝ) (ℓ : Fin H → Fin K → ℝ) (a b ε δ : ℝ)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hab : a < b) (hℓ : ∀ h i, a ≤ ℓ h i ∧ ℓ h i ≤ b)
    (hε : 0 < ε) (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H : ℝ)) + Real.log (1 / δ)) / (2 * ε ^ 2) ≤ (n : ℝ)) :
    let μ : Fin H → ℝ := fun h => ∑ i : Fin K, p i * ℓ h i
    let emp : Fin H → (Fin n → Fin K) → ℝ := fun h x => (∑ j : Fin n, ℓ h (x j)) / (n : ℝ)
    let w : (Fin n → Fin K) → ℝ := fun x => ∏ j : Fin n, p (x j)
    (∑ h : Fin H, ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |emp h x - μ h|), w x ≤ δ) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ∃ h : Fin H, ε ≤ |emp h x - μ h|), w x ≤ δ)

theorem subgaussian_bon_expected_reward_ceiling {K N : ℕ} (hK : 1 ≤ K) (hN : 2 ≤ N)
    (q r : Fin K → ℝ) (a b : ℝ) (hq : ∀ i, 0 < q i) (hsq : ∑ i : Fin K, q i = 1)
    (hab : a < b) (hr : ∀ i : Fin K, a ≤ r i ∧ r i ≤ b) :
    let hNne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let μ := ∑ i : Fin K, q i * r i
    let w : (Fin N → Fin K) → ℝ := fun x => ∏ j : Fin N, q (x j)
    let M : (Fin N → Fin K) → ℝ := fun x => Finset.univ.sup' hNne (fun j => r (x j))
    μ ≤ ∑ x : Fin N → Fin K, w x * M x ∧
    ∑ x : Fin N → Fin K, w x * M x ≤ μ + (b - a) * Real.sqrt (Real.log (N : ℝ) / 2)

theorem unified_round15_rlhf_certificate {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T)
    {ε_ppo G β a b : ℝ} (hε0 : 0 < ε_ppo) (hε1 : ε_ppo < 1) (hG : 0 < G) (hβ : 0 < β)
    (z v q r : Fin K → ℝ) (vMin vMax : ℝ)
    (hv : ∀ i, vMin ≤ v i ∧ v i ≤ vMax)
    (hq : ∀ i, 0 < q i) (hsq : ∑ i : Fin K, q i = 1)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) :
    (Real.sqrt (∑ i : Fin K, (smaxJacApp (smaxVec z) v i) ^ 2) ≤
      (1 / 2) * Real.sqrt (∑ i : Fin K, (v i) ^ 2)) ∧
    (∀ ratio A : ℝ, 0 ≤ A → ppoClip ratio ε_ppo A ≤ (1 + ε_ppo) * A) ∧
    (let ηStar := Real.sqrt (8 * Real.log (K : ℝ) / ((T : ℝ) * G ^ 2))
     Real.log (K : ℝ) / ηStar + (ηStar / 8) * (T : ℝ) * G ^ 2 =
       G * Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2)) ∧
    (0 ≤ cgfVec q r β / β - ∑ i : Fin K, q i * r i ∧
      cgfVec q r β / β - ∑ i : Fin K, q i * r i ≤ β * (b - a) ^ 2 / 8)

theorem pac_bon_unified_m24_witness :
    (∀ (ℓ : Fin 8 → Fin 2 → ℝ), (∀ h i, 0 ≤ ℓ h i ∧ ℓ h i ≤ 1) →
      let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let μ : Fin 8 → ℝ := fun h => ∑ i : Fin 2, p i * ℓ h i
      let emp : Fin 8 → (Fin 12 → Fin 2) → ℝ := fun h x => (∑ j : Fin 12, ℓ h (x j)) / 12
      ∑ x ∈ Finset.univ.filter (fun x : Fin 12 → Fin 2 => ∃ h : Fin 8, (1 / 2 : ℝ) ≤ |emp h x - μ h|),
        ∏ j : Fin 12, p (x j) ≤ 1 / 10) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let r : Fin 2 → ℝ := ![-1, 1]
     let h2 : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
     let h16 : (Finset.univ : Finset (Fin 16)).Nonempty := ⟨0, Finset.mem_univ _⟩
     (0 ≤ ∑ x : Fin 2 → Fin 2, (∏ j : Fin 2, q (x j)) * Finset.univ.sup' h2 (fun j => r (x j)) ∧
       ∑ x : Fin 2 → Fin 2, (∏ j : Fin 2, q (x j)) * Finset.univ.sup' h2 (fun j => r (x j)) ≤
         Real.sqrt (2 * Real.log 2)) ∧
     (0 ≤ ∑ x : Fin 16 → Fin 2, (∏ j : Fin 16, q (x j)) * Finset.univ.sup' h16 (fun j => r (x j)) ∧
       ∑ x : Fin 16 → Fin 2, (∏ j : Fin 16, q (x j)) * Finset.univ.sup' h16 (fun j => r (x j)) ≤
         Real.sqrt (2 * Real.log 16))) ∧
    (ppoClip (3 / 2) (1 / 5) 2 ≤ 12 / 5 ∧
     (let ηStar := Real.sqrt (8 * Real.log 4 / 16)
      Real.log 4 / ηStar + (ηStar / 8) * 16 = Real.sqrt (8 * Real.log 4)) ∧
     (0 ≤ cgfVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![-1, 1] : Fin 2 → ℝ) 1 ∧
      cgfVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![-1, 1] : Fin 2 → ℝ) 1 ≤ 1 / 2))

```

### `M16` — M36 (`M-6` | Level-2 Frontier: Random Matrix Theory & Spiked Spectral Phase Transition): — Rank-1 Spiked Perturbation Secular Law, Exact BBP-Type Outlier Threshold & Eigenvector Ov
*File*: `TheoryLab/NNSubRiemannian/M16SpikedRMTAndBBP.lean` (1440 lines | 6 theorems, 29 lemmas, 15 defs)

```lean
theorem additive_rank1_secular_and_overlap {n : ℕ} (d u : Fin n → ℝ) {θ lam : ℝ}
    (hθ : 0 < θ) (havoid : ∀ i, d i ≠ lam) :
    HasDerivAt (secular d u) (-(secularNegDeriv d u lam)) lam ∧
    ((∃ v : Fin n → ℝ, v ≠ 0 ∧ (diagPlusSpike d u θ).mulVec v = lam • v) ↔
      θ * secular d u lam = 1) ∧
    (∀ v : Fin n → ℝ, v ≠ 0 → (diagPlusSpike d u θ).mulVec v = lam • v →
      dot v u ^ 2 / normSq v = 1 / (θ ^ 2 * secularNegDeriv d u lam)) ∧
    (∀ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 → Qᵀ * Q = 1 →
      let M := Q * Matrix.diagonal d * Qᵀ + θ • Matrix.vecMulVec (Q.mulVec u) (Q.mulVec u)
      ((∃ w : Fin n → ℝ, w ≠ 0 ∧ M.mulVec w = lam • w) ↔ θ * secular d u lam = 1) ∧
      (∀ w : Fin n → ℝ, w ≠ 0 → M.mulVec w = lam • w →
        dot w (Q.mulVec u) ^ 2 / normSq w = 1 / (θ ^ 2 * secularNegDeriv d u lam)))

theorem additive_rank1_outlier_threshold_and_monotonicity {n : ℕ} [NeZero n]
    (d u : Fin n → ℝ) (hu : normSq u = 1) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    let dMax := Finset.univ.sup' hne d
    let dBar := ∑ i : Fin n, u i ^ 2 * d i
    (∀ θ lam : ℝ, 0 < θ → dMax < lam → θ * secular d u lam = 1 →
      dBar + θ ≤ lam ∧ lam ≤ dMax + θ) ∧
    (∀ θ₁ θ₂ lam₁ lam₂ : ℝ, 0 < θ₁ → θ₁ < θ₂ → dMax < lam₁ → dMax < lam₂ →
      θ₁ * secular d u lam₁ = 1 → θ₂ * secular d u lam₂ = 1 → lam₁ < lam₂) ∧
    ((∀ i, d i = dMax → u i = 0) →
      0 < secular d u dMax ∧
      let θc := (secular d u dMax)⁻¹
      0 < θc ∧
      (∀ θ, 0 < θ → θ ≤ θc →
        (¬ ∃ lam > dMax, ∃ v : Fin n → ℝ, v ≠ 0 ∧ (diagPlusSpike d u θ).mulVec v = lam • v) ∧
        (∀ k, d k = dMax →
          (diagPlusSpike d u θ).mulVec (Pi.single k 1 : Fin n → ℝ) =
            dMax • (Pi.single k 1 : Fin n → ℝ) ∧
          dot (Pi.single k 1 : Fin n → ℝ) u = 0)) ∧
      (∀ θ, θc < θ →
        (∃! lam : ℝ, dMax < lam ∧ θ * secular d u lam = 1) ∧
        (∀ lam, dMax < lam → θ * secular d u lam = 1 →
          let v : Fin n → ℝ := fun i => u i / (lam - d i)
          v ≠ 0 ∧ (diagPlusSpike d u θ).mulVec v = lam • v ∧ 0 < dot v u ^ 2 / normSq v))) ∧
    ((∃ i, d i = dMax ∧ u i ≠ 0) →
      ∀ θ, 0 < θ → ∃! lam : ℝ, dMax < lam ∧ θ * secular d u lam = 1)

theorem additive_rank1_cauchy_interlacing {m : ℕ} [NeZero m] (d u : Fin m → ℝ)
    (hstrict : StrictMono d) (hu : ∀ k, u k ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    ∃ lam : Fin m → ℝ,
      (∀ k, d k < lam k) ∧
      (∀ k (hk : k.val + 1 < m), lam k < d ⟨k.val + 1, hk⟩) ∧
      (∀ k, θ * secular d u (lam k) = 1) ∧
      (∀ k, ∃ v : Fin m → ℝ, v ≠ 0 ∧ (diagPlusSpike d u θ).mulVec v = lam k • v)

theorem multiplicative_rank1_secular_and_overlap {n : ℕ} (d u : Fin n → ℝ)
    (hu : normSq u = 1) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    (havoid : ∀ i, d i ≠ lam) :
    ((∃ v : Fin n → ℝ, v ≠ 0 ∧ (multSpike d u θ).mulVec v = lam • v) ↔
      lam * secular d u lam = (1 + θ) / θ) ∧
    (∀ v : Fin n → ℝ, v ≠ 0 → (multSpike d u θ).mulVec v = lam • v →
      dot v u ^ 2 / normSq v =
        1 / ((θ ^ 2 / (1 + θ)) * (lam ^ 2 * secularNegDeriv d u lam) - θ))

theorem mp_stieltjes_and_bbp_phase_transition {γ : ℝ} (hγ : 0 < γ) :
    (∀ g ∈ Set.Ioo (0 : ℝ) 1,
      mpEdgePlus γ ≤ mpZ γ g ∧ (mpZ γ g = mpEdgePlus γ ↔ g = 1 / (1 + Real.sqrt γ)) ∧
      HasDerivAt (mpZ γ) (γ / (1 - g) ^ 2 - 1 / g ^ 2) g) ∧
    (∀ θ, 0 < θ → θ ≤ Real.sqrt γ →
      ¬ ∃ lam > mpEdgePlus γ, lam * mpStieltjes γ lam = (1 + θ) / θ) ∧
    bbpOverlap γ (Real.sqrt γ) = 0 ∧
    (∀ θ, Real.sqrt γ < θ →
      (∃! lam : ℝ, mpEdgePlus γ < lam ∧ lam * mpStieltjes γ lam = (1 + θ) / θ) ∧
      let lam := bbpOutlier γ θ
      let g := mpCompanion γ lam
      mpEdgePlus γ < lam ∧
      lam - mpEdgePlus γ = (θ - Real.sqrt γ) ^ 2 / θ ∧
      g = 1 / (1 + θ) ∧
      lam * mpStieltjes γ lam = (1 + θ) / θ ∧
      (∃ s' : ℝ, HasDerivAt (mpStieltjes γ) s' lam ∧
        -(lam ^ 2 * s') = (1 + θ) ^ 2 / (θ ^ 2 * (1 - γ / θ ^ 2)) ∧
        1 / ((θ ^ 2 / (1 + θ)) * (lam ^ 2 * (-s')) - θ) = bbpOverlap γ θ) ∧
      bbpOverlap γ θ = (-(g) * (γ / (1 - g) ^ 2 - 1 / g ^ 2)) / lam ∧
      0 < bbpOverlap γ θ ∧ bbpOverlap γ θ < 1) ∧
    StrictMonoOn (bbpOverlap γ) (Set.Ioi (Real.sqrt γ)) ∧
    Tendsto (bbpOverlap γ) (nhdsWithin (Real.sqrt γ) (Set.Ioi (Real.sqrt γ))) (nhds 0) ∧
    Tendsto (bbpOverlap γ) atTop (nhds 1)

theorem spiked_rmt_bbp_m36_witness :
    let d : Fin 3 → ℝ := ![4, 1, 0]
    let u : Fin 3 → ℝ := ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2]
    let v : Fin 3 → ℝ := ![0, 6, 5]
    let e0 : Fin 3 → ℝ := ![1, 0, 0]
    normSq u = 1 ∧
    (secular d u 4)⁻¹ = 24 / 7 ∧
    (¬ ∃ lam : ℝ, lam > 4 ∧ ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ (diagPlusSpike d u 3).mulVec w = lam • w) ∧
    (diagPlusSpike d u 3).mulVec e0 = (4 : ℝ) • e0 ∧ dot e0 u = 0 ∧
    (diagPlusSpike d u (60 / 11)).mulVec v = (6 : ℝ) • v ∧
    dot v u ^ 2 / normSq v = 121 / 122 ∧
    (6 : ℝ) * secular d u 6 = (1 + 10) / 10 ∧
    1 / (((10 : ℝ) ^ 2 / (1 + 10)) * ((6 : ℝ) ^ 2 * secularNegDeriv d u 6) - 10) = 11 / 12 ∧
    mpEdgePlus 1 = 4 ∧
    (¬ ∃ lam > 4, lam * mpStieltjes 1 lam = 3) ∧
    bbpOverlap 1 1 = 0 ∧
    bbpOutlier 1 2 = 9 / 2 ∧
    mpCompanion 1 (9 / 2) = 1 / 3 ∧
    mpStieltjes 1 (9 / 2) = 1 / 3 ∧
    bbpOverlap 1 2 = 1 / 2

```

### `M17` — M37 (`M-7` | Level-2 Frontier: Information Theory, Bottleneck & Rate-Distortion): — Gaussian Rate-Distortion Reverse Water-Filling, Shannon Data-Processing Chain Rule — & Exact Inf
*File*: `TheoryLab/NNSubRiemannian/M17RateDistortionAndIB.lean` (611 lines | 4 theorems, 0 lemmas, 7 defs)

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

### `M18` — M38 (`M-8` | Level-2 Frontier: Mean-Field / Wasserstein Gradient Flow & Feature-Learning Bridges): — Entropic Boltzmann-Gibbs Global Optimality, Fenchel-Rockafellar Strong Duality,
*File*: `TheoryLab/NNSubRiemannian/M18MeanFieldEntropicAndMcKeanVlasov.lean` (768 lines | 5 theorems, 4 lemmas, 8 defs)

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

### `M19` — M39 (`M-9` | Level-2 Frontier: Test-Time Scaling, Reasoning Search & Generative Sample-Quality Laws): — Best-of-`N` vs. Verifier Tree Search Scaling, CoT Error vs. Self-Correction 
*File*: `TheoryLab/NNSubRiemannian/M19TestTimeScalingAndDiffusionKL.lean` (1510 lines | 5 theorems, 7 lemmas, 12 defs)

```lean
theorem bestOfN_vs_prm_tree_search_scaling
    (p η δ ε : ℝ) (H : ℕ)
    (hp0 : 0 < p) (hp1 : p < 1) (hH : 1 ≤ H) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (∀ N : ℕ, 1 - η ≤ bonSuccess p H N → (1 - η) * (p ^ H)⁻¹ ≤ (N : ℝ)) ∧
    (∀ N : ℕ, 1 - η ≤ bonSuccess p H N →
      (1 - p ^ H) * (p ^ H)⁻¹ * Real.log (η⁻¹) ≤ (N : ℝ)) ∧
    (∀ N : ℕ, (p ^ H)⁻¹ * Real.log (η⁻¹) ≤ (N : ℝ) → 1 - η ≤ bonSuccess p H N) ∧
    (∀ B : ℕ, p⁻¹ * Real.log ((H : ℝ) / η) ≤ (B : ℝ) → 1 - η ≤ prmSuccess p H B) ∧
    (∀ B : ℕ, bonSuccess p H B ≤ prmSuccess p H B) ∧
    (∀ B : ℕ, 2 ≤ H → 2 ≤ B → bonSuccess p H B < prmSuccess p H B) ∧
    (0 < prmStepPass p δ ε ∧ prmStepPass p δ ε < 1) ∧
    (0 < verifierPrecision p δ ε ∧ verifierPrecision p δ ε ≤ 1) ∧
    (0 < ε → verifierPrecision p δ ε < 1) ∧
    (∀ B : ℕ, noisyPrmSuccess p δ ε H B < (verifierPrecision p δ ε) ^ H) ∧
    Tendsto (fun B : ℕ => noisyPrmSuccess p δ ε H B) atTop (nhds ((verifierPrecision p δ ε) ^ H)) ∧
    ((verifierPrecision p δ ε) ^ H ≤ 1 - η → ∀ B : ℕ, noisyPrmSuccess p δ ε H B < 1 - η) ∧
    (1 - η < (verifierPrecision p δ ε) ^ H →
      ∀ B : ℕ, (prmStepPass p δ ε)⁻¹ * Real.log ((H : ℝ) / (1 - (1 - η) / (verifierPrecision p δ ε) ^ H)) ≤ (B : ℝ) →
        1 - η ≤ noisyPrmSuccess p δ ε H B)

theorem cot_error_vs_self_correction_phase_transition
    (α β p₀ : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let pStar := β / (α + β)
    (∀ t : ℕ, cotAcc α β p₀ t = pStar + (1 - α - β) ^ t * (p₀ - pStar)) ∧
    |1 - α - β| < 1 ∧
    Tendsto (cotAcc α β p₀) atTop (nhds pStar) ∧
    (α + β ≤ 1 → ∀ t : ℕ, |cotAcc α β p₀ (t + 1) - pStar| ≤ |cotAcc α β p₀ t - pStar| ∧
      0 ≤ (cotAcc α β p₀ t - pStar) * (cotAcc α β p₀ (t + 1) - pStar)) ∧
    (1 < α + β → ∀ t : ℕ,
      (cotAcc α β p₀ t - pStar) * (cotAcc α β p₀ (t + 1) - pStar) =
        (1 - α - β) * (cotAcc α β p₀ t - pStar) ^ 2 ∧
      (cotAcc α β p₀ t ≠ pStar → (cotAcc α β p₀ t - pStar) * (cotAcc α β p₀ (t + 1) - pStar) < 0)) ∧
    ((1 / 2 < pStar ↔ α < β) ∧ (pStar = 1 / 2 ↔ α = β) ∧ (pStar < 1 / 2 ↔ β < α)) ∧
    (α < β → ∀ᶠ t in atTop, 1 / 2 < cotAcc α β p₀ t) ∧
    (β < α → ∀ᶠ t in atTop, cotAcc α β p₀ t < 1 / 2) ∧
    (∀ t : ℕ, cotAcc α 0 p₀ t = (1 - α) ^ t * p₀) ∧
    Tendsto (cotAcc α 0 p₀) atTop (nhds 0) ∧
    (0 ≤ p₀ → p₀ ≤ 1 → ∀ t : ℕ, cotAcc α 0 p₀ t ≤ cotAcc α β p₀ t) ∧
    (0 ≤ p₀ → p₀ < 1 → ∀ t : ℕ, 1 ≤ t → cotAcc α 0 p₀ t < cotAcc α β p₀ t) ∧
    (0 ≤ p₀ → p₀ ≤ 1 → ∀ t : ℕ, 2 ≤ t → cotAcc α 0 p₀ t < cotAcc α β p₀ t)

theorem imperfect_verifier_best_of_n_goodhart_ceiling
    (q δ ε : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let sPass := q * (1 - δ) + (1 - q) * ε
    let sFail := 1 - sPass
    let precPass := verifierPrecision q δ ε
    let precFail := q * δ / sFail
    (∀ N : ℕ, 1 ≤ N →
      (q * (1 - δ) * (∑ k ∈ Finset.range N, sFail ^ k)) / (1 - sFail ^ N) = precPass) ∧
    precPass < 1 ∧
    (bonNoisyAcc q δ ε 1 = q) ∧
    (∀ N : ℕ, bonNoisyAcc q δ ε N = precPass - sFail ^ N * (precPass - precFail)) ∧
    Tendsto (bonNoisyAcc q δ ε) atTop (nhds precPass) ∧
    (precPass - q = q * (1 - q) * (1 - δ - ε) / sPass) ∧
    (precPass - precFail = q * (1 - q) * (1 - δ - ε) / (sPass * sFail)) ∧
    (ε < 1 - δ → StrictMono (bonNoisyAcc q δ ε) ∧ ∀ N : ℕ, 1 ≤ N → q ≤ bonNoisyAcc q δ ε N) ∧
    (1 - δ = ε → ∀ N : ℕ, bonNoisyAcc q δ ε N = q) ∧
    (1 - δ < ε → StrictAnti (bonNoisyAcc q δ ε) ∧ precPass < q ∧
      ∀ N : ℕ, 2 ≤ N → bonNoisyAcc q δ ε N < q) ∧
    (q + ε < 1 →
      (q < bonHackAcc q ε 2 ↔ q + 2 * ε < 1) ∧
      (∀ N : ℕ, bonHackAcc q ε N < bonHackAcc q ε (N + 1) ↔
        ((1 - ε) / (1 - q - ε)) ^ N < (q + ε) / ε) ∧
      (∀ N : ℕ, bonHackAcc q ε (N + 1) < bonHackAcc q ε N ↔
        (q + ε) / ε < ((1 - ε) / (1 - q - ε)) ^ N) ∧
      Tendsto (bonHackAcc q ε) atTop (nhds 0) ∧
      (∀ᶠ N in atTop, bonHackAcc q ε N < q) ∧
      Tendsto (bonHackAcc q 0) atTop (nhds 1))

theorem discrete_markov_diffusion_kl_contraction {α : Type*} [Fintype α]
    (K : α → α → ℝ) (ν : α → ℝ) (a : ℝ)
    (hα0 : 0 < a) (hα1 : a < 1)
    (hνnn : ∀ y, 0 ≤ ν y) (hνsum : ∑ y, ν y = 1)
    (hKrow : ∀ x, ∑ y, K x y = 1)
    (hdoeblin : ∀ x y, a * ν y ≤ K x y) :
    (∀ p q : α → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) → ∑ x, p x = 1 → ∑ x, q x = 1 →
      klDiv (markovStep K p) (markovStep K q) ≤ (1 - a) * klDiv p q) ∧
    (∀ p q : α → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) → ∑ x, p x = 1 → ∑ x, q x = 1 →
      (∀ T : ℕ, klDiv ((markovStep K)^[T] p) ((markovStep K)^[T] q) ≤ (1 - a) ^ T * klDiv p q) ∧
      Tendsto (fun T : ℕ => klDiv ((markovStep K)^[T] p) ((markovStep K)^[T] q)) atTop (nhds 0)) ∧
    (∀ β μ v : ℝ, 0 < β → β < 1 → 0 < v →
      gaussKL (Real.sqrt (1 - β) * μ) ((1 - β) * v + β) ≤ (1 - β) * gaussKL μ v) ∧
    (∀ β μ₀ v₀ : ℝ, 0 < β → β < 1 → 0 < v₀ →
      let step : ℝ × ℝ → ℝ × ℝ := fun s => (Real.sqrt (1 - β) * s.1, (1 - β) * s.2 + β)
      (∀ T : ℕ, gaussKL (step^[T] (μ₀, v₀)).1 (step^[T] (μ₀, v₀)).2 ≤
        (1 - β) ^ T * gaussKL μ₀ v₀) ∧
      Tendsto (fun T : ℕ => gaussKL (step^[T] (μ₀, v₀)).1 (step^[T] (μ₀, v₀)).2) atTop (nhds 0))

theorem test_time_scaling_m39_witness :
    (∀ N : ℕ, 3 / 4 ≤ bonSuccess (1 / 2) 6 N → 48 ≤ N ∧ 288 ≤ N * 6) ∧
    (3 / 4 < prmSuccess (1 / 2) 6 7 ∧ 7 * 6 = 42) ∧
    (bonSuccess (1 / 2) 2 2 = 7 / 16 ∧ prmSuccess (1 / 2) 2 2 = 9 / 16) ∧
    (Tendsto (cotAcc (1 / 10) (1 / 5) 0) atTop (nhds (2 / 3)) ∧
      cotAcc (1 / 10) (1 / 5) 0 1 = 1 / 5 ∧
      cotAcc (1 / 10) 0 1 10 = (9 / 10) ^ 10 ∧
      cotAcc (1 / 10) 0 1 10 < 2 / 3) ∧
    (verifierPrecision (1 / 2) (1 / 10) (1 / 5) = 9 / 11 ∧
      verifierPrecision (1 / 2) (3 / 5) (3 / 5) = 2 / 5 ∧
      bonNoisyAcc (1 / 2) (3 / 5) (3 / 5) 2 < 1 / 2) ∧
    (bonHackAcc (1 / 2) (1 / 10) 1 = 1 / 2 ∧
      bonHackAcc (1 / 2) (1 / 10) 2 = 65 / 100 ∧
      bonHackAcc (1 / 2) (1 / 10) 10 < 1 / 2 ∧
      Tendsto (bonHackAcc (1 / 2) (1 / 10)) atTop (nhds 0)) ∧
    (let K : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3 / 4 else 1 / 4
     ∀ p q : Fin 2 → ℝ, (∀ x, 0 < p x) → (∀ x, 0 < q x) → ∑ x, p x = 1 → ∑ x, q x = 1 →
       ∀ T : ℕ, klDiv ((markovStep K)^[T] p) ((markovStep K)^[T] q) ≤ (1 / 2) ^ T * klDiv p q) ∧
    (∀ μ v : ℝ, 0 < v →
      gaussKL (Real.sqrt (3 / 4) * μ) ((3 / 4) * v + 1 / 4) ≤ (3 / 4) * gaussKL μ v)

```

### `M20` — M40 (`M-6` | Level-2 Deepening toward `SOLID`: Random Matrix Theory & Free Probability Macro-Laws): — Wigner Semicircle / Catalan & Free Additive Convolution, Marchenko–Pastur / Na
*File*: `TheoryLab/NNSubRiemannian/M20FreeProbNarayanaWeylDK.lean` (2856 lines | 11 theorems, 7 lemmas, 18 defs)

```lean
theorem card_allDyck_eq_cat (k : ℕ) : (allDyck k).card = cat k

theorem catalan_closed_form (k : ℕ) :
    (k + 1) * cat k = Nat.choose (2 * k) k ∧
    k.factorial * (k + 1).factorial * cat k = (2 * k).factorial

theorem wigner_semicircle_stieltjes_and_free_additivity :
    (∀ k : ℕ, scMoment (2 * k + 1) = 0 ∧ scMoment (2 * k) = cat k) ∧
    (∀ k : ℕ, scMoment (2 * k + 2) = ∑ j : Fin (k + 1), scMoment (2 * j.val) * scMoment (2 * (k - j.val))) ∧
    (∀ v z : ℝ, 0 < v → 2 * Real.sqrt v < z →
      let G := scStieltjesVar v z
      v * G ^ 2 - z * G + 1 = 0 ∧
      0 < G ∧ v * G < Real.sqrt v ∧
      v * G + 1 / G = z ∧
      HasDerivAt (scStieltjesVar v) ((1 - z / Real.sqrt (z ^ 2 - 4 * v)) / (2 * v)) z) ∧
    (∀ z : ℝ, 2 < z →
      scStieltjesNeg z = -scStieltjesVar 1 z ∧
      scStieltjesNeg z ^ 2 + z * scStieltjesNeg z + 1 = 0) ∧
    (∀ v w : ℝ, 0 < v → 0 < w → v * w ^ 2 < 1 →
      scStieltjesVar v (1 / w + scR v w) = w) ∧
    (∀ v₁ v₂ w : ℝ, scR v₁ w + scR v₂ w = scR (v₁ + v₂) w) ∧
    (∀ K : ℕ, ∀ z : ℝ, z ≠ 0 →
      scTrunc K z ^ 2 - z * scTrunc K z + 1 =
        ∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          if K < j + l + 1 then (cat j : ℝ) * (cat l : ℝ) * (z⁻¹) ^ (2 * (j + l + 1)) else 0)

theorem narayana_eq_det_and_dvd (n s : ℕ) (hs : s ≤ n) :
    (n + 1) ∣ Nat.choose (n + 1) (s + 1) * Nat.choose (n + 1) s ∧
    badCount n s ≤ Nat.choose n s ^ 2 ∧
    narayana n s = Nat.choose n s ^ 2 - badCount n s

theorem card_goodPairs_eq_narayana (n s : ℕ) (hs : s ≤ n) :
    (goodPairs n s).card = narayana n s

theorem mpMoment_recurrence (γ : ℝ) (k : ℕ) :
    mpMoment γ (k + 1) =
      γ * (∑ j : Fin (k + 1), mpMoment γ j.val * mpMoment γ (k - j.val)) - (γ - 1) * mpMoment γ k

theorem marchenko_pastur_narayana_and_m36_bridge :
    (∀ k : ℕ, mpMoment 1 k = (cat k : ℝ)) ∧
    (∀ γ : ℝ, ∀ k : ℕ, γ ≠ 0 → 1 ≤ k → γ ^ (k - 1) * mpMoment γ⁻¹ k = mpMoment γ k) ∧
    (∀ γ : ℝ,
      mpMoment γ 1 = 1 ∧
      mpMoment γ 2 = 1 + γ ∧
      mpMoment γ 3 = 1 + 3 * γ + γ ^ 2 ∧
      mpMoment γ 4 = 1 + 6 * γ + 6 * γ ^ 2 + γ ^ 3 ∧
      mpMoment γ 2 - mpMoment γ 1 ^ 2 = γ ∧
      mpMoment γ 3 - 3 * mpMoment γ 2 * mpMoment γ 1 + 2 * mpMoment γ 1 ^ 3 = γ ^ 2 ∧
      mpMoment γ 4 - 4 * mpMoment γ 3 * mpMoment γ 1 + 6 * mpMoment γ 2 * mpMoment γ 1 ^ 2 -
        3 * mpMoment γ 1 ^ 4 = γ ^ 3 + 2 * γ ^ 2) ∧
    (∀ γ : ℝ, 0 < γ →
      (mpMoment γ 3 - 3 * mpMoment γ 2 * mpMoment γ 1 + 2 * mpMoment γ 1 ^ 3) /
        (γ * Real.sqrt γ) = Real.sqrt γ ∧
      (mpMoment γ 3 - 3 * mpMoment γ 2 * mpMoment γ 1 + 2 * mpMoment γ 1 ^ 3) / γ = γ) ∧
    (∀ γ z : ℝ, 0 < γ → M36.mpEdgePlus γ < z →
      let s := M36.mpStieltjes γ z
      γ * z * s ^ 2 - (z + γ - 1) * s + 1 = 0 ∧
      0 < s ∧ γ * s < 1 ∧
      1 / s + mpR γ s = z) ∧
    (∀ γ w : ℝ, 0 < γ → 0 < w → w < 1 / (Real.sqrt γ * (1 + Real.sqrt γ)) →
      M36.mpEdgePlus γ < 1 / w + mpR γ w ∧
      M36.mpStieltjes γ (1 / w + mpR γ w) = w) ∧
    (∀ γ : ℝ, ∀ K : ℕ, ∀ z : ℝ, z ≠ 0 →
      γ * z * mpTrunc γ K z ^ 2 - (z + γ - 1) * mpTrunc γ K z + 1 =
        γ * (∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          if K < j + l + 1 then mpMoment γ j * mpMoment γ l * (z⁻¹) ^ (j + l + 1) else 0) -
        (γ - 1) * mpMoment γ K * (z⁻¹) ^ (K + 1))

theorem exists_sorted_orth_eigen {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), IsOrthEigen A Q lam ∧ Monotone lam

theorem weyl_eigenvalue_stability_and_interlacing {n : ℕ}
    {A E Q_A Q_B : Matrix (Fin n) (Fin n) ℝ} {lamA lamB : Fin n → ℝ}
    (hEA : IsOrthEigen A Q_A lamA) (hMA : Monotone lamA)
    (hEB : IsOrthEigen (A + E) Q_B lamB) (hMB : Monotone lamB) :
    (∀ M : ℝ, OpBound E M → ∀ k : Fin n, |lamB k - lamA k| ≤ M) ∧
    ((∀ v : Fin n → ℝ, 0 ≤ dotProduct v (E.mulVec v)) →
      (∀ k : Fin n, lamA k ≤ lamB k) ∧
      (∀ (r : ℕ) (K : Submodule ℝ (Fin n → ℝ)), n ≤ Module.finrank ℝ K + r →
        (∀ v ∈ K, dotProduct v (E.mulVec v) = 0) →
        ∀ (k : Fin n) (hk : k.val + r < n), lamB k ≤ lamA ⟨k.val + r, hk⟩)) ∧
    (∀ (r : ℕ) (W : Submodule ℝ (Fin n → ℝ)) (μ : ℝ), r ≤ Module.finrank ℝ W →
      (∀ v ∈ W, v ≠ 0 → μ * dotProduct v v < dotProduct v ((A + E).mulVec v)) →
      ∀ k : Fin n, n - r ≤ k.val → μ < lamB k)

theorem davis_kahan_sin_theta {n s r : ℕ}
    {A E : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin s) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    {Λ₁ : Matrix (Fin s) (Fin s) ℝ} {Λ₂ : Matrix (Fin r) (Fin r) ℝ}
    (hA : Aᵀ = A) (hΛ₁_sym : Λ₁ᵀ = Λ₁) (hΛ₂_sym : Λ₂ᵀ = Λ₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hAU : A * U = U * Λ₁) (hBV : (A + E) * V = V * Λ₂) :
    (∀ (Δ : ℝ), 0 < Δ →
      (∀ (Q₁ : Matrix (Fin s) (Fin s) ℝ) (α : Fin s → ℝ)
         (Q₂ : Matrix (Fin r) (Fin r) ℝ) (β : Fin r → ℝ),
        IsOrthEigen Λ₁ Q₁ α → IsOrthEigen Λ₂ Q₂ β →
        (∀ i j, Δ ≤ |β j - α i|)) →
      Δ ^ 2 * (∑ i : Fin s, ∑ j : Fin r, (Uᵀ * V) i j ^ 2) ≤
        ∑ i : Fin s, ∑ j : Fin r, (Uᵀ * E * V) i j ^ 2) ∧
    (∀ (a Δ C_E : ℝ), 0 < Δ →
      (∀ u : Fin s → ℝ, dotProduct u (Λ₁.mulVec u) ≤ a * dotProduct u u) →
      (∀ v : Fin r → ℝ, (a + Δ) * dotProduct v v ≤ dotProduct v (Λ₂.mulVec v)) →
      OpNormLe E C_E →
      OpNormLe (Uᵀ * V) (C_E / Δ) ∧
      ∀ v : Fin r → ℝ, dotProduct ((Uᵀ * V).mulVec v) ((Uᵀ * V).mulVec v) ≤
        (C_E / Δ) ^ 2 * dotProduct v v)

theorem free_prob_narayana_weyl_dk_m40_witness :
    (cat 0 = 1 ∧ cat 1 = 1 ∧ cat 2 = 2 ∧ cat 3 = 5 ∧ cat 4 = 14) ∧
    (scStieltjesVar 1 (5 / 2) = 1 / 2 ∧ scStieltjesNeg (5 / 2) = -(1 / 2) ∧
      scStieltjesVar 1 (5 / 2) ^ 2 - (5 / 2) * scStieltjesVar 1 (5 / 2) + 1 = 0 ∧
      scStieltjesNeg (5 / 2) ^ 2 + (5 / 2) * scStieltjesNeg (5 / 2) + 1 = 0 ∧
      ∀ w : ℝ, scR 2 w + scR 3 w = scR 5 w) ∧
    (mpMoment (1 / 2) 1 = 1 ∧ mpMoment (1 / 2) 2 = 3 / 2 ∧
      mpMoment (1 / 2) 3 = 11 / 4 ∧ mpMoment (1 / 2) 4 = 45 / 8 ∧
      (1 / 2 : ℝ) ^ 2 * mpMoment 2 3 = mpMoment (1 / 2) 3) ∧
    (M36.mpStieltjes 1 (9 / 2) = 1 / 3 ∧ mpR 1 (1 / 3) = 3 / 2 ∧
      1 / (1 / 3 : ℝ) + mpR 1 (1 / 3) = 9 / 2) ∧
    (let Aw : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 3]
     let Ew : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
     Aw + Ew = Matrix.diagonal ![2, 5] ∧ OpBound Ew 2 ∧
       |(2 : ℝ) - 0| = 2 ∧ |(5 : ℝ) - 3| = 2) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
     let E : Matrix (Fin 2) (Fin 2) ℝ := ![![-(1 / 2), 1 / 2], ![1 / 2, 1 / 2]]
     let uperp : Matrix (Fin 2) (Fin 1) ℝ := ![![0], ![1]]
     let vhat : Matrix (Fin 2) (Fin 1) ℝ := ![![1 / Real.sqrt 2], ![1 / Real.sqrt 2]]
     OpNormLe E (1 / Real.sqrt 2) ∧
     A * uperp = 0 ∧ (A + E) * vhat = vhat ∧
     |(uperpᵀ * vhat) 0 0| = 1 / Real.sqrt 2)

```

### `M21` — M41 (`M-7` | Level-2 Deepening toward `SOLID`: Information Theory, Compression & Rate-Distortion): — Blahut–Arimoto Global `O(1/T)` Convergence (Csiszár–Tusnády 1984), — Finite Kra
*File*: `TheoryLab/NNSubRiemannian/M21BlahutArimotoKraftAndLloydMax.lean` (1707 lines | 6 theorems, 0 lemmas, 16 defs)

```lean
theorem blahut_arimoto_alternating_min_and_convergence {m n : ℕ}
    (hn : 0 < n) {p : Fin m → ℝ} (hp : IsSimplex p)
    (d : Fin m → Fin n → ℝ) (β : ℝ)
    {q₀ : Fin n → ℝ} (hq₀ : IsPosSimplex q₀) :
    let qSeq := baSeq p d β q₀
    let QSeq := fun t => baQStep d β (qSeq t)
    let FSeq := fun t => baFreeEnergy p d β (QSeq t) (qSeq (t + 1))
    (∀ t, IsPosSimplex (qSeq t) ∧ ∀ x, IsPosSimplex (QSeq t x)) ∧
    (∀ t Q, (∀ x, IsSimplex (Q x)) →
      baFreeEnergy p d β Q (qSeq t) - baFreeEnergy p d β (QSeq t) (qSeq t) =
        ∑ x : Fin m, p x * klDiv (Q x) (QSeq t x) ∧
      0 ≤ ∑ x : Fin m, p x * klDiv (Q x) (QSeq t x)) ∧
    (∀ t q, IsPosSimplex q →
      baFreeEnergy p d β (QSeq t) q - FSeq t = klDiv (qSeq (t + 1)) q ∧
      0 ≤ klDiv (qSeq (t + 1)) q ∧
      (klDiv (qSeq (t + 1)) q = 0 ↔ q = qSeq (t + 1))) ∧
    (∀ t,
      FSeq t - FSeq (t + 1) =
        ∑ x : Fin m, p x * klDiv (QSeq t x) (QSeq (t + 1) x) +
        klDiv (qSeq (t + 2)) (qSeq (t + 1)) ∧
      FSeq (t + 1) ≤ FSeq t) ∧
    (∀ QStar qStar, (∀ x, IsSimplex (QStar x)) → qStar = baMarg p QStar →
      ∀ t, FSeq t - baFreeEnergy p d β QStar qStar ≤
        klDiv qStar (qSeq t) - klDiv qStar (qSeq (t + 1))) ∧
    (∀ QStar qStar, (∀ x, IsSimplex (QStar x)) → qStar = baMarg p QStar →
      ∀ T : ℕ, 1 ≤ T →
        FSeq (T - 1) - baFreeEnergy p d β QStar qStar ≤ klDiv qStar q₀ / (T : ℝ) ∧
        ((∀ y, q₀ y = (n : ℝ)⁻¹) →
          FSeq (T - 1) - baFreeEnergy p d β QStar qStar ≤ Real.log (n : ℝ) / (T : ℝ))) ∧
    (∀ QStar qStar, (∀ x, IsSimplex (QStar x)) → qStar = baMarg p QStar →
      (∀ t, baFreeEnergy p d β QStar qStar ≤ FSeq t) →
      ∀ t, klDiv qStar (qSeq (t + 1)) ≤ klDiv qStar (qSeq t))

theorem kraft_shannon_source_coding_optimality {n : ℕ} :
    (∀ c : Fin n → List Bool, IsPrefixFree c →
      ∑ i : Fin n, (2 : ℝ)⁻¹ ^ (c i).length ≤ 1) ∧
    (∀ c : Fin n → List Bool, IsUniquelyDecodable c →
      ∑ i : Fin n, (2 : ℝ)⁻¹ ^ (c i).length ≤ 1) ∧
    (∀ p ℓ : Fin n → ℝ, IsSimplex p →
      ∑ i : Fin n, (2 : ℝ) ^ (-ℓ i) ≤ 1 →
      shannonH2 p ≤ ∑ i : Fin n, p i * ℓ i ∧
      (∑ i : Fin n, p i * ℓ i = shannonH2 p ↔
        ∑ i : Fin n, (2 : ℝ) ^ (-ℓ i) = 1 ∧ ∀ i, p i = (2 : ℝ) ^ (-ℓ i))) ∧
    (∀ p : Fin n → ℝ, IsPosSimplex p →
      let ℓ : Fin n → ℕ := fun i => Nat.ceil (-Real.log (p i) / Real.log 2)
      ∑ i : Fin n, (2 : ℝ)⁻¹ ^ ℓ i ≤ 1 ∧
      ∑ i : Fin n, p i * (ℓ i : ℝ) < shannonH2 p + 1)

theorem voronoi_midpoint_iff {c₀ c₁ x : ℝ} (hc : c₀ < c₁) :
    ((x - c₀) ^ 2 ≤ (x - c₁) ^ 2 ↔ x ≤ (c₀ + c₁) / 2) ∧
    ((x - c₀) ^ 2 = (x - c₁) ^ 2 ↔ x = (c₀ + c₁) / 2) ∧
    ((x - c₀) ^ 2 < (x - c₁) ^ 2 ↔ x < (c₀ + c₁) / 2)

theorem centroid_pythagorean_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (w : Fin m → ℝ) (x : Fin m → E)
    (hW : 0 < ∑ i : Fin m, w i) (c : E) :
    let W := ∑ i : Fin m, w i
    let μ := W⁻¹ • ∑ i : Fin m, w i • x i
    (∑ i : Fin m, w i * ‖x i - c‖ ^ 2 =
      ∑ i : Fin m, w i * ‖x i - μ‖ ^ 2 + W * ‖μ - c‖ ^ 2) ∧
    (∑ i : Fin m, w i * ‖x i - μ‖ ^ 2 ≤ ∑ i : Fin m, w i * ‖x i - c‖ ^ 2) ∧
    (∑ i : Fin m, w i * ‖x i - c‖ ^ 2 = ∑ i : Fin m, w i * ‖x i - μ‖ ^ 2 ↔ c = μ)

theorem lloyd_max_optimal_quantization :
    (∀ {m K : ℕ} (w x : Fin m → ℝ) (_hw : ∀ i, 0 ≤ w i)
      (a a' : Fin m → Fin K) (c : Fin K → ℝ),
      (∀ i k, (x i - c (a' i)) ^ 2 ≤ (x i - c k) ^ 2) →
      let c' := clusterCentroid w x a' c
      quantMSE w x a' c ≤ quantMSE w x a c ∧
      quantMSE w x a' c' + ∑ k : Fin K, clusterWt w a' k * (c' k - c k) ^ 2 =
        quantMSE w x a' c ∧
      quantMSE w x a' c' ≤ quantMSE w x a c ∧
      ((∃ k : Fin K, 0 < clusterWt w a' k ∧ c' k ≠ c k) →
        quantMSE w x a' c' < quantMSE w x a c)) ∧
    (∀ {m K : ℕ} (w x : Fin m → ℝ) (_hw : ∀ i, 0 ≤ w i)
      (a : ℕ → Fin m → Fin K) (c : ℕ → Fin K → ℝ),
      (∀ t i k, (x i - c t (a (t + 1) i)) ^ 2 ≤ (x i - c t k) ^ 2) →
      (∀ t, c (t + 1) = clusterCentroid w x (a (t + 1)) (c t)) →
      ∀ t, 0 ≤ quantMSE w x (a t) (c t) ∧
        quantMSE w x (a (t + 1)) (c (t + 1)) ≤ quantMSE w x (a t) (c t)) ∧
    (∀ u Δ c : ℝ, 0 < Δ →
      let mid := u + Δ / 2
      (∫ t in u..(u + Δ), (t - c) ^ 2 = Δ ^ 3 / 12 + Δ * (c - mid) ^ 2) ∧
      (Δ⁻¹ * ∫ t in u..(u + Δ), (t - mid) ^ 2 = Δ ^ 2 / 12)) ∧
    (∀ (a b : ℝ) (K : ℕ), a < b → 1 ≤ K →
      let Δ := (b - a) / (K : ℝ)
      (∑ k : Fin K,
        ∫ t in (a + (k.val : ℝ) * Δ)..(a + ((k.val : ℝ) + 1) * Δ),
          (t - (a + ((k.val : ℝ) + 1 / 2) * Δ)) ^ 2 = (b - a) * Δ ^ 2 / 12) ∧
      ((b - a)⁻¹ * ∑ k : Fin K,
        ∫ t in (a + (k.val : ℝ) * Δ)..(a + ((k.val : ℝ) + 1) * Δ),
          (t - (a + ((k.val : ℝ) + 1 / 2) * Δ)) ^ 2 = Δ ^ 2 / 12) ∧
      (Δ ^ 2 / 12 = (b - a) ^ 2 / (12 * (K : ℝ) ^ 2)))

theorem blahut_kraft_lloyd_m41_witness :
    (∀ β : ℝ, 0 < β →
      let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let d : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 0 else 1
      let qStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let QStar : Fin 2 → Fin 2 → ℝ := fun x y =>
        (if x = y then 1 else Real.exp (-β)) / (1 + Real.exp (-β))
      let fStar : ℝ := -Real.log ((1 + Real.exp (-β)) / 2)
      let q₀ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
      let qSeq := baSeq p d β q₀
      let FSeq := fun t => baFreeEnergy p d β (baQStep d β (qSeq t)) (qSeq (t + 1))
      baFreeEnergy p d β QStar qStar = fStar ∧
      (∀ Q, (∀ x, IsSimplex (Q x)) → fStar ≤ baFreeEnergy p d β Q (baMarg p Q)) ∧
      qSeq 1 0 < 3 / 4 ∧
      FSeq 1 < FSeq 0 ∧
      (∀ T : ℕ, 1 ≤ T → FSeq (T - 1) - fStar ≤ Real.log 2 / (T : ℝ))) ∧
    (let c : Fin 3 → List Bool := ![[false], [true, false], [true, true]]
     let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     IsPrefixFree c ∧
     ∑ i : Fin 3, (2 : ℝ)⁻¹ ^ (c i).length = 1 ∧
     shannonH2 p = 3 / 2 ∧
     ∑ i : Fin 3, p i * ((c i).length : ℝ) = 3 / 2) ∧
    (((1 - 0 : ℝ)⁻¹ * ∑ k : Fin 4,
        ∫ t in ((k.val : ℝ) * (1 / 4))..(((k.val : ℝ) + 1) * (1 / 4)),
          (t - ((k.val : ℝ) + 1 / 2) * (1 / 4)) ^ 2 = 1 / 192) ∧
     (∫ t in (0 : ℝ)..(1 / 4), (t - 1 / 8) ^ 2 = 1 / 768) ∧
     ((1 / 4 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(1 / 4), (t - 1 / 8) ^ 2 = 1 / 192) ∧
     ((1 / 4 : ℝ)⁻¹ * ∑ k : Fin 2,
        ∫ t in ((k.val : ℝ) * (1 / 8))..(((k.val : ℝ) + 1) * (1 / 8)),
          (t - ((k.val : ℝ) + 1 / 2) * (1 / 8)) ^ 2 = 1 / 768)) ∧
    (let w : Fin 4 → ℝ := ![1, 1, 1, 1]
     let x : Fin 4 → ℝ := ![0, 2, 10, 12]
     let a₀ : Fin 4 → Fin 2 := ![0, 0, 0, 0]
     let a₁ : Fin 4 → Fin 2 := ![0, 0, 1, 1]
     let c₀ : Fin 2 → ℝ := ![0, 4]
     let c₁ := clusterCentroid w x a₁ c₀
     c₁ 0 = 1 ∧ c₁ 1 = 11 ∧
     quantMSE w x a₁ c₀ = 104 ∧ quantMSE w x a₁ c₁ = 4 ∧
     quantMSE w x a₁ c₁ < quantMSE w x a₀ c₀)

```

### `M22` — M42 (`M-8` | Level-2 Deepening toward `✅ SOLID`: Mean-Field / Wasserstein Gradient Flow): — Entropic Optimal Transport & Sinkhorn Duality, 1D Gaussian `W₂` Displacement Convexity &
*File*: `TheoryLab/NNSubRiemannian/M22EntropicOTJKOLSIAndGronwall.lean` (2057 lines | 4 theorems, 0 lemmas, 26 defs)

```lean
theorem entropic_ot_sinkhorn_duality_and_limits {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {μ : Fin m → ℝ} {ν : Fin n → ℝ} (hμ : IsPosProb μ) (hν : IsPosProb ν)
    (C : Fin m → Fin n → ℝ) :
    (∀ {ε : ℝ} (_ : 0 < ε) (P : Fin m → Fin n → ℝ) (_ : IsCoupling μ ν P)
        (f : Fin m → ℝ) (g : Fin n → ℝ),
      otPrimal C ε P - otDual μ ν C ε f g = ε * klGen2D P (gibbsKernel C ε f g) ∧
      0 ≤ klGen2D P (gibbsKernel C ε f g) ∧
      (otPrimal C ε P = otDual μ ν C ε f g ↔ P = gibbsKernel C ε f g)) ∧
    (∀ {ε : ℝ} (_ : 0 < ε) (P : Fin m → Fin n → ℝ) (_ : IsCoupling μ ν P)
        (f : Fin m → ℝ) (g : Fin n → ℝ),
      otPrimal C ε P - otDualNorm μ ν C ε f g =
        ε * M38.klDiv (Function.uncurry P) (Function.uncurry (gibbsNorm C ε f g)) ∧
      otDualNorm μ ν C ε f g ≤ otPrimal C ε P ∧
      (otPrimal C ε P = otDualNorm μ ν C ε f g ↔ P = gibbsNorm C ε f g)) ∧
    (∀ {ε : ℝ} (_ : 0 < ε) (fStar : Fin m → ℝ) (gStar : Fin n → ℝ)
        (_ : IsCoupling μ ν (gibbsKernel C ε fStar gStar)),
      otDual μ ν C ε fStar gStar = otPrimal C ε (gibbsKernel C ε fStar gStar) ∧
      otDualNorm μ ν C ε fStar gStar = otPrimal C ε (gibbsKernel C ε fStar gStar) ∧
      ∀ P : Fin m → Fin n → ℝ, IsCoupling μ ν P →
        otPrimal C ε P - otPrimal C ε (gibbsKernel C ε fStar gStar) =
          ε * M38.klDiv (Function.uncurry P) (Function.uncurry (gibbsKernel C ε fStar gStar)) ∧
        otPrimal C ε (gibbsKernel C ε fStar gStar) ≤ otPrimal C ε P ∧
        (otPrimal C ε P = otPrimal C ε (gibbsKernel C ε fStar gStar) ↔
          P = gibbsKernel C ε fStar gStar)) ∧
    (∀ {ε : ℝ} (_ : 0 < ε) (f : Fin m → ℝ) (g : Fin n → ℝ),
      let f' := sinkhornRow μ C ε g
      let K := gibbsKernel C ε f g
      let K' := gibbsKernel C ε f' g
      let r : Fin m → ℝ := fun i => ∑ j : Fin n, K i j
      let Z := ∑ i : Fin m, r i
      (∀ i, ∑ j : Fin n, K' i j = μ i) ∧
      (∑ i : Fin m, ∑ j : Fin n, K' i j = 1) ∧
      otDual μ ν C ε f' g - otDual μ ν C ε f g = ε * klGen1D μ r ∧
      0 ≤ klGen1D μ r ∧
      (otDual μ ν C ε f' g = otDual μ ν C ε f g ↔ ∀ i, r i = μ i) ∧
      otDualNorm μ ν C ε f' g - otDualNorm μ ν C ε f g =
        ε * M38.klDiv μ (fun i => r i / Z) ∧
      0 ≤ M38.klDiv μ (fun i => r i / Z) ∧
      (∀ P : Fin m → Fin n → ℝ, IsCoupling μ ν P →
        klGen2D P K - M38.klDiv (Function.uncurry P) (Function.uncurry K') = klGen1D μ r ∧
        M38.klDiv (Function.uncurry P) (Function.uncurry K') ≤ klGen2D P K)) ∧
    (∀ {ε : ℝ} (_ : 0 < ε) (f : Fin m → ℝ) (g : Fin n → ℝ),
      let g' := sinkhornCol ν C ε f
      let K := gibbsKernel C ε f g
      let K' := gibbsKernel C ε f g'
      let c : Fin n → ℝ := fun j => ∑ i : Fin m, K i j
      let Z := ∑ j : Fin n, c j
      (∀ j, ∑ i : Fin m, K' i j = ν j) ∧
      (∑ i : Fin m, ∑ j : Fin n, K' i j = 1) ∧
      otDual μ ν C ε f g' - otDual μ ν C ε f g = ε * klGen1D ν c ∧
      0 ≤ klGen1D ν c ∧
      (otDual μ ν C ε f g' = otDual μ ν C ε f g ↔ ∀ j, c j = ν j) ∧
      otDualNorm μ ν C ε f g' - otDualNorm μ ν C ε f g =
        ε * M38.klDiv ν (fun j => c j / Z) ∧
      0 ≤ M38.klDiv ν (fun j => c j / Z) ∧
      (∀ P : Fin m → Fin n → ℝ, IsCoupling μ ν P →
        klGen2D P K - M38.klDiv (Function.uncurry P) (Function.uncurry K') = klGen1D ν c ∧
        M38.klDiv (Function.uncurry P) (Function.uncurry K') ≤ klGen2D P K)) ∧
    ((∀ i j, Filter.Tendsto
        (fun ε : ℝ => gibbsNorm C ε (fun a => ε * Real.log (μ a))
          (fun b => ε * Real.log (ν b)) i j)
        Filter.atTop (nhds (prodCoupling μ ν i j))) ∧
      (∀ (MC : ℝ) (_ : ∀ i j, |C i j| ≤ MC) (P : ℝ → Fin m → Fin n → ℝ)
          (_ : ∀ ε : ℝ, 0 < ε → IsCoupling μ ν (P ε))
          (_ : ∀ ε : ℝ, 0 < ε → otPrimal C ε (P ε) ≤ otPrimal C ε (prodCoupling μ ν)),
        (∀ ε : ℝ, 0 < ε →
          M38.klDiv (Function.uncurry (P ε)) (Function.uncurry (prodCoupling μ ν)) ≤
            2 * MC / ε) ∧
        (∀ ε : ℝ, 0 < ε →
          ∑ i : Fin m, ∑ j : Fin n, |P ε i j - prodCoupling μ ν i j| ≤
            2 * Real.sqrt (MC / ε)) ∧
        (∀ i j, Filter.Tendsto (fun ε : ℝ => P ε i j)
          Filter.atTop (nhds (prodCoupling μ ν i j)))))

theorem gaussian_w2_displacement_convexity_and_jko :
    (∀ {k : ℕ} (p z₀ z₁ : Fin k → ℝ) (_ : M38.IsProb p)
        (_ : ∑ i, p i * z₀ i = 0) (_ : ∑ i, p i * z₁ i = 0)
        (_ : ∑ i, p i * (z₀ i) ^ 2 = 1) (_ : ∑ i, p i * (z₁ i) ^ 2 = 1)
        (m₀ σ₀ m₁ σ₁ : ℝ) (_ : 0 < σ₀) (_ : 0 < σ₁),
      gaussW2Sq m₀ σ₀ m₁ σ₁ ≤
        ∑ i, p i * ((m₀ + σ₀ * z₀ i) - (m₁ + σ₁ * z₁ i)) ^ 2 ∧
      (∑ i, p i * ((m₀ + σ₀ * z₀ i) - (m₁ + σ₁ * z₁ i)) ^ 2 = gaussW2Sq m₀ σ₀ m₁ σ₁ ↔
        ∑ i, p i * (z₀ i - z₁ i) ^ 2 = 0)) ∧
    (∀ {lam τ m₀ σ₀ m₁ σ₁ t : ℝ} (_ : 0 < lam) (_ : 0 < τ)
        (_ : 0 < σ₀) (_ : 0 < σ₁) (_ : 0 < t) (_ : t < 1),
      let mt := fun u => (1 - u) * m₀ + u * m₁
      let σt := fun u => (1 - u) * σ₀ + u * σ₁
      let g := fun u => gaussFreeEnergy lam τ (mt u) (σt u)
      let g' := fun u => lam * (mt u * (m₁ - m₀) + σt u * (σ₁ - σ₀)) - τ * (σ₁ - σ₀) / σt u
      0 < σt t ∧
      g t ≤ (1 - t) * g 0 + t * g 1 - (lam / 2) * t * (1 - t) * gaussW2Sq m₀ σ₀ m₁ σ₁ ∧
      ((m₀, σ₀) ≠ (m₁, σ₁) →
        g t < (1 - t) * g 0 + t * g 1 - (lam / 2) * t * (1 - t) * gaussW2Sq m₀ σ₀ m₁ σ₁ ∨
          (σ₀ = σ₁ ∧ m₀ ≠ m₁)) ∧
      HasDerivAt g (g' t) t ∧
      HasDerivAt g' (lam * gaussW2Sq m₀ σ₀ m₁ σ₁ + τ * (σ₁ - σ₀) ^ 2 / (σt t) ^ 2) t) ∧
    (∀ {lam τ η m σ : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < η) (_ : 0 < σ),
      let m' := jkoMean lam η m
      let σ' := jkoStd lam τ η σ
      0 < σ' ∧
      (1 + η * lam) * σ' ^ 2 - σ * σ' - η * τ = 0 ∧
      (∀ m'' σ'' : ℝ, 0 < σ'' →
        ((1 + η * lam) / (2 * η)) * gaussW2Sq m' σ' m'' σ'' ≤
          jkoObj lam τ η m σ m'' σ'' - jkoObj lam τ η m σ m' σ' ∧
        (jkoObj lam τ η m σ m'' σ'' = jkoObj lam τ η m σ m' σ' ↔ m'' = m' ∧ σ'' = σ')) ∧
      gaussFreeEnergy lam τ m' σ' + (1 / (2 * η) + lam / 2) * gaussW2Sq m σ m' σ' ≤
        gaussFreeEnergy lam τ m σ) ∧
    (∀ {lam τ η : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < η),
      let σs := Real.sqrt (τ / lam)
      (0 < σs) ∧
      (∀ m σ : ℝ, 0 < σ →
        (jkoStep lam τ η (m, σ) = (m, σ) ↔ m = 0 ∧ σ = σs)) ∧
      (∀ m σ : ℝ, 0 < σ →
        (lam / 2) * gaussW2Sq 0 σs m σ ≤
          gaussFreeEnergy lam τ m σ - gaussFreeEnergy lam τ 0 σs) ∧
      (∀ m σ : ℝ, 0 < σ →
        let p' := jkoStep lam τ η (m, σ)
        (1 + η * lam + η * lam * σs / p'.2) * (p'.2 - σs) = σ - σs ∧
        gaussW2Sq p'.1 p'.2 0 σs ≤ gaussW2Sq m σ 0 σs / (1 + η * lam) ^ 2 ∧
        (σ ≠ σs → gaussW2Sq p'.1 p'.2 0 σs < gaussW2Sq m σ 0 σs / (1 + η * lam) ^ 2)) ∧
      (∀ (k : ℕ) (m σ : ℝ), 0 < σ →
        let pk := (jkoStep lam τ η)^[k] (m, σ)
        0 < pk.2 ∧
        gaussW2Sq pk.1 pk.2 0 σs ≤ gaussW2Sq m σ 0 σs / (1 + η * lam) ^ (2 * k)))

theorem lsi_kl_decay_and_mckean_vlasov_gronwall :
    (∀ {lam τ m σ : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < σ),
      let σs := Real.sqrt (τ / lam)
      τ * gaussKL m σ σs = gaussFreeEnergy lam τ m σ - gaussFreeEnergy lam τ 0 σs ∧
      0 ≤ gaussKL m σ σs ∧
      (gaussKL m σ σs = 0 ↔ m = 0 ∧ σ = σs) ∧
      2 * (1 / σs ^ 2) * gaussKL m σ σs ≤ gaussFisher m σ σs ∧
      (2 * (1 / σs ^ 2) * gaussKL m σ σs = gaussFisher m σ σs ↔ σ = σs) ∧
      gaussW2Sq m σ 0 σs / 2 ≤ σs ^ 2 * gaussKL m σ σs ∧
      (gaussW2Sq m σ 0 σs / 2 = σs ^ 2 * gaussKL m σ σs ↔ σ = σs)) ∧
    (∀ (kl fish : ℝ → ℝ) {α T : ℝ} (_ : 0 ≤ T)
        (_ : ∀ u ∈ Set.Icc 0 T, HasDerivAt kl (-fish u) u ∧ 2 * α * kl u ≤ fish u),
      kl T ≤ Real.exp (-2 * α * T) * kl 0) ∧
    (∀ {lam τ m₀ σ₀ T : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < σ₀) (_ : 0 ≤ T),
      let σs := Real.sqrt (τ / lam)
      0 < ouStd lam σ₀ σs T ∧
      HasDerivAt (fun u => gaussKL (ouMean lam m₀ u) (ouStd lam σ₀ σs u) σs)
        (-τ * gaussFisher (ouMean lam m₀ T) (ouStd lam σ₀ σs T) σs) T ∧
      gaussKL (ouMean lam m₀ T) (ouStd lam σ₀ σs T) σs ≤
        Real.exp (-2 * lam * T) * gaussKL m₀ σ₀ σs ∧
      gaussW2Sq (ouMean lam m₀ T) (ouStd lam σ₀ σs T) 0 σs / 2 ≤
        σs ^ 2 * Real.exp (-2 * lam * T) * gaussKL m₀ σ₀ σs) ∧
    (∀ {α s : ℝ} (_ : 0 < α) (_ : |s| < 1),
      0 ≤ binKL s ∧
      (binKL s = 0 ↔ s = 0) ∧
      binDirichlet α s - 2 * α * binKL s = -α * Real.log (1 - s ^ 2) ∧
      2 * α * binKL s ≤ binDirichlet α s ∧
      (∀ {T : ℝ}, 0 ≤ T →
        binKL (s * Real.exp (-2 * α * T)) ≤ Real.exp (-2 * α * T) * binKL s)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (_ : 0 < m)
        (b : E → E) (K : E → E → E) {κb L₁ L₂ δ T : ℝ}
        (_ : 0 ≤ L₁) (_ : 0 ≤ L₂) (_ : 0 ≤ δ) (_ : 0 ≤ T)
        (_ : ∀ u v : E, inner ℝ (u - v) (b u - b v) ≤ κb * ‖u - v‖ ^ 2)
        (_ : ∀ u₁ u₂ v₁ v₂ : E, ‖K u₁ u₂ - K v₁ v₂‖ ≤ L₁ * ‖u₁ - v₁‖ + L₂ * ‖u₂ - v₂‖)
        (x y r : ℝ → Fin m → E)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
          HasDerivAt (fun u => x u i)
            (b (x t i) + ((m : ℝ)⁻¹ • ∑ j : Fin m, K (x t i) (x t j)) + r t i) t)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
          HasDerivAt (fun u => y u i)
            (b (y t i) + (m : ℝ)⁻¹ • ∑ j : Fin m, K (y t i) (y t j)) t)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m, ‖r t i‖ ≤ δ),
      let G₀ := 2 * (κb + L₁ + L₂)
      (δ = 0 → particleMSE (x T) (y T) ≤ Real.exp (G₀ * T) * particleMSE (x 0) (y 0)) ∧
      (∀ μ : ℝ, 0 < μ → G₀ + μ ≠ 0 →
        particleMSE (x T) (y T) ≤
          Real.exp ((G₀ + μ) * T) * particleMSE (x 0) (y 0) +
            (δ ^ 2 / (μ * (G₀ + μ))) * (Real.exp ((G₀ + μ) * T) - 1)) ∧
      (∀ c μ : ℝ, 0 < c → 0 < μ → G₀ + μ = -2 * c →
        particleMSE (x T) (y T) ≤
          Real.exp (-2 * c * T) * particleMSE (x 0) (y 0) + δ ^ 2 / (2 * c * μ)))

theorem ot_jko_lsi_m42_witness :
    (let μ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let C : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
     let f : Fin 2 → ℝ := ![1, 0]
     let g : Fin 2 → ℝ := ![0, 0]
     let f' := sinkhornRow μ C 1 g
     (∀ i, ∑ j : Fin 2, gibbsKernel C 1 f' g i j = μ i) ∧
     otDual μ ν C 1 f g < otDual μ ν C 1 f' g) ∧
    (let p' := jkoStep 1 1 1 (2, 2)
     p'.1 = 1 ∧ 1 < p'.2 ∧ p'.2 < 2 ∧ gaussW2Sq p'.1 p'.2 0 1 < gaussW2Sq 2 2 0 1 / 4) ∧
    (0 < gaussKL 1 2 1 ∧
     gaussKL (ouMean 1 1 1) (ouStd 1 2 1 1) 1 ≤ Real.exp (-2) * gaussKL 1 2 1 ∧
     0 < binKL (1 / 2) ∧
     binKL ((1 / 2) * Real.exp (-2)) ≤ Real.exp (-2) * binKL (1 / 2)) ∧
    (let x : ℝ → Fin 2 → ℝ := fun t i =>
       if i = 0 then Real.exp (-(5 / 2 : ℝ) * t) else -Real.exp (-(5 / 2 : ℝ) * t)
     let y : ℝ → Fin 2 → ℝ := fun _ _ => 0
     particleMSE (x 1) (y 1) ≤ Real.exp (-2) * particleMSE (x 0) (y 0))

```

### `M23` — M43 (`M-9` | Level-2 Deepening): Condorcet Majority Vote & Branching-Tree Phase Transition, — UCB1 / PUCT MCTS Regret & `d`-D Reverse-Diffusion Score-Error KL / `W₂` Contraction
*File*: `TheoryLab/NNSubRiemannian/M23CondorcetMCTSandReverseDiffusion.lean` (1018 lines | 4 theorems, 0 lemmas, 10 defs)

```lean
theorem majority_vote_condorcet_and_branching_backtracking :
    (∀ (p : ℝ) (m : ℕ), majErr p m + majWin p m = 1) ∧
    (∀ (p : ℝ) (m : ℕ), majErr p m + majErr (1 - p) m = 1) ∧
    (∀ m : ℕ, majErr (1 / 2) m = 1 / 2) ∧
    (∀ (p : ℝ) (m : ℕ), majErr p (m + 1) - majErr p m =
      (Nat.choose (2 * m + 1) m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) * (1 - 2 * p)) ∧
    (∀ (p : ℝ), 1 / 2 < p → p ≤ 1 →
      (∀ m : ℕ, majErr p m ≤ (1 - p) * (4 * p * (1 - p)) ^ m) ∧
      Tendsto (majErr p) atTop (𝓝 0) ∧
      (p < 1 → ∀ m : ℕ, 1 ≤ m → majErr p m < 1 - p ∧ p < majWin p m)) ∧
    (∀ (p : ℝ), 0 ≤ p → p < 1 / 2 →
      Tendsto (majErr p) atTop (𝓝 1) ∧
      (0 < p → ∀ m : ℕ, 1 ≤ m → 1 - p < majErr p m ∧ majWin p m < p)) ∧
    (∀ (p : ℝ) (B H : ℕ), 0 ≤ p → p ≤ 1 →
      0 ≤ gwExtinct p B H ∧ gwExtinct p B H ≤ gwExtinct p B (H + 1) ∧ gwExtinct p B H ≤ 1 ∧
      1 - gwExtinct p B H ≤ ((B : ℝ) * p) ^ H) ∧
    (∀ (p : ℝ) (B : ℕ), 0 ≤ p → p ≤ 1 → (B : ℝ) * p < 1 →
      Tendsto (fun H : ℕ => 1 - gwExtinct p B H) atTop (𝓝 0)) ∧
    (∀ (p : ℝ) (B : ℕ), 0 < p → p < 1 → 2 ≤ B → 1 < (B : ℝ) * p →
      ∃ qStar : ℝ, 0 < qStar ∧ qStar < 1 ∧ (1 - p + p * qStar) ^ B = qStar ∧
        ∀ H : ℕ, 1 - qStar ≤ 1 - gwExtinct p B H) ∧
    (∀ (p : ℝ), 1 / 2 < p → p ≤ 1 →
      let qStar := ((1 - p) / p) ^ 2
      qStar < 1 ∧ (1 - p + p * qStar) ^ 2 = qStar ∧
      ∀ H : ℕ, (2 * p - 1) / p ^ 2 ≤ 1 - gwExtinct p 2 H) ∧
    (∀ H : ℕ, 1 - gwExtinct (1 / 2) 2 H ≤ 4 / ((H : ℝ) + 4))

theorem ucb1_mcts_regret_and_optimistic_allocation
    {K : ℕ} (hK : 1 ≤ K) (iStar : Fin K) (μ : Fin K → ℝ)
    (hμ_lo : ∀ i : Fin K, 0 ≤ μ i) (hμ_hi : ∀ i : Fin K, μ i ≤ 1)
    (hopt : ∀ i : Fin K, μ i ≤ μ iStar)
    {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) :
    let Δ := fun i : Fin K => μ iStar - μ i
    (∀ (i : Fin K) (μhat_i μhat_star t ni nStar : ℝ),
      1 ≤ t → 0 < ni → 0 < nStar → 0 < Δ i →
      |μhat_i - μ i| ≤ ucbRad c t ni →
      |μhat_star - μ iStar| ≤ ucbRad c t nStar →
      4 * c * Real.log t / (Δ i) ^ 2 ≤ ni →
      ucbScore μhat_i c t ni ≤ ucbScore μhat_star c t nStar ∧
      (4 * c * Real.log t / (Δ i) ^ 2 < ni →
        ucbScore μhat_i c t ni < ucbScore μhat_star c t nStar)) ∧
    (∀ (N : Fin K → ℕ),
      (∀ i ∈ Finset.univ.erase iStar, 0 < Δ i →
        (N i : ℝ) ≤ 4 * c * Real.log T / (Δ i) ^ 2 + 1) →
      ∑ i : Fin K, Δ i * (N i : ℝ) ≤
        ∑ i ∈ Finset.univ.erase iStar,
          (if 0 < Δ i then 4 * c * Real.log T / Δ i + Δ i else 0)) ∧
    (∀ (N : Fin K → ℕ),
      ∑ i : Fin K, (N i : ℝ) ≤ T →
      (∀ i : Fin K, 0 < Δ i → (N i : ℝ) ≤ 4 * c * Real.log T / (Δ i) ^ 2 + 1) →
      ∑ i : Fin K, Δ i * (N i : ℝ) ≤
        2 * Real.sqrt (4 * c * (K : ℝ) * T * Real.log T) + (K : ℝ)) ∧
    (∀ (N : Fin K → ℕ),
      (∀ i ∈ Finset.univ.erase iStar, T / (K : ℝ) ≤ (N i : ℝ)) →
      (T / (K : ℝ)) * ∑ i ∈ Finset.univ.erase iStar, Δ i ≤ ∑ i : Fin K, Δ i * (N i : ℝ)) ∧
    (∀ (Q1 Q2 P1 P2 cpuct N_tot n1 n2 : ℝ),
      0 < cpuct → 0 < N_tot → 0 ≤ n1 → 0 ≤ n2 →
      (Q1 < Q2 → puctScore Q1 P1 cpuct N_tot n1 < puctScore Q2 P1 cpuct N_tot n1) ∧
      (P1 < P2 → puctScore Q1 P1 cpuct N_tot n1 < puctScore Q1 P2 cpuct N_tot n1) ∧
      (0 < P1 → n1 < n2 → puctScore Q1 P1 cpuct N_tot n2 < puctScore Q1 P1 cpuct N_tot n1) ∧
      (puctScore Q1 P1 cpuct N_tot n1 = puctScore Q1 P2 cpuct N_tot n2 ↔
        P1 / (1 + n1) = P2 / (1 + n2)))

theorem multidim_reverse_diffusion_score_error_kl_and_w2
    {d K : ℕ} {E : Type*} [SeminormedAddCommGroup E] :
    (∀ (μ₁ μ₂ : Fin d → ℝ) (v : ℝ), 0 < v →
      0 ≤ gaussKLVec μ₁ μ₂ v ∧ (gaussKLVec μ₁ μ₂ v = 0 ↔ μ₁ = μ₂)) ∧
    (∀ (x sStar sHat : Fin d → ℝ) (h : ℝ), 0 < h →
      gaussKLVec (fun i => x i + h * (x i + 2 * sStar i))
        (fun i => x i + h * (x i + 2 * sHat i)) (2 * h) =
      h * vecSqNorm (fun i => sStar i - sHat i)) ∧
    (∀ (h εSq stepKL : Fin K → ℝ) (klPath klInit tv : ℝ),
      (∀ k, 0 ≤ h k) →
      (∀ k, stepKL k ≤ h k * εSq k) →
      klPath ≤ klInit + ∑ k : Fin K, stepKL k →
      0 ≤ klPath →
      tv ≤ Real.sqrt (klPath / 2) →
      klPath ≤ klInit + ∑ k : Fin K, h k * εSq k ∧
      tv ≤ Real.sqrt ((klInit + ∑ k : Fin K, h k * εSq k) / 2)) ∧
    (∀ (μ₀ v₀ : Fin d → ℝ) (β : ℝ), 0 < β → β < 1 → (∀ i, 0 < v₀ i) →
      (∀ T : ℕ,
        diagGaussKL (fun i => (Real.sqrt (1 - β)) ^ T * μ₀ i)
          (fun i => (1 - β) ^ T * v₀ i + (1 - (1 - β) ^ T)) ≤
        (1 - β) ^ T * diagGaussKL μ₀ v₀) ∧
      Tendsto (fun T : ℕ =>
        diagGaussKL (fun i => (Real.sqrt (1 - β)) ^ T * μ₀ i)
          (fun i => (1 - β) ^ T * v₀ i + (1 - (1 - β) ^ T))) atTop (𝓝 0)) ∧
    (∀ (F Fhat : E → E) (X Xhat : ℕ → E) (ξ : ℕ → E) (ρ h ε : ℝ),
      0 ≤ ρ → 0 ≤ h → 0 ≤ ε →
      (∀ k, X (k + 1) = F (X k) + ξ k) →
      (∀ k, Xhat (k + 1) = Fhat (Xhat k) + ξ k) →
      (∀ a b, ‖F a - F b‖ ≤ ρ * ‖a - b‖) →
      (∀ y, ‖F y - Fhat y‖ ≤ 2 * h * ε) →
      (∀ k : ℕ, ‖X k - Xhat k‖ ≤
        ρ ^ k * ‖X 0 - Xhat 0‖ + (∑ j ∈ Finset.range k, ρ ^ j) * (2 * h * ε)) ∧
      (ρ < 1 → ∀ k : ℕ,
        ‖X k - Xhat k‖ ≤ ρ ^ k * ‖X 0 - Xhat 0‖ + (1 - ρ ^ k) / (1 - ρ) * (2 * h * ε) ∧
        ‖X k - Xhat k‖ ≤ ρ ^ k * ‖X 0 - Xhat 0‖ + (2 * h * ε) / (1 - ρ)) ∧
      (1 < ρ → ∀ k : ℕ,
        ‖X k - Xhat k‖ ≤ ρ ^ k * ‖X 0 - Xhat 0‖ + (ρ ^ k - 1) / (ρ - 1) * (2 * h * ε)))

theorem reasoning_search_diffusion_m43_witness :
    majErr (3 / 4) 0 = 1 / 4 ∧
    majErr (3 / 4) 1 = 5 / 32 ∧
    majErr (1 / 4) 1 = 27 / 32 ∧
    (∀ m : ℕ, majErr (3 / 4) m ≤ (1 / 4) * (3 / 4) ^ m) ∧
    (∀ H : ℕ, 1 - gwExtinct (1 / 3) 2 H ≤ (2 / 3) ^ H) ∧
    (∀ H : ℕ, (8 / 9 : ℝ) ≤ 1 - gwExtinct (3 / 4) 2 H) ∧
    (∀ (T : ℝ) (N : Fin 2 → ℕ), 1 ≤ T →
      (N 1 : ℝ) ≤ 32 * Real.log T + 1 →
      (1 / 2 : ℝ) * (N 1 : ℝ) ≤ 16 * Real.log T + 1 / 2) ∧
    puctScore (1 / 2) (2 / 3) 2 16 3 = puctScore (1 / 2) (1 / 3) 2 16 1 ∧
    gaussKLVec (fun _ : Fin 4 => (0 : ℝ) + (1 / 10) * (0 + 2 * (1 / 10)))
      (fun _ : Fin 4 => 0) (2 * (1 / 10)) = 1 / 250 ∧
    (∑ _k : Fin 10, (1 / 10 : ℝ) * (1 / 25 : ℝ)) = 1 / 25 ∧
    (1 - (1 / 2 : ℝ) ^ 10) / (1 - (1 / 2 : ℝ)) * (1 / 25) ≤ 2 / 25 ∧
    (1 : ℝ) < ((3 / 2 : ℝ) ^ 10 - 1) / ((3 / 2 : ℝ) - 1) * (1 / 25)

```

### `M24` — M44 (`M-10` | New Level-2 Frontier: Algorithmic Statistical Learning Theory): — PAC-Bayes Donsker–Varadhan / Gaussian Generalization, Exact Ledoux–Talagrand — Rademacher Contractio
*File*: `TheoryLab/NNSubRiemannian/M24PACBayesRademacherAndConformalPrediction.lean` (842 lines | 4 theorems, 1 lemmas, 4 defs)

```lean
theorem pac_bayes_donsker_varadhan_and_mcallester :
    (∀ (K : ℕ) (hK : 0 < K) (P Q f : Fin K → ℝ),
      (∀ k, 0 < P k) → ∑ k : Fin K, P k = 1 →
      (∀ k, 0 ≤ Q k) → ∑ k : Fin K, Q k = 1 →
      let Z := ∑ k : Fin K, P k * Real.exp (f k)
      let Qstar := fun k : Fin K => P k * Real.exp (f k) / Z
      0 < Z ∧
      (∑ k : Fin K, Q k * f k) - klFin Q P = Real.log Z - klFin Q Qstar ∧
      (∑ k : Fin K, Q k * f k) - klFin Q P ≤ Real.log Z ∧
      ((∑ k : Fin K, Q k * f k) - klFin Q P = Real.log Z ↔ Q = Qstar)) ∧
    (∀ (K : ℕ) (hK : 0 < K) (P Q R Rhat : Fin K → ℝ) (n lam δ : ℝ),
      (∀ k, 0 < P k) → ∑ k : Fin K, P k = 1 →
      (∀ k, 0 ≤ Q k) → ∑ k : Fin K, Q k = 1 →
      0 < n → 0 < lam → 0 < δ → δ ≤ 1 →
      (∑ k : Fin K, P k * Real.exp (n * lam * (R k - Rhat k))) ≤ Real.exp (n * lam ^ 2 / 8) / δ →
      ∑ k : Fin K, Q k * R k ≤ ∑ k : Fin K, Q k * Rhat k +
        (klFin Q P + Real.log (1 / δ)) / (n * lam) + lam / 8) ∧
    (∀ (K : ℕ) (hK : 0 < K) (P Q R Rhat : Fin K → ℝ) (n δ : ℝ),
      (∀ k, 0 < P k) → ∑ k : Fin K, P k = 1 →
      (∀ k, 0 ≤ Q k) → ∑ k : Fin K, Q k = 1 →
      0 < n → 0 < δ → δ < 1 →
      (∀ lam : ℝ, 0 < lam →
        ∑ k : Fin K, P k * Real.exp (n * lam * (R k - Rhat k)) ≤ Real.exp (n * lam ^ 2 / 8) / δ) →
      ∑ k : Fin K, Q k * R k ≤ ∑ k : Fin K, Q k * Rhat k +
        Real.sqrt ((klFin Q P + Real.log (1 / δ)) / (2 * n))) ∧
    (∀ (d : ℕ) (μ : Fin d → ℝ) (σ σ0 : ℝ), 0 < σ → 0 < σ0 →
      0 ≤ gaussKLd μ σ σ0 ∧ (gaussKLd μ σ σ0 = 0 ↔ (∀ i : Fin d, μ i = 0) ∧ (d = 0 ∨ σ = σ0)))

theorem rademacher_talagrand_contraction_and_linear_ball :
    (∀ (n : ℕ) (S : Finset (Fin n → ℝ)) (hS : S.Nonempty) (φ : ℝ → ℝ) (L : ℝ),
      0 ≤ L → (∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|) →
      empRad (S.image (fun f i => φ (f i))) (hS.image _) ≤ L * empRad S hS) ∧
    (∀ (n d : ℕ) (W : Finset (Fin d → ℝ)) (hW : W.Nonempty) (x : Fin n → Fin d → ℝ) (B : ℝ),
      0 ≤ B → (∀ w ∈ W, ∑ j : Fin d, (w j) ^ 2 ≤ B ^ 2) →
      empRad (W.image (fun w i => ∑ j : Fin d, w j * x i j)) (hW.image _) ≤
        (B / (n : ℝ)) * Real.sqrt (∑ i : Fin n, ∑ j : Fin d, (x i j) ^ 2))

theorem split_conformal_prediction_exact_coverage {n : ℕ} (hn : 0 < n)
    (a : Fin (n + 1) → ℝ) (hmono : Monotone a) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hk_le : Nat.ceil (((n + 1 : ℕ) : ℝ) * (1 - α)) ≤ n) :
    let k : ℕ := Nat.ceil (((n + 1 : ℕ) : ℝ) * (1 - α))
    let qHat := fun j : Fin (n + 1) => a (j.succAbove ⟨k - 1, by omega⟩)
    (1 ≤ k ∧ k ≤ n) ∧
    (1 - α ≤ (k : ℝ) / ((n + 1 : ℕ) : ℝ)) ∧
    ((k : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 - α + 1 / ((n + 1 : ℕ) : ℝ)) ∧
    (∀ j : Fin (n + 1), j.val < k → a j ≤ qHat j) ∧
    (1 - α ≤ (∑ j : Fin (n + 1), if a j ≤ qHat j then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ)) ∧
    (StrictMono a →
      (∀ j : Fin (n + 1), a j ≤ qHat j ↔ j.val < k) ∧
      (∑ j : Fin (n + 1), if a j ≤ qHat j then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) =
        (k : ℝ) / ((n + 1 : ℕ) : ℝ) ∧
      (∑ j : Fin (n + 1), if a j ≤ qHat j then (1 : ℝ) else 0) / ((n + 1 : ℕ) : ℝ) <
        1 - α + 1 / ((n + 1 : ℕ) : ℝ))

theorem pacbayes_rademacher_conformal_m44_witness :
    (let P : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let f : Fin 2 → ℝ := ![Real.log 3, 0]
     let Qstar : Fin 2 → ℝ := ![3 / 4, 1 / 4]
     ∑ k : Fin 2, P k * Real.exp (f k) = 2 ∧
     (∑ k : Fin 2, Qstar k * f k) - klFin Qstar P = Real.log 2) ∧
    gaussKLd (d

```

### `M25` — M45 (`M-11` | New Level-2 Frontier: Differential Privacy, Rényi DP Composition & Algorithmic Stability): — Laplace/Gaussian RDP Mechanisms, Mironov `(ε, δ)`-DP Conversion, DP-SGD U
*File*: `TheoryLab/NNSubRiemannian/M25DifferentialPrivacyRDPAndStability.lean` (977 lines | 4 theorems, 0 lemmas, 6 defs)

```lean
theorem laplace_gaussian_rdp_mechanisms :
    (∀ (Δ₁ ε : ℝ) (_hΔ : 0 < Δ₁) (_hε : 0 < ε) (x x' z : ℝ),
      |x - x'| ≤ Δ₁ →
      let b : ℝ := Δ₁ / ε
      laplacePDF x b z ≤ Real.exp ε * laplacePDF x' b z ∧
      laplacePDF x' b z ≤ Real.exp ε * laplacePDF x b z) ∧
    (∀ (α Δ b : ℝ) (_hα : 1 < α) (_hΔ : 0 < Δ) (_hb : 0 < b),
      laplaceRDP α Δ b < Δ / b) ∧
    (∀ (d : ℕ) (α σ : ℝ) (_hα : 1 < α) (_hσ : 0 < σ) (μ₁ μ₂ z : Fin d → ℝ),
      let m : Fin d → ℝ := fun i => α * μ₁ i + (1 - α) * μ₂ i
      α * (-(∑ i : Fin d, (z i - μ₁ i) ^ 2) / (2 * σ ^ 2)) +
        (1 - α) * (-(∑ i : Fin d, (z i - μ₂ i) ^ 2) / (2 * σ ^ 2)) =
        -(∑ i : Fin d, (z i - m i) ^ 2) / (2 * σ ^ 2) +
          α * (α - 1) * (∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2) / (2 * σ ^ 2) ∧
      (1 / (α - 1)) * Real.log
          (Real.exp (α * (α - 1) * (∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2) / (2 * σ ^ 2))) =
        gaussRDP α (Real.sqrt (∑ i : Fin d, (μ₁ i - μ₂ i) ^ 2)) σ) ∧
    (∀ (k : ℕ) (α Δ₂ σ : ℝ), gaussRDP α ((k : ℝ) * Δ₂) σ = (k : ℝ) ^ 2 * gaussRDP α Δ₂ σ) ∧
    (∀ {Ω Ω' : Type u} [Fintype Ω] [Fintype Ω']
      (P Q : Ω → ℝ) (K : Ω → Ω' → ℝ) (ε δ : ℝ),
      isEDP P Q ε δ →
      (∀ ω ω', 0 ≤ K ω ω') →
      (∀ ω, ∑ ω' : Ω', K ω ω' = 1) →
      isEDP (fun ω' => ∑ ω : Ω, P ω * K ω ω') (fun ω' => ∑ ω : Ω, Q ω * K ω ω') ε δ) ∧
    (∀ {Ω : Type u} [Fintype Ω] (ε : ℝ) (k : ℕ) (D : Fin (k + 1) → Ω → ℝ),
      (∀ j : Fin k, isEDP (D j.castSucc) (D j.succ) ε 0) →
      isEDP (D 0) (D (Fin.last k)) ((k : ℝ) * ε) 0)

theorem rdp_composition_conversion_and_dpsgd_utility :
    (∀ {Ω₁ Ω₂ : Type u} [Fintype Ω₁] [Fintype Ω₂]
      (α : ℝ) (_hα : 1 < α)
      (P₁ Q₁ : Ω₁ → ℝ) (P₂ Q₂ : Ω₁ → Ω₂ → ℝ) (ε₁ ε₂ : ℝ),
      (∀ x, 0 ≤ P₁ x) → (∑ x : Ω₁, P₁ x = 1) →
      (∀ x, 0 < Q₁ x) → (∑ x : Ω₁, Q₁ x = 1) →
      (∀ x y, 0 ≤ P₂ x y) → (∀ x, ∑ y : Ω₂, P₂ x y = 1) →
      (∀ x y, 0 < Q₂ x y) → (∀ x, ∑ y : Ω₂, Q₂ x y = 1) →
      rdpDiv α P₁ Q₁ ≤ ε₁ →
      (∀ x, rdpDiv α (P₂ x) (Q₂ x) ≤ ε₂) →
      rdpDiv α (fun p : Ω₁ × Ω₂ => P₁ p.1 * P₂ p.1 p.2)
               (fun p : Ω₁ × Ω₂ => Q₁ p.1 * Q₂ p.1 p.2) ≤ ε₁ + ε₂) ∧
    (∀ (T : ℕ) (α Δ₂ σ : ℝ), (T : ℝ) * gaussRDP α Δ₂ σ = α * ((T : ℝ) * Δ₂ ^ 2) / (2 * σ ^ 2)) ∧
    (∀ {Ω : Type u} [Fintype Ω] (α εR δ : ℝ) (_hα : 1 < α) (_hδ0 : 0 < δ) (_hδ1 : δ < 1)
      (P Q : Ω → ℝ),
      (∀ ω, 0 ≤ P ω) → (∀ ω, 0 < Q ω) →
      rdpMoment α P Q ≤ Real.exp ((α - 1) * εR) →
      isEDP P Q (εR + Real.log (1 / δ) / (α - 1)) δ) ∧
    (∀ (ρ L : ℝ) (_hρ : 0 < ρ) (_hL : 0 < L),
      (∀ α : ℝ, 1 < α → ρ + 2 * Real.sqrt (ρ * L) ≤ α * ρ + L / (α - 1)) ∧
      (1 + Real.sqrt (L / ρ)) * ρ + L / ((1 + Real.sqrt (L / ρ)) - 1) =
        ρ + 2 * Real.sqrt (ρ * L)) ∧
    (∀ (D G n ε L d T : ℝ) (_hD : 0 < D) (_hG : 0 < G) (_hn : 0 < n) (_hε : 0 < ε)
      (_hL : 0 < L) (_hd : 0 < d) (_hT : 1 ≤ T),
      let σ : ℝ := 2 * G * Real.sqrt (2 * T * L) / (n * ε)
      let η : ℝ := D / (Real.sqrt T * Real.sqrt (G ^ 2 + d * σ ^ 2))
      (D ^ 2 / (2 * η * T) + (η / 2) * (G ^ 2 + d * σ ^ 2)) =
        D * G * Real.sqrt (1 / T + 8 * d * L / (n ^ 2 * ε ^ 2)) ∧
      D * G * Real.sqrt (1 / T + 8 * d * L / (n ^ 2 * ε ^ 2)) ≤
        D * G * (1 / Real.sqrt T + 2 * Real.sqrt (2 * d * L) / (n * ε)))

theorem algorithmic_stability_and_dp_generalization :
    (∀ {Z : Type u} [Fintype Z] (n : ℕ) (_hn : 1 ≤ n)
      (p : Z → ℝ) (_hp_nn : ∀ z, 0 ≤ p z) (_hp_sum : ∑ z : Z, p z = 1)
      (loss : (Fin n → Z) → Z → ℝ) (β : ℝ)
      (_hstab : ∀ (S : Fin n → Z) (i : Fin n) (z' : Z),
        |loss S z' - loss (Function.update S i z') z'| ≤ β),
      let w : (Fin n → Z) → ℝ := fun S => ∏ j : Fin n, p (S j)
      let empRisk : ℝ := ∑ S : Fin n → Z, w S * ((1 / (n : ℝ)) * ∑ i : Fin n, loss S (S i))
      let popRisk : ℝ := ∑ S : Fin n → Z, w S * (∑ z' : Z, p z' * loss S z')
      popRisk - empRisk =
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
          w S * p z' * (loss S z' - loss (Function.update S i z') z') ∧
      |popRisk - empRisk| ≤ β) ∧
    (∀ {Z : Type u} [Fintype Z] (n : ℕ) (_hn : 1 ≤ n)
      (p : Z → ℝ) (_hp_nn : ∀ z, 0 ≤ p z) (_hp_sum : ∑ z : Z, p z = 1)
      (eloss : (Fin n → Z) → Z → ℝ) (ε δ : ℝ) (_hε : 0 ≤ ε) (_hδ : 0 ≤ δ),
      (∀ S z, 0 ≤ eloss S z ∧ eloss S z ≤ 1) →
      (∀ S i z', eloss S z' ≤ Real.exp ε * eloss (Function.update S i z') z' + δ) →
      let w : (Fin n → Z) → ℝ := fun S => ∏ j : Fin n, p (S j)
      let empRisk : ℝ := ∑ S : Fin n → Z, w S * ((1 / (n : ℝ)) * ∑ i : Fin n, eloss S (S i))
      let popRisk : ℝ := ∑ S : Fin n → Z, w S * (∑ z' : Z, p z' * eloss S z')
      popRisk - empRisk ≤ (Real.exp ε - 1) * empRisk + δ ∧
      popRisk - empRisk ≤ Real.exp ε - 1 + δ) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (L η : ℝ) (_hL : 0 < L) (_hη0 : 0 ≤ η) (_hηL : η ≤ 2 / L)
      (w₁ w₂ g₁ g₂ : E),
      (1 / L) * ‖g₁ - g₂‖ ^ 2 ≤ ⟪g₁ - g₂, w₁ - w₂⟫ →
      ‖(w₁ - η • g₁) - (w₂ - η • g₂)‖ ≤ ‖w₁ - w₂‖) ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (μ L η : ℝ) (_hμ : 0 < μ) (_hμL : μ ≤ L) (_hη0 : 0 ≤ η) (_hη : η ≤ 2 / (L + μ))
      (w₁ w₂ g₁ g₂ : E),
      (μ * L / (L + μ)) * ‖w₁ - w₂‖ ^ 2 + (1 / (L + μ)) * ‖g₁ - g₂‖ ^ 2 ≤ ⟪g₁ - g₂, w₁ - w₂⟫ →
      ‖(w₁ - η • g₁) - (w₂ - η • g₂)‖ ≤ (1 - η * μ * L / (L + μ)) * ‖w₁ - w₂‖) ∧
    (∀ (ρ c : ℝ) (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ < 1) (_hc : 0 ≤ c) (b : ℕ → ℝ),
      b 0 = 0 → (∀ t : ℕ, b (t + 1) ≤ ρ * b t + c) →
      ∀ T : ℕ, b T ≤ c / (1 - ρ))

theorem dp_stability_m45_witness :
    ((∀ x x' z : ℝ, |x - x'| ≤ 1 →
        laplacePDF x 2 z ≤ Real.exp (1 / 2) * laplacePDF x' 2 z) ∧
      laplaceRDP 2 1 1 < 1) ∧
    (gaussRDP 5 1 2 = 5 / 8 ∧
      (16 : ℝ) * gaussRDP 5 1 2 = 10 ∧
      gaussRDP 5 (2 * 1) 2 = 5 / 2) ∧
    ((∀ α : ℝ, 1 < α → 5 ≤ α * 1 + 4 / (α - 1)) ∧
      (3 : ℝ) * 1 + 4 / (3 - 1) = 5) ∧
    (∀ w₁ w₂ : ℝ, ‖(w₁ - 1 • w₁) - (w₂ - 1 • w₂)‖ ≤ (1 / 2) * ‖w₁ - w₂‖) ∧
    (Real.exp (Real.log 2) - 1 + (1 / 10 : ℝ) = 11 / 10)

```

### `M26` — M46 (`M-12` | NEW Level-2 Frontier: Causal Inference, Structural Equations, Instrumental Variables & Invariant Prediction)
*File*: `TheoryLab/NNSubRiemannian/M26CausalSCMIVAndIRM.lean` (587 lines | 4 theorems, 1 lemmas, 3 defs)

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

### `M27` — M47 (`M-13` | NEW Level-2 Frontier: Statistical Estimation, Minimax Lower Bounds & Shrinkage Dominance)
*File*: `TheoryLab/NNSubRiemannian/M27MinimaxLowerBoundsCramerRaoAndJamesStein.lean` (1104 lines | 4 theorems, 0 lemmas, 13 defs)

```lean
theorem le_cam_fano_and_assouad_lower_bounds {ι : Type*} [Fintype ι] :
    (∀ (p q : ι → ℝ),
      m47IsSimplex p → m47IsSimplex q →
        (∑ x, min (p x) (q x) = 1 - m47TV p q) ∧
        (∑ x, max (p x) (q x) = 1 + m47TV p q) ∧
        (0 ≤ m47TV p q ∧ m47TV p q ≤ 1)) ∧
    (∀ (p q test : ι → ℝ),
      m47IsSimplex p → m47IsSimplex q → (∀ x, 0 ≤ test x ∧ test x ≤ 1) →
        1 - m47TV p q ≤ ∑ x, p x * test x + ∑ x, q x * (1 - test x) ∧
        (1 / 2 : ℝ) * (1 - m47TV p q) ≤
          max (∑ x, p x * test x) (∑ x, q x * (1 - test x)) ∧
        (let npTest : ι → ℝ := fun x => if q x < p x then 0 else 1
         (∀ x, 0 ≤ npTest x ∧ npTest x ≤ 1) ∧
         ∑ x, p x * npTest x + ∑ x, q x * (1 - npTest x) = 1 - m47TV p q)) ∧
    (∀ (p q : ι → ℝ),
      m47IsPosSimplex p → m47IsPosSimplex q →
        Real.exp (-m47KL p q) ≤ 1 - (m47TV p q) ^ 2 ∧
        (1 / 2 : ℝ) * Real.exp (-m47KL p q) ≤ 1 - m47TV p q ∧
        (m47TV p q) ^ 2 ≤ m47HellSq p q * (2 - m47HellSq p q) ∧
        m47TV p q ≤ Real.sqrt (m47HellSq p q * (2 - m47HellSq p q))) ∧
    (∀ (M : ℕ) (P : Fin M → ι → ℝ) (Q : ι → ℝ) (q : ι → Fin M → ℝ),
      2 ≤ M → (∀ i, m47IsPosSimplex (P i)) → m47IsPosSimplex Q →
      (∀ x, m47IsSimplex (q x)) →
        let pErr := (M : ℝ)⁻¹ * ∑ i : Fin M, (1 - ∑ x, P i x * q x i)
        1 - ((M : ℝ)⁻¹ * ∑ i : Fin M, m47KL (P i) Q + Real.log 2) / Real.log (M : ℝ) ≤ pErr) ∧
    (∀ (d : ℕ) (P : (Fin d → Bool) → ι → ℝ)
      (T : ι → Fin d → Bool) (δ α : ℝ),
      (∀ v, m47IsPosSimplex (P v)) →
      (∀ v j, m47TV (P v) (P (m47FlipAt j v)) ≤ δ) →
      (∀ v j, m47KL (P v) (P (m47FlipAt j v)) ≤ α) →
        let avgHam := ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool,
          ∑ x, P v x * (m47Hamming (T x) v : ℝ)
        ((d : ℝ) / 2) * (1 - δ) ≤ avgHam ∧
        ((d : ℝ) / 4) * Real.exp (-α) ≤ avgHam)

theorem hammersley_chapman_robbins_and_cramer_rao {ι : Type*} [Fintype ι] :
    (∀ (p q T : ι → ℝ),
      m47IsPosSimplex p → m47IsSimplex q →
        (m47Mean q T - m47Mean p T) ^ 2 ≤ m47Var p T * m47ChiSq q p ∧
        (0 < m47ChiSq q p → (m47Mean q T - m47Mean p T) ^ 2 / m47ChiSq q p ≤ m47Var p T)) ∧
    (∀ (p : ℝ → ι → ℝ) (p' T : ι → ℝ) (θ : ℝ),
      m47IsPosSimplex (p θ) →
      (∀ t, ∑ x, p t x = 1) →
      (∀ x, HasDerivAt (fun t => p t x) (p' x) θ) →
        let score : ι → ℝ := fun x => p' x / p θ x
        let I : ℝ := ∑ x, p θ x * (score x) ^ 2
        let m' : ℝ := ∑ x, p' x * T x
        HasDerivAt (fun t => m47Mean (p t) T) m' θ ∧
        ∑ x, p' x = 0 ∧
        0 ≤ I ∧
        m' ^ 2 ≤ m47Var (p θ) T * I ∧
        (m' = 1 → 0 < I ∧ I⁻¹ ≤ m47Var (p θ) T) ∧
        (0 < I →
          (m' ^ 2 = m47Var (p θ) T * I ↔
            ∀ x, T x - m47Mean (p θ) T = (m' / I) * score x)))

theorem james_stein_inadmissibility_and_positive_part :
    (∀ (d : ℕ) (x : Fin d → ℝ),
      let r2 : ℝ := ∑ j : Fin d, (x j) ^ 2
      0 < r2 →
      ∃ divCoord : Fin d → ℝ,
        (∀ i : Fin d, HasDerivAt
          (fun t => t / ∑ j : Fin d, (Function.update x i t j) ^ 2) (divCoord i) (x i)) ∧
        ∑ i : Fin d, divCoord i = ((d : ℝ) - 2) / r2) ∧
    (∀ (μ σ a b : ℝ) (g g' : ℝ → ℝ),
      0 < σ →
      (∀ x, HasDerivAt g (g' x) x) →
      ContinuousOn g' (Set.Icc a b) →
      ContinuousOn g (Set.Icc a b) →
      a ≤ b →
        (∫ x in a..b, (x - μ) * g x * m47Gauss1d μ σ x) =
          σ ^ 2 * (∫ x in a..b, g' x * m47Gauss1d μ σ x) -
          σ ^ 2 * (g b * m47Gauss1d μ σ b - g a * m47Gauss1d μ σ a)) ∧
    (∀ (d : ℕ) (σ c E_invNormSq E_cross : ℝ),
      0 < σ → 0 < E_invNormSq →
      E_cross = ((d : ℝ) - 2) * σ ^ 2 * E_invNormSq →
        ((d : ℝ) * σ ^ 2 - 2 * c * σ ^ 2 * E_cross + c ^ 2 * σ ^ 4 * E_invNormSq =
          jsRisk d σ c E_invNormSq) ∧
        (jsRisk d σ ((d : ℝ) - 2) E_invNormSq ≤ jsRisk d σ c E_invNormSq) ∧
        (3 ≤ d → 0 < c → c < 2 * ((d : ℝ) - 2) →
          jsRisk d σ c E_invNormSq < (d : ℝ) * σ ^ 2) ∧
        (3 ≤ d →
          jsRisk d σ ((d : ℝ) - 2) E_invNormSq =
            (d : ℝ) * σ ^ 2 - ((d : ℝ) - 2) ^ 2 * σ ^ 4 * E_invNormSq ∧
          jsRisk d σ ((d : ℝ) - 2) E_invNormSq < (d : ℝ) * σ ^ 2) ∧
        (d = 2 → c ≠ 0 → 2 * σ ^ 2 < jsRisk d σ c E_invNormSq) ∧
        (d = 1 → 0 < c → σ ^ 2 < jsRisk d σ c E_invNormSq)) ∧
    (∀ (d : ℕ) (x θ : EuclideanSpace ℝ (Fin d)) (σ α : ℝ),
      0 < σ → 1 < α → x ≠ 0 →
        let w : EuclideanSpace ℝ (Fin d) → ℝ :=
          fun y => Real.exp (-(‖y - θ‖ ^ 2) / (2 * σ ^ 2))
        w x * ‖(0 : EuclideanSpace ℝ (Fin d)) - θ‖ ^ 2 +
          w (-x) * ‖(0 : EuclideanSpace ℝ (Fin d)) - θ‖ ^ 2 <
        w x * ‖(1 - α) • x - θ‖ ^ 2 +
          w (-x) * ‖(1 - α) • (-x) - θ‖ ^ 2)

theorem estimation_lower_bounds_m47_witness :
    (let p : Bool → ℝ := fun b => if b then 1 / 4 else 3 / 4
     let q : Bool → ℝ := fun b => if b then 3 / 4 else 1 / 4
     m47TV p q = 1 / 2 ∧
     m47HellSq p q = 1 - Real.sqrt 3 / 2 ∧
     (m47TV p q) ^ 2 = m47HellSq p q * (2 - m47HellSq p q) ∧
     (1 / 2 : ℝ) * Real.exp (-m47KL p q) ≤ 1 - m47TV p q ∧
     (1 / 2 : ℝ) ≤ (4 : ℝ)⁻¹ * ∑ i : Fin 4, (1 - ∑ b : Bool, p b * (if i = 0 then (1 : ℝ) else 0))) ∧
    (let pFam : ℝ → Bool → ℝ := fun θ b => if b then θ else 1 - θ
     let T : Bool → ℝ := fun b => if b then 1 else 0
     let I : ℝ := 16 / 3
     m47Var (pFam (1 / 4)) T = 3 / 16 ∧
     m47Var (pFam (1 / 4)) T * I = 1 ∧
     m47ChiSq (pFam (1 / 2)) (pFam (1 / 4)) = 1 / 3 ∧
     (m47Mean (pFam (1 / 2)) T - m47Mean (pFam (1 / 4)) T) ^ 2 /
       m47ChiSq (pFam (1 / 2)) (pFam (1 / 4)) = m47Var (pFam (1 / 4)) T) ∧
    (jsRisk 3 1 1 (1 / 2) = 5 / 2 ∧ jsRisk 3 1 1 (1 / 2) < 3 ∧
     jsRisk 3 1 2 (1 / 2) = 3 ∧
     jsRisk 2 1 1 (1 / 2) = 5 / 2 ∧ 2 < jsRisk 2 1 1 (1 / 2) ∧
     jsRisk 1 1 1 (1 / 2) = 5 / 2 ∧ 1 < jsRisk 1 1 1 (1 / 2) ∧
     (let x : Fin 3 → ℝ := ![1, 0, 0]
      let r2 : ℝ := ∑ j : Fin 3, (x j) ^ 2
      ((3 : ℝ) - 2) / r2 = 1)) ∧
    (let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
     let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => Real.exp (-(‖y - x‖ ^ 2) / 2)
     w x * ‖(0 : EuclideanSpace ℝ (Fin 3)) - x‖ ^ 2 +
       w (-x) * ‖(0 : EuclideanSpace ℝ (Fin 3)) - x‖ ^ 2 <
     w x * ‖(1 - (2 : ℝ)) • x - x‖ ^ 2 +
       w (-x) * ‖(1 - (2 : ℝ)) • (-x) - x‖ ^ 2)

```

### `M28` — M48 (`M-14` | NEW Level-2 Frontier: Martingales, Ville/E-Values & Sharp Concentration)
*File*: `TheoryLab/NNSubRiemannian/M28MartingalesVilleAndConcentration.lean` (1826 lines | 4 theorems, 21 lemmas, 15 defs)

```lean
theorem martingale_optional_stopping_ville_and_doob {Ω α : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {tag : ℕ → Ω → α} {T : ℕ} (href : Refines tag) :
    (∀ (S : ℕ → Ω → ℝ) (τ : Ω → ℕ),
      IsSupermartingale p tag T S → IsStoppingTime tag T τ → fExp p (fun ω => S (τ ω) ω) ≤ fExp p (S 0)) ∧
    (∀ (M : ℕ → Ω → ℝ) (τ : Ω → ℕ),
      IsMartingale p tag T M → IsStoppingTime tag T τ → fExp p (fun ω => M (τ ω) ω) = fExp p (M 0)) ∧
    (∀ (S : ℕ → Ω → ℝ) (τ : Ω → ℕ),
      IsSubmartingale p tag T S → IsStoppingTime tag T τ → fExp p (S 0) ≤ fExp p (fun ω => S (τ ω) ω)) ∧
    (∀ (E : ℕ → Ω → ℝ) (a : ℝ),
      IsSupermartingale p tag T E →
      (∀ t ≤ T, ∀ ω, 0 ≤ E t ω) →
      (∀ ω, E 0 ω = 1) →
      (∑ ω : Ω, p ω = 1) →
      0 < a →
      fProb p (fun ω => ∃ t ≤ T, 1 / a ≤ E t ω) ≤ a) ∧
    (∀ (S : ℕ → Ω → ℝ) (c : ℝ),
      IsSubmartingale p tag T S →
      0 < c →
      letI

theorem azuma_bernstein_and_mcdiarmid :
    (∀ {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} {tag : ℕ → Ω → α} {T : ℕ}
      (M : ℕ → Ω → ℝ) (a b : ℕ → Ω → ℝ) (c : ℕ → ℝ) (ε : ℝ),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) → Refines tag →
      IsMartingale p tag T M →
      (∀ t < T, Adapted tag t (a t) ∧ Adapted tag t (b t)) →
      (∀ t < T, ∀ ω, a t ω ≤ M (t + 1) ω - M t ω ∧ M (t + 1) ω - M t ω ≤ b t ω) →
      (∀ t < T, 0 ≤ c t ∧ ∀ ω, b t ω - a t ω ≤ c t) →
      0 ≤ ε → 0 < ∑ t ∈ Finset.range T, (c t) ^ 2 →
      fProb p (fun ω => ε ≤ M T ω - M 0 ω) ≤
        Real.exp (-2 * ε ^ 2 / ∑ t ∈ Finset.range T, (c t) ^ 2)) ∧
    (∀ {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} {tag : ℕ → Ω → α} {T : ℕ}
      (M : ℕ → Ω → ℝ) (v : ℕ → ℝ) (K V ε : ℝ),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) → Refines tag →
      IsMartingale p tag T M →
      0 < K → 0 < V → 0 ≤ ε →
      (∀ t < T, ∀ ω, M (t + 1) ω - M t ω ≤ K) →
      (∀ t < T, 0 ≤ v t ∧ ∀ ω, condExp p tag t (fun ω' => (M (t + 1) ω' - M t ω') ^ 2) ω ≤ v t) →
      ∑ t ∈ Finset.range T, v t ≤ V →
      fProb p (fun ω => ε ≤ M T ω - M 0 ω) ≤
        Real.exp (-(ε ^ 2) / (2 * (V + K * ε / 3)))) ∧
    (∀ {n : ℕ} {A : Type*} [Fintype A] (q : Fin n → A → ℝ) (f : (Fin n → A) → ℝ)
      (c : Fin n → ℝ) (ε : ℝ),
      (∀ i a, 0 ≤ q i a) → (∀ i, ∑ a : A, q i a = 1) →
      (∀ i, 0 ≤ c i) →
      (∀ (i : Fin n) (x : Fin n → A) (a : A),
        |f x - f (Function.update x i a)| ≤ c i) →
      0 ≤ ε → 0 < ∑ i : Fin n, (c i) ^ 2 →
      fProb (prodWeight q) (fun x => ε ≤ f x - fExp (prodWeight q) f) ≤
        Real.exp (-2 * ε ^ 2 / ∑ i : Fin n, (c i) ^ 2))

theorem wald_identities_and_kelly_evalue :
    (∀ {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} {tag : ℕ → Ω → α} {T : ℕ}
      (S d : ℕ → Ω → ℝ) (τ : Ω → ℕ) (μ σSq : ℝ),
      (∀ ω, 0 ≤ p ω) → Refines tag → IsStoppingTime tag T τ →
      (∀ ω, S 0 ω = 0) →
      (∀ t < T, ∀ ω, S (t + 1) ω = S t ω + d t ω) →
      Adapted tag 0 (S 0) →
      (∀ t < T, Adapted tag (t + 1) (d t)) →
      (∀ t < T, ∀ ω, ∑ ω' ∈ fiber tag t ω, p ω' ≠ 0 → condExp p tag t (d t) ω = μ) →
      (∀ t < T, ∀ ω, ∑ ω' ∈ fiber tag t ω, p ω' ≠ 0 →
        condExp p tag t (fun ω' => (d t ω' - μ) ^ 2) ω = σSq) →
      fExp p (fun ω => S (τ ω) ω) = μ * fExp p (fun ω => (τ ω : ℝ)) ∧
      fExp p (fun ω => (S (τ ω) ω - (τ ω : ℝ) * μ) ^ 2) = σSq * fExp p (fun ω => (τ ω : ℝ))) ∧
    (∀ p lam : ℝ, 1 / 2 < p → p < 1 → -1 < lam → lam < 1 →
      (0 ≤ 1 + lam ∧ 0 ≤ 1 - lam ∧ (1 / 2 : ℝ) * (1 + lam) + (1 / 2 : ℝ) * (1 - lam) = 1) ∧
      (lam ≠ 2 * p - 1 → kellyLogGrowth p lam < kellyLogGrowth p (2 * p - 1)) ∧
      kellyLogGrowth p (2 * p - 1) =
        p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) ∧
      0 < kellyLogGrowth p (2 * p - 1))

theorem martingale_concentration_m48_witness :
    (let p : Fin 4 → ℝ := fun _ => 1 / 4
     let M : ℕ → Fin 4 → ℝ := fun t ω =>
       match t, ω with
       | 0, _ => 1
       | 1, 0 => 2 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 0
       | _, 0 => 4 | _, 1 => 0 | _, 2 => 0 | _, 3 => 0
     fProb p (fun ω => ∃ t ≤ 2, (2 : ℝ) ≤ M t ω) = 1 / 2 ∧
     fProb p (fun ω => (2 : ℝ) ≤ M 2 ω) = 1 / 4 ∧
     fExp p (fun ω => ((Finset.range 3).sup' (by simp) (fun t => M t ω)) ^ 2) = 11 / 2 ∧
     4 * fExp p (fun ω => (M 2 ω) ^ 2) = 16) ∧
    ((5 : ℝ) ^ 2 / (2 * (1 + 1 * 5 / 3)) = 75 / 16 ∧
     2 * (5 : ℝ) ^ 2 / 100 = 1 / 2 ∧
     9 * (2 * (5 : ℝ) ^ 2 / 100) < (5 : ℝ) ^ 2 / (2 * (1 + 1 * 5 / 3))) ∧
    (kellyLogGrowth (3 / 4) (1 / 2) = (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) ∧
     0 < kellyLogGrowth (3 / 4) (1 / 2))

```

### `M29` — M29 (`M-5` | `M06 × M08 × Support.RademacherMatrixConc`): — Finite-Sample Meta-GD Discovery of In-Context Linear Regression
*File*: `TheoryLab/NNSubRiemannian/M29ICLMetaGDFiniteSample.lean` (1236 lines | 7 theorems, 2 lemmas, 4 defs)

```lean
theorem icl_pop_risk_exact {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    let α := ((n : ℝ) + (d : ℝ) - 1) / (n : ℝ)
    iclPopRisk d n P =
      (2 : ℝ)⁻¹ * (α * frobNormSq (P - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1)) ∧
    iclPopRisk d n 0 = (d : ℝ) / 2

theorem hasDerivAt_iclEmpMetaLoss_entry {d n K : ℕ}
    (X : Fin n → Fin d → Bool) (W_data : Fin K → Fin d → Bool)
    (P : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    HasDerivAt
      (fun t : ℝ => iclEmpMetaLoss X W_data (Matrix.updateRow P a (Function.update (P a) b t)))
      (iclEmpMetaGrad X W_data P a b) (P a b)

theorem icl_emp_gd_frob_contraction {d : ℕ}
    (G B P₀ P_star : Matrix (Fin d) (Fin d) ℝ) (hG : G.IsHermitian)
    {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hquad : ∀ v : Fin d → ℝ,
      μ * ∑ j : Fin d, v j ^ 2 ≤ dotProduct v (G.mulVec v) ∧
      dotProduct v (G.mulVec v) ≤ L * ∑ j : Fin d, v j ^ 2)
    (hη0 : 0 < η) (hηL : η ≤ 1 / L)
    (hPstar : P_star * G = B) :
    let P : ℕ → Matrix (Fin d) (Fin d) ℝ :=
      Nat.rec P₀ fun _ Pk => Pk - η • (Pk * G - B)
    ∀ t : ℕ, frobNormSq (P t - P_star) ≤ (1 - η * μ) ^ (2 * t) * frobNormSq (P₀ - P_star)

theorem emp_meta_spectral_and_inv_bound {d : ℕ}
    (S Wh : Matrix (Fin d) (Fin d) ℝ)
    (hS_sym : S.IsHermitian) (hW_sym : Wh.IsHermitian)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hS_bd : ∀ u : Fin d → ℝ,
      ∑ j : Fin d, ((S - 1).mulVec u j) ^ 2 ≤ ε ^ 2 * ∑ j : Fin d, u j ^ 2)
    (hW_bd : ∀ u : Fin d → ℝ,
      ∑ j : Fin d, ((Wh - 1).mulVec u j) ^ 2 ≤ ε ^ 2 * ∑ j : Fin d, u j ^ 2) :
    IsUnit S.det ∧
    S⁻¹ * S = 1 ∧
    (S * Wh * S).IsHermitian ∧
    (∀ v : Fin d → ℝ,
      (1 - ε) ^ 3 * ∑ j : Fin d, v j ^ 2 ≤ dotProduct v ((S * Wh * S).mulVec v) ∧
      dotProduct v ((S * Wh * S).mulVec v) ≤ (1 + ε) ^ 3 * ∑ j : Fin d, v j ^ 2) ∧
    S⁻¹ * (S * Wh * S) = Wh * S ∧
    frobNormSq S⁻¹ ≤ (d : ℝ) / (1 - ε) ^ 2 ∧
    frobNormSq (S⁻¹ - 1) ≤ (d : ℝ) * (ε / (1 - ε)) ^ 2

theorem icl_finite_sample_meta_gd_pac {d n K : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (T : ℕ) :
    let α := ((n : ℝ) + (d : ℝ) - 1) / (n : ℝ)
    let η := ((1 + ε) ^ 3)⁻¹
    let ρ := 1 - η * (1 - ε) ^ 3
    let errB := 2 * ρ ^ (2 * T) * ((d : ℝ) / (1 - ε) ^ 2) +
      4 * (d : ℝ) * ((ε / (1 - ε)) ^ 2 + ((d : ℝ) / (n : ℝ)) ^ 2)
    let Ω := (Fin n → Fin d → Bool) × (Fin K → Fin d → Bool)
    ((Finset.univ.filter (fun p : Ω =>
      let PT := iclEmpGDTraj p.1 p.2 η 0 T
      ¬(frobNormSq (PT - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ errB ∧
        iclPopRisk d n PT ≤
          (2 : ℝ)⁻¹ * (α * errB + (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1))))).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) +
      2 * (9 : ℝ) ^ d * Real.exp (-(K : ℝ) * ε ^ 2 / 16384)

theorem icl_meta_gd_strictly_beats_zero_pac {d n K T : ℕ}
    (hd : 1 ≤ d) (hn : 10 * d ≤ n) (hK : 1 ≤ K) (hT : 6 ≤ T) :
    let η := ((1 + (1 / 8 : ℝ)) ^ 3)⁻¹
    let Ω := (Fin n → Fin d → Bool) × (Fin K → Fin d → Bool)
    ((Finset.univ.filter (fun p : Ω =>
      ¬(iclPopRisk d n (iclEmpGDTraj p.1 p.2 η 0 T) < (d : ℝ) / 4 ∧
        (d : ℝ) / 4 < iclPopRisk d n 0))).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) / 1048576) +
      2 * (9 : ℝ) ^ d * Real.exp (-(K : ℝ) / 1048576)

theorem m29_icl_finite_sample_witness :
    iclPopRisk 2 2 ((2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 / 3 ∧
    iclPopRisk 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 / 2 ∧
    iclPopRisk 2 2 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
    let S : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1 / 4], ![1 / 4, 1]]
    let Wh : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -(1 / 8)], ![-(1 / 8), 1]]
    let Pstar : Matrix (Fin 2) (Fin 2) ℝ := ![![16 / 15, -(4 / 15)], ![-(4 / 15), 16 / 15]]
    Pstar * S = 1 ∧
    Pstar * (S * Wh * S) = Wh * S ∧
    (∀ v : Fin 2 → ℝ,
      (27 / 64 : ℝ) * ∑ j : Fin 2, v j ^ 2 ≤ dotProduct v ((S * Wh * S).mulVec v) ∧
      dotProduct v ((S * Wh * S).mulVec v) ≤ (125 / 64 : ℝ) * ∑ j : Fin 2, v j ^ 2)

```

### `M30` — M30 (`M-1` | `M01 × M02 × E08`): — Multi-Step Finite-Width `μP` Macroscopic Closure, Exact Width Transfer & Nonlinear NTK Freezing
*File*: `TheoryLab/NNSubRiemannian/M30MuPMultiStepFeatureEvolution.lean` (748 lines | 4 theorems, 2 lemmas, 6 defs)

```lean
theorem mup_multistep_exact_closure {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (η : ℝ)
    (gFn : (Fin d → ℝ) → Fin d → ℝ) (a₀ : Fin N → ℝ) (W₀ : Matrix (Fin N) (Fin d) ℝ) (t : ℕ) :
    let st := (mupNetStep η gFn)^[t] (a₀, W₀)
    let ms := (mupMacroStep η gFn)^[t] (extractMacro a₀ W₀)
    extractMacro st.1 st.2 = ms ∧
    ∀ x : Fin d → ℝ, dotProduct st.1 (st.2.mulVec x) / (N : ℝ) = dotProduct ms.p x

theorem mup_exact_width_transfer {N₁ N₂ d : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hd : 0 < d)
    (η : ℝ) (gFn : (Fin d → ℝ) → Fin d → ℝ)
    (a₁ : Fin N₁ → ℝ) (W₁ : Matrix (Fin N₁) (Fin d) ℝ)
    (a₂ : Fin N₂ → ℝ) (W₂ : Matrix (Fin N₂) (Fin d) ℝ)
    (hinit : extractMacro a₁ W₁ = extractMacro a₂ W₂) (t : ℕ) :
    let s₁ := (mupNetStep η gFn)^[t] (a₁, W₁)
    let s₂ := (mupNetStep η gFn)^[t] (a₂, W₂)
    extractMacro s₁.1 s₁.2 = extractMacro s₂.1 s₂.2 ∧
    ∀ x : Fin d → ℝ,
      dotProduct s₁.1 (s₁.2.mulVec x) / (N₁ : ℝ) =
      dotProduct s₂.1 (s₂.2.mulVec x) / (N₂ : ℝ)

theorem ntk_nonlinear_multistep_kernel_freeze {N d n T : ℕ}
    (hN : 0 < N) (hd : 0 < d) (hn : 0 < n)
    (σ σ' : ℝ → ℝ) {Lσ R B A₀ W₀ η : ℝ}
    (hLσ : 0 ≤ Lσ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hA₀ : 0 ≤ A₀) (hW₀ : 0 ≤ W₀) (hη : 0 ≤ η)
    (hσ0 : σ 0 = 0)
    (hσ_deriv : ∀ z : ℝ, HasDerivAt σ (σ' z) z)
    (hσ'_bd : ∀ z : ℝ, |σ' z| ≤ Lσ)
    (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (hX : ∀ i : Fin n, rmsNormSq (X i) ≤ R ^ 2)
    (a₀ : Fin N → ℝ) (W₀_mat : Fin N → Fin d → ℝ)
    (ha₀ : ∀ j : Fin N, |a₀ j| ≤ A₀)
    (hW₀_mat : ∀ j : Fin N, dotProduct (W₀_mat j) (W₀_mat j) ≤ W₀ ^ 2)
    (hbud_a : η * (T : ℝ) * B * Lσ * (W₀ + 1) * Real.sqrt (d : ℝ) * R / Real.sqrt (N : ℝ) ≤ A₀)
    (hbud_w : 2 * η * (T : ℝ) * A₀ * Lσ * B * Real.sqrt (d : ℝ) * R / Real.sqrt (N : ℝ) ≤ 1)
    (hloss : ∀ t : ℕ, t < T →
      let st := (ntkNonlinearStep σ σ' X y η)^[t] (a₀, W₀_mat)
      (∑ i : Fin n,
        ((∑ j : Fin N, st.1 j * σ (dotProduct (st.2 j) (X i))) / Real.sqrt (N : ℝ) - y i) ^ 2) /
        (n : ℝ) ≤ B ^ 2) :
    let traj := fun t : ℕ => (ntkNonlinearStep σ σ' X y η)^[t] (a₀, W₀_mat)
    let Cw := 2 * η * A₀ * Lσ * B * Real.sqrt (d : ℝ) * R / Real.sqrt (N : ℝ)
    let Ca := η * B * Lσ * (W₀ + 1) * Real.sqrt (d : ℝ) * R / Real.sqrt (N : ℝ)
    ∀ t : ℕ, t ≤ T →
      (∀ j : Fin N, |((traj t).1 j) - a₀ j| ≤ (t : ℝ) * Ca) ∧
      (∀ j : Fin N, dotProduct ((traj t).2 j - W₀_mat j) ((traj t).2 j - W₀_mat j) ≤
        ((t : ℝ) * Cw) ^ 2) ∧
      (∀ i₁ i₂ : Fin n, |featKernel σ X (traj t).2 i₁ i₂ - featKernel σ X W₀_mat i₁ i₂| ≤
        2 * Lσ ^ 2 * (W₀ + 1) * (d : ℝ) * R ^ 2 * ((t : ℝ) * Cw))

theorem m30_mup_ntk_sp_witness {N : ℕ} (hN : 0 < N) :
    let gFn : (Fin 1 → ℝ) → Fin 1 → ℝ := fun p _ => 1 - p 0
    let a₀ : Fin N → ℝ := fun _ => 1
    let W₀ : Matrix (Fin N) (Fin 1) ℝ := 0
    let s1 := mupNetStep (1 / 2) gFn (a₀, W₀)
    let s2 := (mupNetStep (1 / 2) gFn)^[2] (a₀, W₀)
    let W_ntk1 : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun _ _ => (1 / 2) / Real.sqrt (N : ℝ)
    let W_sp1 : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun _ _ => (1 / 2 : ℝ)
    (extractMacro s1.1 s1.2).p 0 = 1 / 2 ∧
    (extractMacro s1.1 s1.2).H 0 0 = 1 / 4 ∧
    (extractMacro s2.1 s2.2).α = 81 / 64 ∧
    (extractMacro s2.1 s2.2).p 0 = 27 / 32 ∧
    (extractMacro s2.1 s2.2).H 0 0 = 9 / 16 ∧
    (extractMacro a₀ W_ntk1).H 0 0 = 1 / (4 * (N : ℝ)) ∧
    dotProduct a₀ (W_sp1.mulVec (fun _ => 1)) = (N : ℝ) / 2

```

### `M31` — M31 (`M-2` | `M05 × E08`): — Dynamic Nonlinear NFA / AGOP Closure Control, Mixed Active+Dead ReLU Extinction & Nullspace Alignment
*File*: `TheoryLab/NNSubRiemannian/M31NonlinearNFAClosureControl.lean` (845 lines | 9 theorems, 8 lemmas, 0 defs)

```lean
theorem nfa_hadamard_frob_le {m d : ℕ} (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (E : Matrix (Fin m) (Fin m) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ j₁ j₂, |E j₁ j₂| ≤ ε) :
    frobNorm (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * E j₁ j₂) * W) ≤
      ε * (∑ j : Fin m, a j ^ 2) * frobNorm W ^ 2

theorem p_homog_wd_balance_exp_decay {m d N : ℕ} (σ : ℝ → ℝ) (p lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (hhom : ∀ z : ℝ, z * deriv σ z = p * σ z)
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    (j : Fin m) :
    ∀ t : ℝ, 0 ≤ t →
      (∑ k : Fin d, W t j k ^ 2) - p * a t j ^ 2 =
        Real.exp (-(2 * lam) * t) * ((∑ k : Fin d, W 0 j k ^ 2) - p * a 0 j ^ 2)

theorem active_cone_imbalance_wd_decay {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    {j₁ j₂ : Fin m}
    (hact₁ : ∀ t, 0 ≤ t → ∀ α, deriv σ (nlPreAct (W t) X j₁ α) = 1 ∧
      σ (nlPreAct (W t) X j₁ α) = nlPreAct (W t) X j₁ α)
    (hact₂ : ∀ t, 0 ≤ t → ∀ α, deriv σ (nlPreAct (W t) X j₂ α) = 1 ∧
      σ (nlPreAct (W t) X j₂ α) = nlPreAct (W t) X j₂ α) :
    ∀ t : ℝ, 0 ≤ t →
      nlImbalance (a t) (W t) j₁ j₂ =
        Real.exp (-(2 * lam) * t) * nlImbalance (a 0) (W 0) j₁ j₂

theorem dead_neuron_wd_extinction {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    {j : Fin m}
    (hdead : ∀ t, 0 ≤ t → ∀ α, deriv σ (nlPreAct (W t) X j α) = 0 ∧
      σ (nlPreAct (W t) X j α) = 0) :
    ∀ t : ℝ, 0 ≤ t →
      a t j = Real.exp (-lam * t) * a 0 j ∧
      ∀ k : Fin d, W t j k = Real.exp (-lam * t) * W 0 j k

theorem mixed_active_dead_nfa_exp_decay {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    {lam B : ℝ} (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (X : Matrix (Fin d) (Fin N) ℝ) (isActive : Fin m → Bool)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t)
    (hact : ∀ j, isActive j = true → ∀ t, 0 ≤ t → ∀ α,
      deriv σ (nlPreAct (W t) X j α) = 1 ∧ σ (nlPreAct (W t) X j α) = nlPreAct (W t) X j α)
    (hdead : ∀ j, isActive j = false → ∀ t, 0 ≤ t → ∀ α,
      deriv σ (nlPreAct (W t) X j α) = 0 ∧ σ (nlPreAct (W t) X j α) = 0)
    (hbound : ∀ t, 0 ≤ t →
      frobNorm (Matrix.of fun j k => if isActive j then W t j k else 0) ≤ B) :
    let W_A : ℝ → Matrix (Fin m) (Fin d) ℝ :=
      fun t => Matrix.of fun j k => if isActive j then W t j k else 0
    let W_D0 : Matrix (Fin m) (Fin d) ℝ :=
      Matrix.of fun j k => if isActive j then 0 else W 0 j k
    let C_A0 : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun j₁ j₂ => if isActive j₁ && isActive j₂ then nlImbalance (a 0) (W 0) j₁ j₂ else 0
    let G_D0 : Matrix (Fin d) (Fin d) ℝ := featGram W_D0
    (∀ t, 0 ≤ t →
      featGram (W t) * featGram (W t) - nlAGOP σ (a t) (W t) X =
        Real.exp (-(2 * lam) * t) •
          ((W_A t)ᵀ * C_A0 * W_A t + featGram (W_A t) * G_D0 + G_D0 * featGram (W_A t) +
            Real.exp (-(2 * lam) * t) • (G_D0 * G_D0))) ∧
    (∀ t, 0 ≤ t →
      frobNorm (featGram (W t) * featGram (W t) - nlAGOP σ (a t) (W t) X) ≤
        Real.exp (-(2 * lam) * t) *
          (B ^ 2 * frobNorm C_A0 + 2 * B ^ 2 * frobNorm G_D0 + frobNorm G_D0 ^ 2))

theorem leaky_relu_nfa_frob_bound {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hlo : ∀ j α, γ ≤ deriv σ (nlPreAct W X j α))
    (hhi : ∀ j α, deriv σ (nlPreAct W X j α) ≤ 1) :
    frobNorm (featGram W * featGram W - nlAGOP σ a W X) ≤
      frobNorm W ^ 2 * (frobNorm (nlImbalance a W) + (1 - γ ^ 2) * ∑ j : Fin m, a j ^ 2)

theorem smooth_nfa_agop_frob_bound {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {L₁ L₂ Z_max : ℝ} (hZ : 0 ≤ Z_max)
    (hσ' : Differentiable ℝ (deriv σ))
    (h0 : deriv σ 0 = 1)
    (hb1 : ∀ ξ : ℝ, |deriv σ ξ| ≤ L₁)
    (hb2 : ∀ ξ : ℝ, |deriv (deriv σ) ξ| ≤ L₂)
    (hz : ∀ j α, |nlPreAct W X j α| ≤ Z_max) :
    frobNorm (featGram W * featGram W - nlAGOP σ a W X) ≤
      frobNorm W ^ 2 *
        (frobNorm (nlImbalance a W) + 2 * L₁ * L₂ * Z_max * ∑ j : Fin m, a j ^ 2)

theorem nonlinear_gram_nullspace_wd_decay {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (v : Fin d → ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    (hnull : ∀ α : Fin N, ∑ k : Fin d, X k α * v k = 0)
    (hW : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t) :
    ∀ t : ℝ, 0 ≤ t →
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * featGram (W t) k₁ k₂ * v k₂) =
        Real.exp (-(2 * lam) * t) *
          (∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * featGram (W 0) k₁ k₂ * v k₂)

theorem m31_nfa_closure_control_witness :
    (∀ (a : ℝ → Fin 1 → ℝ) (W : ℝ → Matrix (Fin 1) (Fin 2) ℝ) (u : ℝ → Fin 1 → ℝ),
      a 0 0 = 1 → W 0 0 0 = 2 → W 0 0 1 = 0 →
      (∀ t, 0 ≤ t → HasDerivAt (fun s => a s 0)
        (-1 * a t 0 + ∑ α : Fin 1, u t α * (nlPreAct (W t) ![![1], ![0]] 0 α) ^ 2) t) →
      (∀ t, 0 ≤ t → ∀ k, HasDerivAt (fun s => W s 0 k)
        (-1 * W t 0 k + nlHorizW (fun z => z ^ 2) (a t) (W t) ![![1], ![0]] (u t) 0 k) t) →
      ∀ t, 0 ≤ t → (W t 0 0 ^ 2 + W t 0 1 ^ 2) - 2 * a t 0 ^ 2 = 2 * Real.exp (-2 * t)) ∧
    (let X : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
     let W₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![-1, 0]]
     let a₀ : Fin 2 → ℝ := ![1, 3]
     let isA : Fin 2 → Bool := ![true, false]
     let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => Real.exp (-t) • W₀
     let a : ℝ → Fin 2 → ℝ := fun t => Real.exp (-t) • a₀
     ∀ t, 0 ≤ t →
       (featGram (W t) * featGram (W t) - nlAGOP (fun z => max z 0) (a t) (W t) X) 0 0 =
         21 * Real.exp (-4 * t) ∧
       (∀ j, isA j = true → ∀ α, deriv (fun z => max z 0) (nlPreAct (W t) X j α) = 1) ∧
       (∀ j, isA j = false → ∀ α, deriv (fun z => max z 0) (nlPreAct (W t) X j α) = 0)) ∧
    (1 - (4 / 5 : ℝ) ^ 2 = 9 / 25) ∧
    (let X : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
     let v : Fin 2 → ℝ := ![0, 1]
     ∀ (σ : ℝ → ℝ) (a : ℝ → Fin 1 → ℝ) (W : ℝ → Matrix (Fin 1) (Fin 2) ℝ) (u : ℝ → Fin 1 → ℝ),
       W 0 0 1 = 3 →
       (∀ t, 0 ≤ t → ∀ j k, HasDerivAt (fun s => W s j k)
         (-1 * W t j k + nlHorizW σ (a t) (W t) X (u t) j k) t) →
       ∀ t, 0 ≤ t →
         (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, v k₁ * featGram (W t) k₁ k₂ * v k₂) =
           9 * Real.exp (-2 * t))

```

### `M32` — M32 (`M-4` | `M04`): — First-Principles Spectral Emergence & Systems-Overhead Distortion for Neural Scaling Laws
*File*: `TheoryLab/NNSubRiemannian/M32SpectralEmergenceAndOverhead.lean` (1195 lines | 14 theorems, 0 lemmas, 5 defs)

```lean
theorem spectral_transfer_to_m04 {a b κ_lo κ_hi μ_lo μ_hi : ℝ} {lam cSq : ℕ → ℝ} {M : ℕ}
    (ha : 0 < a) (hb : 1 < b) (hκlo : 0 < κ_lo) (hκhi : 0 < κ_hi)
    (hμlo : 0 < μ_lo) (hμhi : 0 < μ_hi)
    (hlam_lo : ∀ k ∈ Finset.Icc 1 M, κ_lo * (k : ℝ) ^ (-a) ≤ lam k)
    (hlam_hi : ∀ k ∈ Finset.Icc 1 M, lam k ≤ κ_hi * (k : ℝ) ^ (-a))
    (hc_lo : ∀ k ∈ Finset.Icc 1 M, μ_lo * (k : ℝ) ^ (-b) ≤ cSq k)
    (hc_hi : ∀ k ∈ Finset.Icc 1 M, cSq k ≤ μ_hi * (k : ℝ) ^ (-b)) :
    let γ : ℝ := (b - 1) / a
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
      generalSpectralLoss lam cSq M t ≤ μ_hi * c_hi * (κ_lo * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_hi * t → 2 * Nat.ceil ((κ_hi * t) ^ (1 / a)) ≤ M →
      μ_lo * c_lo * (κ_hi * t) ^ (-γ) ≤ generalSpectralLoss lam cSq M t)

theorem hierTreeCov_haar_eigenvalue_exact (L : ℕ) (q : ℝ) {d m : ℕ}
    (hd : d < L) (hm : m < 2 ^ d) :
    ((hierTreeCov L q).mulVec (haarVec L d m) = fun i => hierTreeEig L d q * haarVec L d m i) ∧
    ((hierTreeCov L q).mulVec (fun _ => (1 : ℝ)) =
      fun _ => ∑ d' ∈ Finset.range (L + 1), q ^ d' * (2 : ℝ) ^ (L - d'))

theorem haarVec_orthogonal {L d₁ m₁ d₂ m₂ : ℕ}
    (hd₁ : d₁ < L) (hm₁ : m₁ < 2 ^ d₁) (hd₂ : d₂ < L) (hm₂ : m₂ < 2 ^ d₂) :
    (∑ i : Fin (2 ^ L), haarVec L d₁ m₁ i = 0) ∧
    (∑ i : Fin (2 ^ L), haarVec L d₁ m₁ i * haarVec L d₂ m₂ i =
      if d₁ = d₂ ∧ m₁ = m₂ then (2 : ℝ) ^ (L - d₁) else 0)

theorem hierTree_emergent_powerlaw_scaling {L : ℕ} {q s : ℝ}
    (hq0 : 0 < q) (hq2 : q < 2) (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    let r : ℝ := q / 2
    let a : ℝ := Real.log (2 / q) / Real.log 2
    let b : ℝ := Real.log (1 / s) / Real.log 2
    let γ : ℝ := Real.log (1 / (2 * s)) / Real.log (2 / q)
    let lam : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ L * hierTreeEig L (Nat.log 2 k) q
    let cSq : ℕ → ℝ := fun k => s ^ Nat.log 2 k
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (0 < a ∧ 1 < b ∧ γ = (b - 1) / a) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ r * t →
      generalSpectralLoss lam cSq (2 ^ L - 1) t ≤ s⁻¹ * c_hi * (r * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ (1 / (1 - r)) * t →
      2 * Nat.ceil (((1 / (1 - r)) * t) ^ (1 / a)) ≤ 2 ^ L - 1 →
      c_lo * ((1 / (1 - r)) * t) ^ (-γ) ≤ generalSpectralLoss lam cSq (2 ^ L - 1) t)

theorem discrete_laplacian_eig_exact {N : ℕ} (hN : 1 ≤ N) (k x : ℤ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
    2 * ω ^ x - ω ^ (x - 1) - ω ^ (x + 1) = (lapEig N k.natAbs : ℂ) * ω ^ x

theorem discrete_laplacian_two_sided_bound {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) :
    16 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ lapEig N k ∧
    lapEig N k ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2

theorem sobolev_energy_tail_bound {N K M : ℕ} {s B : ℝ} {cSq : ℕ → ℝ}
    (hN : 2 ≤ N) (hM : 2 * M ≤ N) (hK : 1 ≤ K) (hs : 0 < s)
    (hc_nn : ∀ k ∈ Finset.Icc 1 M, 0 ≤ cSq k)
    (hsob : ∑ k ∈ Finset.Icc 1 M, ((N : ℝ) ^ 2 * lapEig N k) ^ s * cSq k ≤ B ^ 2) :
    ∑ k ∈ Finset.Icc K M, cSq k ≤ B ^ 2 * ((16 : ℝ) ^ (-s)) * (K : ℝ) ^ (-2 * s)

theorem sobolev_matern_emergent_scaling {N M : ℕ} {α s : ℝ}
    (hN : 2 ≤ N) (hM : 2 * M ≤ N) (hα : 0 < α) (hs : 1 / 2 < s) :
    let lam : ℕ → ℝ := fun k => ((N : ℝ) ^ 2 * lapEig N k) ^ (-α)
    let cSq : ℕ → ℝ := fun k => ((N : ℝ) ^ 2 * lapEig N k) ^ (-s)
    let a : ℝ := 2 * α
    let b : ℝ := 2 * s
    let γ : ℝ := (2 * s - 1) / (2 * α)
    let κ_lo : ℝ := (4 * Real.pi ^ 2) ^ (-α)
    let κ_hi : ℝ := (16 : ℝ) ^ (-α)
    let μ_lo : ℝ := (4 * Real.pi ^ 2) ^ (-s)
    let μ_hi : ℝ := (16 : ℝ) ^ (-s)
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
      generalSpectralLoss lam cSq M t ≤ μ_hi * c_hi * (κ_lo * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_hi * t → 2 * Nat.ceil ((κ_hi * t) ^ (1 / a)) ≤ M →
      μ_lo * c_lo * (κ_hi * t) ^ (-γ) ≤ generalSpectralLoss lam cSq M t)

theorem exp_kernel_rough_target_log_plateau {α b t : ℝ} {M : ℕ}
    (hα : 0 < α) (hb : 1 < b) (ht : 1 ≤ t)
    (hM : 2 * max 1 (Nat.ceil (Real.log t / α)) ≤ M) :
    (2 : ℝ) ^ (-b) * Real.exp (-2) * (Real.log t / α + 1) ^ (-(b - 1)) ≤
      generalSpectralLoss (fun k => Real.exp (-α * (k : ℝ))) (fun k => (k : ℝ) ^ (-b)) M t

theorem log_plateau_beats_every_powerlaw {α b γ C₁ C₂ : ℝ}
    (hα : 0 < α) (hb : 1 < b) (hγ : 0 < γ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∀ᶠ t : ℝ in atTop, C₂ * t ^ (-γ) < C₁ * (Real.log t / α + 1) ^ (-(b - 1))

theorem powerlaw_kernel_analytic_target_stretched_exp {a β t : ℝ} {M : ℕ}
    (ha : 0 < a) (hβ : 0 < β) (ht : 1 ≤ t) :
    generalSpectralLoss (fun k => (k : ℝ) ^ (-a)) (fun k => Real.exp (-β * (k : ℝ))) M t ≤
      (2 / (1 - Real.exp (-β))) * Real.exp (-min 2 β * t ^ (1 / (a + 1)))

theorem fixed_overhead_apparent_plateau_and_recovery {cStep cFixed γ c_lo c_hi t L : ℝ}
    (hcs : 0 < cStep) (hcf : 0 < cFixed) (hγ : 0 < γ) (hlo : 0 < c_lo) (hhi : 0 < c_hi)
    (ht : 0 < t) (hL_lo : c_lo * t ^ (-γ) ≤ L) (hL_hi : L ≤ c_hi * t ^ (-γ)) :
    let C := cStep * t + cFixed
    (t ≤ cFixed / cStep → cFixed ≤ C ∧ C ≤ 2 * cFixed ∧ c_lo * (cFixed / cStep) ^ (-γ) ≤ L) ∧
    (cFixed / cStep ≤ t →
      cStep * t ≤ C ∧ C ≤ 2 * cStep * t ∧
      c_lo * cStep ^ γ * C ^ (-γ) ≤ L ∧ L ≤ c_hi * (2 * cStep) ^ γ * C ^ (-γ))

theorem superlinear_overhead_degrades_exponent {cLo cHi β γ c_lo c_hi t C L : ℝ}
    (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hβ : 1 < β) (hγ : 0 < γ)
    (hlo : 0 < c_lo) (hhi : 0 < c_hi) (ht : 0 < t)
    (hC_lo : cLo * t ^ β ≤ C) (hC_hi : C ≤ cHi * t ^ β)
    (hL_lo : c_lo * t ^ (-γ) ≤ L) (hL_hi : L ≤ c_hi * t ^ (-γ)) :
    γ / β < γ ∧
    c_lo * cLo ^ (γ / β) * C ^ (-(γ / β)) ≤ L ∧
    L ≤ c_hi * cHi ^ (γ / β) * C ^ (-(γ / β))

theorem m32_spectral_emergence_witness :
    (hierTreeEig 3 0 1 = 7 ∧ hierTreeEig 3 1 1 = 3 ∧ hierTreeEig 3 2 1 = 1 ∧
      (∑ i : Fin (2 ^ 3), haarVec 3 0 0 i * haarVec 3 0 0 i = 8) ∧
      (∑ i : Fin (2 ^ 3), haarVec 3 0 0 i * haarVec 3 1 0 i = 0) ∧
      Real.log (1 / (2 * (1 / 4 : ℝ))) / Real.log (2 / (1 : ℝ)) = 1) ∧
    (lapEig 8 2 = 2 ∧ lapEig 8 4 = 4 ∧
      16 * (2 : ℝ) ^ 2 / (8 : ℝ) ^ 2 ≤ lapEig 8 2 ∧
      lapEig 8 2 ≤ 4 * Real.pi ^ 2 * (2 : ℝ) ^ 2 / (8 : ℝ) ^ 2) ∧
    ((∀ t : ℝ, 1 ≤ t → ∀ M : ℕ, 2 * max 1 (Nat.ceil (Real.log t / 1)) ≤ M →
        (1 / 4 : ℝ) * Real.exp (-2) * (Real.log t + 1) ^ (-(1 : ℝ)) ≤
          generalSpectralLoss (fun k => Real.exp (-1 * (k : ℝ))) (fun k => (k : ℝ) ^ (-(2 : ℝ))) M t) ∧
      (∀ t : ℝ, 1 ≤ t → ∀ M : ℕ,
        generalSpectralLoss (fun k => (k : ℝ) ^ (-(1 : ℝ))) (fun k => Real.exp (-1 * (k : ℝ))) M t ≤
          (2 / (1 - Real.exp (-1))) * Real.exp (-t ^ (1 / 2 : ℝ)))) ∧
    ((1 : ℝ) / 2 < 1 ∧ ∀ t : ℝ, 0 < t →
      (1 : ℝ) * (1 : ℝ) ^ ((1 : ℝ) / 2) * (t ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 : ℝ)))

```

### `M33` — M33 (`M-1` | `M01 × M30` | Unconditional Nonlinear `NTK` Convergence & `μP` Coupling Limit)
*File*: `TheoryLab/NNSubRiemannian/M33NonlinearNTKAndMuPLimit.lean` (1522 lines | 10 theorems, 13 lemmas, 10 defs)

```lean
theorem mvt_taylor1_remainder {σ σ' : ℝ → ℝ} {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hlip : ∀ a b, |σ' a - σ' b| ≤ L₂ * |a - b|) (z₁ z₂ : ℝ) :
    |σ z₂ - σ z₁ - σ' z₁ * (z₂ - z₁)| ≤ L₂ * (z₂ - z₁) ^ 2

theorem symm_contraction_norm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hSym : Aᵀ = A) {lamLo lamHi η : ℝ} (_hlo0 : 0 ≤ lamLo) (hη : 0 < η) (hηHi : η * lamHi ≤ 1)
    (hlo : ∀ v : Fin n → ℝ, lamLo * dotProduct v v ≤ dotProduct v (A.mulVec v))
    (hhi : ∀ v : Fin n → ℝ, dotProduct v (A.mulVec v) ≤ lamHi * dotProduct v v)
    (r : Fin n → ℝ) :
    vecNorm ((1 - η • A).mulVec r) ≤ (1 - η * lamLo) * vecNorm r

theorem hasDerivAt_ntkLoss_entry {N n d : ℕ} (a : Fin N → ℝ) {σ σ' : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt σ (σ' z) z) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W : Fin N → Fin d → ℝ) (j₀ : Fin N) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => (2 : ℝ)⁻¹ * vecNormSq (ntkRes a σ x y (Function.update W j₀ (Function.update (W j₀) k₀ t))))
      (∑ i : Fin n, ntkRes a σ x y W i *
        ((Real.sqrt N)⁻¹ * a j₀ * σ' (dotProduct (W j₀) (x i)) * x i k₀))
      (W j₀ k₀)

theorem ntkGram_psd_and_upper {N n d : ℕ} (hN : 0 < N) {σ' : ℝ → ℝ} {L₁ R : ℝ}
    (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R) (hσ' : ∀ z, |σ' z| ≤ L₁)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (W : Fin N → Fin d → ℝ) (v : Fin n → ℝ) :
    0 ≤ dotProduct v ((ntkGram σ' x W).mulVec v) ∧
    dotProduct v ((ntkGram σ' x W).mulVec v) ≤ (n : ℝ) * L₁ ^ 2 * R ^ 2 * dotProduct v v

theorem ntkGram_perturbation_bound {N n d : ℕ} (hN : 0 < N) {σ' : ℝ → ℝ} {L₁ L₂ R D : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ a b, |σ' a - σ' b| ≤ L₂ * |a - b|)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (W W₀ : Fin N → Fin d → ℝ) (hW : ∀ j, vecNorm (W j - W₀ j) ≤ D)
    (v : Fin n → ℝ) :
    |dotProduct v ((ntkGram σ' x W - ntkGram σ' x W₀).mulVec v)| ≤
      (2 * (n : ℝ) * L₁ * L₂ * R ^ 3 * D) * dotProduct v v

theorem ntkStep_weight_drift {N n d : ℕ} {η L₁ R : ℝ}
    (hη : 0 ≤ η) (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R)
    (a : Fin N → ℝ) (ha : ∀ j, (a j) ^ 2 = 1)
    {σ σ' : ℝ → ℝ} (hσ' : ∀ z, |σ' z| ≤ L₁)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (W : Fin N → Fin d → ℝ) (j : Fin N) :
    vecNorm (ntkStep η a σ σ' x y W j - W j) ≤
      (η * L₁ * R * Real.sqrt n / Real.sqrt N) * vecNorm (ntkRes a σ x y W)

theorem ntk_nonlinear_unconditional_global_exp_conv {N n d : ℕ} (hN : 0 < N) (hn : 0 < n)
    (a : Fin N → ℝ) (ha : ∀ j, (a j) ^ 2 = 1)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R lam₀ η : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hR : 0 ≤ R) (hlam₀ : 0 < lam₀) (hη : 0 < η)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (W₀ : Fin N → Fin d → ℝ)
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hK₀ : ∀ v : Fin n → ℝ, lam₀ * dotProduct v v ≤ dotProduct v ((ntkGram σ' x W₀).mulVec v))
    (hW1 : 2 * (n : ℝ) * L₁ * L₂ * R ^ 3 *
        (4 * L₁ * R * Real.sqrt n * vecNorm (ntkRes a σ x y W₀) / (lam₀ * Real.sqrt N)) ≤ lam₀ / 2)
    (hW2 : (η * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) *
        vecNorm (ntkRes a σ x y W₀) ≤ lam₀ / 4) :
    let W : ℕ → Fin N → Fin d → ℝ := fun t => (ntkStep η a σ σ' x y)^[t] W₀
    let r₀ := vecNorm (ntkRes a σ x y W₀)
    let ρ := 1 - η * lam₀ / 4
    let Dmax := 4 * L₁ * R * Real.sqrt n * r₀ / (lam₀ * Real.sqrt N)
    ∀ t : ℕ,
      vecNorm (ntkRes a σ x y (W t)) ≤ ρ ^ t * r₀ ∧
      (∀ j : Fin N, vecNorm (W t j - W₀ j) ≤ Dmax) ∧
      (∀ v : Fin n → ℝ, |dotProduct v ((ntkGram σ' x (W t) - ntkGram σ' x W₀).mulVec v)| ≤
        (lam₀ / 2) * dotProduct v v) ∧
      (∀ v : Fin n → ℝ, (lam₀ / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (W t)).mulVec v))

theorem mup_nonlinear_replication_invariance {N k n d : ℕ} (hN : 0 < N) (hk : 0 < k)
    (η : ℝ) (σ σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (st₀ : (Fin N → ℝ) × (Fin N → Fin d → ℝ)) :
    let replIdx : Fin (N * k) → Fin N := fun j => ⟨j.val / k, Nat.div_lt_of_lt_mul (by linarith [j.isLt])⟩
    let repl : (Fin N → ℝ) × (Fin N → Fin d → ℝ) →
        (Fin (N * k) → ℝ) × (Fin (N * k) → Fin d → ℝ)

theorem mup_nonlinear_w1_coupling_gronwall {N₁ N₂ n d T : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (π : Fin N₁ → Fin N₂ → ℝ)
    (hπ_nn : ∀ j l, 0 ≤ π j l)
    (hπ_l : ∀ j : Fin N₁, ∑ l : Fin N₂, π j l = (N₁ : ℝ)⁻¹)
    (hπ_r : ∀ l : Fin N₂, ∑ j : Fin N₁, π j l = (N₂ : ℝ)⁻¹)
    {η B_σ L₁ L₂ R Y A : ℝ}
    (hη : 0 ≤ η) (hB : 0 ≤ B_σ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hR : 0 ≤ R) (hY : 0 ≤ Y) (hA : 0 ≤ A)
    {σ σ' : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ_b : ∀ z, |σ z| ≤ B_σ) (hσ' : ∀ z, |σ' z| ≤ L₁)
    (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ Y)
    (st₁₀ : (Fin N₁ → ℝ) × (Fin N₁ → Fin d → ℝ))
    (st₂₀ : (Fin N₂ → ℝ) × (Fin N₂ → Fin d → ℝ))
    (hbd₁ : ∀ t < T, ∀ j : Fin N₁, |((mupNLStep η σ σ' x y)^[t] st₁₀).1 j| ≤ A)
    (hbd₂ : ∀ t < T, ∀ l : Fin N₂, |((mupNLStep η σ σ' x y)^[t] st₂₀).1 l| ≤ A) :
    let st₁ := fun t => (mupNLStep η σ σ' x y)^[t] st₁₀
    let st₂ := fun t => (mupNLStep η σ σ' x y)^[t] st₂₀
    let Kr := A * B_σ + Y
    let Mf := max B_σ (A * L₁ * R)
    let C := (n : ℝ) * ((B_σ + R * A * L₁) * Mf + max (R * Kr * L₁) (Kr * L₁ * R + R ^ 2 * Kr * A * L₂))
    ∀ t ≤ T,
      couplingDist π (st₁ t) (st₂ t) ≤ Real.exp (η * C * t) * couplingDist π st₁₀ st₂₀ ∧
      (t < T → ∀ i : Fin n,
        |mupNLPred σ (st₁ t) (x i) - mupNLPred σ (st₂ t) (x i)| ≤
          Mf * Real.exp (η * C * t) * couplingDist π st₁₀ st₂₀)

theorem m33_ntk_vs_mup_tanh_witness :
    (∀ (N : ℕ), 1024 ≤ N →
      let W₀ : Fin N → Fin 1 → ℝ := fun _ _ => 0
      let a : Fin N → ℝ := fun _ => 1
      let x : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
      let y : Fin 1 → ℝ := fun _ => 1
      let W : ℕ → Fin N → Fin 1 → ℝ :=
        fun t => (ntkStep (1 / 2) a Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2) x y)^[t] W₀
      ∀ t : ℕ,
        vecNorm (ntkRes a Real.tanh x y (W t)) ≤ (7 / 8 : ℝ) ^ t ∧
        (∀ j : Fin N, vecNorm (W t j - W₀ j) ≤ 4 / Real.sqrt N)) ∧
    (∀ (N : ℕ), 0 < N →
      let st₀ : (Fin N → ℝ) × (Fin N → Fin 1 → ℝ) := (fun _ => 1, fun _ _ => 0)
      let x : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
      let y : Fin 1 → ℝ := fun _ => 1
      let st₁ := mupNLStep (1 / 2) Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2) x y st₀
      (∀ j : Fin N, st₁.2 j 0 = 1 / 2) ∧
      mupNLFeatGram Real.tanh x st₀.2 0 0 = 0 ∧
      1 / 9 < mupNLFeatGram Real.tanh x st₁.2 0 0)

```

### `M34` — M34 (`M-5` | `M29 × M31 × Support.BooleanFourierHypercontractivityAndArrow × Support.ProductAzuma`): — Fresh-Prompt-Per-Task Nonlinear Softmax Attention In-Context Retrieval & Full
*File*: `TheoryLab/NNSubRiemannian/M34SoftmaxICLFreshPrompt.lean` (2592 lines | 23 theorems, 18 lemmas, 16 defs)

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

### `M35` — M35 (`M-1` | `M33 × M34`): Random-Init `λ_min(K(0))` & Output Concentration, — Unconditional High-Probability Global NTK Convergence & `n > d` Non-Orthogonal `tanh` Positivity
*File*: `TheoryLab/NNSubRiemannian/M35RandomInitNTK.lean` (1573 lines | 15 theorems, 10 lemmas, 7 defs)

```lean
theorem ntkPopGram_psd_and_upper {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n d : ℕ}
    {σ' : ℝ → ℝ} {L₁ R : ℝ} (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ) (v : Fin n → ℝ) :
    0 ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v) ∧
    dotProduct v ((ntkPopGram σ' x wOf).mulVec v) ≤
      ((n : ℝ) * L₁ ^ 2 * R ^ 2) * dotProduct v v

theorem ntkPopGram_quad_ge_feature_mul_min_norm_sq {Ω : Type*} [Fintype Ω] {n d : ℕ}
    (σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (wOf : Ω → Fin d → ℝ)
    {lamH rMin : ℝ} (hlamH : 0 ≤ lamH) (hrMin : 0 ≤ rMin)
    (hH : ∀ u : Fin n → ℝ,
      lamH * dotProduct u u ≤ dotProduct u ((ntkFeatPopGram σ' x wOf).mulVec u))
    (hx : ∀ i : Fin n, rMin ≤ vecNorm (x i)) (v : Fin n → ℝ) :
    (lamH * rMin ^ 2) * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v)

theorem finite_hoeffding_abs_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Ω → ℝ) {M : ℝ} (hM : 0 < M) (hbound : ∀ ω, |g ω| ≤ M)
    (N : ℕ) (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ) :
    let μ := (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, g ω
    ((Finset.univ.filter (fun s : Fin N → Ω =>
        τ ≤ |(N : ℝ)⁻¹ * (∑ j : Fin N, g (s j)) - μ|)).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ N ≤
      2 * Real.exp (-((N : ℝ) * τ ^ 2) / (8 * M ^ 2))

theorem ntkGram_spectral_conc {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) {σ' : ℝ → ℝ} {L₁ R ε : ℝ}
    (hL₁ : 0 < L₁) (hR : 0 < R) (hε : 0 < ε)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ) :
    ((Finset.univ.filter (fun Widx : Fin N → Ω =>
        ∃ v : Fin n → ℝ,
          ε * dotProduct v v <
            |dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j)) -
              ntkPopGram σ' x wOf).mulVec v)|)).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ N ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-((N : ℝ) * ε ^ 2) / (8 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4))

theorem ntkGram_lambda_min_conc {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) {σ' : ℝ → ℝ} {L₁ R lamInf : ℝ}
    (hL₁ : 0 < L₁) (hR : 0 < R) (hlamInf : 0 < lamInf)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v)) :
    ((Finset.univ.filter (fun Widx : Fin N → Ω =>
        ¬ ∀ v : Fin n → ℝ,
          (lamInf / 2) * dotProduct v v ≤
            dotProduct v ((ntkGram σ' x (fun j => wOf (Widx j))).mulVec v))).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ N ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4))

theorem ntkGram_lambda_min_conc_paired {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) {σ' : ℝ → ℝ} {L₁ R lamInf : ℝ}
    (hL₁ : 0 < L₁) (hR : 0 < R) (hlamInf : 0 < lamInf)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v)) :
    ((Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
        ¬ ∀ v : Fin n → ℝ,
          (lamInf / 2) * dotProduct v v ≤
            dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v))).card : ℝ) /
        (Fintype.card (NeuronInit Ω) : ℝ) ^ N ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4))

theorem ntkPred_init_conc_paired {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) {σ : ℝ → ℝ} {R Bσ t : ℝ}
    (_hR : 0 ≤ R) (hBσ : 0 < Bσ) (ht : 0 ≤ t)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (wOf : Ω → Fin d → ℝ) (hw : ∀ ω, vecNorm (wOf ω) ≤ 1) :
    ((Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
        ∃ i : Fin n, t < |ntkPred (initA s) σ (initW wOf s) (x i)|)).card : ℝ) /
        (Fintype.card (NeuronInit Ω) : ℝ) ^ N ≤
      2 * (n : ℝ) * Real.exp (-(t ^ 2) / (8 * Bσ ^ 2))

theorem ntk_random_init_global_exp_conv_whp {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R Bσ lamInf η t δ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hR : 0 < R) (hBσ : 0 < Bσ)
    (hlamInf : 0 < lamInf) (hη : 0 < η) (ht : 0 ≤ t)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (wOf : Ω → Fin d → ℝ) (hw : ∀ ω, vecNorm (wOf ω) ≤ 1)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v))
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hprobK : 2 * (n : ℝ) ^ 2 *
        Real.exp (-((N : ℝ) * lamInf ^ 2) / (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4)) ≤ δ / 2)
    (hprobF : 2 * (n : ℝ) * Real.exp (-(t ^ 2) / (8 * Bσ ^ 2)) ≤ δ / 2)
    (hW1 : 2 * (n : ℝ) * L₁ * L₂ * R ^ 3 *
        (4 * L₁ * R * Real.sqrt n * (vecNorm y + Real.sqrt n * t) /
          ((lamInf / 2) * Real.sqrt N)) ≤ (lamInf / 2) / 2) :
    let rBound := vecNorm y + Real.sqrt n * t
    let ρ := 1 - η * lamInf / 8
    let Dmax := 8 * L₁ * R * Real.sqrt n * rBound / (lamInf * Real.sqrt N)
    let Good := Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
      let W : ℕ → Fin N → Fin d → ℝ :=
        fun k => (ntkStep η (initA s) σ σ' x y)^[k] (initW wOf s)
      vecNorm (ntkRes (initA s) σ x y (initW wOf s)) ≤ rBound ∧
      (∀ v : Fin n → ℝ, (lamInf / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v)) ∧
      (∀ k : ℕ,
        vecNorm (ntkRes (initA s) σ x y (W k)) ≤ ρ ^ k * rBound ∧
        (∀ j : Fin N, vecNorm (W k j - initW wOf s j) ≤ Dmax) ∧
        (∀ v : Fin n → ℝ,
          |dotProduct v ((ntkGram σ' x (W k) - ntkGram σ' x (initW wOf s)).mulVec v)| ≤
            (lamInf / 4) * dotProduct v v) ∧
        (∀ v : Fin n → ℝ, (lamInf / 4) * dotProduct v v ≤
          dotProduct v ((ntkGram σ' x (W k)).mulVec v))))
    1 - δ ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N

theorem ntk_random_init_global_exp_conv_explicit_N {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R Bσ lamInf η δ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hR : 0 < R) (hBσ : 0 < Bσ)
    (hlamInf : 0 < lamInf) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (wOf : Ω → Fin d → ℝ) (hw : ∀ ω, vecNorm (wOf ω) ≤ 1)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x wOf).mulVec v))
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hNK : (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4 / lamInf ^ 2) *
        Real.log (4 * (n : ℝ) ^ 2 / δ) ≤ (N : ℝ))
    (hNW : let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
        let rBound := vecNorm y + Real.sqrt n * t
        4096 * (n : ℝ) ^ 3 * L₁ ^ 4 * L₂ ^ 2 * R ^ 8 * rBound ^ 2 / lamInf ^ 4 ≤ (N : ℝ)) :
    let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
    let rBound := vecNorm y + Real.sqrt n * t
    let ρ := 1 - η * lamInf / 8
    let Dmax := 8 * L₁ * R * Real.sqrt n * rBound / (lamInf * Real.sqrt N)
    let Good := Finset.univ.filter (fun s : Fin N → NeuronInit Ω =>
      let W : ℕ → Fin N → Fin d → ℝ :=
        fun k => (ntkStep η (initA s) σ σ' x y)^[k] (initW wOf s)
      vecNorm (ntkRes (initA s) σ x y (initW wOf s)) ≤ rBound ∧
      (∀ v : Fin n → ℝ, (lamInf / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (initW wOf s)).mulVec v)) ∧
      (∀ k : ℕ,
        vecNorm (ntkRes (initA s) σ x y (W k)) ≤ ρ ^ k * rBound ∧
        (∀ j : Fin N, vecNorm (W k j - initW wOf s j) ≤ Dmax) ∧
        (∀ v : Fin n → ℝ,
          |dotProduct v ((ntkGram σ' x (W k) - ntkGram σ' x (initW wOf s)).mulVec v)| ≤
            (lamInf / 4) * dotProduct v v) ∧
        (∀ v : Fin n → ℝ, (lamInf / 4) * dotProduct v v ≤
          dotProduct v ((ntkGram σ' x (W k)).mulVec v))))
    1 - δ ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit Ω) : ℝ) ^ N ∧ Good.Nonempty

theorem ntk_rademacher_init_global_exp_conv_explicit_N {N n d : ℕ}
    (hN : 0 < N) (hn : 0 < n) (hd_pos : 0 < d)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R Bσ lamInf η δ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hR : 0 < R) (hBσ : 0 < Bσ)
    (hlamInf : 0 < lamInf) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (hσ_bd : ∀ z, |z| ≤ R → |σ z| ≤ Bσ)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ)
    (hKInf : ∀ v : Fin n → ℝ,
      lamInf * dotProduct v v ≤ dotProduct v ((ntkPopGram σ' x (rademacherW d)).mulVec v))
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hNK : (32 * (n : ℝ) ^ 2 * L₁ ^ 4 * R ^ 4 / lamInf ^ 2) *
        Real.log (4 * (n : ℝ) ^ 2 / δ) ≤ (N : ℝ))
    (hNW : let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
        let rBound := vecNorm y + Real.sqrt n * t
        4096 * (n : ℝ) ^ 3 * L₁ ^ 4 * L₂ ^ 2 * R ^ 8 * rBound ^ 2 / lamInf ^ 4 ≤ (N : ℝ)) :
    let t := Bσ * Real.sqrt (8 * Real.log (4 * (n : ℝ) / δ))
    let rBound := vecNorm y + Real.sqrt n * t
    let ρ := 1 - η * lamInf / 8
    let Dmax := 8 * L₁ * R * Real.sqrt n * rBound / (lamInf * Real.sqrt N)
    let Good := Finset.univ.filter (fun s : Fin N → NeuronInit (Fin d → Bool) =>
      let W : ℕ → Fin N → Fin d → ℝ :=
        fun k => (ntkStep η (initA s) σ σ' x y)^[k] (initW (rademacherW d) s)
      vecNorm (ntkRes (initA s) σ x y (initW (rademacherW d) s)) ≤ rBound ∧
      (∀ v : Fin n → ℝ, (lamInf / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (initW (rademacherW d) s)).mulVec v)) ∧
      (∀ k : ℕ,
        vecNorm (ntkRes (initA s) σ x y (W k)) ≤ ρ ^ k * rBound ∧
        (∀ j : Fin N, vecNorm (W k j - initW (rademacherW d) s j) ≤ Dmax) ∧
        (∀ v : Fin n → ℝ,
          |dotProduct v ((ntkGram σ' x (W k) - ntkGram σ' x (initW (rademacherW d) s)).mulVec v)| ≤
            (lamInf / 4) * dotProduct v v) ∧
        (∀ v : Fin n → ℝ, (lamInf / 4) * dotProduct v v ≤
          dotProduct v ((ntkGram σ' x (W k)).mulVec v))))
    1 - δ ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit (Fin d → Bool)) : ℝ) ^ N ∧
      Good.Nonempty

theorem ntkGram_orthogonal_det_lambda_min {N n d : ℕ} (hN : 0 < N)
    {σ' : ℝ → ℝ} {R rMin cMin : ℝ} (hrMin : 0 ≤ rMin) (hcMin : 0 ≤ cMin)
    (x : Fin n → Fin d → ℝ)
    (horth : ∀ i i' : Fin n, i ≠ i' → dotProduct (x i) (x i') = 0)
    (hnorm_lo : ∀ i : Fin n, rMin ≤ vecNorm (x i))
    (hnorm_hi : ∀ i : Fin n, vecNorm (x i) ≤ R)
    (hσ'_lo : ∀ z : ℝ, |z| ≤ R → cMin ≤ |σ' z|)
    (W : Fin N → Fin d → ℝ) (hW : ∀ j : Fin N, vecNorm (W j) ≤ 1)
    (v : Fin n → ℝ) :
    (cMin ^ 2 * rMin ^ 2) * dotProduct v v ≤ dotProduct v ((ntkGram σ' x W).mulVec v)

theorem ntkGram_antipodal_singular {N n d : ℕ}
    {σ' : ℝ → ℝ} (heven : ∀ z, σ' (-z) = σ' z)
    (x : Fin n → Fin d → ℝ) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (hant : x i₁ = -x i₀)
    (W : Fin N → Fin d → ℝ) :
    let v : Fin n → ℝ := Pi.single i₀ 1 + Pi.single i₁ 1
    dotProduct v v = 2 ∧ dotProduct v ((ntkGram σ' x W).mulVec v) = 0

theorem ntkPopGram_antipodal_singular {Ω : Type*} [Fintype Ω] {n d : ℕ}
    {σ' : ℝ → ℝ} (heven : ∀ z, σ' (-z) = σ' z)
    (x : Fin n → Fin d → ℝ) {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) (hant : x i₁ = -x i₀)
    (wOf : Ω → Fin d → ℝ) :
    let v : Fin n → ℝ := Pi.single i₀ 1 + Pi.single i₁ 1
    dotProduct v v = 2 ∧ dotProduct v ((ntkPopGram σ' x wOf).mulVec v) = 0

theorem tanh_ntkPopGram_n3_d2_pos (v : Fin 3 → ℝ) :
    (1 / 144 : ℝ) * dotProduct v v ≤
      dotProduct v ((ntkPopGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (rademacherW 2)).mulVec v)

theorem m35_random_init_ntk_witness :
    (∀ v : Fin 3 → ℝ,
      (1 / 144 : ℝ) * dotProduct v v ≤
        dotProduct v ((ntkPopGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (rademacherW 2)).mulVec v)) ∧
    (∀ (N : ℕ), 0 < N →
      let y : Fin 3 → ℝ := ![1, -1, 1]
      let t := Real.sqrt (8 * Real.log 120)
      let rBound := vecNorm y + Real.sqrt 3 * t
      let Dmax := 8 * Real.sqrt 2 * Real.sqrt 3 * rBound / ((1 / 144 : ℝ) * Real.sqrt N)
      ((32 * 9 * 1 * 4 / ((1 / 144 : ℝ) ^ 2)) * Real.log 360 ≤ (N : ℝ)) →
      (4096 * 27 * 1 * 4 * 16 * rBound ^ 2 / ((1 / 144 : ℝ) ^ 4) ≤ (N : ℝ)) →
      let Good := Finset.univ.filter (fun s : Fin N → NeuronInit (Fin 2 → Bool) =>
        let W : ℕ → Fin N → Fin 2 → ℝ :=
          fun k => (ntkStep (1 / 6) (initA s) Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2)
            biasData3 y)^[k] (initW (rademacherW 2) s)
        vecNorm (ntkRes (initA s) Real.tanh biasData3 y (initW (rademacherW 2) s)) ≤ rBound ∧
        (∀ v : Fin 3 → ℝ, (1 / 288 : ℝ) * dotProduct v v ≤
          dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3
            (initW (rademacherW 2) s)).mulVec v)) ∧
        (∀ k : ℕ,
          vecNorm (ntkRes (initA s) Real.tanh biasData3 y (W k)) ≤
            (1 - (1 / 6912 : ℝ)) ^ k * rBound ∧
          (∀ j : Fin N, vecNorm (W k j - initW (rademacherW 2) s j) ≤ Dmax) ∧
          (∀ v : Fin 3 → ℝ, (1 / 576 : ℝ) * dotProduct v v ≤
            dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) biasData3 (W k)).mulVec v))))
      (9 / 10 : ℝ) ≤ (Good.card : ℝ) / (Fintype.card (NeuronInit (Fin 2 → Bool)) : ℝ) ^ N ∧
        Good.Nonempty) ∧
    (∀ (N : ℕ), 0 < N → ∀ (W : Fin N → Fin 2 → ℝ), (∀ j, vecNorm (W j) ≤ 1) →
      let xOrth : Fin 2 → Fin 2 → ℝ := ![![(1 : ℝ), 0], ![0, 1]]
      ∀ v : Fin 2 → ℝ, (1 / 16 : ℝ) * dotProduct v v ≤
        dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) xOrth W).mulVec v)) ∧
    (∀ (N : ℕ) (W : Fin N → Fin 2 → ℝ),
      let xAnt : Fin 2 → Fin 2 → ℝ := ![![(-1 : ℝ), 1], ![1, -1]]
      let v : Fin 2 → ℝ := Pi.single 0 1 + Pi.single 1 1
      dotProduct v v = 2 ∧
      dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) xAnt W).mulVec v) = 0 ∧
      dotProduct v ((ntkPopGram (fun z => (Real.cosh z)⁻¹ ^ 2) xAnt (rademacherW 2)).mulVec v) = 0)

```

### `M36` — M36 (`M-2` | `M05 × M31`): — Coercive Regularized-MSE Energy Bounds, ReLU Kink-Crossing Trajectories & Post-Crossing NFA Decay
*File*: `TheoryLab/NNSubRiemannian/M36ReLUKinkAndCoerciveNFA.lean` (1782 lines | 15 theorems, 11 lemmas, 8 defs)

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

theorem bias_free_relu_no_strict_sign_of_zero_in_conv {d N : ℕ}
    (X : Matrix (Fin d) (Fin N) ℝ) (p : Fin N → ℝ)
    (hp_nn : ∀ α, 0 ≤ p α) (hp_sum : ∑ α : Fin N, p α = 1)
    (hzero : ∀ k : Fin d, ∑ α : Fin N, p α * X k α = 0)
    (w : Fin d → ℝ) :
    ¬ (∀ α : Fin N, 0 < ∑ k : Fin d, w k * X k α) ∧
    ¬ (∀ α : Fin N, ∑ k : Fin d, w k * X k α < 0)

theorem relu_mixed_gate_stationary_nfa_counterexample {lam : ℝ} (_hlam : 0 < lam) :
    let X : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
    let a : Fin 1 → ℝ := ![1]
    let W : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let y : Fin 2 → ℝ := ![1 + lam, 0]
    let u : Fin 2 → ℝ := fun α => y α - nlEval relu a W X α
    (-lam * a 0 + ∑ α : Fin 2, u α * relu (nlPreAct W X 0 α) = 0) ∧
    (-lam * W 0 0 + nlHorizW relu a W X u 0 0 = 0) ∧
    nlImbalance a W = 0 ∧
    (featGram W * featGram W - nlAGOP relu a W X) 0 0 = 1 / 2 ∧
    frobNorm (featGram W * featGram W - nlAGOP relu a W X) = 1 / 2

theorem relu_kink_right_active_velocity_pos {tstar : ℝ}
    (hr_pos : 0 < kinkR tstar) (hr_lt2 : kinkR tstar < 2) :
    let r := kinkR tstar
    let z01_dot_right := -(0 : ℝ) + r * ((5 - r * r) + 2 * (5 - r * 0))
    z01_dot_right = r * (15 - r ^ 2) ∧ 0 < z01_dot_right

```

### `M37` — M37 (`M × A` | `M01 × A15 × A39 × O07` | Motivated by `P01`): — Data-Weighted Mahalanobis Modular Norm, Two-Sided Finsler Duality — & Rank-1 Pre-RMSNorm Spike Separation
*File*: `TheoryLab/NNSubRiemannian/M37MahalanobisModularAndRank1Spike.lean` (1174 lines | 13 theorems, 14 lemmas, 5 defs)

```lean
theorem dataOpLe_iff_mahal {m n : ℕ}
    {S_out_inv : Matrix (Fin m) (Fin m) ℝ}
    {S_in S_in_inv : Matrix (Fin n) (Fin n) ℝ}
    (W : Matrix (Fin m) (Fin n) ℝ) {c : ℝ}
    (hSout_sym : S_out_invᵀ = S_out_inv)
    (hSin_sym : S_in_invᵀ = S_in_inv)
    (hLR : S_in * S_in_inv = 1) (hRL : S_in_inv * S_in = 1) :
    DataOpLe S_out_inv S_in W c ↔
      0 ≤ c ∧ ∀ x : Fin n → ℝ,
        mahalSq (S_out_inv * S_out_inv) (W.mulVec x) ≤
          c ^ 2 * mahalSq (S_in_inv * S_in_inv) x

theorem dataOpLe_iff_directional_cov {m n : ℕ}
    {S_in : Matrix (Fin n) (Fin n) ℝ} (W : Matrix (Fin m) (Fin n) ℝ) {c : ℝ}
    (hSin_sym : S_inᵀ = S_in) :
    SpecLe (W * S_in) c ↔
      0 ≤ c ∧ ∀ u : Fin m → ℝ,
        dotProduct u ((W * (S_in * S_in) * Wᵀ).mulVec u) ≤ c ^ 2 * dotProduct u u

theorem dataOpLe_eq_rmsOpLe {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (W : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} :
    DataOpLe ((Real.sqrt (m : ℝ))⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
      (Real.sqrt (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) W c ↔
      RmsOpLe W c

theorem mahalanobis_deep_perturbation_bound {dims : ℕ → ℕ}
    (S Sinv : ∀ k : ℕ, Matrix (Fin (dims k)) (Fin (dims k)) ℝ)
    (hLR : ∀ k, S k * Sinv k = 1) (hRL : ∀ k, Sinv k * S k = 1)
    (W ΔW : ∀ k : ℕ, Matrix (Fin (dims (k + 1))) (Fin (dims k)) ℝ) {δ : ℝ}
    (hW : ∀ k, DataOpLe (Sinv (k + 1)) (S k) (W k) 1)
    (hΔW : ∀ k, DataOpLe (Sinv (k + 1)) (S k) (ΔW k) δ) :
    ∀ L : ℕ,
      DataOpLe (Sinv L) (S 0) (modProd W L) 1 ∧
      DataOpLe (Sinv L) (S 0) (modProd (fun k => W k + ΔW k) L - modProd W L)
        ((1 + δ) ^ L - 1) ∧
      (∀ η : ℝ, 0 ≤ η → 1 ≤ L → δ = η / (L : ℝ) →
        DataOpLe (Sinv L) (S 0) (modProd (fun k => W k + ΔW k) L - modProd W L)
          (Real.exp η - 1))

theorem dataOpLe_dual_pairing {m n : ℕ}
    {S_out S_out_inv : Matrix (Fin m) (Fin m) ℝ}
    {S_in S_in_inv : Matrix (Fin n) (Fin n) ℝ}
    {M P : Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hSout_sym : S_outᵀ = S_out) (hSin_inv_sym : S_in_invᵀ = S_in_inv)
    (hOutLR : S_out * S_out_inv = 1) (hOutRL : S_out_inv * S_out = 1)
    (hInLR : S_in * S_in_inv = 1) (hInRL : S_in_inv * S_in = 1)
    (hpol : IsRectPolar (S_out * M * S_in_inv) P S) :
    let Vstar := S_out * P * S_in_inv
    DataOpLe S_out_inv S_in Vstar 1 ∧
    frobInner M Vstar = Matrix.trace S ∧
    (∀ {c : ℝ}, 0 ≤ c → ∀ V : Matrix (Fin m) (Fin n) ℝ,
      DataOpLe S_out_inv S_in V c → frobInner M V ≤ c * Matrix.trace S)

theorem pre_rmsnorm_mean_spike_split {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    let u : Fin d → ℝ := fun _ => (Real.sqrt (d : ℝ))⁻¹
    let x_perp : Fin d → ℝ := x - (dotProduct u x) • u
    dotProduct u u = 1 ∧
    dotProduct u x_perp = 0 ∧
    (dotProduct u x) ^ 2 = (d : ℝ) * lnMean x ^ 2 ∧
    dotProduct x_perp x_perp = (d : ℝ) * lnVar x ∧
    dotProduct x x = (d : ℝ) * (lnVar x + lnMean x ^ 2)

theorem spikeCov_action_and_cond {n : ℕ} {σ μ : ℝ} {u v : Fin n → ℝ}
    (hσ : 0 < σ) (hμ : 0 ≤ μ) (hu : dotProduct u u = 1) (huv : dotProduct u v = 0) :
    (spikeCov σ μ u).mulVec u = (σ ^ 2 + μ ^ 2) • u ∧
    (spikeCov σ μ u).mulVec v = σ ^ 2 • v ∧
    μ / σ < Real.sqrt (σ ^ 2 + μ ^ 2) / σ

theorem rank1Deflation_eq_orthDiag_pow {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ1 : Q * Qᵀ = 1)
    (i₀ : Fin n) (u : Fin n → ℝ) (hcol : ∀ j, Q j i₀ = u j)
    {σ μ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    let c : Fin n → ℝ := fun i => if i = i₀ then σ ^ 2 + μ ^ 2 else σ ^ 2
    orthDiag Q c = spikeCov σ μ u ∧
    orthDiag Q (fun i => (c i) ^ (-a)) = rank1Deflation σ μ a u ∧
    rank1Deflation σ μ a u = σ ^ (-2 * a) • rank1DeflationUnit σ μ a u

theorem mul_rank1Deflation_apply {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (σ μ a : ℝ) (u : Fin n → ℝ) :
    M * rank1Deflation σ μ a u =
      σ ^ (-2 * a) • M +
        ((σ ^ 2 + μ ^ 2) ^ (-a) - σ ^ (-2 * a)) • Matrix.vecMulVec (M.mulVec u) u

theorem rank1Deflation_mul_and_whitening_unique {n : ℕ} {σ μ : ℝ}
    {u : Fin n → ℝ} (hσ : 0 < σ) (hu : dotProduct u u = 1) :
    (∀ a b : ℝ, rank1Deflation σ μ a u * rank1Deflation σ μ b u =
        rank1Deflation σ μ (a + b) u) ∧
    (rank1Deflation σ μ (-1 / 2) u * rank1Deflation σ μ (-1 / 2) u = spikeCov σ μ u) ∧
    (rank1Deflation σ μ (1 / 2) u * spikeCov σ μ u * rank1Deflation σ μ (1 / 2) u = 1) ∧
    (∀ (v : Fin n → ℝ) (a : ℝ), 0 < μ → dotProduct v v = 1 → dotProduct u v = 0 →
      (rank1Deflation σ μ a u * spikeCov σ μ u * rank1Deflation σ μ a u = 1 ↔ a = 1 / 2))

theorem iso_muon_vs_rank1_spike_slowdown {m n : ℕ}
    {σ μ e₀ : ℝ} {a : Fin m → ℝ} {u v : Fin n → ℝ}
    (hσ : 0 < σ) (hμ : 0 ≤ μ) (he₀ : 0 < e₀)
    (ha : dotProduct a a = 1)
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) (huv : dotProduct u v = 0) :
    let r := Real.sqrt (σ ^ 2 + μ ^ 2)
    let C := spikeCov σ μ u
    let S_C := rank1Deflation σ μ (-1 / 2) u
    let R_half := rank1Deflation σ μ (1 / 2) u
    let E := (e₀ / r) • Matrix.vecMulVec a u + (e₀ / σ) • Matrix.vecMulVec a v
    let G := E * C
    let Eu := Matrix.vecMulVec a u
    let Ev := Matrix.vecMulVec a v
    let w_iso := r • u + σ • v
    let ρ_iso := Real.sqrt (r ^ 2 + σ ^ 2)
    let P_iso := Matrix.vecMulVec a (ρ_iso⁻¹ • w_iso)
    let S_iso := (e₀ / ρ_iso) • Matrix.vecMulVec w_iso w_iso
    let c_iso := Real.sqrt ((r ^ 4 + σ ^ 4) / (r ^ 2 + σ ^ 2))
    let P_r1 := Matrix.vecMulVec a ((Real.sqrt 2)⁻¹ • (u + v))
    let S_r1 := (e₀ / Real.sqrt 2) • Matrix.vecMulVec (u + v) (u + v)
    let D_r1 := P_r1 * R_half
    (S_C * S_C = C ∧
     frobInner (E * S_C) (E * S_C) = 2 * e₀ ^ 2 ∧
     frobInner (E * S_C) Eu = e₀ ∧
     frobInner (E * S_C) Ev = e₀ ∧
     G = e₀ • Matrix.vecMulVec a w_iso) ∧
    (IsRectPolar G P_iso S_iso ∧
     frobInner Eu P_iso = r / ρ_iso ∧
     frobInner Ev P_iso = σ / ρ_iso ∧
     frobInner Eu P_iso / frobInner Ev P_iso = r / σ ∧
     μ / σ < r / σ ∧
     (0 < μ → frobInner Ev P_iso < σ / μ) ∧
     (frobInner ((e₀ * r) • Eu) P_iso) / (frobInner ((e₀ * σ) • Ev) P_iso) = 1 + μ ^ 2 / σ ^ 2 ∧
     DataOpLe (1 : Matrix (Fin m) (Fin m) ℝ) S_C (c_iso⁻¹ • P_iso) 1 ∧
     frobInner ((e₀ * σ) • Ev) (c_iso⁻¹ • P_iso) ≤ e₀ * (σ ^ 2 / r ^ 2)) ∧
    (IsRectPolar (G * R_half) P_r1 S_r1 ∧
     DataOpLe (1 : Matrix (Fin m) (Fin m) ℝ) S_C D_r1 1 ∧
     frobInner ((e₀ * r) • Eu) (Matrix.vecMulVec a ((Real.sqrt 2 * r)⁻¹ • u)) = e₀ / Real.sqrt 2 ∧
     frobInner ((e₀ * σ) • Ev) (Matrix.vecMulVec a ((Real.sqrt 2 * σ)⁻¹ • v)) = e₀ / Real.sqrt 2 ∧
     D_r1 = Matrix.vecMulVec a ((Real.sqrt 2 * r)⁻¹ • u) +
       Matrix.vecMulVec a ((Real.sqrt 2 * σ)⁻¹ • v))

theorem rank1Deflation_fails_anisotropic_perp
    {c₀ c₁ c₂ : ℝ} (hc12 : c₁ ≠ c₂) :
    let e₀ : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![c₀, c₁, c₂]
    ∀ (α β τ : ℝ), 0 < τ →
      let R : Matrix (Fin 3) (Fin 3) ℝ :=
        α • (1 : Matrix (Fin 3) (Fin 3) ℝ) + β • Matrix.vecMulVec e₀ e₀
      R * C * R ≠ τ • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem mahalanobis_spike_m37_witness :
    (lnMean ![11, 9] = 10 ∧ lnVar ![11, 9] = 1 ∧
      dotProduct (![11, 9] : Fin 2 → ℝ) ![11, 9] = 202) ∧
    (let u : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
     let v : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
     let r := Real.sqrt (1 ^ 2 + 10 ^ 2)
     let ρ := Real.sqrt (r ^ 2 + 1 ^ 2)
     10 < r ∧ 1 / ρ < 1 / 10 ∧
     rank1Deflation 1 10 (1 / 2) u * spikeCov 1 10 u * rank1Deflation 1 10 (1 / 2) u = 1 ∧
     orthDiag (1 : Matrix (Fin 2) (Fin 2) ℝ)
       (fun i => (if i = 0 then 1 ^ 2 + 10 ^ 2 else 1 ^ 2) ^ (-(1 / 2 : ℝ))) =
       rank1Deflation 1 10 (1 / 2) u ∧
     (r / ρ) / (1 / ρ) = r ∧
     frobInner (((1 : ℝ) * 1) • Matrix.vecMulVec u v)
       (Matrix.vecMulVec u ((Real.sqrt 2 * 1)⁻¹ • v)) = 1 / Real.sqrt 2 ∧
     frobInner (((1 : ℝ) * r) • Matrix.vecMulVec u u)
       (Matrix.vecMulVec u ((Real.sqrt 2 * r)⁻¹ • u)) = 1 / Real.sqrt 2) ∧
    (∀ α β τ : ℝ, 0 < τ →
      let e₀ : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
      let R := α • (1 : Matrix (Fin 3) (Fin 3) ℝ) + β • Matrix.vecMulVec e₀ e₀
      R * Matrix.diagonal ![100, 4, 1] * R ≠ τ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (∀ (L : ℕ) (η : ℝ), 0 ≤ η → 1 ≤ L →
      let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
      let Sinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 1]
      let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
      let ΔW : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => (η / (L : ℝ)) • 1
      DataOpLe Sinv S (modProd (dims := fun _ => 2) (fun k => W k + ΔW k) L - modProd (dims := fun _ => 2) W L) (Real.exp η - 1))

```

### `M37` — M37-R Closure (`M37WidePolarGaussianLaw.lean` | Reuses Immutable ID `M37`): — Genuine Mathlib Gaussian Random-Matrix Law, A.S. Full Rank & Eigenspace Mixing, — and Exact Identifica
*File*: `TheoryLab/NNSubRiemannian/M37WidePolarGaussianLaw.lean` (1563 lines | 11 theorems, 6 lemmas, 6 defs)

```lean
theorem orthEquiv_measurePreserving_stdGauss {k : ℕ} (T : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    (hnorm : ∀ z, sqNormVec (T z) = sqNormVec z) :
    MeasurePreserving T (stdGaussMeasure k) (stdGaussMeasure k)

theorem mvPolynomial_zero_set_volume_zero :
    ∀ (k : ℕ) (p : MvPolynomial (Fin k) ℝ), p ≠ 0 →
      (volume : Measure (Fin k → ℝ)) {z | MvPolynomial.eval z p = 0} = 0
  | 0, p, hp => by
      have hempty : {z : Fin 0 → ℝ | MvPolynomial.eval z p = 0} = ∅

theorem stdGaussMeasure_mvPoly_zero_null {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (hp : p ≠ 0) :
    stdGaussMeasure k {z | MvPolynomial.eval z p = 0} = 0

theorem noisyGrad_law_eq_gaussX {m n : ℕ} {B τ : ℝ} (hB : 0 < B) :
    let μ := stdGaussMeasure (m * n + m * n)
    let Nfun : (Fin (m * n + m * n) → ℝ) → (Fin m → Fin n → ℝ) := fun z i j => noisyGrad B τ z i j
    let Xfun : (Fin (m * n + m * n) → ℝ) → (Fin m → Fin n → ℝ) := fun z i j => gaussX z i j
    μ.map Nfun = μ.map Xfun

theorem noisyGrad_cov_exact {m n : ℕ} {B τ : ℝ} (hB : 0 < B)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    let μ := stdGaussMeasure (m * n + m * n)
    ∫ z, noisyGrad B τ z i₁ j₁ ∂μ = 0 ∧
    ∫ z, noisyGrad B τ z i₁ j₁ * noisyGrad B τ z i₂ j₂ ∂μ =
      if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0

theorem noisyGrad_posterior_condExp {m n : ℕ} {B τ : ℝ} (hB : 0 < B)
    (i : Fin m) (j : Fin n) :
    let μ := stdGaussMeasure (m * n + m * n)
    let N := noisyGrad (m := m) (n := n) B τ
    μ[fun z => gaussX z i j | matComap N] =ᵐ[μ] fun z => batchSignalFactor B τ * N z i j

theorem gaussian_postStepRisk_eq_oneStepRisk {m n : ℕ} {B τ h : ℝ} (hB : 0 < B)
    (P : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (hPm : ∀ i j, Measurable (fun M => P M i j))
    (hPbd : ∀ M, SpecLe (P M) 1)
    (Rmat : Matrix (Fin n) (Fin n) ℝ) :
    let μ := stdGaussMeasure (m * n + m * n)
    let N := noisyGrad (m := m) (n := n) B τ
    let f_val : ℝ := ∫ z, frobInner (gaussX z) (P (fun i j => gaussX z i j) * Rmat) ∂μ
    let g_val : ℝ := ∫ z, frobNorm (P (fun i j => gaussX z i j) * Rmat) ^ 2 ∂μ
    ∫ z, (1 / 2 : ℝ) * frobNorm (gaussX z - h • (P (fun i j => N z i j) * Rmat)) ^ 2 ∂μ =
      oneStepRisk (m * n : ℝ) B τ h (fun _ => f_val) (fun _ => g_val) 0

theorem noisyGrad_as_full_row_rank {m n : ℕ} (hmn : m ≤ n) {B τ a : ℝ} (hB : 0 < B)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * n)),
      let A := noisyGrad B τ z * orthDiag Q (fun j => c j ^ (1 / 2 - a))
      IsUnit (A * Aᵀ).det

theorem noisyGrad_as_full_col_rank {m n : ℕ} (hnm : n ≤ m) {B τ a : ℝ} (hB : 0 < B)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * n)),
      let A := noisyGrad B τ z * orthDiag Q (fun j => c j ^ (1 / 2 - a))
      IsUnit (Aᵀ * A).det

theorem wide_noisyGrad_as_eigenspace_mixing {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {B τ a : ℝ} (hB : 0 < B)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * n)),
      let A := noisyGrad B τ z * orthDiag Q (fun j => c j ^ (1 / 2 - a))
      let Proj := Aᵀ * (A * Aᵀ)⁻¹ * A
      IsUnit (A * Aᵀ).det ∧ (Qᵀ * Proj * Q) i₀ j₀ ≠ 0

theorem gaussian_wide_1x2_end_to_end_witness :
    let μ := stdGaussMeasure (1 * 2 + 1 * 2)
    let c : Fin 2 → ℝ := ![4, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Rmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let P_a : ℝ → (Fin 1 → Fin 2 → ℝ) → Matrix (Fin 1) (Fin 2) ℝ := fun a M =>
      let a₀ := M 0 0 * (2 : ℝ) ^ (1 - 2 * a)
      let a₁ := M 0 1
      let nm := Real.sqrt (a₀ ^ 2 + a₁ ^ 2)
      Matrix.of fun _ j => if j = 0 then a₀ / nm else a₁ / nm
    let f_indep : ℝ → ℝ := fun a => ∫ z, frobInner (gaussX z) (P_a a (fun i j => gaussX z i j) * Rmat) ∂μ
    let g_indep : ℝ → ℝ := fun a => ∫ z, frobNorm (P_a a (fun i j => gaussX z i j) * Rmat) ^ 2 ∂μ
    (∀ B > 0, ∀ j : Fin 2,
      μ[fun z => gaussX z 0 j | matComap (noisyGrad (m

```

### `M37` — M37 Full-Target Generalization (`M37WidePolarGeneralTarget.lean` | Reuses Immutable ID `M37`): — General `1 ≤ m < n` Wide-Matrix & `1 ≤ n ≤ m` Tall/Square-Matrix — `stdGaussMeasure
*File*: `TheoryLab/NNSubRiemannian/M37WidePolarGeneralTarget.lean` (1571 lines | 4 theorems, 14 lemmas, 9 defs)

```lean
theorem fIndepWide_pos_and_kantorovich_zero_deriv {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b : ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j) :
    0 < fIndepWide (m

theorem gIndepWide_hasDerivAt_neg_and_strictAnti {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b : ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    (hnonscalar : ∃ i₀ j₀ : Fin n, c i₀ ≠ c j₀) (hb : b < 1 / 2) :
    (∀ a : ℝ, 0 < gIndepWide (m

theorem m37_wide_gaussian_full_target {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b : ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    (hnonscalar : ∃ i₀ j₀ : Fin n, c i₀ ≠ c j₀) (hb : b < 1 / 2) :
    let μ := stdGaussMeasure (m * n + m * n)
    let Rmat := scaleMat Q c (1 / 2 - b)
    let f := fIndepWide (m := m) Q c b
    let g := gIndepWide (m := m) Q c b
    (∀ B > 0, ∀ τ : ℝ, ∀ i : Fin m, ∀ j : Fin n,
      μ[fun z => gaussX z i j | matComap (noisyGrad (m

theorem m37_tall_square_gaussian_full_target {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b : ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    (hnonscalar : ∃ i₀ j₀ : Fin n, c i₀ ≠ c j₀) :
    let μ := stdGaussMeasure (m * n + m * n)
    let Rmat := scaleMat Q c (1 / 2 - b)
    let f := fIndepTall (m := m) Q c b
    let g := gIndepTall (m := m) Q c b
    (∀ B > 0, ∀ τ : ℝ, ∀ i : Fin m, ∀ j : Fin n,
      μ[fun z => gaussX z i j | matComap (noisyGrad (m

```

### `M37` — M37 (`M37-R` | `M01 × O05 × O07 × O45` | Motivated by `P01`): — Rectangularity-Dependent Optimal Asymmetric Preconditioning, — Wide-Matrix Projector Derivative & Batch-Size No-Go T
*File*: `TheoryLab/NNSubRiemannian/M37WidePolarRiskAndBatchNoGo.lean` (728 lines | 10 theorems, 0 lemmas, 3 defs)

```lean
theorem rowspace_projector_hasDerivAt {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Ginv : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (Ginv' : Matrix (Fin m) (Fin m) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) {a₀ : ℝ}
    (hL : Lᵀ = L)
    (hA : HasMatDerivAt A (-(A a₀ * L)) a₀)
    (hGinv : HasMatDerivAt Ginv Ginv' a₀)
    (hinv_left : ∀ a, Ginv a * (A a * (A a)ᵀ) = 1)
    (hinv_right0 : (A a₀ * (A a₀)ᵀ) * Ginv a₀ = 1) :
    let Proj : ℝ → Matrix (Fin n) (Fin n) ℝ := fun a => (A a)ᵀ * Ginv a * A a
    HasMatDerivAt Proj (-(Proj a₀ * L * (1 - Proj a₀) + (1 - Proj a₀) * L * Proj a₀)) a₀

theorem wide_projector_curvature_cost_hasDerivAt {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (Proj : ℝ → Matrix (Fin n) (Fin n) ℝ) {b a₀ : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hP_symm : (Proj a₀)ᵀ = Proj a₀) (hP_idem : Proj a₀ * Proj a₀ = Proj a₀)
    (hP_deriv : HasMatDerivAt Proj
      (-(Proj a₀ * orthDiag Q (fun i => Real.log (c i)) * (1 - Proj a₀) +
        (1 - Proj a₀) * orthDiag Q (fun i => Real.log (c i)) * Proj a₀)) a₀) :
    let M := orthDiag Q (fun i => c i ^ (1 - 2 * b))
    let g' := -∑ i : Fin n, ∑ j : Fin n,
      (c i ^ (1 - 2 * b) - c j ^ (1 - 2 * b)) *
      (Real.log (c i) - Real.log (c j)) *
      (Qᵀ * Proj a₀ * Q) i j ^ 2
    HasDerivAt (fun a => Matrix.trace (M * Proj a)) g' a₀ ∧
    (b < 1 / 2 → g' ≤ 0) ∧
    (b < 1 / 2 → (∃ i j : Fin n, c i ≠ c j ∧ (Qᵀ * Proj a₀ * Q) i j ≠ 0) → g' < 0)

theorem tall_square_risk_minimizer_eq_b {mn B τ h b g₀ : ℝ} {f g : ℝ → ℝ}
    (hB : 0 < B) (hh : 0 < h)
    (hg : ∀ a, g a = g₀)
    (hf_max : ∀ a, a ≠ b → f a < f b) :
    ∀ a, a ≠ b → oneStepRisk mn B τ h f g b < oneStepRisk mn B τ h f g a

theorem wide_risk_minimizer_strictly_gt_b {mn B τ h b g' : ℝ} {f g : ℝ → ℝ}
    (hh : 0 < h) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hf_max : ∀ a ∈ Set.Icc (0 : ℝ) 1, f a ≤ f b)
    (hf_deriv : HasDerivAt f 0 b)
    (hg_anti : ∀ a ∈ Set.Icc (0 : ℝ) b, g b ≤ g a)
    (hg_deriv : HasDerivAt g g' b) (hg'_neg : g' < 0) :
    HasDerivAt (oneStepRisk mn B τ h f g) ((h ^ 2 / 2) * g') b ∧
    (h ^ 2 / 2) * g' < 0 ∧
    (∀ a ∈ Set.Icc (0 : ℝ) b, ∃ a' ∈ Set.Ioc b 1,
      oneStepRisk mn B τ h f g a' < oneStepRisk mn B τ h f g a) ∧
    (∀ aStar ∈ Set.Icc (0 : ℝ) 1,
      (∀ a ∈ Set.Icc (0 : ℝ) 1, oneStepRisk mn B τ h f g aStar ≤ oneStepRisk mn B τ h f g a) →
      b < aStar)

theorem fixed_step_batch_comparative_statics {mn B₁ B₂ τ h : ℝ} {f g : ℝ → ℝ}
    {S : Set ℝ} {a₁ a₂ : ℝ}
    (hB1 : 0 < B₁) (hB12 : B₁ < B₂) (hτ : 0 < τ) (hh : 0 < h)
    (ha1 : a₁ ∈ S) (ha2 : a₂ ∈ S)
    (hmin1 : ∀ a ∈ S, oneStepRisk mn B₁ τ h f g a₁ ≤ oneStepRisk mn B₁ τ h f g a)
    (hmin2 : ∀ a ∈ S, oneStepRisk mn B₂ τ h f g a₂ ≤ oneStepRisk mn B₂ τ h f g a) :
    f a₁ ≤ f a₂ ∧
    g a₁ ≤ g a₂ ∧
    (StrictAntiOn f S → a₂ ≤ a₁)

theorem lr_optimized_batch_size_nogo {mn B₁ B₂ τ : ℝ} {f g : ℝ → ℝ}
    (hB1 : 0 < B₁) (hB2 : 0 < B₂) :
    (∀ B : ℝ, 0 < B → ∀ a : ℝ, 0 < f a → 0 < g a →
      let hStar := batchSignalFactor B τ * f a / g a
      0 < hStar ∧
      oneStepRisk mn B τ hStar f g a =
        mn / 2 - (1 / (2 * (1 + τ ^ 2 / B))) * (f a ^ 2 / g a) ∧
      ∀ h : ℝ, oneStepRisk mn B τ hStar f g a ≤ oneStepRisk mn B τ h f g a) ∧
    (∀ (S : Set ℝ) (aStar : ℝ), (∀ a ∈ S, 0 < f a ∧ 0 < g a) → aStar ∈ S →
      ((∀ a ∈ S,
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f a / g a) f g a) ↔
       (∀ a ∈ S, f a ^ 2 / g a ≤ f aStar ^ 2 / g aStar)) ∧
      ((∀ a ∈ S,
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f a / g a) f g a) ↔
       (∀ a ∈ S,
          oneStepRisk mn B₂ τ (batchSignalFactor B₂ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₂ τ (batchSignalFactor B₂ τ * f a / g a) f g a)))

theorem m37_wide_polar_risk_witness :
    let c : Fin 2 → ℝ := ![4, 1]
    let Proj₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • !![4, 2; 2, 1]
    Proj₀ᵀ = Proj₀ ∧
    Proj₀ * Proj₀ = Proj₀ ∧
    (-∑ i : Fin 2, ∑ j : Fin 2,
      (c i ^ (1 - 2 * (0 : ℝ)) - c j ^ (1 - 2 * (0 : ℝ))) *
      (Real.log (c i) - Real.log (c j)) * Proj₀ i j ^ 2) = -(24 / 25 : ℝ) * Real.log 4 ∧
    -(24 / 25 : ℝ) * Real.log 4 < 0

theorem wide_projector_aligned_zero_deriv_counterexample :
    let c : Fin 2 → ℝ := ![4, 1]
    let Proj₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
    Proj₀ᵀ = Proj₀ ∧
    Proj₀ * Proj₀ = Proj₀ ∧
    (-∑ i : Fin 2, ∑ j : Fin 2,
      (c i ^ (1 - 2 * (0 : ℝ)) - c j ^ (1 - 2 * (0 : ℝ))) *
      (Real.log (c i) - Real.log (c j)) * Proj₀ i j ^ 2) = 0

theorem wide_projector_curvature_cost_deriv_uniform_bound {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (m l : Fin n → ℝ) {osc_m osc_l : ℝ}
    (hB_symm : Bᵀ = B) (hB_idem : B * B = B)
    (hm : ∀ i j : Fin n, |m i - m j| ≤ osc_m) (hl : ∀ i j : Fin n, |l i - l j| ≤ osc_l) :
    |∑ i : Fin n, ∑ j : Fin n, (m i - m j) * (l i - l j) * B i j ^ 2| ≤
      Matrix.trace B * osc_m * osc_l

theorem polar_alignment_kantorovich_zero_deriv_at_matched {f : ℝ → ℝ} {b κ : ℝ}
    (hκ : 1 ≤ κ) (hfb : 0 ≤ f b)
    (hsand : ∀ a : ℝ,
      (2 * Real.sqrt (κ ^ (-|a - b|)) / (1 + κ ^ (-|a - b|))) * f b ≤ f a ∧ f a ≤ f b) :
    HasDerivAt f 0 b

```

### `M38` — M38 (`M-5` | `M29 × M34 × A44`): — Two-Layer Causal Induction Heads: Sharp 1-Layer Impossibility, Exact `S_d` Full-Matrix — Symmetry Reduction, 3-Stage Circuit Emergence & Uncondit
*File*: `TheoryLab/NNSubRiemannian/M38TwoLayerInductionHead.lean` (1902 lines | 15 theorems, 34 lemmas, 32 defs)

```lean
theorem oneLayerAttn_perm_inv {m d : ℕ} (Q K Wv Wo : Matrix (Fin d) (Fin d) ℝ)
    (q : Fin d) (y : Fin m ↪ Fin d) (σ : Equiv.Perm (Fin m)) :
    oneLayerAttn Q K Wv Wo q (σ.toEmbedding.trans y) = oneLayerAttn Q K Wv Wo q y

theorem oneLayer_permEquiv_mse_lower {m d : ℕ} (hm : 0 < m)
    (y : Fin m ↪ Fin d) (f : Fin d → ℝ) :
    ((m : ℝ) - 1) / (m : ℝ) ≤
      (1 / (m : ℝ)) * ∑ t : Fin m, vecNormSq (fun i => f i - oneHot (y t) i)

theorem oneLayer_permEquiv_ce_lower {m d : ℕ} (hm : 0 < m)
    (y : Fin m ↪ Fin d) (p : Fin d → ℝ)
    (hp_pos : ∀ c : Fin d, 0 < p c) (hp_sum : ∑ c : Fin d, p c = 1) :
    Real.log (m : ℝ) ≤ (1 / (m : ℝ)) * ∑ t : Fin m, (-Real.log (p (y t)))

theorem oneLayer_permEquiv_top1_upper {m d : ℕ} (hm : 0 < m)
    (y : Fin m ↪ Fin d) (pred : Fin d) :
    (1 / (m : ℝ)) * (∑ t : Fin m, if pred = y t then (1 : ℝ) else 0) ≤ 1 / (m : ℝ)

theorem matrix_eq_smul_projCenter_of_perm_inv_rowSum_zero {d : ℕ} (hd : 2 ≤ d)
    (G : Matrix (Fin d) (Fin d) ℝ)
    (hperm : ∀ (π : Equiv.Perm (Fin d)) (i j : Fin d), G (π i) (π j) = G i j)
    (hrow : ∀ i : Fin d, ∑ j : Fin d, G i j = 0) :
    G = (matFrobInner G (projCenter d) / ((d : ℝ) - 1)) • projCenter d

theorem fullIndPopCE_eq_reduced {m d : ℕ} (hm : 0 < m) (hmd : m < d) (α β w : ℝ) :
    fullIndPopCE m d α (β • projCenter d) (w • projCenter d) = indPopCE m d α β w

theorem fullGradW_eq_smul_projCenter {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (α β w : ℝ) :
    fullGradW m d α (β • projCenter d) (w • projCenter d) =
      (gradW m d α β w / ((d : ℝ) - 1)) • projCenter d

theorem fullGradB_eq_smul_projCenter {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (α β w : ℝ) :
    fullGradB m d α (β • projCenter d) (w • projCenter d) =
      (gradBeta m d α β w / ((d : ℝ) - 1)) • projCenter d

theorem hasDerivAt_fullIndPopCE_alpha_sym {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (α β w : ℝ) :
    HasDerivAt (fun α' => fullIndPopCE m d α' (β • projCenter d) (w • projCenter d))
      (gradAlpha m d α β w) α

theorem fullIndGD_stays_on_sym_manifold {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (η : ℕ → ℝ) (t : ℕ) :
    let s := indGD m d η t
    fullIndGD m d η t = (s.1, s.2.1 • projCenter d, s.2.2 • projCenter d)

theorem indDelta_lower_and_pos {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (w : ℝ) (u : Fin m) :
    attn2Prob α β u u * ((d : ℝ) - (m : ℝ)) * outQOff m d α β w u ≤ indDelta m d α β w u ∧
    0 < indDelta m d α β w u

theorem indPopCE_grad_signs {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {α β w : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    gradW m d α β w < 0 ∧
    gradBeta m d α β w ≤ 0 ∧ (0 < w → gradBeta m d α β w < 0) ∧
    gradAlpha m d α β w ≤ 0 ∧ (0 < β → 0 < w → gradAlpha m d α β w < 0)

theorem indGD_three_stage_emergence {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {η : ℕ → ℝ} (hη : ∀ t, 0 < η t) :
    let s1 := indGD m d η 1
    let s2 := indGD m d η 2
    let s3 := indGD m d η 3
    s1.1 = 0 ∧ s1.2.1 = 0 ∧ s1.2.2 = η 0 * (1 / (m : ℝ) - 1 / (d : ℝ)) ∧ 0 < s1.2.2 ∧
    s2.1 = 0 ∧ 0 < s2.2.1 ∧ s1.2.2 < s2.2.2 ∧
    0 < s3.1 ∧ s2.2.1 < s3.2.1 ∧ s2.2.2 < s3.2.2

theorem twoLayer_induction_global_convergence {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {η : ℕ → ℝ} (hη : ∀ t, 0 < η t)
    (hsum_div : Filter.Tendsto (fun t => ∑ s ∈ Finset.range t, η s) Filter.atTop Filter.atTop) :
    let traj := fullIndGD m d η
    let red := indGD m d η
    (∀ t : ℕ, traj t = ((red t).1, (red t).2.1 • projCenter d, (red t).2.2 • projCenter d)) ∧
    Filter.Tendsto (fun t => (red t).2.2) Filter.atTop Filter.atTop ∧
    (∀ t : ℕ, 2 ≤ t → ∀ (x : Fin (m + 1) ↪ Fin d) (u : Fin m) (i : Fin d), i ≠ x u.succ →
      fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u i <
      fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u (x u.succ)) ∧
    Filter.Tendsto (fun t => fullIndPopCE m d (traj t).1 (traj t).2.1 (traj t).2.2)
      Filter.atTop (nhds 0)

theorem m38_induction_head_witness :
    (∀ (y : Fin 2 ↪ Fin 3) (f : Fin 3 → ℝ) (p : Fin 3 → ℝ) (pred : Fin 3),
      (∀ c, 0 < p c) → ∑ c, p c = 1 →
      (1 / 2 : ℝ) ≤ (1 / 2) * ∑ t : Fin 2, vecNormSq (fun i => f i - oneHot (y t) i) ∧
      Real.log 2 ≤ (1 / 2) * ∑ t : Fin 2, (-Real.log (p (y t))) ∧
      (1 / 2 : ℝ) * (∑ t : Fin 2, if pred = y t then (1 : ℝ) else 0) ≤ 1 / 2) ∧
    (let traj := fullIndGD 2 3 (fun _ => 1)
     let red := indGD 2 3 (fun _ => 1)
     (red 1).2.2 = 1 / 6 ∧
     0 < (red 3).1 ∧ 0 < (red 3).2.1 ∧ 0 < (red 3).2.2 ∧
     (∀ t : ℕ, 2 ≤ t → ∀ (x : Fin 3 ↪ Fin 3) (u : Fin 2) (i : Fin 3), i ≠ x u.succ →
       fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u i <
       fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u (x u.succ)) ∧
     Filter.Tendsto (fun t => fullIndPopCE 2 3 (traj t).1 (traj t).2.1 (traj t).2.2)
       Filter.atTop (nhds 0)) ∧
    (∀ (y : Fin 3 ↪ Fin 4) (f : Fin 4 → ℝ) (p : Fin 4 → ℝ) (pred : Fin 4),
      (∀ c, 0 < p c) → ∑ c, p c = 1 →
      (2 / 3 : ℝ) ≤ (1 / 3) * ∑ t : Fin 3, vecNormSq (fun i => f i - oneHot (y t) i) ∧
      Real.log 3 ≤ (1 / 3) * ∑ t : Fin 3, (-Real.log (p (y t))) ∧
      (1 / 3 : ℝ) * (∑ t : Fin 3, if pred = y t then (1 : ℝ) else 0) ≤ 1 / 3) ∧
    (let traj := fullIndGD 3 4 (fun _ => 1)
     Filter.Tendsto (fun t => fullIndPopCE 3 4 (traj t).1 (traj t).2.1 (traj t).2.2)
       Filter.atTop (nhds 0))

```

### `M39` — M39-R (`M-1` | `M39 × M37-R × O46` | Motivated by `P01`): — Unconditional General `(m, n)` Same-Batch Covariance Posterior Polar `FULL_TARGET`
*File*: `TheoryLab/NNSubRiemannian/M39SameBatchGeneralTarget.lean` (3154 lines | 4 theorems, 17 lemmas, 6 defs)

```lean
theorem cauchy_comonotone_pos_of_cut {n : ℕ} (σ τ l : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hτ : Monotone τ) (hl : Monotone l)
    (p₀ : Fin n) (hp₀ : p₀.val + 1 < n)
    (hτ_st : τ p₀ < τ ⟨p₀.val + 1, hp₀⟩) (hl_st : l p₀ < l ⟨p₀.val + 1, hp₀⟩)
    (i₀ j₀ : Fin n) (hσ_ne : σ i₀ ≠ σ j₀)
    (hcut_ne : (Wᵀ * Matrix.diagonal (fun k => if p₀ < k then (1 : ℝ) else 0) * W) i₀ j₀ ≠ 0) :
    let Tt := Wᵀ * Matrix.diagonal τ * W
    let Lt := Wᵀ * Matrix.diagonal l * W
    0 < ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i

theorem sameBatchG_ae_mvPoly_ne_zero {m n N : ℕ} {X : Matrix (Fin n) (Fin N) ℝ} {σ_w σ_ε : ℝ}
    (hσw : 0 < σ_w) (hS : IsSPD (sampleCov X))
    (p : MvPolynomial (Fin (m * n)) ℝ) (hp : p ≠ 0) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * N)),
      MvPolynomial.eval (fun t => sameBatchG X σ_w σ_ε z
        (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) p ≠ 0

theorem m39_tall_square_gaussian_full_target {m n N : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ j, 0 < s j)
    (hns : ∃ i j : Fin n, s i < s j)
    (hS : sampleCov X = orthDiag Q s) (b : ℝ) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let pMin := pMinEig s δ hns
    let pMax := pMaxEig s δ hns
    let Rmat := orthDiag Q (fun j => s j ^ (-b))
    let f := sameBatchFTall (m := m) X σ_w σ_ε Q s δ b
    let g₀ := ∑ j : Fin n, s j ^ (-2 * b)
    (∀ h a : ℝ,
      ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE σ_w z -
        h • (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat)) ^ 2 ∂μ =
      (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g₀) ∧
    (0 < pMin ∧ pMin ≤ pMax ∧ pMax < 1) ∧
    (∀ a : ℝ, 0 < f a) ∧
    StrictMonoOn f (Set.Iic (b + pMin)) ∧
    StrictAntiOn f (Set.Ici (b + pMax)) ∧
    (∀ h > 0, ∀ aStar : ℝ,
      (∀ a : ℝ, (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f aStar + (h ^ 2 / 2) * g₀ ≤
        (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g₀) →
      aStar ∈ Set.Icc (b + pMin) (b + pMax))

theorem m39_wide_gaussian_full_target {m n N : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ j, 0 < s j)
    (hns : ∃ i j : Fin n, s i < s j)
    (hS : sampleCov X = orthDiag Q s) (b : ℝ) (hb : 0 ≤ b) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let pMin := pMinEig s δ hns
    let pMax := pMaxEig s δ hns
    let Rmat := orthDiag Q (fun j => s j ^ (-b))
    let f := sameBatchFWide (m := m) X σ_w σ_ε Q s δ b
    let g := sameBatchGWide (m := m) X σ_w σ_ε Q s b
    (∀ h a : ℝ,
      ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE σ_w z -
        h • (widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat)) ^ 2 ∂μ =
      (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g a) ∧
    (0 < pMin ∧ pMin ≤ pMax ∧ pMax < 1) ∧
    (∀ a : ℝ, 0 < f a) ∧
    (∀ a : ℝ, 0 < g a) ∧
    StrictMonoOn f (Set.Iic (b + pMin)) ∧
    StrictAntiOn f (Set.Ici (b + pMax)) ∧
    (b = 0 → ∀ h > 0, ∀ aStar : ℝ,
      (∀ a : ℝ, (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f aStar + (h ^ 2 / 2) * g aStar ≤
        (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g a) →
      aStar ∈ Set.Icc pMin pMax) ∧
    (0 < b →
      StrictMono g ∧
      (∀ h > 0, ∀ aStar : ℝ,
        (∀ a : ℝ, (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f aStar + (h ^ 2 / 2) * g aStar ≤
          (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g a) →
        aStar < b + pMax) ∧
      (∀ aStar : ℝ,
        (∀ a : ℝ, (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - (1 / 2 : ℝ) * (f aStar ^ 2 / g aStar) ≤
          (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - (1 / 2 : ℝ) * (f a ^ 2 / g a)) →
        aStar < b + pMax))

```

### `M39` — M39 (`M-SAMPLE-POLAR` | `M37 × O45 × O07 × D42` | Motivated by `P01`): — Same-Batch Covariance Estimation Breaks the Gaussian Batch-Size No-Go — via Posterior Spectral Shrinkage
*File*: `TheoryLab/NNSubRiemannian/M39SampleBatchPosteriorPolar.lean` (2514 lines | 14 theorems, 43 lemmas, 22 defs)

```lean
theorem condExp_dot_eq_zero_of_orth {k : ℕ} {α : Type*} [mα : MeasurableSpace α]
    (u : Fin k → ℝ) (G : (Fin k → ℝ) → α)
    (hGm : Measurable G)
    (hGinv : u ≠ 0 → ∀ z, G (householderVec u z) = G z) :
    (stdGaussMeasure k)[fun z => dotVec u z | MeasurableSpace.comap G mα] =ᵐ[stdGaussMeasure k] 0

theorem same_batch_gaussian_posterior_condExp {m n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (i : Fin m) (j : Fin n) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let K := (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    let G := sameBatchG (m := m) X σ_w σ_ε
    μ[fun z => gaussE σ_w z i j | matComap G] =ᵐ[μ] fun z => (G z * K) i j

theorem same_batch_residual_covariance {m n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let K := (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    let R := fun z => gaussE σ_w z - sameBatchG (m := m) X σ_w σ_ε z * K
    ∫ z, R z i₁ j₁ * R z i₂ j₂ ∂μ =
      (if i₁ = i₂ then 1 else 0) * ((σ_ε ^ 2 / (N : ℝ)) * K j₁ j₂)

theorem same_batch_expected_risk_tower {m n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (P : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (hPm : ∀ i j, Measurable (fun M => P M i j))
    (hPbd : ∀ M, SpecLe (P M) 1)
    (Rmat : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let K := (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    let G := sameBatchG (m := m) X σ_w σ_ε
    ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE σ_w z - h • (P (fun i j => G z i j) * Rmat)) ^ 2 ∂μ =
      (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) -
        h * ∫ z, frobInner (G z * K) (P (fun i j => G z i j) * Rmat) ∂μ +
        (h ^ 2 / 2) * ∫ z, frobNorm (P (fun i j => G z i j) * Rmat) ^ 2 ∂μ

theorem cauchy_quadForm_nonneg_and_eq_zero_iff {n : ℕ} (σ u : Fin n → ℝ) (hσ : ∀ i, 0 ≤ σ i) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, (σ i * σ j / (σ i + σ j)) * u i * u j ∧
    ((∑ i : Fin n, ∑ j : Fin n, (σ i * σ j / (σ i + σ j)) * u i * u j) = 0 →
      ∀ c : ℝ, 0 < c → (∑ i : Fin n with σ i = c, u i) = 0)

theorem cauchy_comonotone_nonneg {n : ℕ} (σ τ l : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hτ : Monotone τ) (hl : Monotone l) :
    let Tt := Wᵀ * Matrix.diagonal τ * W
    let Lt := Wᵀ * Matrix.diagonal l * W
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i

theorem cauchy_anticomonotone_nonpos {n : ℕ} (σ τ l : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hτ : Antitone τ) (hl : Monotone l) :
    let Tt := Wᵀ * Matrix.diagonal τ * W
    let Lt := Wᵀ * Matrix.diagonal l * W
    ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i ≤ 0

theorem two_eigenvalue_exact_global_max {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    {b s_H s_L δ : ℝ} (hsL : 0 < s_L) (hLH : s_L < s_H) (hδ : 0 < δ)
    (hs : ∀ i, s i = s_L ∨ s i = s_H)
    (G : Matrix (Fin m) (Fin n) ℝ) (a : ℝ)
    (P_a P_star : Matrix (Fin m) (Fin n) ℝ) (S_a S_star : Matrix (Fin n) (Fin n) ℝ)
    (hpol_a : IsRectPolar (G * orthDiag Q (fun i => s i ^ (-a))) P_a S_a)
    (hpol_star : IsRectPolar (G * orthDiag Q (fun i => s i ^ (-(twoEigOpt b s_H s_L δ)))) P_star S_star) :
    let B₀ := G * orthDiag Q (fun i => s i ^ (-b) / (s i + δ))
    frobInner B₀ P_a ≤ frobInner B₀ P_star

theorem two_eigenvalue_bounds_and_mono_N {b s_H s_L σ_w σ_ε : ℝ}
    (hsL : 0 < s_L) (hLH : s_L < s_H) (hσw : 0 < σ_w) (hσε : 0 < σ_ε) :
    let δ : ℕ → ℝ := fun N => σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    (∀ N : ℕ, 0 < N →
      b + shrink s_L (δ N) < twoEigOpt b s_H s_L (δ N) ∧
      twoEigOpt b s_H s_L (δ N) < b + shrink s_H (δ N) ∧
      b + shrink s_H (δ N) < b + 1) ∧
    (∀ N₁ N₂ : ℕ, 0 < N₁ → N₁ < N₂ →
      twoEigOpt b s_H s_L (δ N₁) < twoEigOpt b s_H s_L (δ N₂)) ∧
    Tendsto (fun N : ℕ => twoEigOpt b s_H s_L (δ N)) atTop (nhds (b + 1))

theorem exponent_localization_of_const_g {f : ℝ → ℝ} {c₀ g₀ h b pMin pMax aStar : ℝ}
    (hh : 0 < h)
    (hinc : StrictMonoOn f (Set.Iic (b + pMin)))
    (hdec : StrictAntiOn f (Set.Ici (b + pMax)))
    (hopt : ∀ a : ℝ, c₀ - h * f aStar + h ^ 2 / 2 * g₀ ≤ c₀ - h * f a + h ^ 2 / 2 * g₀) :
    aStar ∈ Set.Icc (b + pMin) (b + pMax)

theorem wide_same_batch_curvature_cost_hasDerivAt {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (Proj : ℝ → Matrix (Fin n) (Fin n) ℝ) {b a₀ : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ i, 0 < s i) (hb : 0 < b)
    (hP_symm : (Proj a₀)ᵀ = Proj a₀) (hP_idem : Proj a₀ * Proj a₀ = Proj a₀)
    (hP_deriv : HasMatDerivAt Proj
      (-(Proj a₀ * orthDiag Q (fun i => Real.log (s i)) * (1 - Proj a₀) +
        (1 - Proj a₀) * orthDiag Q (fun i => Real.log (s i)) * Proj a₀)) a₀) :
    let M := orthDiag Q (fun i => s i ^ (-2 * b))
    let g' := -∑ i : Fin n, ∑ j : Fin n,
      (s i ^ (-2 * b) - s j ^ (-2 * b)) * (Real.log (s i) - Real.log (s j)) *
        (Qᵀ * Proj a₀ * Q) i j ^ 2
    HasDerivAt (fun a => (M * Proj a).trace) g' a₀ ∧
    0 ≤ g' ∧
    ((∃ i j, s i ≠ s j ∧ (Qᵀ * Proj a₀ * Q) i j ≠ 0) → 0 < g')

theorem wide_strict_downward_correction_fixed_h {f g : ℝ → ℝ} {c₀ h aRef df dg aStar : ℝ}
    (hh : 0 < h)
    (hf_deriv : HasDerivAt f df aRef) (hg_deriv : HasDerivAt g dg aRef)
    (hdf : df ≤ 0) (hdg : 0 < dg)
    (hf_anti : AntitoneOn f (Set.Ici aRef))
    (hg_mono : MonotoneOn g (Set.Ici aRef))
    (hopt : ∀ a : ℝ, c₀ - h * f aStar + h ^ 2 / 2 * g aStar ≤ c₀ - h * f a + h ^ 2 / 2 * g a) :
    aStar < aRef

theorem wide_strict_downward_correction_lr_opt {f g : ℝ → ℝ} {c₀ aRef df dg aStar : ℝ}
    (hf_pos : ∀ a, 0 < f a) (hg_pos : ∀ a, 0 < g a)
    (hf_deriv : HasDerivAt f df aRef) (hg_deriv : HasDerivAt g dg aRef)
    (hdf : df ≤ 0) (hdg : 0 < dg)
    (hf_anti : AntitoneOn f (Set.Ici aRef))
    (hg_mono : MonotoneOn g (Set.Ici aRef))
    (hopt : ∀ a : ℝ, c₀ - (1 / 2 : ℝ) * (f aStar ^ 2 / g aStar) ≤
      c₀ - (1 / 2 : ℝ) * (f a ^ 2 / g a)) :
    aStar < aRef

theorem m39_same_batch_wide_1x2_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 * Real.sqrt 2, Real.sqrt 2]
    let μ := stdGaussMeasure (1 * 2 + 1 * 2)
    let K := (sampleCov X + (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹
    let G := sameBatchG (m := 1) X 1 1
    let Rmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), 1]
    let R_exp : ℝ → ℝ → ℝ := fun h a =>
      ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE 1 z - h • (witnessP1x2 a (fun i j => G z i j) * Rmat)) ^ 2 ∂μ
    let f_exp : ℝ → ℝ := fun a => ∫ z, witnessF1x2 (G z 0 0) (G z 0 1) a ∂μ
    let g_exp : ℝ → ℝ := fun a => ∫ z, witnessG1x2 (G z 0 0) (G z 0 1) a ∂μ
    sampleCov X = Matrix.diagonal ![4, 1] ∧
    (∀ j : Fin 2, μ[fun z => gaussE 1 z 0 j | matComap G] =ᵐ[μ] fun z => (G z * K) 0 j) ∧
    (∫ z, (gaussE 1 z - G z * K) 0 0 * (gaussE 1 z - G z * K) 0 0 ∂μ = 1 / 9 ∧
     ∫ z, (gaussE 1 z - G z * K) 0 1 * (gaussE 1 z - G z * K) 0 1 ∂μ = 1 / 3) ∧
    (twoEigOpt (1 / 2) 4 1 (1 / 2) = 1 / 2 + Real.log 3 / Real.log 4 ∧
     7 / 6 < twoEigOpt (1 / 2) 4 1 (1 / 2) ∧
     twoEigOpt (1 / 2) 4 1 (1 / 2) < twoEigOpt (1 / 2) 4 1 (1 / 4) ∧
     twoEigOpt (1 / 2) 4 1 (1 / 4) < 25 / 18 ∧
     (25 / 18 : ℝ) < 3 / 2 ∧
     Tendsto (fun N : ℕ => twoEigOpt (1 / 2) 4 1 (1 / (N : ℝ))) atTop (nhds (3 / 2))) ∧
    (∀ h a, R_exp h a = 1 - h * f_exp a + h ^ 2 / 2 * g_exp a) ∧
    (∀ h > 0, ∀ aStar, (∀ a, R_exp h aStar ≤ R_exp h a) → aStar < twoEigOpt (1 / 2) 4 1 (1 / 2)) ∧
    (∀ aStar, (∀ a, 1 - (1 / 2 : ℝ) * (f_exp aStar ^ 2 / g_exp aStar) ≤
        1 - (1 / 2 : ℝ) * (f_exp a ^ 2 / g_exp a)) → aStar < twoEigOpt (1 / 2) 4 1 (1 / 2))

```

### `M40` — M40 (`M-5` | `M38 × C01`): — Multi-Lag Causal Induction Heads, Factored `(Q₂, K₂, W_O, W_V)` `C01` Balance & — Asymmetric Escape, and Duplicate-Token Conflicting-Target Bayes Floor
*File*: `TheoryLab/NNSubRiemannian/M40MultiLagFactoredInductionHead.lean` (2113 lines | 14 theorems, 19 lemmas, 16 defs)

```lean
theorem mlSVal_diag_gt_off {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, hm⟩) {u k : Fin m} (hk : k ≠ u) :
    mlSVal a u k < mlSVal a u u

theorem mlDelta_lower_and_pos {m d : ℕ} (hm : 0 < m) (hmd : m < d) {a : Fin m → ℝ}
    {β w : ℝ} (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, hm⟩) (hβ : 0 ≤ β) (u : Fin m) :
    mlAttn2 a β u u * ((d : ℝ) - (m : ℝ)) * mlOutQOff m d a β w u ≤ mlDelta m d a β w u ∧
    0 < mlDelta m d a β w u

theorem hasDerivAt_mlPopCE_a {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (a : Fin m → ℝ) (β w : ℝ) (Δ : Fin m) :
    HasDerivAt (fun x => mlPopCE m d (Function.update a Δ x) β w) (mlGradA m d a β w Δ) (a Δ)

theorem hasDerivAt_mlPopCE_beta {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (a : Fin m → ℝ) (β w : ℝ) :
    HasDerivAt (fun b => mlPopCE m d a b w) (mlGradB m d a β w) β

theorem hasDerivAt_mlPopCE_w {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (a : Fin m → ℝ) (β w : ℝ) :
    HasDerivAt (fun v => mlPopCE m d a β v) (mlGradW m d a β w) w

theorem mlGradA_sum_zero {m d : ℕ} (a : Fin m → ℝ) (β w : ℝ) :
    ∑ Δ : Fin m, mlGradA m d a β w Δ = 0

theorem mlPopCE_grad_signs_and_lag1_dominance {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {a : Fin m → ℝ} {β w : ℝ}
    (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, by omega⟩) (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    mlGradW m d a β w < 0 ∧
    mlGradB m d a β w ≤ 0 ∧
    (0 < w → mlGradB m d a β w < 0) ∧
    mlGradA m d a β w ⟨0, by omega⟩ ≤ 0 ∧
    (0 < β → 0 < w → mlGradA m d a β w ⟨0, by omega⟩ < 0) ∧
    (0 < β → 0 < w → ∀ Δ : Fin m, Δ ≠ ⟨0, by omega⟩ →
      mlGradA m d a β w ⟨0, by omega⟩ < mlGradA m d a β w Δ)

theorem mlGradA_distractor_negative_counterexample :
    let a : Fin 3 → ℝ := ![0, Real.log 10, 0]
    mlGradA 3 4 a 2 4 ⟨2, by omega⟩ < 0

theorem factored_ind_imbalance_const
    {d rB rW : Type*} [Fintype d] [Fintype rB] [Fintype rW]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W₁B : ℝ → Matrix rB d ℝ) (W₂B : ℝ → Matrix d rB ℝ) (UB : ℝ → Matrix d d ℝ)
    (W₁W : ℝ → Matrix rW d ℝ) (W₂W : ℝ → Matrix d rW ℝ) (UW : ℝ → Matrix d d ℝ)
    (h1B : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁B τ i j) (horizStep1 (W₂B t) (UB t) i j) t)
    (h2B : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₂B τ i j) (horizStep2 (W₁B t) (UB t) i j) t)
    (h1W : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁W τ i j) (horizStep1 (W₂W t) (UW t) i j) t)
    (h2W : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₂W τ i j) (horizStep2 (W₁W t) (UW t) i j) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    imbalance (W₁B t₁) (W₂B t₁) = imbalance (W₁B t₂) (W₂B t₂) ∧
    imbalance (W₁W t₁) (W₂W t₁) = imbalance (W₁W t₂) (W₂W t₂)

theorem factored_zero_init_saddle {m d : ℕ} (hm : 0 < m) (hmd : m < d) (η : ℝ) :
    ∀ t : ℕ,
      factIndGD m d η 0 0 0 0 t = (fun _ => 0, 0, 0, 0, 0) ∧
      mlPopCE m d (factIndGD m d η 0 0 0 0 t).1 0 0 = Real.log (d : ℝ)

theorem factored_multiLag_3stage_and_global_conv {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {η q₀ u₀ : ℝ} (hη : 0 < η) (hq₀ : 0 < q₀) (hu₀ : 0 < u₀) :
    let tr := factIndGD m d η q₀ 0 u₀ 0
    (0 < (tr 1).2.2.2.1 * (tr 1).2.2.2.2 ∧ (tr 1).2.1 * (tr 1).2.2.1 = 0 ∧
      (tr 1).1 = fun _ => 0) ∧
    (0 < (tr 2).2.1 * (tr 2).2.2.1 ∧ (tr 2).1 = fun _ => 0) ∧
    (∀ t : ℕ, 3 ≤ t → ∀ Δ : Fin m, Δ ≠ ⟨0, by omega⟩ →
      (tr t).1 Δ < (tr t).1 ⟨0, by omega⟩) ∧
    (∀ t : ℕ, 2 ≤ t → ∀ u k : Fin m, k ≠ u →
      mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u k <
        mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u u) ∧
    Filter.Tendsto (fun t => (tr t).2.2.2.1 * (tr t).2.2.2.2) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun t =>
      mlPopCE m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1) ((tr t).2.2.2.1 * (tr t).2.2.2.2))
      Filter.atTop (nhds 0)

theorem dupToken_ce_eq_entropy_add_kl {p r q₁ q₂ : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hsum : q₁ + q₂ ≤ 1) :
    let π := p / (p + r)
    let kl := π * Real.log (π / q₁) + (1 - π) * Real.log ((1 - π) / q₂)
    dupCE p r q₁ q₂ = binEntropy π + kl ∧
    binEntropy π ≤ dupCE p r q₁ q₂ ∧
    (dupCE p r q₁ q₂ = binEntropy π ↔ q₁ = π ∧ q₂ = 1 - π)

theorem dupToken_top1_phase_transition {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    (p > r → 1 / 2 < p / (p + r) ∧ r / (p + r) < 1 / 2) ∧
    (p = r → p / (p + r) = 1 / 2 ∧ r / (p + r) = 1 / 2) ∧
    (p < r → p / (p + r) < 1 / 2 ∧ 1 / 2 < r / (p + r))

theorem m40_multilag_factored_dup_witness :
    (∀ t : ℕ, mlPopCE 3 4 (factIndGD 3 4 1 0 0 0 0 t).1 0 0 = Real.log 4) ∧
    (let tr := factIndGD 3 4 1 1 0 1 0
     0 < (tr 1).2.2.2.1 * (tr 1).2.2.2.2 ∧
     0 < (tr 2).2.1 * (tr 2).2.2.1 ∧
     (∀ Δ : Fin 3, Δ ≠ ⟨0, by omega⟩ → (tr 3).1 Δ < (tr 3).1 ⟨0, by omega⟩) ∧
     (∀ t : ℕ, 2 ≤ t → ∀ u k : Fin 3, k ≠ u →
       mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u k <
         mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u u) ∧
     Filter.Tendsto (fun t =>
       mlPopCE 3 4 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) ((tr t).2.2.2.1 * (tr t).2.2.2.2))
       Filter.atTop (nhds 0)) ∧
    (mlGradA 3 4 ![0, Real.log 10, 0] 2 4 ⟨2, by omega⟩ < 0) ∧
    (dupCE (3 / 4) (1 / 4) (3 / 4) (1 / 4) = binEntropy (3 / 4) ∧
      binEntropy (3 / 4) < dupCE (3 / 4) (1 / 4) (1 / 2) (1 / 2) ∧
      (1 / 2 : ℝ) < (3 / 4 : ℝ) / (3 / 4 + 1 / 4) ∧ (1 / 4 : ℝ) / (3 / 4 + 1 / 4) < 1 / 2)

```

### `M41` — M41 (`M-1` | `D48 × M39-R`): — Random-Batch Gaussian Wishart Polar Shrinkage Concentration, — Unconditional High-Probability Exponent Localization & `O(1/N)` Asymptotic Law
*File*: `TheoryLab/NNSubRiemannian/M41RandomWishartPolarShrinkage.lean` (542 lines | 6 theorems, 1 lemmas, 0 defs)

```lean
theorem pairShrinkSlope_mvt_bounds {s₁ s₂ δ : ℝ}
    (hs₁ : 0 < s₁) (h12 : s₁ < s₂) (hδ : 0 < δ) :
    s₁ / (s₁ + δ) < pairShrinkSlope s₁ s₂ δ ∧
    pairShrinkSlope s₁ s₂ δ < s₂ / (s₂ + δ)

theorem pMin_pMax_in_band {n : ℕ} {s : Fin n → ℝ} {δ sLo sHi : ℝ}
    (hsLo : 0 < sLo) (hδ : 0 < δ) (hns : ∃ i j : Fin n, s i < s j)
    (hband : ∀ j : Fin n, sLo ≤ s j ∧ s j ≤ sHi) :
    sLo / (sLo + δ) < pMinEig s δ hns ∧
    pMaxEig s δ hns < sHi / (sHi + δ)

theorem eigs_in_band_and_nonscalar_of_opNorm {n : ℕ}
    {S Sig Q : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    {lamMin lamMax η : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hS : S = orthDiag Q s)
    (hOp : OpNormLe (S - Sig) η)
    (hRay : ∀ v : Fin n → ℝ, euclNormSq v = 1 →
      lamMin ≤ dotProduct v (Sig.mulVec v) ∧ dotProduct v (Sig.mulVec v) ≤ lamMax)
    (uMin uMax : Fin n → ℝ) (huMin : euclNormSq uMin = 1) (huMax : euclNormSq uMax = 1)
    (hAtMin : dotProduct uMin (Sig.mulVec uMin) = lamMin)
    (hAtMax : dotProduct uMax (Sig.mulVec uMax) = lamMax)
    (hη_pos : η < lamMin) (hη_gap : 2 * η < lamMax - lamMin) :
    (∀ j : Fin n, 0 < s j ∧ lamMin - η ≤ s j ∧ s j ≤ lamMax + η) ∧
    (∃ i j : Fin n, s i < s j)

theorem m41_random_wishart_tall_polar_hp {m n N : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hN : 1 ≤ N)
    {Sig : Matrix (Fin n) (Fin n) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lamMin lamMax s σ_w σ_ε : ℝ}
    (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hs : 0 ≤ s)
    (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (hRay : ∀ v : Fin n → ℝ, euclNormSq v = 1 →
      lamMin ≤ dotProduct v (Sig.mulVec v) ∧ dotProduct v (Sig.mulVec v) ≤ lamMax)
    (uMin uMax : Fin n → ℝ) (huMin : euclNormSq uMin = 1) (huMax : euclNormSq uMax = 1)
    (hAtMin : dotProduct uMin (Sig.mulVec uMin) = lamMin)
    (hAtMax : dotProduct uMax (Sig.mulVec uMax) = lamMax)
    (hsmall :
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      L * ε < lamMin ∧ 2 * (L * ε) < lamMax - lamMin)
    (b : ℝ) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      let η : ℝ := L * ε
      let δ : ℝ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
      let Xof : (Fin (N * n) → ℝ) → Matrix (Fin n) (Fin N) ℝ := fun z => (matOfVec N n z * B)ᵀ
      let Good : Set (Fin (N * n) → ℝ) := {z |
        ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (ev : Fin n → ℝ),
          Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
          (∀ j, 0 < ev j ∧ lamMin - η ≤ ev j ∧ ev j ≤ lamMax + η) ∧
          (∃ i j, ev i < ev j) ∧
          M39SampleBatchPolar.sampleCov (Xof z) = orthDiag Q ev ∧
          (∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
            (∀ a : ℝ,
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (tallPolarOp Q ev (aStar + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N)) ≤
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (tallPolarOp Q ev (a + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N))) →
            b + (lamMin - η) / (lamMin - η + δ) < aStar ∧
            aStar < b + (lamMax + η) / (lamMax + η + δ))}
      stdGaussMeasure (N * n) Goodᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s))

theorem m41_random_wishart_wide_polar_hp {m n N : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) (hN : 1 ≤ N)
    {Sig : Matrix (Fin n) (Fin n) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lamMin lamMax s σ_w σ_ε : ℝ}
    (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hs : 0 ≤ s)
    (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (hRay : ∀ v : Fin n → ℝ, euclNormSq v = 1 →
      lamMin ≤ dotProduct v (Sig.mulVec v) ∧ dotProduct v (Sig.mulVec v) ≤ lamMax)
    (uMin uMax : Fin n → ℝ) (huMin : euclNormSq uMin = 1) (huMax : euclNormSq uMax = 1)
    (hAtMin : dotProduct uMin (Sig.mulVec uMin) = lamMin)
    (hAtMax : dotProduct uMax (Sig.mulVec uMax) = lamMax)
    (hsmall :
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      L * ε < lamMin ∧ 2 * (L * ε) < lamMax - lamMin)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      let η : ℝ := L * ε
      let δ : ℝ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
      let Xof : (Fin (N * n) → ℝ) → Matrix (Fin n) (Fin N) ℝ := fun z => (matOfVec N n z * B)ᵀ
      let Good : Set (Fin (N * n) → ℝ) := {z |
        ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (ev : Fin n → ℝ),
          Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
          (∀ j, 0 < ev j ∧ lamMin - η ≤ ev j ∧ ev j ≤ lamMax + η) ∧
          (∃ i j, ev i < ev j) ∧
          M39SampleBatchPolar.sampleCov (Xof z) = orthDiag Q ev ∧
          (b = 0 → ∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
            (∀ a : ℝ,
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (widePolarOp Q ev (aStar + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N)) ≤
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (widePolarOp Q ev (a + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N))) →
            (lamMin - η) / (lamMin - η + δ) < aStar ∧
            aStar < (lamMax + η) / (lamMax + η + δ)) ∧
          (0 < b →
            (∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
              (∀ a : ℝ,
                ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                  h • (widePolarOp Q ev (aStar + 1 / 2)
                    (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                    orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N)) ≤
                ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                  h • (widePolarOp Q ev (a + 1 / 2)
                    (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                    orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N))) →
              aStar < b + (lamMax + η) / (lamMax + η + δ)) ∧
            (∀ aStar : ℝ,
              (∀ a : ℝ,
                (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) -
                  (1 / 2 : ℝ) * (sameBatchFWide (m

theorem m41_random_wishart_polar_witness :
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let x : ℝ := 2 * Real.log 9 + 2
    let ε : ℝ := 2 * (2 * Real.sqrt (x / 70000) + 2 * x / 70000)
    let η : ℝ := 4 * ε
    η < 1 / 2 ∧
    (∀ (s₁ s₂ : ℝ), 1 / 2 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 2 →
      (35000 / 35001 : ℝ) < pairShrinkSlope s₁ s₂ (1 / 70000) ∧
      pairShrinkSlope s₁ s₂ (1 / 70000) < 1) ∧
    (∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm ∧ B * B = Sig ∧
      let Xof : (Fin (70000 * 2) → ℝ) → Matrix (Fin 2) (Fin 70000) ℝ :=
        fun z => (matOfVec 70000 2 z * B)ᵀ
      stdGaussMeasure (70000 * 2) {z |
        ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (ev : Fin 2 → ℝ),
          Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
          (∀ j, 0 < ev j ∧ 1 - η ≤ ev j ∧ ev j ≤ 4 + η) ∧
          (∃ i j, ev i < ev j) ∧
          M39SampleBatchPolar.sampleCov (Xof z) = orthDiag Q ev ∧
          (∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
            (∀ a : ℝ,
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE (m

```

### `M42` — M42 (`M-4` | `M32 × M04`): — `d`-Dimensional Periodic Sobolev/Matérn Scaling (`(2s - d)/(2α)` Curse of Dimensionality), — Exact Chinchilla Optimal `(N, D)` Compute-Allocation Front
*File*: `TheoryLab/NNSubRiemannian/M42MultiDimSobolevChinchillaAndReLUNTK.lean` (1029 lines | 12 theorems, 2 lemmas, 7 defs)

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

### `M44` — M44 (`M-5` | `M40 × C01 × A04 × O03`): — Dynamic Duplicate-Token Conflicting-Target Induction-Head GD: — Finite Bayes Equilibrium `δ* = log(p/r)`, Sharp `η = 8` Period-2 EoS Cycle,
*File*: `TheoryLab/NNSubRiemannian/M44DynamicDuplicateTokenAndEoS.lean` (542 lines | 10 theorems, 2 lemmas, 4 defs)

```lean
theorem dupLogitCE_eq_entropy_add_kl {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (δ : ℝ) :
    let π := p / (p + r)
    binEntropy π ≤ dupLogitCE p r δ ∧
    (dupLogitCE p r δ = binEntropy π ↔ δ = Real.log (p / r))

theorem hasDerivAt_dupLogitCE {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (δ : ℝ) :
    let π := p / (p + r)
    HasDerivAt (dupLogitCE p r) (selSigmoid δ - π) δ ∧
    HasDerivAt (fun x => selSigmoid x - π) (selSigmoid δ * (1 - selSigmoid δ)) δ ∧
    0 < selSigmoid δ * (1 - selSigmoid δ) ∧
    selSigmoid δ * (1 - selSigmoid δ) ≤ 1 / 4

theorem dupLogitCE_gd_global_conv {p r η : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hη0 : 0 < η) (hη8 : η < 8) (δ₀ : ℝ) :
    let π := p / (p + r)
    let δ := fun t : ℕ => (dupLogitGDStep p r η)^[t] δ₀
    (∀ t : ℕ, dupLogitCE p r (δ (t + 1)) ≤ dupLogitCE p r (δ t) -
      η * (1 - η / 8) * (selSigmoid (δ t) - π) ^ 2) ∧
    Tendsto δ atTop (nhds (Real.log (p / r))) ∧
    Tendsto (fun t => dupLogitCE p r (δ t)) atTop (nhds (binEntropy π)) ∧
    (r < p → ∃ T : ℕ, ∀ t ≥ T, 0 < δ t)

theorem dupLogitCE_eos_period2_counterexample {η : ℝ} (hη : 8 < η) :
    ∃ δp > 0,
      dupLogitGDStep 1 1 η δp = -δp ∧
      dupLogitGDStep 1 1 η (-δp) = δp ∧
      (∀ t : ℕ, (dupLogitGDStep 1 1 η)^[t] δp = if t % 2 = 0 then δp else -δp) ∧
      (∀ t : ℕ, binEntropy (1 / 2) < dupLogitCE 1 1 ((dupLogitGDStep 1 1 η)^[t] δp))

theorem hasDerivAt_factoredDupCE {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (α w : ℝ) :
    let π := p / (p + r)
    HasDerivAt (fun a => dupLogitCE p r (w * a)) (w * (selSigmoid (w * α) - π)) α ∧
    HasDerivAt (fun u => dupLogitCE p r (u * α)) (α * (selSigmoid (w * α) - π)) w

theorem factoredDup_imbalance_const {p r : ℝ} (α w : ℝ → ℝ)
    (hα : ∀ t, HasDerivAt α (-w t * (selSigmoid (w t * α t) - p / (p + r))) t)
    (hw : ∀ t, HasDerivAt w (-α t * (selSigmoid (w t * α t) - p / (p + r))) t) (t : ℝ) :
    α t ^ 2 - w t ^ 2 = α 0 ^ 2 - w 0 ^ 2

theorem dupDistractorCE_decomp {p r M : ℝ} (hp : 0 < p) (hr : 0 < r) (hM : 0 ≤ M) (a₁ a₂ : ℝ) :
    dupDistractorCE p r M a₁ a₂ =
      dupLogitCE p r (a₁ - a₂) + Real.log (1 + M / (Real.exp a₁ + Real.exp a₂))

theorem dupDistractorCE_no_finite_min {p r M : ℝ} (hp : 0 < p) (hr : 0 < r) (hM : 0 < M) (a₁ a₂ : ℝ) :
    binEntropy (p / (p + r)) < dupDistractorCE p r M a₁ a₂

theorem dupDistractorCE_common_mode_inv_t {M η : ℝ} (hM : 0 < M) (hη0 : 0 < η) :
    let a := fun t : ℕ => (dupDistractorSymStep M η)^[t] 0
    Tendsto a atTop atTop ∧
    (∀ t : ℕ, Real.log (1 + M / (2 * Real.exp (a t))) ≤
      max (M / 2) ((2 + M) / η) / ((t : ℝ) + 1))

theorem m44_dynamic_dup_token_witness :
    (let δ := fun t : ℕ => (dupLogitGDStep 3 1 2)^[t] (-2)
     (∃ T : ℕ, ∀ t ≥ T, 0 < δ t) ∧
     Tendsto δ atTop (nhds (Real.log 3)) ∧
     Tendsto (fun t => dupLogitCE 3 1 (δ t)) atTop (nhds (binEntropy (3 / 4)))) ∧
    (∃ δp > 0,
      dupLogitGDStep 1 1 10 δp = -δp ∧
      dupLogitGDStep 1 1 10 (-δp) = δp ∧
      ∀ t : ℕ, binEntropy (1 / 2) < dupLogitCE 1 1 ((dupLogitGDStep 1 1 10)^[t] δp)) ∧
    (let a := fun t : ℕ => (dupDistractorSymStep 2 1)^[t] 0
     Tendsto a atTop atTop ∧
     ∀ t : ℕ, Real.log (1 + 2 / (2 * Real.exp (a t))) ≤ 4 / ((t : ℝ) + 1))

```

### `M45` — M45 (`M-5` | `M44 × M40 × O03`): — Coupled 2-Variable `(a₁, a₂)` Asymmetric (`p ≠ r`) Distractor-Bearing Duplicate-Token GD, — Exact `O(1/t)` Excess-Risk Decay (`O(1/t²)` Margin KL
*File*: `TheoryLab/NNSubRiemannian/M45CoupledDistractorAndAsymEoS.lean` (789 lines | 6 theorems, 5 lemmas, 4 defs)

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

### `M46` — M46 (`M-5` | `M44 × M45 × C01 × E12 × O-2`): — Factored Conflicting-Target Induction-Head Dynamics (`C01` Hyperbola, `E12` Arcsinh ODE, — `Θ(log(1/r₀))` Balanced Saddle Delay vs. `
*File*: `TheoryLab/NNSubRiemannian/M46FactoredInductionDynamicsAndAsymEoS.lean` (1303 lines | 12 theorems, 1 lemmas, 2 defs)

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

### `M47` — M47 (`M-5` | `M46 × C01 × O-2`): — Global Period-2 EoS Limit Cycle Existence for Factored Conflicting-Target Induction Heads — (`η > 1 / (δ* π (1 - π))`), Exact Factored-vs-Unfacto
*File*: `TheoryLab/NNSubRiemannian/M47FactoredDupPeriod2EoS.lean` (297 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem factoredDup_balanced_period2_of_gt {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη_gt : 1 / (Real.log (p / r) * ((p / (p + r)) * (1 - p / (p + r)))) < η) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let xs := Real.sqrt δs
    let f := factoredBalStep p r η
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < xs ∧ xs < x₂ ∧ f x₁ = x₂ ∧ f x₂ = x₁ ∧
      binEntropy π < dupLogitCE p r (x₁ ^ 2) ∧
      binEntropy π < dupLogitCE p r (x₂ ^ 2)

theorem factoredDup_vs_unfactored_eos_window {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hδ_half : Real.exp (1 / 2) < p / r)
    (hη_lo : 1 / (Real.log (p / r) * ((p / (p + r)) * (1 - p / (p + r)))) < η)
    (hη_hi : η ≤ 2 / ((p / (p + r)) * (1 - p / (p + r)))) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let xs := Real.sqrt δs
    (1 / (δs * (π * (1 - π))) < 2 / (π * (1 - π))) ∧
    (∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < xs ∧ xs < x₂ ∧
      factoredBalStep p r η x₁ = x₂ ∧ factoredBalStep p r η x₂ = x₁) ∧
    (¬ ∃ δ₁ δ₂ : ℝ, δ₁ ≠ δ₂ ∧
      dupLogitGDStep p r η δ₁ = δ₂ ∧ dupLogitGDStep p r η δ₂ = δ₁)

theorem factoredDup_discrete_imbalance_envelope {p r η ρ : ℝ}
    (st₀ : ℝ × ℝ) (hρ1 : ρ < 1)
    (hstep_bd : ∀ t : ℕ,
      let st := (factoredDupGDStep p r η)^[t] st₀
      |η * (selSigmoid (st.1 * st.2) - p / (p + r))| ≤ ρ) :
    let imb := fun t => ((factoredDupGDStep p r η)^[t] st₀).1 ^ 2 -
      ((factoredDupGDStep p r η)^[t] st₀).2 ^ 2
    (∀ t, |imb (t + 1)| ≤ |imb t|) ∧
    (∀ t, |imb t| ≤ |imb 0|) ∧
    (st₀.1 = st₀.2 → ∀ t, ((factoredDupGDStep p r η)^[t] st₀).1 =
      ((factoredDupGDStep p r η)^[t] st₀).2)

theorem m47_factored_period2_eos_witness :
    (1 / (Real.log 3 * ((3 / 4 : ℝ) * (1 - 3 / 4))) < 6) ∧
    (∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < Real.sqrt (Real.log 3) ∧ Real.sqrt (Real.log 3) < x₂ ∧
      factoredBalStep 3 1 6 x₁ = x₂ ∧ factoredBalStep 3 1 6 x₂ = x₁ ∧
      binEntropy (3 / 4) < dupLogitCE 3 1 (x₁ ^ 2) ∧
      binEntropy (3 / 4) < dupLogitCE 3 1 (x₂ ^ 2)) ∧
    (¬ ∃ δ₁ δ₂ : ℝ, δ₁ ≠ δ₂ ∧
      dupLogitGDStep 3 1 6 δ₁ = δ₂ ∧ dupLogitGDStep 3 1 6 δ₂ = δ₁)

```

### `M48` — M48 (`M-5` | `M46 × M47 × D-17 × C01`): — Factored Induction-Head Sub-Threshold Attraction `iff`, Full 2-Branch Horseshoe & — All-Minimal-Period Chaos, and Strict `C01` Imbalance G
*File*: `TheoryLab/NNSubRiemannian/M48FactoredDupChaosAndDecay.lean` (490 lines | 7 theorems, 1 lemmas, 0 defs)

```lean
theorem factoredBalStep_odd (p r η x : ℝ) :
    factoredBalStep p r η (-x) = -factoredBalStep p r η x

theorem factoredBalStep_sub_threshold_attracting {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη : 0 < η) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let xs := Real.sqrt δs
    let ηc := 1 / (δs * (π * (1 - π)))
    let lam := 1 - 2 * η * δs * (π * (1 - π))
    let f := factoredBalStep p r η
    (|lam| < 1 ↔ η < ηc) ∧
    (lam = 0 ↔ η = 1 / (2 * δs * (π * (1 - π)))) ∧
    (∀ ρ : ℝ, |lam| < ρ → ρ < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - xs| < δ →
        (∀ t : ℕ, |f^[t] x - xs| ≤ ρ ^ t * |x - xs|) ∧
        Tendsto (fun t : ℕ => f^[t] x) atTop (𝓝 xs))

theorem factoredBalStep_horseshoe_of_endpoints {p r η x₀ x_hi : ℝ}
    (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < x_hi)
    (hpeak : x_hi < factoredBalStep p r η x₀)
    (hflip : factoredBalStep p r η x_hi < 0) :
    let f := factoredBalStep p r η
    ∃ a b c : ℝ,
      0 < a ∧ a < x₀ ∧ x₀ < b ∧ b < c ∧ c < x_hi ∧
      let I : Bool → ℝ × ℝ := fun s => if s then (b, c) else (0, a)
      (∀ σ : ℕ → Bool, ∃ x ∈ Set.Icc (0 : ℝ) x_hi,
        ∀ t : ℕ, f^[t] x ∈ Set.Icc (I (σ t)).1 (I (σ t)).2) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ x : ℝ, 0 < x ∧ x ≤ x_hi ∧ f^[k] x = x ∧
        ∀ d : ℕ, 1 ≤ d → d < k → f^[d] x ≠ x) ∧
      (∃ x : ℝ, 0 < x ∧ x ≤ x_hi ∧ f^[3] x = x ∧
        f x ≠ x ∧ f (f x) ≠ x ∧ f x ≠ f (f x)) ∧
      (∀ (σ : ℕ → Bool) (k : ℕ), ∃ x y : ℝ,
        x ∈ Set.Icc (0 : ℝ) x_hi ∧ y ∈ Set.Icc (0 : ℝ) x_hi ∧
        (∀ t < k, f^[t] x ∈ Set.Icc (I (σ t)).1 (I (σ t)).2 ∧
          f^[t] y ∈ Set.Icc (I (σ t)).1 (I (σ t)).2) ∧
        b - a ≤ |f^[k] x - f^[k] y|)

theorem factoredBalStep_large_eta_chaos {p r : ℝ} (hr : 0 < r) (hrp : r < p) :
    ∃ η_chaos : ℝ, 0 < η_chaos ∧ ∀ η : ℝ, η_chaos ≤ η →
      let f := factoredBalStep p r η
      (∃ x : ℝ, 0 < x ∧ f x < 0) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ x : ℝ, 0 < x ∧ f^[k] x = x ∧
        ∀ d : ℕ, 1 ≤ d → d < k → f^[d] x ≠ x) ∧
      (∃ x : ℝ, 0 < x ∧ f^[3] x = x ∧ f x ≠ x ∧ f (f x) ≠ x ∧ f x ≠ f (f x))

theorem factoredDup_imbalance_geometric_decay {p r η c ρ : ℝ} (st₀ : ℝ × ℝ)
    (hc : 0 < c) (hρ : ρ < 1)
    (hband : ∀ t : ℕ,
      let st := (factoredDupGDStep p r η)^[t] st₀
      c ≤ |η * (selSigmoid (st.1 * st.2) - p / (p + r))| ∧
      |η * (selSigmoid (st.1 * st.2) - p / (p + r))| ≤ ρ) :
    let imb := fun t => ((factoredDupGDStep p r η)^[t] st₀).1 ^ 2 -
      ((factoredDupGDStep p r η)^[t] st₀).2 ^ 2
    (∀ t : ℕ, |imb t| ≤ (1 - c ^ 2) ^ t * |imb 0|) ∧
    Tendsto (fun t : ℕ => |imb t|) atTop (𝓝 0)

theorem factoredDup_imbalance_supercrit_blowup {p r η α w : ℝ}
    (hne : α ^ 2 ≠ w ^ 2)
    (hgt : 2 < (η * (selSigmoid (α * w) - p / (p + r))) ^ 2) :
    let st' := factoredDupGDStep p r η (α, w)
    let imb := α ^ 2 - w ^ 2
    let imb' := st'.1 ^ 2 - st'.2 ^ 2
    imb' * imb < 0 ∧ |imb| < |imb'|

theorem m48_factored_chaos_and_decay_witness :
    (1 - 2 * (8 / (3 * Real.log 3)) * Real.log 3 * ((3 / 4 : ℝ) * (1 - 3 / 4)) = 0) ∧
    (2 < factoredBalStep 3 1 20 (1 / 2) ∧ factoredBalStep 3 1 20 2 < 0) ∧
    (∃ x : ℝ, 0 < x ∧ x ≤ 2 ∧ (factoredBalStep 3 1 20)^[3] x = x ∧
      factoredBalStep 3 1 20 x ≠ x ∧
      factoredBalStep 3 1 20 (factoredBalStep 3 1 20 x) ≠ x ∧
      factoredBalStep 3 1 20 x ≠ factoredBalStep 3 1 20 (factoredBalStep 3 1 20 x)) ∧
    (let st' := factoredDupGDStep 3 1 10 (2, 0);
      (st'.1 ^ 2 - st'.2 ^ 2) * ((2 : ℝ) ^ 2 - 0 ^ 2) < 0 ∧
      |(2 : ℝ) ^ 2 - 0 ^ 2| < |st'.1 ^ 2 - st'.2 ^ 2|)

```

### `M49` — M49 (`M-5` | `M46 × M47 × M48 × C01 × E12 × O-2`): — Exact 2D Unbalanced Factored Induction-Head Dynamics: 45° `(u, v)` Decoupling, — Universal Period-2 Balancing, Hyperbola EoS Lo
*File*: `TheoryLab/NNSubRiemannian/M49FactoredUnbalancedEoSAndBalancing.lean` (1360 lines | 9 theorems, 5 lemmas, 3 defs)

```lean
theorem factoredDup_uv_decoupling (p r η : ℝ) (st : ℝ × ℝ) :
    let uv := toUV st
    toUV (factoredDupGDStep p r η st) = factoredUVStep p r η uv ∧
    st.1 * st.2 = (uv.1 ^ 2 - uv.2 ^ 2) / 4 ∧
    st.1 ^ 2 - st.2 ^ 2 = uv.1 * uv.2 ∧
    st.1 ^ 2 + st.2 ^ 2 = (uv.1 ^ 2 + uv.2 ^ 2) / 2

theorem factoredDup_antibalanced_trap {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη0 : 0 < η) (hη_hi : η < 2 / (p / (p + r))) (α₀ : ℝ) :
    let π := p / (p + r)
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] (α₀, -α₀)
    (∀ t : ℕ, (st t).1 = -(st t).2) ∧
    Tendsto st atTop (𝓝 (0, 0)) ∧
    (∀ t : ℕ, dupLogitCE p r 0 ≤ dupLogitCE p r ((st t).1 * (st t).2)) ∧
    binEntropy π < dupLogitCE p r 0

theorem factoredDup_no_unbalanced_period2_all_eta {p r η : ℝ} (hη : η ≠ 0) (st₀ : ℝ × ℝ)
    (hper : (factoredDupGDStep p r η)^[2] st₀ = st₀) (hunbal : st₀.1 ^ 2 ≠ st₀.2 ^ 2) :
    factoredDupGDStep p r η st₀ = st₀

theorem factoredDup_periodic_must_be_balanced {p r η : ℝ} {k : ℕ} (hk : 0 < k) (st₀ : ℝ × ℝ)
    (hper : (factoredDupGDStep p r η)^[k] st₀ = st₀)
    (hbd : ∀ t < k,
      let st := (factoredDupGDStep p r η)^[t] st₀
      (η * (selSigmoid (st.1 * st.2) - p / (p + r))) ^ 2 < 2)
    (hnonstat : ∃ t < k,
      let st := (factoredDupGDStep p r η)^[t] st₀
      η * (selSigmoid (st.1 * st.2) - p / (p + r)) ≠ 0) :
    ∀ t : ℕ,
      let st := (factoredDupGDStep p r η)^[t] st₀
      st.1 ^ 2 = st.2 ^ 2

theorem factoredDup_hyperbola_eos_threshold {p r η α w : ℝ} (hr : 0 < r) (hrp : r < p)
    (heq : α * w = Real.log (p / r)) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let c := α ^ 2 - w ^ 2
    let normFactor := Real.sqrt (c ^ 2 + 4 * δs ^ 2)
    let ηc := fun imb : ℝ => 2 / (Real.sqrt (imb ^ 2 + 4 * δs ^ 2) * (π * (1 - π)))
    let lamPerp := 1 - η * normFactor * (π * (1 - π))
    factoredDupGDStep p r η (α, w) = (α, w) ∧
    (∃ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasFDerivAt (factoredDupGDStep p r η) L (α, w) ∧
      L (α, -w) = (α, -w) ∧
      L (w, α) = lamPerp • (w, α)) ∧
    (|lamPerp| < 1 ↔ 0 < η ∧ η < ηc c) ∧
    (c ≠ 0 → ηc c < ηc 0) ∧
    Tendsto ηc atTop (𝓝 0)

theorem factoredDup_period2_transverse_multiplier {p r η x₁ x₂ : ℝ}
    (hx₁ : x₁ ≠ 0) (hf1 : factoredBalStep p r η x₁ = x₂)
    (hf2 : factoredBalStep p r η x₂ = x₁) :
    let g₁ := selSigmoid (x₁ ^ 2) - p / (p + r)
    let g₂ := selSigmoid (x₂ ^ 2) - p / (p + r)
    let df := fun x : ℝ => 1 - η * (selSigmoid (x ^ 2) - p / (p + r)) -
      2 * η * x ^ 2 * (selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)))
    let lamU := df x₁ * df x₂
    let lamV := (1 + η * g₁) * (1 + η * g₂)
    lamV = (1 - (η * g₁) ^ 2) * (1 - (η * g₂) ^ 2) ∧
    lamV = 1 + 2 * η ^ 2 * (g₁ * g₂) ∧
    HasFDerivAt ((factoredUVStep p r η)^[2])
      ((lamU • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (lamV • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (2 * x₁, 0) ∧
    (g₁ * g₂ < 0 → -1 < η ^ 2 * (g₁ * g₂) → |lamV| < 1) ∧
    (η ^ 2 * (g₁ * g₂) < -1 → lamV < -1)

theorem m49_factored_2d_period2_attractor :
    let T := factoredDupGDStep 3 1 (11 / 2)
    let Tuv := factoredUVStep 3 1 (11 / 2)
    let B₀ : Set (ℝ × ℝ) := Metric.closedBall ((155873 / 100000 : ℝ), (0 : ℝ)) (1 / 100)
    ∃ αs α₁ : ℝ,
      toUV (αs, αs) ∈ B₀ ∧
      αs < α₁ ∧
      T^[2] (αs, αs) = (αs, αs) ∧
      T (αs, αs) = (α₁, α₁) ∧
      binEntropy (3 / 4) < dupLogitCE 3 1 (αs * αs) ∧
      binEntropy (3 / 4) < dupLogitCE 3 1 (α₁ * α₁) ∧
      (∀ st₀ : ℝ × ℝ, toUV st₀ ∈ B₀ →
        (∀ k : ℕ, dist (Tuv^[2 * k] (toUV st₀)) (toUV (αs, αs)) ≤
          (7 / 10 : ℝ) ^ k * dist (toUV st₀) (toUV (αs, αs))) ∧
        Tendsto (fun k => T^[2 * k] st₀) atTop (𝓝 (αs, αs)) ∧
        Tendsto (fun k => T^[2 * k + 1] st₀) atTop (𝓝 (α₁, α₁)) ∧
        Tendsto (fun t => (T^[t] st₀).1 - (T^[t] st₀).2) atTop (𝓝 0))

theorem m49_factored_transverse_symmetry_breaking_witness :
    let f := factoredBalStep 10 1 8
    let g := fun x : ℝ => selSigmoid (x ^ 2) - 10 / 11
    let df := fun x : ℝ => 1 - 8 * (selSigmoid (x ^ 2) - 10 / 11) -
      16 * x ^ 2 * (selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)))
    ∃ x₁ x₂ : ℝ,
      7 / 10 < x₁ ∧ x₁ < 73 / 100 ∧
      f x₁ = x₂ ∧ f x₂ = x₁ ∧
      |df x₁ * df x₂| < 1 / 2 ∧
      (1 + 8 * g x₁) * (1 + 8 * g x₂) < -3 / 2

theorem m49_factored_unbalanced_eos_witness :
    (∃ αs α₁ : ℝ, αs < α₁ ∧ (factoredDupGDStep 3 1 (11 / 2))^[2] (αs, αs) = (αs, αs) ∧
      factoredDupGDStep 3 1 (11 / 2) (αs, αs) = (α₁, α₁)) ∧
    (∃ x₁ x₂ : ℝ, 7 / 10 < x₁ ∧ x₁ < 73 / 100 ∧
      factoredBalStep 10 1 8 x₁ = x₂ ∧ factoredBalStep 10 1 8 x₂ = x₁ ∧
      (1 + 8 * (selSigmoid (x₁ ^ 2) - 10 / 11)) *
        (1 + 8 * (selSigmoid (x₂ ^ 2) - 10 / 11)) < -3 / 2) ∧
    (let ηc := fun c : ℝ =>
      2 / (Real.sqrt (c ^ 2 + 4 * Real.log 3 ^ 2) * ((3 / 4 : ℝ) * (1 - 3 / 4)))
     (4 : ℝ) < ηc 0 ∧ ηc (4 - Real.log 3 ^ 2 / 4) < 4) ∧
    (Tendsto (fun t => (factoredDupGDStep 3 1 1)^[t] (1, -1)) atTop (𝓝 (0, 0)) ∧
     ∀ t, dupLogitCE 3 1 0 ≤
       dupLogitCE 3 1 (((factoredDupGDStep 3 1 1)^[t] (1, -1)).1 *
         ((factoredDupGDStep 3 1 1)^[t] (1, -1)).2))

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

### `M51` — M51 (`M-5` | `M46 × M49 × M50 × O-2`): — Sharp `η = √2 / π` Imbalance-Decay Boundary, General Period-`(k+1)` `(-)(+)^k` Blowup Family, — Anti-Balanced `2 / π` Sharp Dichotomy, and 
*File*: `TheoryLab/NNSubRiemannian/M51FactoredSharpBlowupAndTrichotomy.lean` (1251 lines | 6 theorems, 0 lemmas, 0 defs)

```lean
theorem factoredDup_sqrt2_div_pi_imbalance_decay {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let c := fun t : ℕ => (st t).1 ^ 2 - (st t).2 ^ 2
    (∀ t : ℕ, |c (t + 1)| ≤ |c t|) ∧
    (∀ t : ℕ, |c t| ≤ |c 0|) ∧
    (∀ t : ℕ, c t ≠ 0 → (st t).1 * (st t).2 ≠ Real.log (p / r) → |c (t + 1)| < |c t|)

theorem factoredDup_anti_balanced_dichotomy {p r η : ℝ} (hr : 0 < r) (hrp : r < p) :
    let π := p / (p + r)
    (0 < η → η ≤ 2 / π → ∀ α₀ : ℝ,
      Tendsto (fun t : ℕ => (factoredDupGDStep p r η)^[t] (α₀, -α₀)) atTop (𝓝 (0, 0))) ∧
    (2 / π < η → ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ α₀ : ℝ, A₀ ≤ |α₀| →
      let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] (α₀, -α₀)
      (∀ t : ℕ, A₀ * (η * π / 2) ^ t ≤ |(st t).1|) ∧
      Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop atBot ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop atTop)

theorem factoredDup_period_kp1_balance_algebra {k : ℕ} {x y : ℝ}
    (hx : 1 < x) (hy0 : 0 < y) (hy1 : y < 1)
    (hbal : (x + 1) / (x - 1) = ((1 + y) / (1 - y)) ^ k) :
    let η := x + y
    let π := x / (x + y)
    let μ := (1 + x) * (1 - y) ^ k
    1 / 2 < π ∧ π < 1 ∧
    η * π = x ∧ η * (1 - π) = y ∧
    (x - 1) * (1 + y) ^ k = μ ∧
    μ ^ 2 = (x ^ 2 - 1) * (1 - y ^ 2) ^ k

theorem factoredDup_asymp_sqrt2_div_pi_blowup_exists {x : ℝ} (hx : Real.sqrt 2 < x) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      let c := Real.log ((x + 1) / (x - 1))
      let y := Real.tanh (c / (2 * k))
      let η := x + y
      let π := x / (x + y)
      0 < y ∧ y < 1 ∧
      (x + 1) / (x - 1) = ((1 + y) / (1 - y)) ^ k ∧
      1 < (1 + x) * (1 - y) ^ k ∧
      Real.sqrt 2 / π < η ∧
      (x < 2 → η < 2 / π ∧ 2 / π < 1 / Real.sqrt (π * (1 - π)))

theorem factoredDup_period_kp1_blowup {k : ℕ} (hk : 1 ≤ k) {p r η ra rb : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη : 0 < η)
    (hx_gt1 : 1 < η * (p / (p + r))) (hy_lt1 : η * (1 - p / (p + r)) < 1)
    (hbal : (1 + η * (p / (p + r))) * (1 - η * (1 - p / (p + r))) ^ k =
      (η * (p / (p + r)) - 1) * (1 + η * (1 - p / (p + r))) ^ k)
    (hμ_gt1 : 1 < (1 + η * (p / (p + r))) * (1 - η * (1 - p / (p + r))) ^ k)
    (hra : (1 - η * (1 - p / (p + r))) / (1 + η * (1 - p / (p + r))) < ra)
    (hrab : ra ≤ rb) (hrb : rb < 1) :
    let π := p / (p + r)
    let μ := (1 + η * π) * (1 - η * (1 - π)) ^ k
    let μlo := (1 + μ) / 2
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ u₀ v₀ : ℝ, U₀ ≤ |u₀| → ra * |v₀| ≤ |u₀| → |u₀| ≤ rb * |v₀| →
      let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] (fromUV (u₀, v₀))
      let uv := fun t : ℕ => (factoredUVStep p r η)^[t] (u₀, v₀)
      (∀ t : ℕ, U₀ * μlo ^ t ≤ |(uv ((k + 1) * t)).1|) ∧
      (∀ t : ℕ, ra * |(uv ((k + 1) * t)).2| ≤ |(uv ((k + 1) * t)).1| ∧
        |(uv ((k + 1) * t)).1| ≤ ((rb + 1) / 2) * |(uv ((k + 1) * t)).2|) ∧
      Tendsto (fun t : ℕ => |(st ((k + 1) * t)).1 ^ 2 - (st ((k + 1) * t)).2 ^ 2|) atTop atTop ∧
      Tendsto (fun t : ℕ => (st ((k + 1) * t)).1 * (st ((k + 1) * t)).2) atTop atBot ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st ((k + 1) * t)).1 * (st ((k + 1) * t)).2)) atTop atTop

theorem m51_sub_etastar_trichotomy_witness :
    let π := (5 : ℝ) / (5 + 1)
    let η := (2 : ℝ)
    let ηs := 1 / Real.sqrt (π * (1 - π))
    let ηc0 := 1 / (Real.log (5 / 1) * (π * (1 - π)))
    1 / π < Real.sqrt 2 / π ∧
    Real.sqrt 2 / π < η ∧
    η < 2 / π ∧
    2 / π < ηs ∧
    ηs < ηc0 ∧
    (Tendsto (fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)) atTop
      (𝓝 (Real.sqrt (Real.log 5), Real.sqrt (Real.log 5))) ∧
     Tendsto (fun t : ℕ => dupLogitCE 5 1
      (((factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)).1 *
       ((factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)).2)) atTop (𝓝 (binEntropy π))) ∧
    Tendsto (fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (10, -10)) atTop (𝓝 (0, 0)) ∧
    (∃ U₀ : ℝ, 0 < U₀ ∧ ∀ u₀ v₀ : ℝ, U₀ ≤ |u₀| → (3 / 5 : ℝ) * |v₀| ≤ |u₀| → |u₀| ≤ (4 / 5 : ℝ) * |v₀| →
      let st := fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (fromUV (u₀, v₀))
      let uv := fun t : ℕ => (factoredUVStep 5 1 η)^[t] (u₀, v₀)
      (∀ t : ℕ, U₀ * (59 / 54 : ℝ) ^ t ≤ |(uv (3 * t)).1|) ∧
      Tendsto (fun t : ℕ => |(st (3 * t)).1 ^ 2 - (st (3 * t)).2 ^ 2|) atTop atTop ∧
      Tendsto (fun t : ℕ => (st (3 * t)).1 * (st (3 * t)).2) atTop atBot ∧
      Tendsto (fun t : ℕ => dupLogitCE 5 1 ((st (3 * t)).1 * (st (3 * t)).2)) atTop atTop)

```

### `M52` — M52 (`M-5` | `M46 × M49 × M50 × M51 × O-2`): — Complete Global Convergence & Exact `p / r = √2` Off-Manifold Collapse Dichotomy — for Factored Induction Heads Across ALL `0 < η ≤ √
*File*: `TheoryLab/NNSubRiemannian/M52FactoredGlobalSqrt2DivPi.lean` (1466 lines | 7 theorems, 0 lemmas, 0 defs)

```lean
theorem factoredDup_sqrt2_div_pi_bounded {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) :
    let uv := fun t : ℕ => (factoredUVStep p r η)^[t] (toUV st₀)
    let ds := Real.log (p / r)
    let c0 := |st₀.1 ^ 2 - st₀.2 ^ 2|
    let M1 := max (Real.sqrt (4 * ds + c0) + 1) (2 * Real.sqrt (c0 + 1))
    let B := max (max |(toUV st₀).1| |(toUV st₀).2|) ((1 + Real.sqrt 2) * M1)
    ∀ t : ℕ, max |(uv t).1| |(uv t).2| ≤ B

theorem factoredDup_balanced_mono_lt {p r η d v : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (hd0 : 0 ≤ d) (hd_lt : d < Real.log (p / r)) (hv2 : v ^ 2 ≤ 1 / 25) :
    let g := selSigmoid d - p / (p + r)
    let d' := (1 - η * g) ^ 2 * d - η * g * v ^ 2
    d ≤ d' ∧ (0 < d ∨ v ≠ 0 → d < d') ∧ d' < Real.log (p / r)

theorem factoredDup_sqrt2_div_pi_pos_c_conv {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ)
    (hc_pos : 0 < ⨅ t : ℕ, |((factoredDupGDStep p r η)^[t] st₀).1 ^ 2 -
        ((factoredDupGDStep p r η)^[t] st₀).2 ^ 2|) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let π := p / (p + r)
    let cInf := ⨅ t : ℕ, |(st t).1 ^ 2 - (st t).2 ^ 2|
    ∃ stInf : ℝ × ℝ,
      stInf.1 * stInf.2 = Real.log (p / r) ∧
      |stInf.1 ^ 2 - stInf.2 ^ 2| = cInf ∧
      Tendsto st atTop (𝓝 stInf) ∧
      Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop (𝓝 (Real.log (p / r))) ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π))

theorem factoredDup_sqrt2_div_pi_global_dichotomy {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let π := p / (p + r)
    (∃ t₀ : ℕ, (toUV (st t₀)).1 = 0) ∧
      Tendsto st atTop (𝓝 (0, 0)) ∧
      binEntropy π < dupLogitCE p r 0 ∨
    (∀ t : ℕ, (toUV (st t)).1 ≠ 0) ∧
      ∃ stInf : ℝ × ℝ,
        stInf.1 * stInf.2 = Real.log (p / r) ∧
        Tendsto st atTop (𝓝 stInf) ∧
        Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop (𝓝 (Real.log (p / r))) ∧
        Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π))

theorem factoredDup_sqrt2_div_pi_p_ge_sqrt2_global_conv {p r η : ℝ}
    (hr : 0 < r) (hrp : Real.sqrt 2 * r ≤ p)
    (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) (hu₀ : st₀.1 + st₀.2 ≠ 0) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let π := p / (p + r)
    ∃ stInf : ℝ × ℝ,
      stInf.1 * stInf.2 = Real.log (p / r) ∧
      Tendsto st atTop (𝓝 stInf) ∧
      Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop (𝓝 (Real.log (p / r))) ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π))

theorem factoredDup_sqrt2_div_pi_off_manifold_collapse_counterexample {p r : ℝ}
    (hr : 0 < r) (hrp : r < p) (hplt : p < Real.sqrt 2 * r) :
    let π := p / (p + r)
    let η := Real.sqrt 2 / π
    ∃ st₀ : ℝ × ℝ,
      st₀.1 + st₀.2 ≠ 0 ∧
      st₀.1 - st₀.2 ≠ 0 ∧
      let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
      (toUV (st 1)).1 = 0 ∧
      Tendsto st atTop (𝓝 (0, 0)) ∧
      (∀ t : ℕ, 1 ≤ t → dupLogitCE p r 0 ≤ dupLogitCE p r ((st t).1 * (st t).2)) ∧
      binEntropy π < dupLogitCE p r 0

theorem m52_sqrt2_div_pi_global_and_collapse_witness :
    (∀ st₀ : ℝ × ℝ, st₀.1 + st₀.2 ≠ 0 →
      Tendsto (fun t : ℕ => ((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).1 *
        ((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).2) atTop (𝓝 (Real.log 3)) ∧
      Tendsto (fun t : ℕ => dupLogitCE 3 1
        (((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).1 *
          ((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).2)) atTop (𝓝 (binEntropy (3 / 4)))) ∧
    (∃ st₀ : ℝ × ℝ,
      st₀.1 + st₀.2 ≠ 0 ∧ st₀.1 - st₀.2 ≠ 0 ∧
      (toUV ((factoredDupGDStep 6 5 (11 * Real.sqrt 2 / 6))^[1] st₀)).1 = 0 ∧
      Tendsto (fun t : ℕ => (factoredDupGDStep 6 5 (11 * Real.sqrt 2 / 6))^[t] st₀) atTop (𝓝 (0, 0)) ∧
      binEntropy (6 / 11) < dupLogitCE 6 5 0)

```

### `M53` — M53 (`M-2` | `M05 × M31 × M36 × D48`): — Exact AGOP Dispersion Decomposition, Degree-`p` `1 : p` Neuron Balance Conservation, — Width-`m` Quadratic-Net `M₁³ = 2 AGOP` Law, Dynamic 
*File*: `TheoryLab/NNSubRiemannian/M53DegreePNFAAndDispersion.lean` (1067 lines | 18 theorems, 2 lemmas, 8 defs)

```lean
theorem nlAGOP_eq_mean_outer_add_cov {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    nlAGOP σ a W X =
      Matrix.of (fun k₁ k₂ => nlMeanGrad σ a W X k₁ * nlMeanGrad σ a W X k₂) +
      nlGradCov σ a W X

theorem nlGradCov_posSemidef {m d N : ℕ} (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (v : Fin d → ℝ) :
    0 ≤ ∑ k₁ : Fin d, ∑ k₂ : Fin d, v k₁ * nlGradCov σ a W X k₁ k₂ * v k₂

theorem nlGradCov_eq_zero_iff {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    nlGradCov σ a W X = 0 ↔
      ∀ (α : Fin N) (k : Fin d), nlInputGrad σ a W X α k = nlMeanGrad σ a W X k

theorem nlM1_sq_sub_agop_mean_cov_decomp {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    featGram W * featGram W - nlAGOP σ a W X =
      Wᵀ * nlImbalance a W * W +
      (Wᵀ * Matrix.of (fun j₁ j₂ => a j₁ * a j₂) * W -
        Matrix.of (fun k₁ k₂ => nlMeanGrad σ a W X k₁ * nlMeanGrad σ a W X k₂)) -
      nlGradCov σ a W X

theorem powAct_hasDerivAt {p : ℕ} (hp : 1 ≤ p) (z : ℝ) :
    HasDerivAt (powAct p) (powAct (p - 1) z) z

theorem powAct_euler {p : ℕ} (hp : 1 ≤ p) (z : ℝ) :
    z * powAct (p - 1) z = (p : ℝ) * powAct p z

theorem powAct_neuron_balance_wd_hasDerivAt {m d N p : ℕ} (hp : 1 ≤ p)
    (lam : ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : Fin N → ℝ} {t : ℝ}
    (j : Fin m)
    (ha : HasDerivAt (fun s => a s j)
      ((∑ α : Fin N, u α * powAct p (nlPreAct (W t) X j α)) - lam * a t j) t)
    (hW : ∀ k : Fin d, HasDerivAt (fun s => W s j k)
      (nlHorizW (powAct p) (a t) (W t) X u j k - lam * W t j k) t) :
    HasDerivAt (fun s => degImb p (a s) (W s) j) (-2 * lam * degImb p (a t) (W t) j) t

theorem powAct_neuron_balance_exp_decay {m d N p : ℕ} (hp : 1 ≤ p)
    (lam : ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (j : Fin m)
    (ha : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => a s j)
      ((∑ α : Fin N, u t α * powAct p (nlPreAct (W t) X j α)) - lam * a t j) t)
    (hW : ∀ t ∈ Set.Icc 0 T, ∀ k : Fin d, HasDerivAt (fun s => W s j k)
      (nlHorizW (powAct p) (a t) (W t) X (u t) j k - lam * W t j k) t) :
    ∀ t ∈ Set.Icc 0 T,
      degImb p (a t) (W t) j = Real.exp (-2 * lam * t) * degImb p (a 0) (W 0) j

theorem quad_agop_exact_factorization {m d N : ℕ}
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    let sigX : Matrix (Fin d) (Fin d) ℝ := (N : ℝ)⁻¹ • (X * Xᵀ)
    nlAGOP (powAct 2) a W X =
      Wᵀ * (Matrix.diagonal a * (W * sigX * Wᵀ) * Matrix.diagonal a) * W

theorem quad_pos_unit_agop_eq_m1_sq {m d N : ℕ}
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1) :
    nlAGOP (powAct 2) (fun _ => 1) W X = featGram W * featGram W

theorem quad_signed_unit_agop_eq_ms_sq {m d N : ℕ}
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1) :
    let MS : Matrix (Fin d) (Fin d) ℝ := Wᵀ * Matrix.diagonal a * W
    nlAGOP (powAct 2) a W X = MS * MS

theorem quad_balanced_orth_agop_eq_half_m1_cube {m d N : ℕ}
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    (horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (W * Wᵀ) j₁ j₂ = 0)
    (hbal : ∀ j : Fin m, degImb 2 a W j = 0) :
    nlAGOP (powAct 2) a W X = (1 / 2 : ℝ) • (featGram W * featGram W * featGram W)

theorem quad_orth_dynamic_nfa_decay {m d N : ℕ}
    (lam : ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : ℝ → Fin N → ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (ha : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin m, HasDerivAt (fun s => a s j)
      ((∑ α : Fin N, u t α * powAct 2 (nlPreAct (W t) X j α)) - lam * a t j) t)
    (hW : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin m, ∀ k : Fin d, HasDerivAt (fun s => W s j k)
      (nlHorizW (powAct 2) (a t) (W t) X (u t) j k - lam * W t j k) t)
    (horth : ∀ t ∈ Set.Icc 0 T, ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (W t * (W t)ᵀ) j₁ j₂ = 0)
    {C0 : ℝ} (hC0 : ∀ j : Fin m, |degImb 2 (a 0) (W 0) j| ≤ C0) :
    ∀ t ∈ Set.Icc 0 T,
      (2 : ℝ) • nlAGOP (powAct 2) (a t) (W t) X -
        featGram (W t) * featGram (W t) * featGram (W t) =
      (-Real.exp (-2 * lam * t)) •
        ((W t)ᵀ * Matrix.diagonal (fun j : Fin m =>
          degImb 2 (a 0) (W 0) j * ∑ k : Fin d, W t j k ^ 2) * W t) ∧
      frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (a t) (W t) X -
        featGram (W t) * featGram (W t) * featGram (W t)) ≤
      Real.exp (-2 * lam * t) * frobNorm (W t) ^ 4 * C0

theorem quad_orth_coercive_nfa_decay {m d N : ℕ}
    {lam E₀ : ℝ} (hlam : 0 < lam) (X : Matrix (Fin d) (Fin N) ℝ)
    (y : Fin N → ℝ) (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (hE : ∀ t ∈ Set.Icc 0 T, regMSE (powAct 2) lam X y (a t) (W t) ≤ E₀)
    (ha : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin m, HasDerivAt (fun s => a s j)
      ((∑ α : Fin N, (y α - nlEval (powAct 2) (a t) (W t) X α) *
          powAct 2 (nlPreAct (W t) X j α)) - lam * a t j) t)
    (hW : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin m, ∀ k : Fin d, HasDerivAt (fun s => W s j k)
      (nlHorizW (powAct 2) (a t) (W t) X
        (fun α => y α - nlEval (powAct 2) (a t) (W t) X α) j k - lam * W t j k) t)
    (horth : ∀ t ∈ Set.Icc 0 T, ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (W t * (W t)ᵀ) j₁ j₂ = 0)
    {C0 : ℝ} (hC0_nn : 0 ≤ C0) (hC0 : ∀ j : Fin m, |degImb 2 (a 0) (W 0) j| ≤ C0) :
    ∀ t ∈ Set.Icc 0 T,
      frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (a t) (W t) X -
        featGram (W t) * featGram (W t) * featGram (W t)) ≤
      Real.exp (-2 * lam * t) * (2 * E₀ / lam) ^ 2 * C0

theorem integral_stdGaussPdf1_mul_pow_even (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) * stdGaussPdf1 x = (oddDoubleFact k : ℝ)

theorem integral_stdGauss_dot_pow_even {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (w : Fin d → ℝ) :
    ∫ x : Fin d → ℝ, (dotVec w x) ^ (2 * k) ∂stdGaussMeasure d =
      (sqNormVec w) ^ k * (oddDoubleFact k : ℝ)

theorem powAct_popAGOP_eq_m1_pow_succ {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    (a : ℝ) (w : Fin d → ℝ) (hbal : sqNormVec w = (p : ℝ) * a ^ 2) :
    powActPopAGOP p a w =
      ((oddDoubleFact (p - 1) : ℝ) / ((p : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2))) •
        ((rank1Mat w) ^ (p + 1))

theorem m53_degree_p_nfa_witness :
    (let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
     let a : Fin 2 → ℝ := ![1, -1]
     nlAGOP (powAct 2) a W whitenedX2 = ![![1, 1], ![1, 2]] ∧
     featGram W * featGram W = ![![5, 3], ![3, 2]] ∧
     nlAGOP (powAct 2) a W whitenedX2 ≠ featGram W * featGram W) ∧
    (let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![2, -2]]
     let a : Fin 2 → ℝ := ![1, 2]
     nlAGOP (powAct 2) a W whitenedX2 = (1 / 2 : ℝ) • (featGram W * featGram W * featGram W) ∧
     nlAGOP (powAct 2) a W whitenedX2 0 0 = 130 ∧
     (featGram W * featGram W) 0 0 = 34) ∧
    (let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![2, 2]]
     let a : Fin 2 → ℝ := ![1, 2]
     (∀ j : Fin 2, degImb 2 a W j = 0) ∧
     nlAGOP (powAct 2) a W whitenedX2 0 0 = 162 ∧
     ((1 / 2 : ℝ) • (featGram W * featGram W * featGram W)) 0 0 = 250 ∧
     (featGram W * featGram W) 0 0 = 50) ∧
    (let W : Matrix (Fin 2) (Fin 2) ℝ := 1
     let a : Fin 2 → ℝ := ![1, 1]
     0 < nlGradCov relu a W whitenedX2 0 0) ∧
    (let w : Fin 2 → ℝ := ![Real.sqrt 3, 0]
     powActPopAGOP 3 1 w = (1 / 4 : ℝ) • ((rank1Mat w) ^ 4) ∧
     powActPopAGOP 3 1 w 0 0 = 81 / 4 ∧
     ((rank1Mat w) ^ 2) 0 0 = 9)

```

### `M54` — M54 (`M-2` | Multi-Neuron Upgrade of `M53`): — Exact Arbitrary-`(m, d, p)` Gaussian Population `AGOP`, — Odd-Degree Mean-Gradient Cross-Term Obstruction, and — Universal Centered-D
*File*: `TheoryLab/NNSubRiemannian/M54MultiNeuronDegreePPopAGOP.lean` (1138 lines | 10 theorems, 1 lemmas, 4 defs)

```lean
theorem integral_stdGauss_dot_pow {d : ℕ} (hd : 1 ≤ d) (q : ℕ) (u : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ => (dotVec u x) ^ q) (stdGaussMeasure d) ∧
    ∫ x : Fin d → ℝ, (dotVec u x) ^ q ∂stdGaussMeasure d =
      if Even q then (sqNormVec u) ^ (q / 2) * (oddDoubleFact (q / 2) : ℝ) else 0

theorem integral_stdGauss_two_dot_pow {d : ℕ} (hd : 1 ≤ d) (q : ℕ) (u v : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ => (dotVec u x) ^ q * (dotVec v x) ^ q) (stdGaussMeasure d) ∧
    ∫ x : Fin d → ℝ, (dotVec u x) ^ q * (dotVec v x) ^ q ∂stdGaussMeasure d =
      ∑ t ∈ Finset.range (q / 2 + 1),
        (q.choose (2 * t) : ℝ) * (oddDoubleFact (q - t) : ℝ) * (oddDoubleFact t : ℝ) *
          (dotVec u v) ^ (q - 2 * t) *
          (sqNormVec u * sqNormVec v - (dotVec u v) ^ 2) ^ t

theorem powActMultiPopMeanGrad_eq {m d p : ℕ} (hd : 1 ≤ d) (_hp : 1 ≤ p)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (k : Fin d) :
    powActMultiPopMeanGrad p a W k =
      if Even (p - 1) then
        ((oddDoubleFact ((p - 1) / 2) : ℝ) / (Nat.factorial (p - 1) : ℝ)) *
          ∑ j : Fin m, a j * (sqNormVec (rowVec W j)) ^ ((p - 1) / 2) * W j k
      else 0

theorem powActMultiPopAGOP_eq_sum {m d p : ℕ} (hd : 1 ≤ d)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (k₁ k₂ : Fin d) :
    powActMultiPopAGOP p a W k₁ k₂ =
      ((Nat.factorial (p - 1) : ℝ) ^ 2)⁻¹ *
      ∑ j : Fin m, ∑ l : Fin m,
        a j * a l * W j k₁ * W l k₂ *
        ∑ t ∈ Finset.range ((p - 1) / 2 + 1),
          ((p - 1).choose (2 * t) : ℝ) * (oddDoubleFact (p - 1 - t) : ℝ) * (oddDoubleFact t : ℝ) *
            (dotVec (rowVec W j) (rowVec W l)) ^ (p - 1 - 2 * t) *
            (sqNormVec (rowVec W j) * sqNormVec (rowVec W l) -
              (dotVec (rowVec W j) (rowVec W l)) ^ 2) ^ t

theorem powActMulti_quad_popAGOP_eq {m d : ℕ} (hd : 1 ≤ d)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    powActMultiPopAGOP 2 a W = Wᵀ * (Matrix.diagonal a * (W * Wᵀ) * Matrix.diagonal a) * W

theorem powActMulti_cubic_popAGOP_eq {m d : ℕ} (hd : 1 ≤ d)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    powActMultiPopAGOP 3 a W =
      rank1Mat (powActMultiPopMeanGrad 3 a W) +
      (1 / 2 : ℝ) • Matrix.of fun k₁ k₂ =>
        ∑ j : Fin m, ∑ l : Fin m,
          a j * a l * (dotVec (rowVec W j) (rowVec W l)) ^ 2 * W j k₁ * W l k₂

theorem featGram_pow_of_orth {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → dotVec (rowVec W j₁) (rowVec W j₂) = 0) :
    ∀ n : ℕ, 1 ≤ n →
      (featGram W) ^ n = ∑ j : Fin m, (sqNormVec (rowVec W j)) ^ (n - 1) • rank1Mat (rowVec W j)

theorem powActMulti_orth_bal_popAGOP_even {m d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    (heven : Even p) (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → dotVec (rowVec W j₁) (rowVec W j₂) = 0)
    (hbal : ∀ j : Fin m, degImb p a W j = 0) :
    powActMultiPopMeanGrad p a W = 0 ∧
    powActMultiPopAGOP p a W =
      ((oddDoubleFact (p - 1) : ℝ) / ((p : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2))) •
        ((featGram W) ^ (p + 1)) ∧
    powActMultiPopGradCov p a W = powActMultiPopAGOP p a W

theorem powActMulti_orth_bal_popGradCov_odd {m d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    (hodd : Odd p) (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → dotVec (rowVec W j₁) (rowVec W j₂) = 0)
    (hbal : ∀ j : Fin m, degImb p a W j = 0) :
    powActMultiPopGradCov p a W =
      (((oddDoubleFact (p - 1) : ℝ) - (oddDoubleFact ((p - 1) / 2) : ℝ) ^ 2) /
        ((p : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2))) •
      ((featGram W) ^ (p + 1))

theorem m54_multi_neuron_degree_p_witness :
    let W3 : Matrix (Fin 2) (Fin 2) ℝ := ![![Real.sqrt 3, 0], ![0, Real.sqrt 3]]
    let W4 : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 2]]
    (powActMultiPopGradCov 3 ![1, 1] W3 = (1 / 6 : ℝ) • ((featGram W3) ^ 4) ∧
      powActMultiPopGradCov 3 ![1, 1] W3 0 0 = 27 / 2 ∧
      powActMultiPopAGOP 3 ![1, 1] W3 0 1 = 27 / 4 ∧
      powActMultiPopAGOP 3 ![1, 1] W3 ≠ (1 / 4 : ℝ) • ((featGram W3) ^ 4)) ∧
    (powActMultiPopGradCov 3 ![1, -1] W3 = (1 / 6 : ℝ) • ((featGram W3) ^ 4) ∧
      powActMultiPopAGOP 3 ![1, -1] W3 0 1 = -(27 / 4)) ∧
    (powActMultiPopMeanGrad 4 ![1, 1] W4 = 0 ∧
      powActMultiPopAGOP 4 ![1, 1] W4 = (5 / 48 : ℝ) • ((featGram W4) ^ 5) ∧
      powActMultiPopAGOP 4 ![1, 1] W4 0 0 = 320 / 3 ∧
      powActMultiPopAGOP 4 ![1, 1] W4 0 1 = 0)

```

### `M55` — M55 (`M-2` | Dynamic Quadratic-Net Upgrade of `M53`): — Unconditional Global Forward-Time Picard–Lindelöf Well-Posedness, — Exact Row-Gram Orthogonality ODE, `O(d)`-Frame-Aligned D
*File*: `TheoryLab/NNSubRiemannian/M55QuadNetDynamicNFAAndWellPosed.lean` (1692 lines | 7 theorems, 8 lemmas, 6 defs)

```lean
theorem quad_regMSE_gf_exists_unique_forward {m d N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ) (st₀ : QuadState m d) :
    let E₀ := regMSE (powAct 2) lam X y st₀.1 st₀.2
    ∃ st : ℝ → QuadState m d,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt st (quadField lam X y (st t)) t) ∧
      (∀ t ≥ 0, regMSE (powAct 2) lam X y (st t).1 (st t).2 ≤ E₀) ∧
      (∀ t ≥ 0, ‖st t‖ ≤ Real.sqrt (2 * E₀ / lam)) ∧
      (∀ t ≥ 0, ∀ j : Fin m,
        degImb 2 (st t).1 (st t).2 j =
          Real.exp (-2 * lam * t) * degImb 2 st₀.1 st₀.2 j) ∧
      (∀ u : ℝ → QuadState m d, u 0 = st₀ →
        (∀ t ≥ 0, HasDerivWithinAt u (quadField lam X y (u t)) (Ici 0) t) →
        ∀ t ≥ 0, u t = st t)

theorem quad_gram_hasDerivAt {m d N : ℕ} {lam : ℝ}
    {X : Matrix (Fin d) (Fin N) ℝ} {y : Fin N → ℝ}
    {st : ℝ → QuadState m d} {t : ℝ}
    (hd : HasDerivAt st (quadField lam X y (st t)) t) (j₁ j₂ : Fin m) :
    HasDerivAt (fun s => ((st s).2 * ((st s).2)ᵀ) j₁ j₂)
      (((st t).1 j₁ + (st t).1 j₂) *
          ((st t).2 * quadResMat X y (st t).1 (st t).2 * ((st t).2)ᵀ) j₁ j₂ -
        2 * lam * ((st t).2 * ((st t).2)ᵀ) j₁ j₂) t

theorem quad_aligned_uncond_nfa_decay {m d N : ℕ} {lam C0 : ℝ} (hlam : 0 < lam)
    {X : Matrix (Fin d) (Fin N) ℝ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsFrameAligned X Q) (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    (y : Fin N → ℝ) {ι : Fin m → Fin d} {st₀ : QuadState m d}
    (hrow : IsRowFrameAligned st₀.2 Q ι)
    (hC0_nn : 0 ≤ C0) (hC0 : ∀ j : Fin m, |degImb 2 st₀.1 st₀.2 j| ≤ C0) :
    let E₀ := regMSE (powAct 2) lam X y st₀.1 st₀.2
    ∃ st : ℝ → QuadState m d,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt st (quadField lam X y (st t)) t) ∧
      (∀ t ≥ 0, ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ((st t).2 * ((st t).2)ᵀ) j₁ j₂ = 0) ∧
      (∀ t ≥ 0,
        frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (st t).1 (st t).2 X -
          featGram (st t).2 * featGram (st t).2 * featGram (st t).2) ≤
        Real.exp (-2 * lam * t) * (2 * E₀ / lam) ^ 2 * C0) ∧
      (∀ u : ℝ → QuadState m d, u 0 = st₀ →
        (∀ t ≥ 0, HasDerivWithinAt u (quadField lam X y (u t)) (Ici 0) t) →
        ∀ t ≥ 0, u t = st t)

theorem quad_orth_not_invariant_counterexample {lam : ℝ} (hlam : 0 < lam) :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let y : Fin 2 → ℝ := ![2, 0]
    let st₀ : QuadState 2 2 := (![1, 1], ![![1, 1], ![-1, 1]])
    (2 : ℝ)⁻¹ • (X * Xᵀ) = 1 ∧
    (st₀.2 * st₀.2ᵀ) 0 1 = 0 ∧
    (∀ j : Fin 2, degImb 2 st₀.1 st₀.2 j = 0) ∧
    ∃ st : ℝ → QuadState 2 2,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      HasDerivWithinAt (fun s => ((st s).2 * ((st s).2)ᵀ) 0 1) (-8) (Ici 0) 0 ∧
      ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ((st t).2 * ((st t).2)ᵀ) 0 1 < 0

theorem quad_dup_axis_nfa_law {m d N : ℕ} (hm : 0 < m)
    (α : ℝ) (w : Fin d → ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    (hbal : (∑ k : Fin d, w k ^ 2) = 2 * α ^ 2) :
    let a : Fin m → ℝ := fun _ => α
    let W : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun _ k => w k
    (2 : ℝ) • nlAGOP (powAct 2) a W X = (1 / (m : ℝ)) • (featGram W * featGram W * featGram W)

theorem quad_dup_axis_dynamic_nfa_decay {m d N : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin d) (Fin N) ℝ) (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    (y : Fin N → ℝ) (α₀ : ℝ) (w₀ : Fin d → ℝ) :
    let st₀ : QuadState m d := (fun _ => α₀, Matrix.of fun _ k => w₀ k)
    let E₀ := regMSE (powAct 2) lam X y st₀.1 st₀.2
    let c₀ := (∑ k : Fin d, w₀ k ^ 2) - 2 * α₀ ^ 2
    ∃ st : ℝ → QuadState m d,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ j : Fin m, (st t).1 j = (st t).1 ⟨0, hm⟩ ∧ (st t).2 j = (st t).2 ⟨0, hm⟩) ∧
      (∀ t ≥ 0,
        frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (st t).1 (st t).2 X -
          (1 / (m : ℝ)) • (featGram (st t).2 * featGram (st t).2 * featGram (st t).2)) ≤
        Real.exp (-2 * lam * t) * (2 * E₀ / lam) ^ 2 * |c₀|)

theorem m55_quad_dynamic_nfa_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let y1 : Fin 2 → ℝ := ![1, 2]
    let st1 : QuadState 2 2 := (![2, 0], ![![1, 0], ![0, 2]])
    let E1 := regMSE (powAct 2) 1 X y1 st1.1 st1.2
    (∃ st : ℝ → QuadState 2 2,
      st 0 = st1 ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField 1 X y1 (st t)) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ j₁ j₂ : Fin 2, j₁ ≠ j₂ → ((st t).2 * ((st t).2)ᵀ) j₁ j₂ = 0) ∧
      (∀ t ≥ 0,
        frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (st t).1 (st t).2 X -
          featGram (st t).2 * featGram (st t).2 * featGram (st t).2) ≤
        Real.exp (-2 * t) * (2 * E1) ^ 2 * 7)) ∧
    (∃ st : ℝ → QuadState 2 2,
      HasDerivWithinAt (fun s => ((st s).2 * ((st s).2)ᵀ) 0 1) (-8) (Ici 0) 0 ∧
      ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ((st t).2 * ((st t).2)ᵀ) 0 1 < 0) ∧
    (let a2 : Fin 2 → ℝ := fun _ => 1 / Real.sqrt 2
     let W2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ k => ![1, 0] k
     (2 : ℝ) • nlAGOP (powAct 2) a2 W2 X =
       (1 / 2 : ℝ) • (featGram W2 * featGram W2 * featGram W2) ∧
     (2 : ℝ) • nlAGOP (powAct 2) a2 W2 X ≠
       featGram W2 * featGram W2 * featGram W2)

```
