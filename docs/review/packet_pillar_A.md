# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: Pillar `A` (Architecture Primitives) Deep Audit
> **Primary Audit Criteria**:
> - Evaluate coverage depth across modern architectures (Attention, Norms, RoPE, MLPs, ResNets, Generative Flows, Circuits), detect repetitive Jacobian wrappers, and identify missing architectural primitives.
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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `ecc9107`, committed `2026-12-29 03:56:18 +0000`)
- **Generated**: `2026-12-29 04:01 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 252 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `252` Lean files (`219,154` lines), **`1561`** public `theorem` declarations, **`853`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=55 (Architecture) | `O`=55 (Optimizers) | `D`=54 (Dynamics & Generalization) | `M`=55 (Macro Effective Theory) | Base=2

---
## All 55 Modules in Pillar `A` — Exact Lean Theorem Signatures (Proof Bodies Stripped)

### `A01` — A01 (Pillar 4.1): Softmax Information Geometry & Attention Coupling
*File*: `TheoryLab/NNSubRiemannian/A01SoftmaxGeometry.lean` (951 lines | 15 theorems, 9 lemmas, 10 defs)

```lean
theorem softmaxEucl_add_smul_ones {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) (c : ℝ) :
    softmaxEucl (z + c • onesVec_a01) = softmaxEucl z

theorem hasFDerivAt_softmaxEucl {T : ℕ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt softmaxEucl (softmaxJac (fun k => softmaxEucl z k)) z

theorem contDiff_softmaxEucl {T : ℕ} (hT : 0 < T) {n : WithTop ℕ∞} :
    ContDiff ℝ n (softmaxEucl (T := T))

theorem inner_softmaxJac_eq_pCov {T : ℕ} {p : Fin T → ℝ} (hsum : ∑ k : Fin T, p k = 1)
    (u v : EuclideanSpace ℝ (Fin T)) :
    inner ℝ u (softmaxJac p v) = pCov p (fun i => u i) (fun i => v i)

theorem softmaxJac_symm_and_psd {T : ℕ} {p : Fin T → ℝ}
    (hnonneg : ∀ i, 0 ≤ p i) (hsum : ∑ k : Fin T, p k = 1)
    (u v : EuclideanSpace ℝ (Fin T)) :
    inner ℝ u (softmaxJac p v) = inner ℝ (softmaxJac p u) v ∧
    0 ≤ inner ℝ u (softmaxJac p u)

theorem softmax_vertSpace_eq_span_ones {T : ℕ} (hT : 0 < T)
    (z v : EuclideanSpace ℝ (Fin T)) :
    v ∈ vertSpace softmaxEucl z ↔ ∃ c : ℝ, v = c • onesVec_a01

theorem softmax_horizField_and_ntk2 {T : ℕ} (hT : 0 < T)
    (z a b : EuclideanSpace ℝ (Fin T)) :
    horizField softmaxEucl a z = softmaxJac (fun k => softmaxEucl z k) a ∧
    ntk2 softmaxEucl z a b =
      inner ℝ (softmaxJac (fun k => softmaxEucl z k) a)
        (softmaxJac (fun k => softmaxEucl z k) b)

theorem softmaxJac_trace_and_frob_bounds {T : ℕ} (hT : 0 < T) {p : Fin T → ℝ}
    (hnonneg : ∀ i, 0 ≤ p i) (hsum : ∑ k : Fin T, p k = 1) :
    (∑ i : Fin T, softmaxJac p (stdE i) i = 1 - ∑ i : Fin T, p i ^ 2) ∧
    (0 ≤ 1 - ∑ i : Fin T, p i ^ 2) ∧
    (1 - ∑ i : Fin T, p i ^ 2 ≤ 1 - 1 / (T : ℝ)) ∧
    ((1 - ∑ i : Fin T, p i ^ 2) -
        ∑ i : Fin T, ∑ j : Fin T, (softmaxJac p (stdE j) i) ^ 2 =
      ∑ i : Fin T, p i * (1 - p i) ^ 2 +
        ∑ i : Fin T, p i * (p i - ∑ k : Fin T, p k ^ 2) ^ 2) ∧
    (∑ i : Fin T, ∑ j : Fin T, (softmaxJac p (stdE j) i) ^ 2 ≤
      1 - ∑ i : Fin T, p i ^ 2)

theorem logSumExp_gradient_and_hessian {T : ℕ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin T)) :
    gradient logSumExp z = softmaxEucl z ∧
    fderiv ℝ (gradient logSumExp) z = softmaxJac (fun k => softmaxEucl z k)

theorem negEntropy_hessian_and_fisherRao_duality {T : ℕ}
    {p : EuclideanSpace ℝ (Fin T)}
    (hpos : ∀ i, 0 < p i) :
    (gradient negEntropy p = WithLp.toLp 2 (fun i => Real.log (p i) + 1)) ∧
    (fderiv ℝ (gradient negEntropy) p = fisherRaoOp (fun i => p i)) ∧
    (∀ v : EuclideanSpace ℝ (Fin T), ∑ i : Fin T, v i = 0 →
      softmaxJac (fun i => p i) (fisherRaoOp (fun i => p i) v) = v) ∧
    (∀ w : EuclideanSpace ℝ (Fin T),
      fisherRaoOp (fun i => p i) (softmaxJac (fun i => p i) w) =
        w - pMean (fun i => p i) (fun i => w i) • onesVec_a01)

theorem softmax_horizField_deriv_eq_pCum3 {T : ℕ} (hT : 0 < T)
    (z a b w : EuclideanSpace ℝ (Fin T)) :
    inner ℝ b (fderiv ℝ (horizField softmaxEucl a) z w) =
      pCum3 (fun k => softmaxEucl z k) (fun k => a k) (fun k => b k) (fun k => w k)

theorem softmax_vertCoupling_eq_zero {T : ℕ} (hT : 0 < T)
    (z a b : EuclideanSpace ℝ (Fin T)) :
    vertCoupling softmaxEucl z a b = 0 ∧
    vertCouplingPlus softmaxEucl z a b = 0 ∧
    vertCouplingMinus softmaxEucl z a b = 0

theorem softmax_collapse_exponential_bound {T : ℕ} (hT : 0 < T)
    (z : Fin T → ℝ) (i₀ : Fin T) (Δ : ℝ)
    (hgap : ∀ j : Fin T, j ≠ i₀ → Δ ≤ z i₀ - z j) :
    (∀ j : Fin T, j ≠ i₀ → softmaxVec z j ≤ Real.exp (-Δ)) ∧
    (1 - softmaxVec z i₀ ≤ ((T : ℝ) - 1) * Real.exp (-Δ)) ∧
    (1 - ∑ k : Fin T, softmaxVec z k ^ 2 ≤ 2 * ((T : ℝ) - 1) * Real.exp (-Δ))

theorem qknorm_temperature_lock_theorem {T d : ℕ} (hT : 2 ≤ T)
    (q : EuclideanSpace ℝ (Fin d)) (K : Fin T → EuclideanSpace ℝ (Fin d))
    {τ R_q R_k : ℝ} (hτ : 0 < τ) (hRq : 0 ≤ R_q)
    (hq : ‖q‖ ≤ R_q) (hK : ∀ j, ‖K j‖ ≤ R_k) :
    let z : Fin T → ℝ := fun j => inner ℝ q (K j) / τ
    let p : Fin T → ℝ := softmaxVec z
    let m : ℝ := (1 + ((T : ℝ) - 1) * Real.exp (2 * R_q * R_k / τ))⁻¹
    0 < m ∧
    (∀ j : Fin T, m ≤ p j) ∧
    (((T : ℝ) - 1) * m ≤ 1 - ∑ k : Fin T, p k ^ 2) ∧
    (((T : ℝ) - 1) * m ≤ shannonEntropy p)

theorem softmax_a01_witnesses :
    let z0 : EuclideanSpace ℝ (Fin 2) := 0
    let z1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 3, 0]
    let p0 : Fin 2 → ℝ := fun k => softmaxEucl z0 k
    let p1 : Fin 2 → ℝ := fun k => softmaxEucl z1 k
    (p0 0 = 1 / 2 ∧ p0 1 = 1 / 2 ∧
      ∑ i : Fin 2, softmaxJac p0 (stdE i) i = 1 / 2 ∧
      pCum3 p0 (fun k => stdE 0 k) (fun k => stdE 0 k) (fun k => stdE 0 k) = 0 ∧
      shannonEntropy p0 = Real.log 2) ∧
    (p1 0 = 3 / 4 ∧ p1 1 = 1 / 4 ∧
      ∑ i : Fin 2, softmaxJac p1 (stdE i) i = 3 / 8 ∧
      pCum3 p1 (fun k => stdE 0 k) (fun k => stdE 0 k) (fun k => stdE 0 k) = -3 / 32) ∧
    (let q : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
     let K : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
       ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
     let pK := softmaxVec (fun j : Fin 2 => inner ℝ q (K j) / 1)
     (1 + Real.exp 2)⁻¹ ≤ pK 0 ∧ (1 + Real.exp 2)⁻¹ ≤ pK 1 ∧
     (1 + Real.exp 2)⁻¹ ≤ 1 - ∑ k : Fin 2, pK k ^ 2 ∧
     (1 + Real.exp 2)⁻¹ ≤ shannonEntropy pK)

```

### `A02` — A02 (Pillar 4.2): Multi-Neuron Nonlinear Competition & Feature Specialization (`m ≥ 2`)
*File*: `TheoryLab/NNSubRiemannian/A02MultiNeuronCompetition.lean` (740 lines | 8 theorems, 0 lemmas, 3 defs)

```lean
theorem twoLayer_mem_vertSpace_iff {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, DifferentiableAt ℝ σ (preActCLM X j α θ))
    (v : TwoLayerParam m d) :
    v ∈ vertSpace (twoLayerNet σ X) θ ↔
      ∀ α : Fin N,
        ∑ j : Fin m, (v (Sum.inl j) * σ (preActCLM X j α θ) +
          θ (Sum.inl j) * deriv σ (preActCLM X j α θ) * preActCLM X j α v) = 0

theorem multiNeuron_inner_vertCouplingMinus_decomp {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (u w : EuclideanSpace ℝ (Fin N))
    {v : TwoLayerParam m d} (hv : v ∈ vertSpace (twoLayerNet σ X) θ) :
    inner ℝ v (vertCouplingMinus (twoLayerNet σ X) θ u w) =
      (2⁻¹ : ℝ) * ∑ j : Fin m, ∑ k : Fin d,
        v (Sum.inr (j, k)) *
          (actS σ X θ w j * featG σ X θ u j k - actS σ X θ u j * featG σ X θ w j k) +
      (2⁻¹ : ℝ) * ∑ j : Fin m, θ (Sum.inl j) ^ 2 * ∑ k : Fin d,
        v (Sum.inr (j, k)) *
          ∑ k' : Fin d,
            (curvH σ X θ u j k k' * featG σ X θ w j k' -
              curvH σ X θ w j k k' * featG σ X θ u j k')

theorem twin_neuron_splitting_mode_holonomy {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (hw_eq : ∀ k : Fin d, θ (Sum.inr (j₁, k)) = θ (Sum.inr (j₂, k)))
    (ha₁ : θ (Sum.inl j₁) ≠ 0) (ha₂ : θ (Sum.inl j₂) ≠ 0)
    (h : Fin d → ℝ) (u w : EuclideanSpace ℝ (Fin N)) :
    let v := splitModeVec j₁ j₂ (θ (Sum.inl j₁)) (θ (Sum.inl j₂)) h
    v ∈ vertSpace (twoLayerNet σ X) θ ∧
    inner ℝ v (vertCouplingMinus (twoLayerNet σ X) θ u w) =
      (2⁻¹ : ℝ) * ((θ (Sum.inl j₁))⁻¹ - (θ (Sum.inl j₂))⁻¹) *
        ∑ k : Fin d, h k *
          (actS σ X θ w j₁ * featG σ X θ u j₁ k - actS σ X θ u j₁ * featG σ X θ w j₁ k) +
      (2⁻¹ : ℝ) * (θ (Sum.inl j₁) - θ (Sum.inl j₂)) *
        ∑ k : Fin d, h k *
          ∑ k' : Fin d,
            (curvH σ X θ u j₁ k k' * featG σ X θ w j₁ k' -
              curvH σ X θ w j₁ k k' * featG σ X θ u j₁ k')

theorem twin_neuron_horizField_eq {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, DifferentiableAt ℝ σ (preActCLM X j α θ))
    {j₁ j₂ : Fin m}
    (ha_eq : θ (Sum.inl j₁) = θ (Sum.inl j₂))
    (hw_eq : ∀ k : Fin d, θ (Sum.inr (j₁, k)) = θ (Sum.inr (j₂, k)))
    (u : EuclideanSpace ℝ (Fin N)) :
    horizField (twoLayerNet σ X) u θ (Sum.inl j₁) =
      horizField (twoLayerNet σ X) u θ (Sum.inl j₂) ∧
    ∀ k : Fin d,
      horizField (twoLayerNet σ X) u θ (Sum.inr (j₁, k)) =
        horizField (twoLayerNet σ X) u θ (Sum.inr (j₂, k))

theorem twin_neuron_competition_bifurcation {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    (ha_eq : θ (Sum.inl j₁) = θ (Sum.inl j₂))
    (hw_eq : ∀ k : Fin d, θ (Sum.inr (j₁, k)) = θ (Sum.inr (j₂, k)))
    (u : EuclideanSpace ℝ (Fin N)) (δa : ℝ) (δw : Fin d → ℝ) :
    let δ := twinPerturb j₁ j₂ δa δw
    let Da : ℝ := ∑ k : Fin d, featG σ X θ u j₁ k * δw k
    let Dw : Fin d → ℝ := fun k =>
      δa * featG σ X θ u j₁ k +
        θ (Sum.inl j₁) * ∑ k' : Fin d, curvH σ X θ u j₁ k k' * δw k'
    HasDerivAt (fun t : ℝ =>
        (horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inl j₁) -
         horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inl j₂)) / 2) Da 0 ∧
    (∀ k : Fin d, HasDerivAt (fun t : ℝ =>
        (horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inr (j₁, k)) -
         horizField (twoLayerNet σ X) u (θ + t • δ) (Sum.inr (j₂, k))) / 2) (Dw k) 0) ∧
    (δa * Da + ∑ k : Fin d, δw k * Dw k =
      2 * δa * ∑ k : Fin d, featG σ X θ u j₁ k * δw k +
      θ (Sum.inl j₁) * ∑ α : Fin N,
        u α * deriv (deriv σ) (preActCLM X j₁ α θ) * (∑ k : Fin d, δw k * X α k) ^ 2)

theorem homogeneous_neuron_balance_hasDerivAt_zero {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (p : ℝ) (j : Fin m)
    (θ : ℝ → TwoLayerParam m d) (u : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (hσ : ∀ j' α, DifferentiableAt ℝ σ (preActCLM X j' α (θ t)))
    (hhom : ∀ α : Fin N,
      preActCLM X j α (θ t) * deriv σ (preActCLM X j α (θ t)) = p * σ (preActCLM X j α (θ t)))
    (hflow : HasDerivAt θ (horizField (twoLayerNet σ X) (u t) (θ t)) t) :
    HasDerivAt (fun s => neuronBalance p (θ s) j) 0 t

theorem homogeneous_neuron_balance_const_open {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (p : ℝ) (j : Fin m)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → TwoLayerParam m d) (u : ℝ → EuclideanSpace ℝ (Fin N))
    (hσ : ∀ t ∈ s, ∀ j' α, DifferentiableAt ℝ σ (preActCLM X j' α (θ t)))
    (hhom : ∀ t ∈ s, ∀ α : Fin N,
      preActCLM X j α (θ t) * deriv σ (preActCLM X j α (θ t)) = p * σ (preActCLM X j α (θ t)))
    (hflow : ∀ t ∈ s, HasDerivAt θ (horizField (twoLayerNet σ X) (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    neuronBalance p (θ t₁) j = neuronBalance p (θ t₂) j

theorem multiNeuron_a02_witnesses :
    (let X1 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
     let θ1 : TwoLayerParam 2 2 :=
       twoLayerVec ![2, 1] ![fun k => if k = 0 then 1 else 0, fun k => if k = 0 then 1 else 0]
     let v1 := splitModeVec (0 : Fin 2) 1 2 1 (fun k => if k = 1 then 1 else 0)
     v1 ∈ vertSpace (twoLayerNet id X1) θ1 ∧
     inner ℝ v1 (vertCouplingMinus (twoLayerNet id X1) θ1 (stdE 0) (stdE 1)) = 1 / 4) ∧
    (let X2 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1]]
     let θ2 : TwoLayerParam 2 2 :=
       twoLayerVec ![1, 1] ![fun k => if k = 0 then 1 else 0, fun k => if k = 0 then 1 else 0]
     let u2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
     let δw2 : Fin 2 → ℝ := fun k => if k = 1 then 1 else 0
     ∀ c : ℝ,
       let σc : ℝ → ℝ := fun z => z + (c / 2) * z ^ 2
       (∑ k : Fin 2, featG σc X2 θ2 u2 0 k * δw2 k = 0) ∧
       (θ2 (Sum.inl 0) * ∑ α : Fin 2,
         u2 α * deriv (deriv σc) (preActCLM X2 0 α θ2) * (∑ k : Fin 2, δw2 k * X2 α k) ^ 2 =
         2 * c)) ∧
    ((∀ z : ℝ, z * deriv (fun t : ℝ => t) z = 1 * z) ∧
     (∀ z : ℝ, z * deriv (fun t : ℝ => t ^ 2) z = 2 * z ^ 2))

```

### `A03` — A03 (Pillar 4.3): Deep Residual Chains (ResNet Propagation & Branch-Scaling Geometry)
*File*: `TheoryLab/NNSubRiemannian/A03DeepResidualChains.lean` (502 lines | 10 theorems, 4 lemmas, 7 defs)

```lean
theorem resRealize_zero_eq_one {L d : ℕ} (α : ℝ) :
    resRealize (L := L) (d := d) α 0 = 1

theorem resRealize_adjoint {L d : ℕ} (α : ℝ)
    (W δW : Fin L → Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin d) (Fin d) ℝ) :
    frobInner U (resDRealize α W δW) =
      ∑ k : Fin L, frobInner (resHorizStep α W U k) (δW k)

theorem resNTK2_at_zero_vs_product {L d : ℕ} (α : ℝ) (U V : Matrix (Fin d) (Fin d) ℝ) :
    resNTK2 (L := L) α 0 U V = (L : ℝ) * α ^ 2 * frobInner U V

theorem product_horizStep_zero_at_origin {m d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (k : Fin (m + 2)) :
    deepHorizStep (L := m + 2) (dims := fun _ => d) (0 : DeepWeights (m + 2) (fun _ => d) ℝ) U k = 0

theorem resNTK2_sqrt_scaling_at_zero {L d : ℕ} (hL : 0 < L)
    (U V : Matrix (Fin d) (Fin d) ℝ) :
    resNTK2 (L := L) (1 / Real.sqrt (L : ℝ)) 0 U V = frobInner U V

theorem nonlinear_resChain_ode_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} (hL : 0 < L) (f : ℕ → E → E) (h₀ : E) {M B : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : ∀ k < L, ∀ x : E, ‖f k x‖ ≤ M * ‖x‖ + B) :
    ‖nonlinearResState (1 / (L : ℝ)) f h₀ L‖ ≤
      (1 + M / (L : ℝ)) ^ L * (‖h₀‖ + B) ∧
    ‖nonlinearResState (1 / (L : ℝ)) f h₀ L‖ ≤
      Real.exp M * (‖h₀‖ + B)

theorem resnet_aligned_branch_trichotomy {c : ℝ} (hc : 0 < c) :
    (∀ L : ℕ, 1 + (L : ℝ) * c ≤ (1 + c) ^ L) ∧
    (∀ L : ℕ, 0 < L → (1 + c / (L : ℝ)) ^ L ≤ Real.exp c) ∧
    Filter.Tendsto (fun L : ℕ => (1 + c / (L : ℝ)) ^ L) Filter.atTop (nhds (Real.exp c))

theorem resImbalance_expand {m d : ℕ} (α : ℝ)
    (W : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) (j : Fin m) :
    resImbalance α W j =
      α • (W j.castSucc + (W j.castSucc)ᵀ - W j.succ - (W j.succ)ᵀ) +
      α ^ 2 • (W j.castSucc * (W j.castSucc)ᵀ - (W j.succ)ᵀ * W j.succ)

theorem resImbalance_const_of_horizFlow_open {m d : ℕ} (α : ℝ)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ)
    (U : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hflow : ∀ t ∈ s, ∀ k a b,
      HasDerivAt (fun τ => W τ k a b) (resHorizStep α (W t) (U t) k a b) t)
    (j : Fin m) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    resImbalance α (W t₁) j = resImbalance α (W t₂) j

theorem resnet_a03_witnesses :
    (let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
     resNTK2 (L

```

### `A04` — A04 (Pillar 4.4): Softmax Cross-Entropy Loss Geometry, Sharp Smoothness & Implicit Margin Bias
*File*: `TheoryLab/NNSubRiemannian/A04CrossEntropyGeometry.lean` (1057 lines | 6 theorems, 4 lemmas, 4 defs)

```lean
theorem crossEntropy_deriv_and_hessian {T : ℕ} (hT : 0 < T)
    (y z : EuclideanSpace ℝ (Fin T)) :
    ((∑ i : Fin T, y i = 1) → ∀ c : ℝ,
      crossEntropy y (z + c • onesVec_a01) = crossEntropy y z) ∧
    HasGradientAt (crossEntropy y) (softmaxEucl z - y) z ∧
    gradient (crossEntropy y) z = softmaxEucl z - y ∧
    fderiv ℝ (gradient (crossEntropy y)) z = softmaxJac (fun k => softmaxEucl z k) ∧
    ((∀ i : Fin T, 0 < y i) → (∑ i : Fin T, y i = 1) →
      crossEntropy y z = klDiv_a04 (fun i => y i) (fun i => softmaxEucl z i) +
        shannonEntropy (fun i => y i)) ∧
    (∀ c : Fin T, crossEntropy (stdE c) z = -Real.log (softmaxEucl z c))

theorem softmaxJac_sharp_eigen_bound {T : ℕ} (hT : 0 < T)
    {p : Fin T → ℝ} (hnn : ∀ i : Fin T, 0 ≤ p i) (hsum : ∑ i : Fin T, p i = 1) :
    (∃ i₀ : Fin T, (∀ i : Fin T, p i ≤ p i₀) ∧
      ∀ v : EuclideanSpace ℝ (Fin T),
        inner ℝ v (softmaxJac p v) ≤ effSharpness (p i₀) * ‖v‖ ^ 2) ∧
    (∀ v : EuclideanSpace ℝ (Fin T),
      inner ℝ v (softmaxJac p v) ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2)

theorem crossEntropy_descent_lemma {T : ℕ} (hT : 0 < T) (y z : EuclideanSpace ℝ (Fin T)) :
    (∀ d : EuclideanSpace ℝ (Fin T),
      crossEntropy y (z + d) ≤
        crossEntropy y z + inner ℝ (softmaxEucl z - y) d + (1 / 4 : ℝ) * ‖d‖ ^ 2) ∧
    (∀ η : ℝ,
      let g := softmaxEucl z - y
      crossEntropy y (z - η • g) ≤ crossEntropy y z - η * (1 - η / 4) * ‖g‖ ^ 2) ∧
    (∀ c : Fin T,
      let p := softmaxEucl z
      ‖p - stdE c‖ ^ 2 ≤ 2 * (1 - p c) ^ 2 ∧
      2 * (1 - p c) ^ 2 ≤ 2 * (1 - p c) ∧
      2 * (1 - p c) ≤ 2 * crossEntropy (stdE c) z)

theorem onehot_vs_label_smoothing {T : ℕ} (hT : 2 ≤ T) (c : Fin T) :
    (∀ z : EuclideanSpace ℝ (Fin T), 0 < crossEntropy (stdE c) z) ∧
    (∀ (z : EuclideanSpace ℝ (Fin T)) (γ : ℝ),
      (∀ j : Fin T, j ≠ c → γ ≤ z c - z j) →
      (∃ j₀ : Fin T, j₀ ≠ c ∧ z c - z j₀ = γ) →
      Real.log (1 + Real.exp (-γ)) ≤ crossEntropy (stdE c) z ∧
      crossEntropy (stdE c) z ≤ Real.log (1 + ((T : ℝ) - 1) * Real.exp (-γ))) ∧
    (∀ u : EuclideanSpace ℝ (Fin T), (∀ j : Fin T, j ≠ c → u j < u c) →
      Tendsto (fun t : ℝ => crossEntropy (stdE c) (t • u)) atTop (nhds 0)) ∧
    (∀ z_seq : ℕ → EuclideanSpace ℝ (Fin T),
      Tendsto (fun n => crossEntropy (stdE c) (z_seq n)) atTop (nhds 0) →
      Tendsto (fun n => softmaxEucl (z_seq n) c) atTop (nhds 1) ∧
      Tendsto (fun n => ∑ i : Fin T, softmaxJac (fun k => softmaxEucl (z_seq n) k) (stdE i) i)
        atTop (nhds 0)) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < 1 →
      let y := labelSmoothTarget c ε
      let z_star : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 (fun i => Real.log (y i))
      gradient (crossEntropy y) z_star = 0 ∧
      (∀ j : Fin T, j ≠ c → z_star c - z_star j = Real.log (1 + (T : ℝ) * (1 - ε) / ε)) ∧
      (∀ z : EuclideanSpace ℝ (Fin T), crossEntropy y z_star ≤ crossEntropy y z) ∧
      (∀ z : EuclideanSpace ℝ (Fin T),
        crossEntropy y z = crossEntropy y z_star ↔ softmaxEucl z = y))

theorem linear_ce_separable_norm_growth {T S d : ℕ} (hT : 2 ≤ T) (hS : 0 < S)
    (x : Fin S → EuclideanSpace ℝ (Fin d)) (c : Fin S → Fin T) :
    let logits : (Fin T → EuclideanSpace ℝ (Fin d)) → Fin S → EuclideanSpace ℝ (Fin T) :=
      fun W s => WithLp.toLp 2 (fun i => inner ℝ (W i) (x s))
    let loss : (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun W => (S : ℝ)⁻¹ * ∑ s : Fin S, crossEntropy (stdE (c s)) (logits W s)
    (∀ W, 0 < loss W) ∧
    (∀ (U : Fin T → EuclideanSpace ℝ (Fin d)) (γ : ℝ), 0 < γ →
      (∀ s : Fin S, ∀ j : Fin T, j ≠ c s → γ ≤ inner ℝ (U (c s)) (x s) - inner ℝ (U j) (x s)) →
      (∀ t : ℝ, 0 ≤ t → loss (fun i => t • U i) ≤
        Real.log (1 + ((T : ℝ) - 1) * Real.exp (-(t * γ)))) ∧
      Tendsto (fun t : ℝ => loss (fun i => t • U i)) atTop (nhds 0)) ∧
    (∀ W_seq : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)),
      Tendsto (fun n => loss (W_seq n)) atTop (nhds 0) →
      Tendsto (fun n => ∑ i : Fin T, ‖W_seq n i‖ ^ 2) atTop atTop)

theorem crossEntropy_a04_witnesses :
    (let p0 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
     inner ℝ v (softmaxJac p0 v) = (1 / 2 : ℝ) * ‖v‖ ^ 2 ∧
     effSharpness (1 / 2) = 1 / 2) ∧
    (let z1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 3, 0]
     let p1 := softmaxEucl z1
     effSharpness (p1 0) = 3 / 8 ∧
     crossEntropy (stdE 0) z1 = Real.log (4 / 3) ∧
     ‖p1 - stdE 0‖ ^ 2 = 1 / 8 ∧
     2 * (1 - p1 0) ^ 2 = 1 / 8) ∧
    (let y := labelSmoothTarget (T := 2) 0 (1 / 10)
     let z_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i => Real.log (y i))
     y 0 = 19 / 20 ∧ y 1 = 1 / 20 ∧
     z_star 0 - z_star 1 = Real.log 19 ∧
     gradient (crossEntropy y) z_star = 0 ∧
     (∀ t : ℝ, 0 < crossEntropy (stdE 0) (t • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)))) ∧
     Tendsto (fun t : ℝ =>
       crossEntropy (stdE 0) (t • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))))
       atTop (nhds 0))

```

### `A05` — A05 (Pillar 4.5): Rotary Position Embedding (RoPE) Geometry, QK-Norm Lock & Conformal Symmetry Breaking
*File*: `TheoryLab/NNSubRiemannian/A05RoPEGeometry.lean` (598 lines | 5 theorems, 2 lemmas, 11 defs)

```lean
theorem rope_group_and_relative_invariance {F : ℕ} (θ : Fin F → ℝ) :
    (∀ α β : ℝ, ∀ v : ℝ × ℝ, ropeRot (α + β) v = ropeRot α (ropeRot β v)) ∧
    (∀ α : ℝ, ∀ v : ℝ × ℝ, pairNormSq (ropeRot α v) = pairNormSq v) ∧
    (∀ (m n : ℝ) (q k : Fin F → ℝ × ℝ),
      ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ n k) =
        ropeInner_a05 q (ropeApply_a05 θ (n - m) k)) ∧
    (∀ (m n t : ℝ) (q k : Fin F → ℝ × ℝ),
      ropeInner_a05 (ropeApply_a05 θ (m + t) q) (ropeApply_a05 θ (n + t) k) =
        ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ n k)) ∧
    (∀ {T : ℕ} (m t τ : ℝ) (n : Fin T → ℝ) (q : Fin F → ℝ × ℝ) (K : Fin T → Fin F → ℝ × ℝ),
      softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ (m + t) q) (ropeApply_a05 θ (n j + t) (K j)) / τ) =
      softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ (n j) (K j)) / τ)) ∧
    (∀ {T : ℕ}, 2 ≤ T → ∀ {τ R_q R_k : ℝ}, 0 < τ → 0 ≤ R_q →
      ∀ (m : ℝ) (n : Fin T → ℝ) (q : Fin F → ℝ × ℝ) (K : Fin T → Fin F → ℝ × ℝ),
        ropeNormSq q ≤ R_q ^ 2 →
        (∀ j : Fin T, ropeNormSq (K j) ≤ R_k ^ 2) →
        0 ≤ R_k →
        let p := softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ m q) (ropeApply_a05 θ (n j) (K j)) / τ)
        let floor := (1 + ((T : ℝ) - 1) * Real.exp (2 * R_q * R_k / τ))⁻¹
        0 < floor ∧
        (∀ j : Fin T, floor ≤ p j) ∧
        ((T : ℝ) - 1) * floor ≤ 1 - ∑ k : Fin T, p k ^ 2 ∧
        ((T : ℝ) - 1) * floor ≤ shannonEntropy p)

theorem rope_calculus_and_lipschitz :
    (∀ v : ℝ × ℝ, sympJ (sympJ v) = -v ∧ pairInner v (sympJ v) = 0 ∧
      pairNormSq (sympJ v) = pairNormSq v) ∧
    (∀ (θ : ℝ) (q k : ℝ × ℝ) (δ : ℝ),
      HasDerivAt (fun t : ℝ => pairInner q (ropeRot (t * θ) k))
        (θ * pairInner q (sympJ (ropeRot (δ * θ) k))) δ ∧
      HasDerivAt (fun t : ℝ => θ * pairInner q (sympJ (ropeRot (t * θ) k)))
        (-(θ ^ 2) * pairInner q (ropeRot (δ * θ) k)) δ) ∧
    (∀ (m n : ℝ) (q k : ℝ × ℝ) (θ : ℝ),
      HasDerivAt (fun ω : ℝ => pairInner (ropeRot (m * ω) q) (ropeRot (n * ω) k))
        ((n - m) * pairInner q (sympJ (ropeRot ((n - m) * θ) k))) θ) ∧
    (∀ (α : ℝ) (q k : ℝ × ℝ),
      |pairInner q (ropeRot α k) - pairInner q k| ≤
        |α| * Real.sqrt (pairNormSq q) * Real.sqrt (pairNormSq k))

theorem rope_kernel_psd_and_dirichlet {F : ℕ} (hF : 0 < F) (θ : Fin F → ℝ) :
    ropeKernel θ 0 = 1 ∧
    (∀ δ : ℝ, |ropeKernel θ δ| ≤ 1 ∧ ropeKernel θ (-δ) = ropeKernel θ δ) ∧
    (∀ δ : ℝ, (∃ f : Fin F, Real.cos (δ * θ f) < 1) → ropeKernel θ δ < 1) ∧
    (∀ {S : ℕ} (c m : Fin S → ℝ),
      0 ≤ ∑ i : Fin S, ∑ j : Fin S, c i * c j * ropeKernel θ (m j - m i)) ∧
    (∀ ω δ : ℝ,
      Real.sin (δ * ω / 2) * (∑ f : Fin F, Real.cos ((f.val : ℝ) * (δ * ω))) =
        Real.sin ((F : ℝ) * (δ * ω) / 2) * Real.cos (((F : ℝ) - 1) * (δ * ω) / 2)) ∧
    (∀ ω δ : ℝ, Real.sin (δ * ω / 2) ≠ 0 →
      |ropeKernel (fun f : Fin F => (f.val : ℝ) * ω) δ| ≤
        ((F : ℝ) * |Real.sin (δ * ω / 2)|)⁻¹)

theorem rope_conformal_symmetry_dichotomy (M : Matrix (Fin 2) (Fin 2) ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    (∀ (m n : ℝ) (q k : ℝ × ℝ),
      let a := (M 0 0 + M 1 1) / 2
      let b := (M 0 1 - M 1 0) / 2
      let c := (M 0 0 - M 1 1) / 2
      let d := (M 0 1 + M 1 0) / 2
      ropeBilinScore M θ m n q k =
        pairInner q (ropeRot ((n - m) * θ) (a * k.1 + b * k.2, -b * k.1 + a * k.2)) +
        pairInner q (ropeRot (-(m + n) * θ) (c * k.1 + d * k.2, d * k.1 - c * k.2))) ∧
    ((∀ m n t : ℝ, ∀ q k : ℝ × ℝ,
        ropeBilinScore M θ (m + t) (n + t) q k = ropeBilinScore M θ m n q k) ↔
      (M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0)) ∧
    ((∀ v : ℝ × ℝ, sympJ (mat2Apply M v) = mat2Apply M (sympJ v)) ↔
      (M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0))

theorem rope_a05_witnesses :
    (ropeKernel (fun f : Fin 4 => (f.val : ℝ) * (Real.pi / 2)) 1 = 0) ∧
    (let M : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 1]]
     ropeBilinScore M (Real.pi / 2) 0 0 (1, 0) (1, 0) = 2 ∧
     ropeBilinScore M (Real.pi / 2) 1 1 (1, 0) (1, 0) = 1 ∧
     ropeBilinScore M (Real.pi / 2) 1 1 (1, 0) (1, 0) ≠
       ropeBilinScore M (Real.pi / 2) 0 0 (1, 0) (1, 0)) ∧
    (∀ (m : ℝ) (n : Fin 2 → ℝ),
      let p := softmaxVec (fun j : Fin 2 =>
        ropeInner_a05 (ropeApply_a05 (fun _ : Fin 1 => (1 : ℝ)) m (fun _ => (1, 0)))
                  (ropeApply_a05 (fun _ : Fin 1 => (1 : ℝ)) (n j) (fun _ => if j = 0 then (1, 0) else (-1, 0))) / 1)
      (1 + Real.exp 2)⁻¹ ≤ p 0 ∧ (1 + Real.exp 2)⁻¹ ≤ p 1 ∧
      (1 + Real.exp 2)⁻¹ ≤ shannonEntropy p)

```

### `A06` — A06 (`A03 × D03 × A02` | Upgrades `A-3` & `D-2`): Pre-Norm vs. Post-Norm Deep Residual Propagation & Attention-MLP Counter-Balance Against Rank Collapse
*File*: `TheoryLab/NNSubRiemannian/A06PrePostNormAndRankBalance.lean` (1567 lines | 16 theorems, 5 lemmas, 6 defs)

```lean
theorem hasFDerivAt_radNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radNorm r) (radNormDeriv r x) x

theorem norm_fderiv_radNorm_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) {x : E} (hx : x ≠ 0) (v : E) :
    ‖radNormDeriv r x v‖ ^ 2 =
      (r / ‖x‖) ^ 2 * (‖v‖ ^ 2 - (inner ℝ x v) ^ 2 / ‖x‖ ^ 2) ∧
    ‖radNormDeriv r x v‖ ≤ (r / ‖x‖) * ‖v‖ ∧
    (inner ℝ x v = 0 → ‖radNormDeriv r x v‖ = (r / ‖x‖) * ‖v‖) ∧
    (∀ c : ℝ, radNormDeriv r x (c • x) = 0)

theorem preNorm_vs_postNorm_forward_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (L : ℕ) (F : ℕ → E → E) (x₀ : E) :
    ((∀ ℓ < L,
        postNormState r F x₀ ℓ + F ℓ (postNormState r F x₀ ℓ) ≠ 0) →
      ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → ‖postNormState r F x₀ ℓ‖ = r) ∧
    (∀ {α B : ℝ}, 0 ≤ α → 0 ≤ B →
      (∀ ℓ < L, preNormState r α F x₀ ℓ ≠ 0) →
      (∀ ℓ < L, ∀ u : E, ‖u‖ = r → ‖F ℓ u‖ ≤ B) →
      ‖preNormState r α F x₀ L‖ ≤ ‖x₀‖ + (L : ℝ) * α * B) ∧
    (∀ {α c_lo c_hi : ℝ}, 0 ≤ c_lo → 0 ≤ c_hi →
      (∀ ℓ < L, inner ℝ (preNormState r α F x₀ ℓ) (F ℓ (radNorm r (preNormState r α F x₀ ℓ))) = 0) →
      (∀ ℓ < L, c_lo ≤ ‖F ℓ (radNorm r (preNormState r α F x₀ ℓ))‖ ∧
        ‖F ℓ (radNorm r (preNormState r α F x₀ ℓ))‖ ≤ c_hi) →
      ‖x₀‖ ^ 2 + (L : ℝ) * α ^ 2 * c_lo ^ 2 ≤ ‖preNormState r α F x₀ L‖ ^ 2 ∧
      ‖preNormState r α F x₀ L‖ ^ 2 ≤ ‖x₀‖ ^ 2 + (L : ℝ) * α ^ 2 * c_hi ^ 2)

theorem preNorm_unscaled_branch_ratio_decay {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r c_lo c_hi : ℝ} (hr : 0 < r) (hclo : 0 < c_lo) (hchi : 0 ≤ c_hi)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (F : ℕ → E → E) (x₀ : E)
    (horth : ∀ k < ℓ, inner ℝ (preNormState r 1 F x₀ k) (F k (radNorm r (preNormState r 1 F x₀ k))) = 0)
    (hbd : ∀ k < ℓ, c_lo ≤ ‖F k (radNorm r (preNormState r 1 F x₀ k))‖ ∧
      ‖F k (radNorm r (preNormState r 1 F x₀ k))‖ ≤ c_hi)
    (hcur : ‖F ℓ (radNorm r (preNormState r 1 F x₀ ℓ))‖ ≤ c_hi) :
    ‖F ℓ (radNorm r (preNormState r 1 F x₀ ℓ))‖ / ‖preNormState r 1 F x₀ ℓ‖ ≤
      (c_hi / c_lo) / Real.sqrt (ℓ : ℝ)

theorem hasFDerivAt_postNormLayer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) {F : E → E} {DF : E →L[ℝ] E} {x : E}
    (hF : HasFDerivAt F DF x) (hu : x + F x ≠ 0) :
    HasFDerivAt (fun y => radNorm r (y + F y))
      ((radNormDeriv r (x + F x)).comp (ContinuousLinearMap.id ℝ E + DF)) x

theorem hasFDerivAt_preNormLayer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r α : ℝ) {F : E → E} {DF : E →L[ℝ] E} {x : E}
    (hx : x ≠ 0) (hF : HasFDerivAt F DF (radNorm r x)) :
    HasFDerivAt (fun y => y + α • F (radNorm r y))
      (ContinuousLinearMap.id ℝ E + α • (DF.comp (radNormDeriv r x))) x

theorem postNorm_jacobian_decay_and_explosion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) (u : ℕ → E) (DF : ℕ → E →L[ℝ] E) :
    let J : ℕ → E → E := fun ℓ v => radNormDeriv r (u ℓ) (v + DF ℓ v)
    (∀ {ρ γ : ℝ}, 0 < ρ → 0 ≤ γ →
      (∀ ℓ, u ℓ ≠ 0 ∧ ρ * r ≤ ‖u ℓ‖) →
      (∀ ℓ v, ‖v + DF ℓ v‖ ≤ γ * ‖v‖) →
      (∀ L v, ‖composeJac J v L‖ ≤ (γ / ρ) ^ L * ‖v‖) ∧
      (γ < ρ → ∀ v, Tendsto (fun L : ℕ => ‖composeJac J v L‖) atTop (𝓝 0))) ∧
    (∀ {ρ_lo : ℝ}, 0 < ρ_lo →
      (∀ ℓ, u ℓ ≠ 0 ∧ ‖u ℓ‖ = ρ_lo * r) →
      (∀ ℓ, DF ℓ = 0) →
      ∀ L v, (∀ ℓ < L, inner ℝ (u ℓ) (composeJac J v ℓ) = 0) →
        ‖composeJac J v L‖ = (ρ_lo⁻¹) ^ L * ‖v‖)

theorem preNorm_jacobian_highway_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (x : ℕ → E) (DF : ℕ → E →L[ℝ] E) :
    let B : ℕ → E → E := fun ℓ w => DF ℓ (radNormDeriv r (x ℓ) w)
    let J : ℝ → ℕ → E → E := fun α ℓ w => w + α • B ℓ w
    (∀ α L v, composeJac (J α) v L =
      v + α • ∑ ℓ ∈ Finset.range L, B ℓ (composeJac (J α) v ℓ)) ∧
    (∀ {L : ℕ} (hL : 0 < L) {M_F : ℝ}, 0 ≤ M_F →
      (∀ ℓ < L, x ℓ ≠ 0 ∧ r ≤ ‖x ℓ‖) →
      (∀ ℓ < L, ∀ w, ‖DF ℓ w‖ ≤ M_F * ‖w‖) →
      ∀ v : E,
        ‖composeJac (J (1 / (L : ℝ))) v L - v‖ ≤ (Real.exp M_F - 1) * ‖v‖ ∧
        (2 - Real.exp M_F) * ‖v‖ ≤ ‖composeJac (J (1 / (L : ℝ))) v L‖ ∧
        ‖composeJac (J (1 / (L : ℝ))) v L‖ ≤ Real.exp M_F * ‖v‖) ∧
    (∀ {L : ℕ} (hL : 0 < L) {M : ℝ}, 0 ≤ M →
      (∀ ℓ < L, ∀ w, inner ℝ w (B ℓ w) = 0 ∧ ‖B ℓ w‖ ≤ M * ‖w‖) →
      ∀ v : E,
        ‖v‖ ^ 2 ≤ ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v L‖ ^ 2 ∧
        ‖composeJac (J (1 / Real.sqrt (L : ℝ))) v L‖ ^ 2 ≤ Real.exp (M ^ 2) * ‖v‖ ^ 2)

theorem rowStoch_dobrushin_contraction {T : ℕ} (hT : 0 < T) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j)
    (hrow : ∀ ℓ i, ∑ j : Fin T, A ℓ i j = 1)
    (hovlp : ∀ ℓ i₁ i₂, m ≤ ∑ k : Fin T, min (A ℓ i₁ k) (A ℓ i₂ k))
    (x₀ : Fin T → E) {D₀ : ℝ} (hD₀ : ∀ i j, ‖x₀ i - x₀ j‖ ≤ D₀) :
    let iterX : ℕ → Fin T → E := fun L => Nat.rec x₀ (fun ℓ x => attnApply (A ℓ) x) L
    ∀ L : ℕ,
      (∀ i j, ‖iterX L i - iterX L j‖ ≤ (1 - m) ^ L * D₀) ∧
      tokenVar (iterX L) ≤ ((T : ℝ) / 2) * (1 - m) ^ (2 * L) * D₀ ^ 2

theorem causal_sink_vector_contraction {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℕ → Matrix (Fin T) (Fin T) ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hsink : ∀ ℓ i, m ≤ causalWeight (S ℓ) i ⟨0, hT⟩)
    (x₀ : Fin T → E) {D₀ : ℝ} (hD₀ : ∀ i j, ‖x₀ i - x₀ j‖ ≤ D₀) :
    let iterX : ℕ → Fin T → E := fun L => Nat.rec x₀ (fun ℓ x => attnApply (causalWeight (S ℓ)) x) L
    ∀ L : ℕ, ∀ i j, ‖iterX L i - iterX L j‖ ≤ (1 - m) ^ L * D₀

theorem nonsym_l2_var_contraction {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Fin T → Fin T → ℝ) (hnn : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (x : Fin T → E) :
    (∀ {C_col : ℝ}, (∀ j, ∑ i, A i j ≤ C_col) →
      tokenVar (attnApply A x) ≤ C_col * tokenVar x) ∧
    ((∀ j, ∑ i, A i j = 1) → ∀ {m : ℝ}, 0 ≤ m → (∀ i j, m ≤ A i j) →
      tokenVar (attnApply A x) ≤ (1 - (T : ℝ) * m) ^ 2 * tokenVar x)

theorem resnet_skip_diversity_floor {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → Fin T → Fin T → ℝ) {C_col : ℝ} (hC : 0 ≤ C_col)
    (hnn : ∀ ℓ i j, 0 ≤ A ℓ i j) (hrow : ∀ ℓ i, ∑ j, A ℓ i j = 1)
    (hcol : ∀ ℓ j, ∑ i, A ℓ i j ≤ C_col)
    {L : ℕ} (hL_big : 2 * (1 + Real.sqrt C_col) ≤ (L : ℝ))
    (x₀ : Fin T → E) :
    let step : (Fin T → E) → ℕ → (Fin T → E) := fun x ℓ =>
      fun i => (1 - (L : ℝ)⁻¹) • x i + (L : ℝ)⁻¹ • attnApply (A ℓ) x i
    let iterX : ℕ → Fin T → E := fun k => Nat.rec x₀ (fun ℓ x => step x ℓ) k
    Real.exp (-4 * (1 + Real.sqrt C_col)) * tokenVar x₀ ≤ tokenVar (iterX L)

theorem attention_mlp_variance_sandwich {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → Fin T → E} {A : ℝ → Fin T → Fin T → ℝ} {M : ℝ → Fin T → E}
    (hsym : ∀ t, 0 ≤ t → ∀ i j, A t i j = A t j i)
    (hode : ∀ t, 0 ≤ t → ∀ i,
      HasDerivAt (fun s => x s i) (∑ j : Fin T, A t i j • (x t j - x t i) + M t i) t) :
    (∀ t, 0 ≤ t →
      HasDerivAt (fun s => tokenVar (x s))
        (-(1 / 2 : ℝ) * ∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2 +
          ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t)) (M t i - tokenMean (M t))) t) ∧
    (∀ {m L_M : ℝ},
      (∀ t, 0 ≤ t → ∀ i j, i ≠ j → m ≤ A t i j) →
      (∀ t, 0 ≤ t → ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t)) (M t i - tokenMean (M t)) ≤
        2 * L_M * tokenVar (x t)) →
      ∀ t, 0 ≤ t → tokenVar (x t) ≤ tokenVar (x 0) * Real.exp (2 * (L_M - (T : ℝ) * m) * t)) ∧
    (∀ {M_A μ : ℝ},
      (∀ t, 0 ≤ t → ∀ i j, i ≠ j → A t i j ≤ M_A) →
      (∀ t, 0 ≤ t → 2 * μ * tokenVar (x t) ≤
        ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t)) (M t i - tokenMean (M t))) →
      ∀ t, 0 ≤ t → tokenVar (x 0) * Real.exp (2 * (μ - (T : ℝ) * M_A) * t) ≤ tokenVar (x t))

theorem bernoulli_diversity_equilibrium {μ ν V₀ : ℝ} (hμ : 1 < μ) (hν : 0 < ν) (hV₀ : 0 < V₀) :
    let Vstar : ℝ := (μ - 1) / ν
    let V : ℝ → ℝ := fun t => Vstar / (1 + (Vstar / V₀ - 1) * Real.exp (-(2 * (μ - 1)) * t))
    V 0 = V₀ ∧
    (∀ t : ℝ, 0 ≤ t → 0 < V t ∧ HasDerivAt V (2 * (μ - 1 - ν * V t) * V t) t) ∧
    Tendsto V atTop (𝓝 Vstar)

theorem tanh_mlp_attention_bifurcation :
    (∀ {T d : ℕ} (hT : 0 < T) {x : ℝ → Fin T → EuclideanSpace ℝ (Fin d)}
      {A : ℝ → Fin T → Fin T → ℝ} {m γ : ℝ}, 0 ≤ γ →
      (∀ t, 0 ≤ t → ∀ i j, A t i j = A t j i) →
      (∀ t, 0 ≤ t → ∀ i j, i ≠ j → m ≤ A t i j) →
      (let M : ℝ → Fin T → EuclideanSpace ℝ (Fin d) := fun t i =>
        WithLp.equiv 2 (Fin d → ℝ) |>.symm fun c => γ * Real.tanh (x t i c)
       (∀ t, 0 ≤ t → ∀ i,
         HasDerivAt (fun s => x s i) (∑ j : Fin T, A t i j • (x t j - x t i) + M t i) t) →
       ∀ t, 0 ≤ t → tokenVar (x t) ≤ tokenVar (x 0) * Real.exp (2 * (γ - (T : ℝ) * m) * t))) ∧
    (∀ {γ : ℝ}, 1 < γ → ∃ xstar : ℝ, 0 < xstar ∧ xstar < γ ∧ γ * Real.tanh xstar = xstar) ∧
    (∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 → ∀ x : ℝ, 0 < x → γ * Real.tanh x < x)

theorem prePostNorm_and_rankBalance_a06_witnesses :
    (∀ v : ℝ, (1 / Real.sqrt 2) ^ 20 * |v| = |v| / 1024) ∧
    (0 < 2 - Real.exp (1 / 2)) ∧
    (let A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
     let x₀ : Fin 2 → ℝ := ![1, -1]
     (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1) ∧
     (∀ α : ℝ, (fun i => (1 - α) * x₀ i + α * attnApply A x₀ i) = fun i => (1 - 2 * α) * x₀ i) ∧
     (∀ L : ℕ, 4 ≤ L →
       Real.exp (-8) * tokenVar x₀ ≤
         tokenVar (Nat.rec x₀ (fun _ x i => (1 - (L : ℝ)⁻¹) * x i + (L : ℝ)⁻¹ * attnApply A x i) L))) ∧
    ((∃ xstar : ℝ, 0 < xstar ∧ xstar < 2 ∧ 2 * Real.tanh xstar = xstar) ∧
     (∀ x : ℝ, 0 < x → 1 * Real.tanh x < x) ∧
     Tendsto (fun t : ℝ => (2 : ℝ) / (1 + 3 * Real.exp (-4 * t))) atTop (𝓝 2))

```

### `A07` — A07 (Pillar 4 | Fills `A-5` Causal/Multi-Head/MoE/SSM Duality + Upgrades `A-4` SwiGLU): — Gated MLPs, Causal Attention Sinks, Multi-Head Orthogonality, MoE Load-Balancing & SSM Dua
*File*: `TheoryLab/NNSubRiemannian/A07GatedCausalMoE.lean` (795 lines | 11 theorems, 0 lemmas, 7 defs)

```lean
theorem gatedNeuron_scaling_invariance {d d_out : ℕ} (σ : ℝ → ℝ) (p : ℕ)
    (hσ : ∀ c : ℝ, 0 < c → ∀ z : ℝ, σ (c * z) = c ^ p * σ z)
    (w₁ w₂ : Fin d → ℝ) (w₃ : Fin d_out → ℝ) (x : Fin d → ℝ)
    {s t u : ℝ} (ht : 0 < t) :
    gatedNeuron σ (s • w₁) (t • w₂) (u • w₃) x =
      (s * t ^ p * u) • gatedNeuron σ w₁ w₂ w₃ x

theorem gatedNeuron_norm_conservation_horizFlow {d d_out : ℕ}
    (σ σ' : ℝ → ℝ) (w₁ w₂ : ℝ → Fin d → ℝ) (w₃ : ℝ → Fin d_out → ℝ)
    (x : ℝ → Fin d → ℝ) (a : ℝ → Fin d_out → ℝ)
    (t : ℝ)
    (hw₁ : ∀ i, HasDerivAt (fun τ => w₁ τ i)
      ((a t ⬝ᵥ w₃ t) * σ (w₂ t ⬝ᵥ x t) * x t i) t)
    (hw₂ : ∀ i, HasDerivAt (fun τ => w₂ τ i)
      ((a t ⬝ᵥ w₃ t) * (w₁ t ⬝ᵥ x t) * σ' (w₂ t ⬝ᵥ x t) * x t i) t)
    (hw₃ : ∀ o, HasDerivAt (fun τ => w₃ τ o)
      ((w₁ t ⬝ᵥ x t) * σ (w₂ t ⬝ᵥ x t) * a t o) t) :
    HasDerivAt (fun τ => (w₁ τ ⬝ᵥ w₁ τ) - (w₃ τ ⬝ᵥ w₃ τ)) 0 t ∧
    (∀ p : ℝ, (w₂ t ⬝ᵥ x t) * σ' (w₂ t ⬝ᵥ x t) = p * σ (w₂ t ⬝ᵥ x t) →
      HasDerivAt (fun τ => (w₂ τ ⬝ᵥ w₂ τ) - p * (w₃ τ ⬝ᵥ w₃ τ)) 0 t ∧
      HasDerivAt (fun τ => (w₂ τ ⬝ᵥ w₂ τ) - p * (w₁ τ ⬝ᵥ w₁ τ)) 0 t)

theorem gated_vs_ungated_mixed_hessian {d : ℕ}
    (σ σ' σ'' : ℝ → ℝ)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, HasDerivAt σ' (σ'' z) z)
    (w₁ w₂ : Fin d → ℝ) (x : Fin d → ℝ) (i j : Fin d) :
    let shift : ℝ → ℝ → Fin d → ℝ := fun s t =>
      fun k => x k + (if k = j then s else 0) + (if k = i then t else 0)
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => σ (shift s t ⬝ᵥ w₂)) 0)
      (σ'' (x ⬝ᵥ w₂) * w₂ i * w₂ j) 0 ∧
    HasDerivAt (fun s : ℝ =>
      deriv (fun t : ℝ => (shift s t ⬝ᵥ w₁) * σ (shift s t ⬝ᵥ w₂)) 0)
      (σ' (x ⬝ᵥ w₂) * (w₁ i * w₂ j + w₁ j * w₂ i) +
        (x ⬝ᵥ w₁) * σ'' (x ⬝ᵥ w₂) * w₂ i * w₂ j) 0

theorem gated_bilinear_indefinite_det_neg
    (s' s'' a b c d_coef : ℝ) :
    let H_ungated : Matrix (Fin 2) (Fin 2) ℝ :=
      ![![s'' * a * a, s'' * a * b], ![s'' * b * a, s'' * b * b]]
    let H_gated_lin : Matrix (Fin 2) (Fin 2) ℝ :=
      ![![s' * (a * c + a * c), s' * (a * d_coef + b * c)],
        ![s' * (b * c + a * d_coef), s' * (b * d_coef + b * d_coef)]]
    H_ungated.det = 0 ∧
    H_gated_lin.det = -(s' ^ 2 * (a * d_coef - b * c) ^ 2) ∧
    (s' ≠ 0 → a * d_coef ≠ b * c → H_gated_lin.det < 0)

theorem causalSoftmaxAttn_props {T d : ℕ}
    (S S' : Matrix (Fin T) (Fin T) ℝ) (V V' : Matrix (Fin T) (Fin d) ℝ) :
    (∀ i j, 0 ≤ causalWeight S i j) ∧
    (∀ i, ∑ j : Fin T, causalWeight S i j = 1) ∧
    (∀ i j, i < j → causalWeight S i j = 0) ∧
    (∀ i₀ : Fin T,
      (∀ i j, i ≤ i₀ → j ≤ i → S i j = S' i j) →
      (∀ j, j ≤ i₀ → ∀ c, V j c = V' j c) →
      ∀ i, i ≤ i₀ → ∀ c, causalSoftmaxAttn S V i c = causalSoftmaxAttn S' V' i c) ∧
    (∀ (hT : 0 < T) (c : Fin d), causalSoftmaxAttn S V ⟨0, hT⟩ c = V ⟨0, hT⟩ c) ∧
    (∀ (i j : Fin T) (c c' : Fin d), i < j →
      HasDerivAt (fun t : ℝ => causalSoftmaxAttn S (fun r s =>
        if r = j ∧ s = c' then V r s + t else V r s) i c) 0 0)

theorem causal_bos_sink_contraction {T d : ℕ} (hT : 0 < T)
    (W : ℕ → Matrix (Fin T) (Fin T) ℝ) (m : ℝ)
    (_hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hnn : ∀ ℓ i j, 0 ≤ W ℓ i j)
    (hrow : ∀ ℓ i, ∑ j : Fin T, W ℓ i j = 1)
    (hcausal : ∀ ℓ i j, i < j → W ℓ i j = 0)
    (hsink : ∀ ℓ i, (⟨0, hT⟩ : Fin T) < i → m ≤ W ℓ i ⟨0, hT⟩)
    (V : Matrix (Fin T) (Fin d) ℝ) (c : Fin d) (M₀ : ℝ)
    (hM₀ : ∀ i : Fin T, |V i c - V ⟨0, hT⟩ c| ≤ M₀) :
    let iterV : ℕ → Matrix (Fin T) (Fin d) ℝ := fun ℓ => Nat.rec V (fun k Vk => W k * Vk) ℓ
    ∀ ℓ : ℕ,
      iterV ℓ ⟨0, hT⟩ c = V ⟨0, hT⟩ c ∧
      ∀ i : Fin T, |iterV ℓ i c - V ⟨0, hT⟩ c| ≤ (1 - m) ^ ℓ * M₀

theorem multiHead_orthogonal_decomposition {H T d d_h : ℕ}
    (W_O : Fin H → Matrix (Fin d) (Fin d_h) ℝ)
    (Z Z' : Fin H → Matrix (Fin T) (Fin d_h) ℝ)
    (horth : ∀ h₁ h₂ : Fin H, h₁ ≠ h₂ → (W_O h₁)ᵀ * W_O h₂ = 0) :
    let headOut : (Fin H → Matrix (Fin T) (Fin d_h) ℝ) → Fin H → Matrix (Fin T) (Fin d) ℝ :=
      fun M h => M h * (W_O h)ᵀ
    (∀ h₁ h₂ : Fin H, h₁ ≠ h₂ → (headOut Z h₁ * (headOut Z' h₂)ᵀ).trace = 0) ∧
    (((∑ h : Fin H, headOut Z h) * (∑ h : Fin H, headOut Z h)ᵀ).trace =
      ∑ h : Fin H, (headOut Z h * (headOut Z h)ᵀ).trace)

theorem moe_aux_loss_variance_and_bounds {E : ℕ} (hE : 0 < E) (p : Fin E → ℝ)
    (hp_nn : ∀ e, 0 ≤ p e) (hp_sum : ∑ e : Fin E, p e = 1) :
    moeAuxLoss p p = 1 + (E : ℝ) * ∑ e : Fin E, (p e - (E : ℝ)⁻¹) ^ 2 ∧
    1 ≤ moeAuxLoss p p ∧
    (moeAuxLoss p p = 1 ↔ ∀ e : Fin E, p e = (E : ℝ)⁻¹) ∧
    (∀ (e₀ : Fin E) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → 1 - δ ≤ p e₀ →
      (E : ℝ) * (1 - δ) ^ 2 ≤ moeAuxLoss p p)

theorem moe_aux_loss_grad_and_restoring_force {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) :
    let p : Fin E → ℝ := moeRouter s
    let meanP : ℝ := ∑ k : Fin E, p k * p k
    (∀ e : Fin E,
      HasDerivAt (fun t : ℝ => moeAuxLoss p (moeRouter (Function.update s e (s e + t))))
        ((E : ℝ) * p e * (p e - meanP)) 0) ∧
    (∀ e_hi e_lo : Fin E,
      (∀ k, p k ≤ p e_hi) → (∀ k, p e_lo ≤ p k) → p e_lo < p e_hi →
      0 < (E : ℝ) * p e_hi * (p e_hi - meanP) ∧
      (E : ℝ) * p e_lo * (p e_lo - meanP) < 0) ∧
    ((∀ e : Fin E, (E : ℝ) * p e * (p e - meanP) = 0) ↔ ∀ e : Fin E, p e = (E : ℝ)⁻¹)

theorem ssm_linear_attention_duality {d_k d_v : ℕ}
    (a : ℕ → ℝ) (q k : ℕ → Fin d_k → ℝ) (v : ℕ → Fin d_v → ℝ) (t : ℕ) :
    (∀ c r, ssmState a k v t c r =
      ∑ j ∈ Finset.Iic t, causalDecay a t j * (v j c * k j r)) ∧
    (∀ c, (ssmState a k v t *ᵥ q t) c =
      ∑ j ∈ Finset.Iic t, causalDecay a t j * (q t ⬝ᵥ k j) * v j c) ∧
    ((∀ m, a m = 1) → ∀ c, (ssmState a k v t *ᵥ q t) c =
      ∑ j ∈ Finset.Iic t, (q t ⬝ᵥ k j) * v j c)

theorem gatedCausalMoE_a07_witnesses :
    (Matrix.det (![![(0 : ℝ), 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
     Matrix.det (![![(0 : ℝ), 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ) = -1 ∧
     Matrix.det (![![(0 : ℝ), 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ) < 0) ∧
    (∀ (W : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ ℓ i j, 0 ≤ W ℓ i j) → (∀ ℓ i, ∑ j : Fin 3, W ℓ i j = 1) →
      (∀ ℓ i j, i < j → W ℓ i j = 0) →
      (∀ ℓ i, (⟨0, by decide⟩ : Fin 3) < i → (1 / 2 : ℝ) ≤ W ℓ i ⟨0, by decide⟩) →
      ∀ (V : Matrix (Fin 3) (Fin 1) ℝ) (M₀ : ℝ),
        (∀ i : Fin 3, |V i 0 - V ⟨0, by decide⟩ 0| ≤ M₀) →
        ∀ i : Fin 3,
          |(Nat.rec (motive

```

### `A08` — A08 (`A01 × A03 × A07 × C03` | Deepens `A-1`, `A-3`, `A-5`): — Online Softmax (`FlashAttention`) Tiling Associativity & Dynamic `tanh` (`DyT`) Normalization-Free Stability
*File*: `TheoryLab/NNSubRiemannian/A08FlashAttnAndDyT.lean` (532 lines | 7 theorems, 2 lemmas, 8 defs)

```lean
theorem mergeSummary_comm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s₁ s₂ : AttnSummary V) :
    mergeSummary s₁ s₂ = mergeSummary s₂ s₁

theorem mergeSummary_assoc {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s₁ s₂ s₃ : AttnSummary V) :
    mergeSummary (mergeSummary s₁ s₂) s₃ = mergeSummary s₁ (mergeSummary s₂ s₃)

theorem onlineFold_invariants {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : ℝ × V) (as : List (ℝ × V)) :
    let xs := a :: as
    let s := onlineFold a as
    (∀ p ∈ xs, p.1 ≤ s.m) ∧
    (∃ p ∈ xs, p.1 = s.m) ∧
    (∀ p ∈ xs, 0 < Real.exp (p.1 - s.m) ∧ Real.exp (p.1 - s.m) ≤ 1) ∧
    (1 ≤ s.l ∧ s.l ≤ (xs.length : ℝ)) ∧
    (s.l = Real.exp (-s.m) * rawDenom xs) ∧
    (s.o = Real.exp (-s.m) • rawNumer xs) ∧
    (s.l⁻¹ • s.o = fullSoftmaxAttn xs)

theorem flashAttn_arbitrary_split_exact {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x₀ : ℝ × V) (xs : List (ℝ × V)) (y₀ : ℝ × V) (ys : List (ℝ × V)) (c : ℝ) :
    let s := mergeSummary (onlineFold x₀ xs) (onlineFold y₀ ys)
    (s.l⁻¹ • s.o = fullSoftmaxAttn ((x₀ :: xs) ++ (y₀ :: ys))) ∧
    (fullSoftmaxAttn ((x₀ :: xs).map fun p => (p.1 + c, p.2)) = fullSoftmaxAttn (x₀ :: xs))

theorem dyt_bounds_and_deriv {d : ℕ} (α : ℝ) (γ β x : Fin d → ℝ) :
    (∀ i, |γ i * Real.tanh (α * x i)| ≤ |γ i|) ∧
    (∀ i, γ i ≠ 0 → |γ i * Real.tanh (α * x i)| < |γ i|) ∧
    (∑ i : Fin d, (γ i * Real.tanh (α * x i)) ^ 2 ≤ ∑ i : Fin d, (γ i) ^ 2) ∧
    (∀ i, HasDerivAt (fun t => γ i * Real.tanh (α * t) + β i)
      (γ i * α * (1 - (Real.tanh (α * x i)) ^ 2)) (x i)) ∧
    (∀ i, HasDerivAt (fun t => γ i * Real.tanh (α * t) + β i) (γ i * α) 0) ∧
    (∀ i (u v : ℝ), |(γ i * Real.tanh (α * u) + β i) - (γ i * Real.tanh (α * v) + β i)| ≤
      |α * γ i| * |u - v|)

theorem dyt_l2_scale_and_depth_stability {d : ℕ} {α γ_max : ℝ} {γ β : Fin d → ℝ}
    (hγ_max : 0 ≤ γ_max) (hγ : ∀ i, |γ i| ≤ γ_max) :
    (∀ x y : EuclideanSpace ℝ (Fin d),
      ‖(WithLp.toLp 2 (dyt α γ β x) : EuclideanSpace ℝ (Fin d)) -
        WithLp.toLp 2 (dyt α γ β y)‖ ≤ |α| * γ_max * ‖x - y‖) ∧
    (∀ (i : Fin d) (x : Fin d → ℝ) (c : ℝ),
      α ≠ 0 → γ i ≠ 0 → x i ≠ 0 → c ≠ 1 →
      dyt α γ (fun _ => 0) (fun j => c * x j) i ≠ dyt α γ (fun _ => 0) x i) ∧
    (∀ (L : ℕ) (B G : ℝ), 1 ≤ L → 0 ≤ B → 0 ≤ G →
      (1 + B * G / (L : ℝ)) ^ L ≤ Real.exp (B * G))

theorem flashAttn_dyt_a08_witness :
    (let xs : List (ℝ × ℝ) := [(1, 2), (3, 4)]
     let ys : List (ℝ × ℝ) := [(2, -1), (3, 6)]
     let s := mergeSummary (onlineFold (1, 2) [(3, 4)]) (onlineFold (2, -1) [(3, 6)])
     s.m = 3 ∧ (1 ≤ s.l ∧ s.l ≤ 4) ∧ s.l⁻¹ • s.o = fullSoftmaxAttn (xs ++ ys)) ∧
    (let γ : Fin 2 → ℝ := fun i => match i with | 0 => 2 | 1 => 1
     let β : Fin 2 → ℝ := fun _ => 0
     let x : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 0
     HasDerivAt (fun t => γ 0 * Real.tanh ((1 / 2 : ℝ) * t) + β 0) 1 0 ∧
     HasDerivAt (fun t => γ 1 * Real.tanh ((1 / 2 : ℝ) * t) + β 1) (1 / 2) 0 ∧
     dyt (1 / 2) γ β (fun j => 2 * x j) 0 ≠ dyt (1 / 2) γ β x 0 ∧
     ∀ L : ℕ, 1 ≤ L → (1 + 1 / (L : ℝ)) ^ L ≤ Real.exp 1)

```

### `A09` — A09 (`A03 × A05 × A07 × A08` | Deepens `A-2`, `A-3`, `A-5`): — Grouped-Query Attention (`GQA`) Rank/KV-Cache Bounds & Pre-DyT `L`-Layer Residual `HasFDerivAt` Composition
*File*: `TheoryLab/NNSubRiemannian/A09GQARankAndPreDyTComp.lean` (713 lines | 10 theorems, 1 lemmas, 8 defs)

```lean
theorem gqa_kvCache_and_balance (T H G d_h : ℕ) (hG : 0 < G) (hdiv : G ∣ H) :
    kvCacheElems T H d_h = (H / G) * kvCacheElems T G d_h ∧
    (0 < T → 0 < d_h →
      (kvCacheElems T H d_h : ℝ) / (kvCacheElems T G d_h : ℝ) = (H : ℝ) / (G : ℝ)) ∧
    (∀ c : Fin G,
      (Finset.univ.filter fun h : Fin H => gqaGroup H G hG hdiv h = c).card = H / G)

theorem gqa_logit_matrix_rank_le {H G T d_h : ℕ} (g : Fin H → Fin G)
    (Q : Fin H → Fin d_h → ℝ) (K : Fin G → Fin T → Fin d_h → ℝ) :
    (gqaLogits g Q K).rank ≤ min H (min T (G * d_h))

theorem gqa_vs_mha_rank_separation {H G T d_h : ℕ}
    (hd : 0 < d_h) (hHT : H ≤ T) (hgap : G * d_h < H) (g : Fin H → Fin G) :
    (∀ (Q : Fin H → Fin d_h → ℝ) (K : Fin G → Fin T → Fin d_h → ℝ),
      (gqaLogits g Q K).rank ≤ G * d_h ∧ (gqaLogits g Q K).rank < H) ∧
    (∃ (Q_mha : Fin H → Fin d_h → ℝ) (K_mha : Fin H → Fin T → Fin d_h → ℝ),
      (gqaLogits id Q_mha K_mha).rank = H)

theorem gqa_intragroup_shared_kv_invariance {H G T F d_v : ℕ}
    (g : Fin H → Fin G) (θ : Fin F → ℝ)
    (Q_rope : Fin H → Fin F → ℝ × ℝ) (K_rope : Fin G → Fin T → Fin F → ℝ × ℝ)
    (V : Fin G → Fin T → Fin d_v → ℝ) :
    (∀ (h : Fin H) (m t τ : ℝ) (n : Fin T → ℝ),
      softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ (m + t) (Q_rope h))
        (ropeApply_a05 θ (n j + t) (K_rope (g h) j)) / τ) =
      softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ m (Q_rope h))
        (ropeApply_a05 θ (n j) (K_rope (g h) j)) / τ)) ∧
    (2 ≤ T → ∀ {τ R_q R_k : ℝ}, 0 < τ → 0 ≤ R_q → 0 ≤ R_k →
      ∀ (h : Fin H) (m : ℝ) (n : Fin T → ℝ),
        ropeNormSq (Q_rope h) ≤ R_q ^ 2 →
        (∀ j : Fin T, ropeNormSq (K_rope (g h) j) ≤ R_k ^ 2) →
        let p := softmaxVec (fun j => ropeInner_a05 (ropeApply_a05 θ m (Q_rope h))
          (ropeApply_a05 θ (n j) (K_rope (g h) j)) / τ)
        let floor := (1 + ((T : ℝ) - 1) * Real.exp (2 * R_q * R_k / τ))⁻¹
        0 < floor ∧ (∀ j : Fin T, floor ≤ p j) ∧ ((T : ℝ) - 1) * floor ≤ shannonEntropy p) ∧
    (∀ (h₁ h₂ : Fin H) (c : Fin G) (z₁ z₂ : Fin T → ℝ) (w : Fin d_v → ℝ),
      g h₁ = c → g h₂ = c →
      (∀ j : Fin T, ∑ a : Fin d_v, w a * V c j a = 0) →
      (∑ a : Fin d_v, w a * (∑ j : Fin T, softmaxVec z₁ j * V (g h₁) j a) = 0) ∧
      (∑ a : Fin d_v, w a * (∑ j : Fin T, softmaxVec z₂ j * V (g h₂) j a) = 0)) ∧
    (∀ (h₁ h₂ : Fin H) (c : Fin G) (S₁ S₂ : Matrix (Fin T) (Fin T) ℝ) (i : Fin T) (w : Fin d_v → ℝ),
      g h₁ = c → g h₂ = c →
      (∀ j : Fin T, j ≤ i → ∑ a : Fin d_v, w a * V c j a = 0) →
      (∑ a : Fin d_v, w a * causalSoftmaxAttn S₁ (V (g h₁)) i a = 0) ∧
      (∑ a : Fin d_v, w a * causalSoftmaxAttn S₂ (V (g h₂)) i a = 0) ∧
      (∀ (hT : 0 < T) (a : Fin d_v), causalSoftmaxAttn S₁ (V (g h₁)) ⟨0, hT⟩ a = V c ⟨0, hT⟩ a))

theorem hasFDerivAt_dytPi {d : ℕ} (α : ℝ) (γ β x : Fin d → ℝ) :
    HasFDerivAt (dyt α γ β) (dytDerivPiCLM α γ x) x ∧
    (∀ {G : ℝ}, 0 ≤ G → (∀ i, |α * γ i| ≤ G) → ‖dytDerivPiCLM α γ x‖ ≤ G)

theorem hasFDerivAt_dytEucl {d : ℕ} (α : ℝ) (γ β : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (dytEucl α γ β) (dytDerivEuclCLM α γ x) x ∧
    (∀ {G : ℝ}, 0 ≤ G → (∀ i, |α * γ i| ≤ G) → ‖dytDerivEuclCLM α γ x‖ ≤ G)

theorem preResNet_hasFDerivAt_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} {B G : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (normLayer : ℕ → E → E) (F : ℕ → E → E)
    (hN : ∀ ℓ, ℓ < L → ∀ y : E, ∃ DN : E →L[ℝ] E, HasFDerivAt (normLayer ℓ) DN y ∧ ‖DN‖ ≤ G)
    (hF : ∀ ℓ, ℓ < L → ∀ z : E, ∃ DF : E →L[ℝ] E, HasFDerivAt (F ℓ) DF z ∧ ‖DF‖ ≤ B) :
    ∀ k, k ≤ L → ∀ x : E,
      ∃ J : E →L[ℝ] E,
        HasFDerivAt (preResNet L normLayer F k) J x ∧
        ‖J‖ ≤ (1 + B * G / (L : ℝ)) ^ k ∧
        (B * G ≤ (L : ℝ) → ∀ v : E, (1 - B * G / (L : ℝ)) ^ k * ‖v‖ ≤ ‖J v‖)

theorem preDytNetPi_hasFDerivAt_and_opNorm_bound {d L : ℕ} {B G : ℝ}
    (hL : 1 ≤ L) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (α : ℕ → ℝ) (γ β : ℕ → Fin d → ℝ)
    (F : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (hαβγ : ∀ ℓ, ℓ < L → ∀ i : Fin d, |α ℓ * γ ℓ i| ≤ G)
    (hF : ∀ ℓ, ℓ < L → ∀ z : Fin d → ℝ,
      ∃ DF : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ), HasFDerivAt (F ℓ) DF z ∧ ‖DF‖ ≤ B)
    (x : Fin d → ℝ) :
    ∃ J : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ),
      HasFDerivAt (preResNet L (fun ℓ => dyt (α ℓ) (γ ℓ) (β ℓ)) F L) J x ∧
      ‖J‖ ≤ (1 + B * G / (L : ℝ)) ^ L ∧
      ‖J‖ ≤ Real.exp (B * G) ∧
      (B * G ≤ (L : ℝ) → ∀ v : Fin d → ℝ, (1 - B * G / (L : ℝ)) ^ L * ‖v‖ ≤ ‖J v‖)

theorem preDytNetEucl_hasFDerivAt_and_opNorm_bound {d L : ℕ} {B G : ℝ}
    (hL : 1 ≤ L) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (α : ℕ → ℝ) (γ β : ℕ → Fin d → ℝ)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hαβγ : ∀ ℓ, ℓ < L → ∀ i : Fin d, |α ℓ * γ ℓ i| ≤ G)
    (hF : ∀ ℓ, ℓ < L → ∀ z : EuclideanSpace ℝ (Fin d),
      ∃ DF : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        HasFDerivAt (F ℓ) DF z ∧ ‖DF‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      HasFDerivAt (preResNet L (fun ℓ => dytEucl (α ℓ) (γ ℓ) (β ℓ)) F L) J x ∧
      ‖J‖ ≤ (1 + B * G / (L : ℝ)) ^ L ∧
      ‖J‖ ≤ Real.exp (B * G) ∧
      (B * G ≤ (L : ℝ) → ∀ v : EuclideanSpace ℝ (Fin d),
        (1 - B * G / (L : ℝ)) ^ L * ‖v‖ ≤ ‖J v‖)

theorem gqa_preDyt_a09_witness :
    (let g := gqaGroup 8 2 (by norm_num) (by norm_num)
     kvCacheElems 8 8 1 = 128 ∧
     kvCacheElems 8 2 1 = 32 ∧
     kvCacheElems 8 8 1 = 4 * kvCacheElems 8 2 1 ∧
     (∀ c : Fin 2, (Finset.univ.filter fun h : Fin 8 => g h = c).card = 4) ∧
     (∀ (Q : Fin 8 → Fin 1 → ℝ) (K : Fin 2 → Fin 8 → Fin 1 → ℝ),
       (gqaLogits g Q K).rank ≤ 2) ∧
     (∃ (Q_mha : Fin 8 → Fin 1 → ℝ) (K_mha : Fin 8 → Fin 8 → Fin 1 → ℝ),
       (gqaLogits (id : Fin 8 → Fin 8) Q_mha K_mha).rank = 8) ∧
     (g 0 = 0 ∧ g 1 = 0 ∧
       let K0 : Fin 8 → ℝ := fun j => if j = 1 then 1 else 0
       softmaxVec (fun j => (0 : ℝ) * K0 j) 1 ≠ softmaxVec (fun j => (1 : ℝ) * K0 j) 1)) ∧
    (let α : ℕ → ℝ := fun _ => 1 / 2
     let γ : ℕ → Fin 2 → ℝ := fun _ i => match i with | 0 => 2 | 1 => 1
     let β : ℕ → Fin 2 → ℝ := fun _ _ => 0
     let F : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ z => z
     let J : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
       LinearMap.toContinuousLinearMap
         { toFun

```

### `A10` — A10 (`A03 × A06 × C01 × M01` | Deepens `A-3`, `A-4`, `A-5`): — `LoRA` Low-Rank Adapter Geometry, `rsLoRA` (`α/√r`) Rank-Stable Scaling & `DoRA` Magnitude-Direction Decoupling
*File*: `TheoryLab/NNSubRiemannian/A10LoRArsLoRAAndDoRA.lean` (336 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem lora_rank_tangent_and_init_asymmetry {m n r : ℕ} (s : ℝ)
    (W₀ G : Matrix (Fin m) (Fin n) ℝ)
    (B dB : Matrix (Fin m) (Fin r) ℝ) (A dA : Matrix (Fin r) (Fin n) ℝ) :
    (loraDelta s B A).rank ≤ min r (min m n) ∧
    (loraTangent s B dB A dA).rank ≤ 2 * r ∧
    (loraTangent s 0 dB A dA).rank ≤ r ∧
    (Gᵀ * loraTangent s B dB A dA).trace =
      ((s • (G * Aᵀ))ᵀ * dB).trace + ((s • (Bᵀ * G))ᵀ * dA).trace ∧
    W₀ + loraDelta s 0 A = W₀ ∧
    (s • ((0 : Matrix (Fin m) (Fin r) ℝ)ᵀ * G) = 0) ∧
    (s ≠ 0 → G * Aᵀ ≠ 0 → s • (G * Aᵀ) ≠ 0)

theorem rslora_vs_lora_scaling {m n r : ℕ} (s α σA σB : ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ)
    (hA : A * Aᵀ = (σA ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ))
    (hB : Bᵀ * B = (σB ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ)) :
    matFrobSq (loraDelta s B A) = s ^ 2 * (r : ℝ) * σA ^ 2 * σB ^ 2 ∧
    (1 ≤ r →
      matFrobSq (loraDelta (α / (r : ℝ)) B A) = α ^ 2 * σA ^ 2 * σB ^ 2 / (r : ℝ)) ∧
    (1 ≤ r →
      matFrobSq (loraDelta (α / Real.sqrt (r : ℝ)) B A) = α ^ 2 * σA ^ 2 * σB ^ 2) ∧
    Tendsto (fun k : ℕ => α ^ 2 * σA ^ 2 * σB ^ 2 / (k : ℝ)) atTop (𝓝 0)

theorem dora_decoupling_and_pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℝ) {v : E} (hv : v ≠ 0) :
    let D : ℝ × E →L[ℝ] E :=
      (ContinuousLinearMap.fst ℝ ℝ E).smulRight (radNorm 1 v) +
        m • ((radNormDeriv 1 v).comp (ContinuousLinearMap.snd ℝ ℝ E))
    (0 ≤ m → ‖doraVec (m, v)‖ = m) ∧
    HasFDerivAt doraVec D (m, v) ∧
    (∀ δv : E, inner ℝ (radNorm 1 v) (radNormDeriv 1 v δv) = 0) ∧
    (∀ (δm : ℝ) (δv : E), ‖D (δm, δv)‖ ^ 2 = δm ^ 2 + m ^ 2 * ‖radNormDeriv 1 v δv‖ ^ 2)

theorem lora_rslora_dora_a10_witness :
    (∀ (B dB : Matrix (Fin 8) (Fin 2) ℝ) (A dA : Matrix (Fin 2) (Fin 8) ℝ),
      (loraDelta 1 B A).rank ≤ 2 ∧ (loraTangent 1 B dB A dA).rank ≤ 4 ∧
      (1 : ℝ) • ((0 : Matrix (Fin 8) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 8) (Fin 8) ℝ)) = 0) ∧
    (∃ (G : Matrix (Fin 8) (Fin 8) ℝ) (A : Matrix (Fin 2) (Fin 8) ℝ),
      (1 : ℝ) • (G * Aᵀ) ≠ 0) ∧
    (∀ r ∈ ({1, 16, 100} : Finset ℕ),
      (∀ (B : Matrix (Fin r) (Fin r) ℝ) (A : Matrix (Fin r) (Fin r) ℝ),
        A * Aᵀ = 1 → Bᵀ * B = 1 →
        matFrobSq (loraDelta (1 / Real.sqrt (r : ℝ)) B A) = 1 ∧
        matFrobSq (loraDelta (1 / (r : ℝ)) B A) = 1 / (r : ℝ))) ∧
    (let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
     let δv : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, 3]
     let D : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
       (ContinuousLinearMap.fst ℝ ℝ _).smulRight (radNorm 1 v) +
         (2 : ℝ) • ((radNormDeriv 1 v).comp (ContinuousLinearMap.snd ℝ ℝ _))
     v ≠ 0 ∧ ‖doraVec (2, v)‖ = 2 ∧ ‖D (1, δv)‖ ^ 2 = 5)

```

### `A11` — A11 (`A01 × A04 × A07 × M11` | Deepens `A-1`, `A-4`, `A-5`): — Gemma-2 Logit Soft-Capping Geometry, `μP` `1/d_h` vs. `1/√d_h` Attention Scaling & `SiLU`/`SwiGLU` Smooth Bounds
*File*: `TheoryLab/NNSubRiemannian/A11SoftcapMuPAttnAndSwiGLU.lean` (344 lines | 6 theorems, 0 lemmas, 3 defs)

```lean
theorem softcap_bounds_deriv_and_lip {c : ℝ} (hc : 0 < c) :
    (∀ z : ℝ, |logitSoftcap c z| < c) ∧
    (∀ z : ℝ, HasDerivAt (logitSoftcap c) (logitSoftcapDeriv c z) z ∧
      logitSoftcapDeriv c z = 1 - (Real.tanh (z / c)) ^ 2 ∧
      0 < logitSoftcapDeriv c z ∧ logitSoftcapDeriv c z ≤ 1 ∧
      (logitSoftcapDeriv c z = 1 ↔ z = 0)) ∧
    (∀ x y : ℝ, |logitSoftcap c x - logitSoftcap c y| ≤ |x - y|)

theorem softcap_softmax_max_weight_cap {T : ℕ} (hT : 2 ≤ T) {c : ℝ} (hc : 0 < c)
    (z : Fin T → ℝ) (i : Fin T) :
    softmaxVec (fun k => logitSoftcap c (z k)) i ≤
      Real.exp (2 * c) / (Real.exp (2 * c) + ((T : ℝ) - 1)) ∧
    Real.exp (2 * c) / (Real.exp (2 * c) + ((T : ℝ) - 1)) < 1

theorem mup_attn_vs_std_scaling :
    (∀ (d : ℕ), 1 ≤ d → ∀ (α : ℝ) (q K : Fin d → ℝ),
      (∀ k : Fin d, q k * K k = α) →
      (d : ℝ)⁻¹ * ∑ k : Fin d, q k * K k = α ∧
      (Real.sqrt (d : ℝ))⁻¹ * ∑ k : Fin d, q k * K k = α * Real.sqrt (d : ℝ)) ∧
    (∀ α : ℝ, 0 < α → Tendsto (fun d : ℕ => α * Real.sqrt (d : ℝ)) atTop atTop) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (q K : Fin d → ℝ),
      (∑ k : Fin d, (q k * K k) ^ 2 = (d : ℝ)) →
      ((Real.sqrt (d : ℝ))⁻¹) ^ 2 * ∑ k : Fin d, (q k * K k) ^ 2 = 1 ∧
      ((d : ℝ)⁻¹) ^ 2 * ∑ k : Fin d, (q k * K k) ^ 2 = (d : ℝ)⁻¹) ∧
    Tendsto (fun d : ℕ => ((d : ℝ)⁻¹)) atTop (𝓝 0)

theorem hasDerivAt_silu_and_floor :
    (∀ x : ℝ, 0 < sigmoid x ∧ sigmoid x < 1) ∧
    (∀ x : ℝ, HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x) ∧
    (∀ x : ℝ, HasDerivAt silu (sigmoid x * (1 + x * (1 - sigmoid x))) x) ∧
    (∀ x : ℝ, -1 < silu x ∧ |silu x| ≤ |x|) ∧
    (silu 0 = 0 ∧ sigmoid 0 * (1 + 0 * (1 - sigmoid 0)) = 1 / 2)

theorem swiglu_gate_partial_bounds (u v : ℝ) :
    HasDerivAt (fun t => swiglu t v) ((sigmoid u * (1 + u * (1 - sigmoid u))) * v) u ∧
    HasDerivAt (fun s => swiglu u s) (silu u) v ∧
    (∀ U V : ℝ, |u| ≤ U → |v| ≤ V → |swiglu u v| ≤ U * V)

theorem softcap_mup_swiglu_a11_witness :
    (|logitSoftcap 1 100| < 1 ∧
      ∀ z : Fin 3 → ℝ, ∀ i : Fin 3,
        softmaxVec (fun k => logitSoftcap 1 (z k)) i ≤ Real.exp 2 / (Real.exp 2 + 2) ∧
        Real.exp 2 / (Real.exp 2 + 2) < 1) ∧
    ((let q : Fin 64 → ℝ := fun _ => 1
      let K : Fin 64 → ℝ := fun _ => 1
      (64 : ℝ)⁻¹ * ∑ k : Fin 64, q k * K k = 1 ∧
      (Real.sqrt (64 : ℝ))⁻¹ * ∑ k : Fin 64, q k * K k = 8) ∧
     ((Real.sqrt (64 : ℝ))⁻¹) ^ 2 * (64 : ℝ) = 1 ∧
     ((64 : ℝ)⁻¹) ^ 2 * (64 : ℝ) = 1 / 64) ∧
    (silu 0 = 0 ∧ sigmoid 0 * (1 + 0 * (1 - sigmoid 0)) = 1 / 2 ∧ -1 < silu (-2))

```

### `A12` — A12 (`A01 × A04 × A05 × A07 × A09 × M12` | Deepens `A-2`, `A-5`, `M-4`): — `ALiBi` Exponential Decay, Weight-Tied Embedding/LM-Head Gradient Coupling & `KV`-Cache Arithmetic Intens
*File*: `TheoryLab/NNSubRiemannian/A12ALiBiWeightTieAndKVAI.lean` (721 lines | 5 theorems, 0 lemmas, 10 defs)

```lean
theorem alibi_causal_decay_and_slope_hierarchy {T : ℕ}
    (S : Matrix (Fin T) (Fin T) ℝ) {m B : ℝ} (hm : 0 < m)
    (i : Fin T) (hB : ∀ k : Fin T, k ≤ i → |S i k| ≤ B) :
    (∀ j : Fin T, j ≤ i →
      0 < causalWeight (alibiLogits S m) i i ∧
      Real.exp (-2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) ≤
        causalWeight (alibiLogits S m) i j / causalWeight (alibiLogits S m) i i ∧
      causalWeight (alibiLogits S m) i j / causalWeight (alibiLogits S m) i i ≤
        Real.exp (2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) ∧
      causalWeight (alibiLogits S m) i j ≤
        Real.exp (2 * B - m * ((i.val : ℝ) - (j.val : ℝ)))) ∧
    (∀ j : Fin T, j ≤ i →
      causalWeight (alibiLogits (0 : Matrix (Fin T) (Fin T) ℝ) m) i j /
        causalWeight (alibiLogits (0 : Matrix (Fin T) (Fin T) ℝ) m) i i =
          Real.exp (-m * ((i.val : ℝ) - (j.val : ℝ)))) ∧
    (∀ W : ℕ,
      ∑ j ∈ Finset.univ.filter (fun j : Fin T => j ≤ i ∧ W ≤ i.val - j.val),
        causalWeight (alibiLogits S m) i j ≤
          Real.exp (2 * B - m * (W : ℝ)) / (1 - Real.exp (-m))) ∧
    (∀ (j : Fin T) (m₁ m₂ : ℝ), j < i → m₁ < m₂ →
      causalWeight (alibiLogits S m₂) i j / causalWeight (alibiLogits S m₂) i i <
        causalWeight (alibiLogits S m₁) i j / causalWeight (alibiLogits S m₁) i i) ∧
    (∀ (H : ℕ), 0 < H →
      alibiSlope H 0 = 1 ∧
      alibiSlope H H = 1 / 256 ∧
      ∀ h : ℕ,
        0 < alibiSlope H h ∧
        alibiSlope H (h + 1) / alibiSlope H h = (2 : ℝ) ^ (-(8 / (H : ℝ))) ∧
        alibiSlope H (h + 1) < alibiSlope H h)

theorem diagonal_chain_rule_hasGradientAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : E × E → ℝ) (W g_in g_out : E)
    (hL : HasFDerivAt L
      ((innerSL ℝ g_in).comp (ContinuousLinearMap.fst ℝ E E) +
        (innerSL ℝ g_out).comp (ContinuousLinearMap.snd ℝ E E)) (W, W)) :
    HasGradientAt (fun W' : E => L (W', W')) (g_in + g_out) W ∧
    gradient (fun W' : E => L (W', W')) W = g_in + g_out

theorem weight_tied_transformer_grad_and_savings {V d : ℕ} (hV : 0 < V)
    (y : EuclideanSpace ℝ (Fin V))
    (W : EuclideanSpace ℝ (Fin V × Fin d))
    (x_t : Fin V)
    (body : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hbody : HasFDerivAt body B (embedRowCLM x_t W)) :
    let h := body (embedRowCLM x_t W)
    let δ := softmaxEucl (lmHeadBilin W h) - y
    let b : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j => ∑ v : Fin V, W (v, j) * δ v)
    let a : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j => inner ℝ b (B (stdE j)))
    let g_in : EuclideanSpace ℝ (Fin V × Fin d) :=
      WithLp.toLp 2 (fun p => if p.1 = x_t then a p.2 else 0)
    let g_out : EuclideanSpace ℝ (Fin V × Fin d) :=
      WithLp.toLp 2 (fun p => δ p.1 * h p.2)
    let L_untied : EuclideanSpace ℝ (Fin V × Fin d) × EuclideanSpace ℝ (Fin V × Fin d) → ℝ :=
      fun pair => crossEntropy y (lmHeadBilin pair.2 (body (embedRowCLM x_t pair.1)))
    HasGradientAt (fun W' => L_untied (W', W')) (g_in + g_out) W ∧
    gradient (fun W' => L_untied (W', W')) W = g_in + g_out ∧
    (∀ j : Fin d, (g_in + g_out) (x_t, j) = a j + δ x_t * h j) ∧
    (∀ v : Fin V, v ≠ x_t → ∀ j : Fin d, (g_in + g_out) (v, j) = δ v * h j) ∧
    untiedEmbedParams V d = 2 * tiedEmbedParams V d ∧
    (0 < d → (untiedEmbedParams V d : ℝ) / (tiedEmbedParams V d : ℝ) = 2 ∧
      tiedEmbedParams V d < untiedEmbedParams V d)

theorem kv_cache_arithmetic_intensity {B H G T d_h b : ℕ}
    (hB : 0 < B) (hH : 0 < H) (hG : 0 < G) (hT : 0 < T) (hd : 0 < d_h) (hb : 0 < b) :
    let aiBase : ℝ := (2 / (b : ℝ)) * ((H : ℝ) / (G : ℝ))
    let aiMHA : ℝ := 2 / (b : ℝ)
    (∑ q : Fin T, 4 * B * H * (q.val + 1) * d_h = causalPrefillAttnFlops B H T d_h) ∧
    ((attnFlops B H 1 (T + 1) d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ) = aiBase) ∧
    ((attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ) =
      ((T : ℝ) / ((T : ℝ) + 1)) * aiBase) ∧
    ((attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ) < aiBase) ∧
    ((attnFlops B H T T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ) = (T : ℝ) * aiBase) ∧
    ((causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ) =
      (((T : ℝ) + 1) / 2) * aiBase) ∧
    (2 ≤ T → aiBase < (causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ)) ∧
    (((attnFlops B H 1 (T + 1) d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ)) /
      ((attnFlops B H 1 (T + 1) d_h : ℝ) / (kvDecodeBytes B T H d_h b : ℝ)) = (H : ℝ) / (G : ℝ)) ∧
    (((attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ)) /
      ((attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T H d_h b : ℝ)) = (H : ℝ) / (G : ℝ)) ∧
    (((attnFlops B H T T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ)) /
      ((attnFlops B H T T d_h : ℝ) / (kvCacheBytes B T H d_h b : ℝ)) = (H : ℝ) / (G : ℝ)) ∧
    (((causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ)) /
      ((causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T H d_h b : ℝ)) = (H : ℝ) / (G : ℝ)) ∧
    (aiBase / aiMHA = (H : ℝ) / (G : ℝ))

theorem alibi_weight_tie_kv_a12_witness :
    (causalWeight (alibiLogits (0 : Matrix (Fin 5) (Fin 5) ℝ) (1 / 2)) ⟨4, by norm_num⟩ ⟨0, by norm_num⟩ /
      causalWeight (alibiLogits (0 : Matrix (Fin 5) (Fin 5) ℝ) (1 / 2)) ⟨4, by norm_num⟩ ⟨4, by norm_num⟩ =
        Real.exp (-2)) ∧
    (alibiSlope 8 1 = 1 / 2 ∧ alibiSlope 8 8 = 1 / 256 ∧
      alibiSlope 8 2 / alibiSlope 8 1 = 1 / 2) ∧
    (let W : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
        WithLp.toLp 2 (fun p => if p.1 = p.2 then (1 : ℝ) else 0)
      let y : EuclideanSpace ℝ (Fin 2) := stdE ⟨1, by norm_num⟩
      let L_untied : EuclideanSpace ℝ (Fin 2 × Fin 2) × EuclideanSpace ℝ (Fin 2 × Fin 2) → ℝ :=
        fun pair => crossEntropy y (lmHeadBilin pair.2 (embedRowCLM ⟨0, by norm_num⟩ pair.1))
      gradient (fun W' => L_untied (W', W')) W (⟨0, by norm_num⟩, ⟨0, by norm_num⟩) =
        2 * Real.exp 1 / (Real.exp 1 + 1) ∧
      gradient (fun W' => L_untied (W', W')) W (⟨0, by norm_num⟩, ⟨1, by norm_num⟩) =
        -Real.exp 1 / (Real.exp 1 + 1) ∧
      gradient (fun W' => L_untied (W', W')) W (⟨1, by norm_num⟩, ⟨0, by norm_num⟩) =
        -Real.exp 1 / (Real.exp 1 + 1) ∧
      untiedEmbedParams 2 2 = 8 ∧ tiedEmbedParams 2 2 = 4 ∧
      (untiedEmbedParams 2 2 : ℝ) / (tiedEmbedParams 2 2 : ℝ) = 2) ∧
    ((attnFlops 1 32 1 1024 128 : ℝ) / (kvDecodeBytes 1 1023 8 128 2 : ℝ) = 4 ∧
      (attnFlops 1 32 1 1024 128 : ℝ) / (kvDecodeBytes 1 1023 32 128 2 : ℝ) = 1 ∧
      (causalPrefillAttnFlops 1 32 1023 128 : ℝ) / (kvCacheBytes 1 1023 8 128 2 : ℝ) = 2048)

```

### `A13` — A13 (`A03 × A05 × A09 × A12` | Deepens `A-2`, `A-3`, `A-5`): — DeepSeek `MLA` Absorption & KV Compression, `NTK`-Aware `RoPE` Scaling & Inverted Dropout Variance
*File*: `TheoryLab/NNSubRiemannian/A13MLARoPEYaRNAndDropout.lean` (280 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem mla_absorption_and_kv_compression {T d_m d_h d_c nKV : ℕ}
    (W_Q : Matrix (Fin d_h) (Fin d_m) ℝ)
    (W_UK : Matrix (Fin d_h) (Fin d_c) ℝ)
    (W_UV : Matrix (Fin d_h) (Fin d_c) ℝ)
    (q : Fin d_m → ℝ) (c : Fin d_c → ℝ)
    (w : Fin T → ℝ) (cs : Fin T → Fin d_c → ℝ) :
    (dotProduct (W_Q.mulVec q) (W_UK.mulVec c) = dotProduct ((W_UKᵀ * W_Q).mulVec q) c) ∧
    (∑ t : Fin T, w t • W_UV.mulVec (cs t) = W_UV.mulVec (∑ t : Fin T, w t • cs t)) ∧
    (0 < T → 0 < d_c →
      (kvCacheElems T nKV d_h : ℝ) / (mlaKvElems T d_c : ℝ) =
        (2 * (nKV : ℝ) * (d_h : ℝ)) / (d_c : ℝ) ∧
      (1 < (kvCacheElems T nKV d_h : ℝ) / (mlaKvElems T d_c : ℝ) ↔ d_c < 2 * nKV * d_h))

theorem ntk_aware_rope_scaling {d : ℕ} (hd : 4 ≤ d) {b s : ℝ} (hb : 1 < b) (hs : 1 < s) :
    let b' := ntkScaledBase b d s
    (∀ k : ℕ, ropeFreq b' d k = ropeFreq b d k * s ^ (-(2 * (k : ℝ) / ((d : ℝ) - 2)))) ∧
    (ropeFreq b' d 0 = 1 ∧ ropeFreq b d 0 = 1) ∧
    (∀ k : ℕ, 2 * k = d - 2 → ropeFreq b' d k = ropeFreq b d k / s) ∧
    (∀ k : ℕ, 0 < k → 2 * k < d - 2 →
      ropeFreq b d k / s < ropeFreq b' d k ∧ ropeFreq b' d k < ropeFreq b d k)

theorem inverted_dropout_and_stochastic_depth {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    dropoutMean p x = x ∧
    dropoutVar p x = ((1 - p) / p) * x ^ 2 ∧
    (x ≠ 0 → 0 < dropoutVar p x) ∧
    (∀ p₁ p₂ : ℝ, 0 < p₁ → p₁ < p₂ → p₂ < 1 → x ≠ 0 →
      dropoutVar p₂ x < dropoutVar p₁ x) ∧
    (∀ L : ℕ, 0 < p ^ L ∧ p ^ (L + 1) < p ^ L)

theorem mla_rope_dropout_a13_witness :
    (∀ T : ℕ, 0 < T →
      (kvCacheElems T 128 128 : ℝ) / (mlaKvElems T 512 : ℝ) = 64 ∧
      (kvCacheElems T 8 128 : ℝ) / (mlaKvElems T 512 : ℝ) = 4) ∧
    (ropeFreq (ntkScaledBase 10000 6 8) 6 0 = 1 ∧
      ropeFreq (ntkScaledBase 10000 6 8) 6 2 = ropeFreq 10000 6 2 / 8) ∧
    (dropoutMean (1 / 2) 2 = 2 ∧ dropoutVar (1 / 2) 2 = 4 ∧ dropoutVar (9 / 10) 2 = 4 / 9)

```

### `A14` — A14 (`A01 × A03 × A06 × A09 × A13` | Deepens `A-1`, `A-3`, `A-4`, `A-5`): — Sliding-Window Attention (`SWA`) KV Cap, `LayerNorm` Affine Invariance & `ReLU`/`LeakyReLU` Geometry
*File*: `TheoryLab/NNSubRiemannian/A14SWALayerNormAndReLU.lean` (284 lines | 4 theorems, 0 lemmas, 7 defs)

```lean
theorem swa_kv_cap_and_receptive_field (T W nKV d_h : ℕ) :
    (swaKvElems T W nKV d_h ≤ kvCacheElems W nKV d_h) ∧
    (W ≤ T → swaKvElems T W nKV d_h = kvCacheElems W nKV d_h) ∧
    (0 < W → W ≤ T → 0 < nKV → 0 < d_h →
      (kvCacheElems T nKV d_h : ℝ) / (swaKvElems T W nKV d_h : ℝ) = (T : ℝ) / (W : ℝ) ∧
      (W < T → 1 < (kvCacheElems T nKV d_h : ℝ) / (swaKvElems T W nKV d_h : ℝ))) ∧
    (∀ (rf : ℕ → ℕ), rf 0 = 0 → (∀ L, rf (L + 1) = rf L + W) → ∀ L, rf L = L * W)

theorem layernorm_affine_invariance {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    (∑ i : Fin d, layerNorm x i = 0) ∧
    (0 < lnVar x → (∑ i : Fin d, (layerNorm x i) ^ 2) / (d : ℝ) = 1) ∧
    (∀ c : ℝ, layerNorm (fun i => x i + c) = layerNorm x) ∧
    (∀ a : ℝ, 0 < a → layerNorm (fun i => a * x i) = layerNorm x)

theorem relu_and_leaky_relu_laws :
    (∀ x y : ℝ, |relu x - relu y| ≤ |x - y|) ∧
    (∀ c x : ℝ, 0 ≤ c → relu (c * x) = c * relu x) ∧
    (∀ x : ℝ, relu x - relu (-x) = x ∧ relu x + relu (-x) = |x|) ∧
    (∀ α : ℝ, 0 < α →
      StrictMono (leakyRelu α) ∧
      (∀ x : ℝ, leakyRelu α⁻¹ (leakyRelu α x) = x) ∧
      (∀ x : ℝ, leakyRelu α (leakyRelu α⁻¹ x) = x))

theorem swa_layernorm_relu_a14_witness :
    (∀ nKV d_h : ℕ, 0 < nKV → 0 < d_h →
      (kvCacheElems 32768 nKV d_h : ℝ) / (swaKvElems 32768 4096 nKV d_h : ℝ) = 8) ∧
    (let x : Fin 3 → ℝ := ![1, 3, 5];
      layerNorm x ⟨0, by norm_num⟩ = -Real.sqrt (3 / 2) ∧
      layerNorm x ⟨1, by norm_num⟩ = 0 ∧
      layerNorm x ⟨2, by norm_num⟩ = Real.sqrt (3 / 2) ∧
      layerNorm (fun i => 2 * x i + 10) = layerNorm x) ∧
    (leakyRelu (1 / 4) (-8) = -2 ∧ leakyRelu 4 (leakyRelu (1 / 4) (-8)) = -8)

```

### `A15` — A15 (`A02 × A03 × A06 × A07 × A11 × A14 × M12` | Deepens `A-3`, `A-4`, `A-5`): — Mixture-of-Depths FLOP Ratio, `GELU`/`SiLU` Odd-Part Symmetry & `RMSNorm` vs. `LayerNorm`
*File*: `TheoryLab/NNSubRiemannian/A15MoDGELURMSNorm.lean` (238 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem mod_sparse_flop_savings {C T d : ℕ} (L : ℕ) (hC : 0 < C) (hCT : C ≤ T) (hd : 0 < d) :
    ((modLayerFlops C d : ℝ) / (modLayerFlops T d : ℝ) = (C : ℝ) / (T : ℝ)) ∧
    (modLayerFlops C d < modLayerFlops T d ↔ C < T) ∧
    (L * modLayerFlops T d - L * modLayerFlops C d = (T - C) * L * d)

theorem sym_cdf_gate_odd_symmetry {Φ : ℝ → ℝ}
    (hsym : ∀ x : ℝ, Φ x + Φ (-x) = 1)
    (hrng : ∀ x : ℝ, 0 ≤ Φ x ∧ Φ x ≤ 1) :
    (∀ x : ℝ, symGate Φ x - symGate Φ (-x) = x) ∧
    (∀ x : ℝ, symGate Φ x + symGate Φ (-x) = x * (2 * Φ x - 1)) ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ symGate Φ x ∧ symGate Φ x ≤ x) ∧
    (∀ x : ℝ, x ≤ 0 → x ≤ symGate Φ x ∧ symGate Φ x ≤ 0) ∧
    (∀ x : ℝ, logisticSig x + logisticSig (-x) = 1 ∧
      0 ≤ logisticSig x ∧ logisticSig x ≤ 1 ∧
      symGate logisticSig x - symGate logisticSig (-x) = x)

theorem rmsnorm_vs_layernorm_separation {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    (∀ a : ℝ, 0 < a → rmsNorm (fun i => a * x i) = rmsNorm x) ∧
    (rmsSq x = lnVar x + lnMean x ^ 2) ∧
    (lnMean x = 0 → rmsNorm x = layerNorm x)

theorem mod_gelu_rmsnorm_a15_witness :
    ((modLayerFlops 1024 16 : ℝ) / (modLayerFlops 8192 16 : ℝ) = 1 / 8) ∧
    (symGate logisticSig 2 - symGate logisticSig (-2) = 2) ∧
    (let x0 : Fin 3 → ℝ := ![-2, 0, 2]
     let x : Fin 3 → ℝ := ![1, 3, 5]
     rmsNorm x0 = layerNorm x0 ∧
     layerNorm (fun i => x i + 2) = layerNorm x ∧
     rmsNorm (fun i => x i + 2) 0 ≠ rmsNorm x 0)

```

### `A16` — A16 (`A01 × A03 × A07 × A08 × A14 × D03` | Deepens `A-1`, `A-3`, `A-4`, `A-5`): — Normed-Space Attention Dobrushin Contraction, `Sigmoid-GLU` Gradient Highway & `AdaLN-Zero` (DiT) 
*File*: `TheoryLab/NNSubRiemannian/A16AttnDobrushinGLUAndAdaLN.lean` (399 lines | 5 theorems, 0 lemmas, 5 defs)

```lean
theorem attention_dobrushin_contraction {T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Fin T → Fin T → ℝ) (V : Fin T → E)
    (hP_nn : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i, ∑ j : Fin T, P i j = 1) :
    (∀ (i : Fin T) (R : ℝ), (∀ j, ‖V j‖ ≤ R) → ‖attnOut P V i‖ ≤ R) ∧
    (∀ (i : Fin T) (c : E), attnOut P (fun j => V j + c) i = attnOut P V i + c) ∧
    (∀ (i₁ i₂ : Fin T) (D : ℝ), (∀ j k, ‖V j - V k‖ ≤ D) →
      ‖attnOut P V i₁ - attnOut P V i₂‖ ≤ (1 - rowOverlap (P i₁) (P i₂)) * D)

theorem attention_doubly_stochastic_energy {T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Fin T → Fin T → ℝ) (V : Fin T → E)
    (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_row : ∀ i, ∑ j : Fin T, P i j = 1)
    (hP_col : ∀ j, ∑ i : Fin T, P i j = 1) :
    ∑ i : Fin T, ‖attnOut P V i‖ ^ 2 ≤ ∑ j : Fin T, ‖V j‖ ^ 2

theorem sigmoid_glu_highway_and_bilinear :
    (∀ u : ℝ, 0 < sgluSig u ∧ sgluSig u < 1) ∧
    (∀ u v : ℝ, |sigmoidGLU u v| ≤ |v| ∧ (v ≠ 0 → |sigmoidGLU u v| < |v|)) ∧
    (∀ {d : ℕ} (u v : Fin d → ℝ),
      ∑ i : Fin d, (sigmoidGLU (u i) (v i)) ^ 2 ≤ ∑ i : Fin d, (v i) ^ 2) ∧
    (∀ u v : ℝ, HasDerivAt (fun x => sigmoidGLU u x) (sgluSig u) v ∧ |sgluSig u| < 1) ∧
    (∀ u v : ℝ,
      HasDerivAt (fun x => sigmoidGLU x v) (sgluSig u * (1 - sgluSig u) * v) u ∧
      |sgluSig u * (1 - sgluSig u) * v| ≤ |v| / 4) ∧
    (∀ u₁ u₂ v₁ v₂ : ℝ, |u₁ * v₁ - u₂ * v₂| ≤ |u₁| * |v₁ - v₂| + |v₂| * |u₁ - u₂|)

theorem adaln_zero_identity_and_symmetry_breaking {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h hNorm β : E) (α γ : ℝ) :
    adaLNZero h hNorm 0 γ β = h ∧
    HasDerivAt (fun a : ℝ => adaLNZero h hNorm a γ β) ((1 + γ) • hNorm + β) α ∧
    HasDerivAt (fun g : ℝ => adaLNZero h hNorm α g β) (α • hNorm) γ ∧
    (α = 0 → α • hNorm = 0) ∧
    (α ≠ 0 → hNorm ≠ 0 → α • hNorm ≠ 0) ∧
    HasFDerivAt (fun b : E => adaLNZero h hNorm α γ b)
      (α • ContinuousLinearMap.id ℝ E) β ∧
    (α = 0 → (α • ContinuousLinearMap.id ℝ E) = 0)

theorem attn_glu_adaln_a16_witness :
    (let P : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
     let v0 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
     let v1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![4, 0]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![v0, v1]
     rowOverlap (P 0) (P 1) = 1 / 2 ∧
     ‖attnOut P V 0 - attnOut P V 1‖ = 2 ∧
     ∑ i : Fin 2, ‖attnOut P V i‖ ^ 2 = 10 ∧
     ∑ j : Fin 2, ‖V j‖ ^ 2 = 16 ∧
     ∑ i : Fin 2, ‖attnOut P V i‖ ^ 2 < ∑ j : Fin 2, ‖V j‖ ^ 2) ∧
    (sgluSig 0 = 1 / 2 ∧
     ∑ i : Fin 2, (sigmoidGLU (![0, 0] i) (![3, -4] i)) ^ 2 = 25 / 4 ∧
     ∑ i : Fin 2, (sigmoidGLU (![0, 0] i) (![3, -4] i)) ^ 2 <
       ∑ i : Fin 2, ((![3, -4] : Fin 2 → ℝ) i) ^ 2) ∧
    (let h : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 2]
     let hNorm : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]
     let β : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
     adaLNZero h hNorm 0 0 β = h ∧
     (1 / 2 : ℝ) • hNorm ≠ 0 ∧
     ((1 / 2 : ℝ) • hNorm) 0 = 1)

```

### `A17` — A17 (`A01 × A03 × A05 × A11 × A13 × A15 × A16` | Deepens `A-1`, `A-2`, `A-3`, `A-5` — **100th Lean File!**): — Normed-Space `Residual` Lipschitz Envelope, Hilbert `Cosine/QK-Norm` 
*File*: `TheoryLab/NNSubRiemannian/A17ResCosAttnAndConv1D.lean` (337 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem residual_chain_lipschitz_envelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α M : ℕ → ℝ) (F : ℕ → E → E)
    (hα : ∀ k, 0 ≤ α k) (hM : ∀ k, 0 ≤ M k)
    (hLip : ∀ k x y, ‖F k x - F k y‖ ≤ M k * ‖x - y‖) (x y : E) :
    (∀ L : ℕ, ‖resChain α F L x - resChain α F L y‖ ≤
      (∏ k ∈ Finset.range L, (1 + α k * M k)) * ‖x - y‖) ∧
    (∀ L : ℕ, ‖resChain α F L x - resChain α F L y‖ ≤
      Real.exp (∑ k ∈ Finset.range L, α k * M k) * ‖x - y‖) ∧
    (∀ (L : ℕ) (c Mmax : ℝ), 1 ≤ L → 0 ≤ c → 0 ≤ Mmax → (∀ k, M k ≤ Mmax) →
      ‖resChain (fun _ => c / (L : ℝ)) F L x - resChain (fun _ => c / (L : ℝ)) F L y‖ ≤
        Real.exp (c * Mmax) * ‖x - y‖)

theorem cosine_qknorm_attention_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 0 < γ) :
    (∀ (q k : E) (a b : ℝ), 0 < a → 0 < b →
      cosLogit γ (a • q) (b • k) = cosLogit γ q k) ∧
    (∀ (q k : E), q ≠ 0 → k ≠ 0 → |cosLogit γ q k| ≤ γ) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∀ (q : E) (keys : Fin K → E) (i : Fin K),
      q ≠ 0 → (∀ j, keys j ≠ 0) →
      1 / (1 + ((K : ℝ) - 1) * Real.exp (2 * γ)) ≤ cosAttnWeight γ q keys i ∧
      cosAttnWeight γ q keys i ≤ Real.exp (2 * γ) / (Real.exp (2 * γ) + ((K : ℝ) - 1)))

theorem depthwise_separable_conv_ratio {cIn cOut k : ℝ}
    (hIn : 0 < cIn) (hOut : 0 < cOut) (hk : 0 < k) :
    dsRatio cIn cOut k = 1 / cOut + 1 / k ∧
    (dsRatio cIn cOut k < 1 ↔ cOut + k < cOut * k) ∧
    ((2 ≤ cOut ∧ 3 ≤ k) ∨ (3 ≤ cOut ∧ 2 ≤ k) → dsRatio cIn cOut k < 1)

theorem res_cosattn_dws_a17_witness :
    (∏ _k ∈ Finset.range 10, (1 + (1 / 10 : ℝ) * 2) ≤ Real.exp 2 ∧
     Real.exp 2 < (1 + (2 : ℝ)) ^ 10) ∧
    (let q : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 4]
     let k₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 8]
     cosLogit 1 q k₀ = 1 ∧
     cosLogit 1 ((5 : ℝ) • q) ((7 : ℝ) • k₀) = 1 ∧
     ∀ keys : Fin 4 → EuclideanSpace ℝ (Fin 2), (∀ j, keys j ≠ 0) →
       cosAttnWeight 1 q keys 0 ≤ Real.exp 2 / (Real.exp 2 + 3)) ∧
    (dsRatio 16 64 4 = 17 / 64 ∧ dsRatio 16 64 4 < 1)

```

### `A18` — A18 (`A03 × A09 × A13 × A14 × A15 × A16 × M16` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5`): — Hilbert Unit-Sphere `1`-Lipschitz Normalization, `Softplus` Uniform `ReLU` Sandwich &
*File*: `TheoryLab/NNSubRiemannian/A18SphereSoftplusGQA.lean` (264 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem hilbert_unit_sphere_lip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖unitProj x‖ = 1 ∧
    ‖unitProj y‖ = 1 ∧
    ‖x - y‖ ^ 2 - ‖unitProj x - unitProj y‖ ^ 2 =
      (‖x‖ - ‖y‖) ^ 2 + 2 * (‖x‖ * ‖y‖ - 1) * (1 - inner ℝ (unitProj x) (unitProj y)) ∧
    ‖unitProj x - unitProj y‖ ≤ ‖x - y‖

theorem softplus_relu_sandwich_and_deriv :
    (∀ x : ℝ, max x 0 < softplus x ∧ softplus x ≤ max x 0 + Real.log 2) ∧
    (∀ x : ℝ, softplus x - softplus (-x) = x) ∧
    (∀ x : ℝ, HasDerivAt softplus (sgluSig x) x) ∧
    StrictMono softplus ∧
    (∀ x y : ℝ, |softplus x - softplus y| ≤ |x - y|)

theorem gqa_int4_kv_compression :
    (∀ H_kv H_q : ℝ, 1 < H_kv → H_kv < H_q → 1 / H_q < H_kv / H_q ∧ H_kv / H_q < 1) ∧
    (∀ (H_q H_kv b₀ b_q b_s : ℝ) (G : ℕ),
      0 < H_q → 0 < H_kv → 0 < b₀ → 0 < kvEffBits b_q b_s G →
      (H_q / H_kv) * kvCompRatio b₀ b_q b_s G = (H_q * b₀) / (H_kv * kvEffBits b_q b_s G))

theorem sphere_softplus_gqa_a18_witness :
    (let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 4]
     let y : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 2]
     ‖unitProj x - unitProj y‖ ^ 2 = 2 / 5 ∧
     ‖x - y‖ ^ 2 = 13 ∧
     ‖unitProj x - unitProj y‖ ≤ ‖x - y‖) ∧
    (softplus 0 = Real.log 2 ∧ softplus 2 - softplus (-2) = 2) ∧
    ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128 = 1024 / 33 ∧
     (31 : ℝ) < (64 / 8 : ℝ) * kvCompRatio 16 4 16 128)

```

### `A19` — A19 (`A03 × A05 × A10 × A15 × A17 × A18 × O19` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5`): — `LayerNorm` Mean-Centering Orthogonal Projection, `LoRA` `BA` Submultiplicative Norm 
*File*: `TheoryLab/NNSubRiemannian/A19MeanCenterLoRAAndSoftplusRes.lean` (379 lines | 4 theorems, 0 lemmas, 3 defs)

```lean
theorem layernorm_center_proj {d : ℕ} (hd : 1 ≤ d) :
    (∀ x : EuclideanSpace ℝ (Fin d), vecMean (centerVec x) = 0) ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)) (c : ℝ), centerVec (x + c • onesVec d) = centerVec x) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), centerVec (centerVec x) = centerVec x) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), inner ℝ (centerVec x) (onesVec d) = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ^ 2 = ‖centerVec x‖ ^ 2 + (d : ℝ) * (vecMean x) ^ 2) ∧
    (∀ x y : EuclideanSpace ℝ (Fin d), ‖centerVec x - centerVec y‖ ≤ ‖x - y‖)

theorem lora_ba_frobenius_submult {m r n : ℕ}
    (B : Fin m → Fin r → ℝ) (A : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin m, ∑ j : Fin n, (∑ k : Fin r, B i k * A k j) ^ 2 ≤
      (∑ i : Fin m, ∑ k : Fin r, B i k ^ 2) * (∑ k : Fin r, ∑ j : Fin n, A k j ^ 2)) ∧
    (∑ i : Fin m, (∑ k : Fin r, B i k * (∑ j : Fin n, A k j * x j)) ^ 2 ≤
      (∑ i : Fin m, ∑ k : Fin r, B i k ^ 2) *
        (∑ k : Fin r, ∑ j : Fin n, A k j ^ 2) *
        (∑ j : Fin n, x j ^ 2))

theorem softplus_reschain_envelope :
    (∀ (α : ℝ) (L : ℕ) (x y : ℝ),
      |resChain (fun _ => α) (fun _ => softplus) L x -
        resChain (fun _ => α) (fun _ => softplus) L y| ≤
        (1 + |α|) ^ L * |x - y|) ∧
    (∀ (α : ℝ) (L : ℕ) (x y : ℝ),
      |resChain (fun _ => α) (fun _ => softplus) L x -
        resChain (fun _ => α) (fun _ => softplus) L y| ≤
        Real.exp ((L : ℝ) * |α|) * |x - y|) ∧
    (∀ (c : ℝ) (L : ℕ) (x y : ℝ), 1 ≤ L →
      |resChain (fun _ => c / (L : ℝ)) (fun _ => softplus) L x -
        resChain (fun _ => c / (L : ℝ)) (fun _ => softplus) L y| ≤
        Real.exp |c| * |x - y|)

theorem center_lora_softplus_a19_witness :
    (let x : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 4, 7]
     vecMean x = 4 ∧
     inner ℝ (centerVec x) (onesVec 3) = 0 ∧
     ‖x‖ ^ 2 = 66 ∧
     ‖centerVec x‖ ^ 2 = 18 ∧
     ‖x‖ ^ 2 = ‖centerVec x‖ ^ 2 + 48) ∧
    (let B : Fin 2 → Fin 1 → ℝ := ![![3], ![4]]
     let A : Fin 1 → Fin 2 → ℝ := ![![1, 2]]
     let x₁ : Fin 2 → ℝ := ![1, 1]
     let x₂ : Fin 2 → ℝ := ![1, 2]
     (∑ i : Fin 2, (∑ k : Fin 1, B i k * (∑ j : Fin 2, A k j * x₁ j)) ^ 2 = 225) ∧
     (∑ i : Fin 2, (∑ k : Fin 1, B i k * (∑ j : Fin 2, A k j * x₁ j)) ^ 2 ≤ 250) ∧
     (∑ i : Fin 2, (∑ k : Fin 1, B i k * (∑ j : Fin 2, A k j * x₂ j)) ^ 2 =
       (∑ i : Fin 2, ∑ k : Fin 1, B i k ^ 2) *
         (∑ k : Fin 1, ∑ j : Fin 2, A k j ^ 2) *
         (∑ j : Fin 2, x₂ j ^ 2))) ∧
    (∀ x y : ℝ,
      |resChain (fun _ => (1 / 4 : ℝ)) (fun _ => softplus) 4 x -
        resChain (fun _ => (1 / 4 : ℝ)) (fun _ => softplus) 4 y| ≤ (625 / 256 : ℝ) * |x - y| ∧
      |resChain (fun _ => (-1 / 4 : ℝ)) (fun _ => softplus) 4 x -
        resChain (fun _ => (-1 / 4 : ℝ)) (fun _ => softplus) 4 y| ≤ (625 / 256 : ℝ) * |x - y|)

```

### `A20` — A20 (`A01 × A03 × A05 × A10 × A15 × A17 × A18 × A19` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **20th `A` Milestone**): — `F`-Pair `RoPE` Orthogonal Group Isometry, `MHA` Outpu
*File*: `TheoryLab/NNSubRiemannian/A20RoPEMHAAndVecSoftplus.lean` (318 lines | 4 theorems, 0 lemmas, 5 defs)

```lean
theorem rope_nd_isometry_and_relpos {F : ℕ} (ω : Fin F → ℝ) :
    (∀ (p : ℝ) (v : Fin F → ℝ × ℝ), ropeSqNorm (ropeApply ω p v) = ropeSqNorm v) ∧
    (∀ v : Fin F → ℝ × ℝ, ropeApply ω 0 v = v) ∧
    (∀ (p₁ p₂ : ℝ) (v : Fin F → ℝ × ℝ),
      ropeApply ω p₁ (ropeApply ω p₂ v) = ropeApply ω (p₁ + p₂) v) ∧
    (∀ (p : ℝ) (v : Fin F → ℝ × ℝ), ropeApply ω (-p) (ropeApply ω p v) = v) ∧
    (∀ (p₁ p₂ : ℝ) (q k : Fin F → ℝ × ℝ),
      ropeInner (ropeApply ω p₁ q) (ropeApply ω p₂ k) = ropeInner (ropeApply ω (p₁ - p₂) q) k)

theorem mha_concat_and_center_bound {d H dh : ℕ} (hd : 1 ≤ d)
    (W_O : Fin d → Fin H → Fin dh → ℝ) (z : Fin H → Fin dh → ℝ) :
    ‖centerVec (concatProj W_O z)‖ ^ 2 ≤ ‖concatProj W_O z‖ ^ 2 ∧
    ‖concatProj W_O z‖ ^ 2 ≤
      (∑ i : Fin d, ∑ h : Fin H, ∑ j : Fin dh, W_O i h j ^ 2) *
        (∑ h : Fin H, ∑ j : Fin dh, z h j ^ 2)

theorem coord_softplus_reschain_hilbert {d : ℕ} :
    (∀ x y : EuclideanSpace ℝ (Fin d), ‖vecSoftplus x - vecSoftplus y‖ ≤ ‖x - y‖) ∧
    (∀ (α : ℝ) (L : ℕ) (x y : EuclideanSpace ℝ (Fin d)),
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L x -
        resChain (fun _ => α) (fun _ => vecSoftplus) L y‖ ≤
        (1 + |α|) ^ L * ‖x - y‖) ∧
    (∀ (α : ℝ) (L : ℕ) (x y : EuclideanSpace ℝ (Fin d)),
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L x -
        resChain (fun _ => α) (fun _ => vecSoftplus) L y‖ ≤
        Real.exp ((L : ℝ) * |α|) * ‖x - y‖) ∧
    (∀ (c : ℝ) (L : ℕ) (x y : EuclideanSpace ℝ (Fin d)), 1 ≤ L →
      ‖resChain (fun _ => c / (L : ℝ)) (fun _ => vecSoftplus) L x -
        resChain (fun _ => c / (L : ℝ)) (fun _ => vecSoftplus) L y‖ ≤
        Real.exp |c| * ‖x - y‖)

theorem rope_mha_vsp_a20_witness :
    (let ω : Fin 2 → ℝ := ![1, 2]
     let q : Fin 2 → ℝ × ℝ := ![(1, 2), (3, 4)]
     let k : Fin 2 → ℝ × ℝ := ![(2, -1), (0, 5)]
     ropeSqNorm (ropeApply ω 3 q) = 30 ∧
     ropeInner (ropeApply ω 3 q) (ropeApply ω 1 k) = ropeInner (ropeApply ω 2 q) k) ∧
    (let W_O : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i h j =>
       if i = h then (if j = 0 then 1 else 0) else 0
     let z : Fin 2 → Fin 2 → ℝ := fun h j => if j = 0 then (if h = 0 then 2 else 4) else 0
     ‖centerVec (concatProj W_O z)‖ ^ 2 = 2 ∧
     ‖concatProj W_O z‖ ^ 2 = 20 ∧
     ‖centerVec (concatProj W_O z)‖ ^ 2 ≤
       (∑ i : Fin 2, ∑ h : Fin 2, ∑ j : Fin 2, W_O i h j ^ 2) *
         (∑ h : Fin 2, ∑ j : Fin 2, z h j ^ 2)) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 3),
      ‖resChain (fun _ => (-1 / 2 : ℝ)) (fun _ => vecSoftplus) 3 x -
        resChain (fun _ => (-1 / 2 : ℝ)) (fun _ => vecSoftplus) 3 y‖ ≤
        (27 / 8 : ℝ) * ‖x - y‖)

```

### `A21` — A21 (`A03 × A05 × A09 × A10 × A15 × A17 × A18 × A19 × A20 × O21` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5`): — `LoRA` Multi-Adapter Convex Merging (Pythagorean Diversity Gain), `
*File*: `TheoryLab/NNSubRiemannian/A21LoRASoupRoPEQKAndBlock.lean` (311 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem lora_soup_pythagorean_and_bound {M m r n : ℕ}
    (w : Fin M → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hsw : ∑ s : Fin M, w s = 1)
    (B : Fin M → Fin m → Fin r → ℝ) (A : Fin M → Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ s : Fin M, w s * ∑ i : Fin m, loraAct (B s) (A s) x i ^ 2 =
      (∑ i : Fin m, loraSoupAct w B A x i ^ 2) +
        ∑ s : Fin M, w s * ∑ i : Fin m,
          (loraAct (B s) (A s) x i - loraSoupAct w B A x i) ^ 2) ∧
    (∑ i : Fin m, loraSoupAct w B A x i ^ 2 ≤
      ∑ s : Fin M, w s * ∑ i : Fin m, loraAct (B s) (A s) x i ^ 2) ∧
    (∑ i : Fin m, loraSoupAct w B A x i ^ 2 ≤
      (∑ s : Fin M, w s *
          (∑ i : Fin m, ∑ k : Fin r, B s i k ^ 2) *
          (∑ k : Fin r, ∑ j : Fin n, A s k j ^ 2)) *
        (∑ j : Fin n, x j ^ 2))

theorem rope_qknorm_logit_invariance_and_cap {F : ℕ} (ω : Fin F → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p₁ p₂ : ℝ) (q k : Fin F → ℝ × ℝ)
    (hq : 0 < ropeSqNorm q) (hk : 0 < ropeSqNorm k) :
    (∀ a b : ℝ, 0 < a → 0 < b →
      ropeCosLogit γ ω p₁ p₂ (ropeScale a q) (ropeScale b k) =
        ropeCosLogit γ ω (p₁ - p₂) 0 q k) ∧
    |ropeCosLogit γ ω p₁ p₂ q k| ≤ γ

theorem unitproj_vecsoftplus_block_envelope {d : ℕ} (α : ℝ) (L : ℕ)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj x) -
      resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj y)‖ ≤
      (1 + |α|) ^ L * ‖x - y‖ ∧
    ‖resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj x) -
      resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj y)‖ ≤
      Real.exp ((L : ℝ) * |α|) * ‖x - y‖

theorem soup_ropeattn_block_a21_witness :
    (let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let B : Fin 2 → Fin 2 → Fin 1 → ℝ := fun s i _ => if s = i then 1 else 0
     let A : Fin 2 → Fin 1 → Fin 2 → ℝ := fun s _ j => if s = j then 2 else 0
     let x : Fin 2 → ℝ := ![1, 1]
     ∑ s : Fin 2, w s * ∑ i : Fin 2, loraAct (B s) (A s) x i ^ 2 = 4 ∧
     ∑ i : Fin 2, loraSoupAct w B A x i ^ 2 = 2 ∧
     ∑ s : Fin 2, w s * ∑ i : Fin 2, (loraAct (B s) (A s) x i - loraSoupAct w B A x i) ^ 2 = 2) ∧
    (let ω : Fin 2 → ℝ := ![1, 2]
     let q : Fin 2 → ℝ × ℝ := ![(1, 2), (3, 4)]
     let k : Fin 2 → ℝ × ℝ := ![(2, -1), (0, 5)]
     ropeCosLogit 1 ω 3 1 (ropeScale 5 q) (ropeScale 7 k) = ropeCosLogit 1 ω 2 0 q k ∧
     |ropeCosLogit 1 ω 3 1 q k| ≤ 1) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ → 1 ≤ ‖y‖ →
      ‖resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj x) -
        resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj y)‖ ≤
        (9 / 4 : ℝ) * ‖x - y‖)

```

### `A22` — A22 (`A01 × A04 × A06 × A17 × A18 × A19 × A20 × A21 × M22` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **120th Lean File Milestone!**): — `LogSumExp` Shift-Equivariance & `ℓ_∞` `
*File*: `TheoryLab/NNSubRiemannian/A22LSEShiftTropicalAndBlock.lean` (216 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem lse_shift_and_smax_invariance {K : ℕ} (hK : 1 ≤ K) :
    (∀ (z : Fin K → ℝ) (c : ℝ), lseVec (fun i => z i + c) = lseVec z + c) ∧
    (∀ (z : Fin K → ℝ) (c : ℝ), smaxVec (fun i => z i + c) = smaxVec z) ∧
    (∀ (z w : Fin K → ℝ) (M : ℝ), (∀ i, |z i - w i| ≤ M) → |lseVec z - lseVec w| ≤ M)

theorem lse_max_sandwich {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℝ) (zMax : ℝ)
    (hle : ∀ i : Fin K, z i ≤ zMax) (heq : ∃ i₀ : Fin K, z i₀ = zMax) :
    (zMax ≤ lseVec z ∧ lseVec z ≤ zMax + Real.log K) ∧
    (∀ β : ℝ, 0 < β →
      zMax ≤ lseVec (fun i => β * z i) / β ∧
      lseVec (fun i => β * z i) / β ≤ zMax + Real.log K / β)

theorem layernorm_unitproj_softplus_block {d : ℕ} (hd : 1 ≤ d) (α : ℝ) (L : ℕ) :
    (∀ (x : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec (x + c • onesVec d))) =
        resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec x))) ∧
    (∀ x y : EuclideanSpace ℝ (Fin d), 1 ≤ ‖centerVec x‖ → 1 ≤ ‖centerVec y‖ →
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec x)) -
        resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec y))‖ ≤
        (1 + |α|) ^ L * ‖x - y‖ ∧
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec x)) -
        resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec y))‖ ≤
        Real.exp ((L : ℝ) * |α|) * ‖x - y‖)

theorem lse_tropical_block_a22_witness :
    (let z : Fin 4 → ℝ := ![1, 2, 3, 5]
     (5 ≤ lseVec z ∧ lseVec z ≤ 5 + Real.log 4) ∧
     (5 ≤ lseVec (fun i => 10 * z i) / 10 ∧
       lseVec (fun i => 10 * z i) / 10 ≤ 5 + Real.log 4 / 10) ∧
     lseVec (fun i => z i + 10) = lseVec z + 10 ∧
     smaxVec (fun i => z i + 10) = smaxVec z) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖centerVec x‖ → 1 ≤ ‖centerVec y‖ →
      ‖resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj (centerVec x)) -
        resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj (centerVec y))‖ ≤
        (9 / 4 : ℝ) * ‖x - y‖)

```

### `A23` — A23 (`A01 × A04 × A15 × A18 × A19 × A21 × A22 × M22 × M23` | Deepens `A-1`, `A-3`, `A-4`, `A-5` — opens Round 15): — Exact `Softmax` Jacobian (`diag(p) - p pᵀ`), `Popoviciu` Varian
*File*: `TheoryLab/NNSubRiemannian/A23SoftmaxJacobianSparsemaxAndRMS.lean` (646 lines | 4 theorems, 0 lemmas, 3 defs)

```lean
theorem softmax_jacobian_popoviciu_bound {K : ℕ} (hK : 1 ≤ K) (z v : Fin K → ℝ)
    (vMin vMax : ℝ) (hv : ∀ i : Fin K, vMin ≤ v i ∧ v i ≤ vMax) :
    let p := smaxVec z
    (∀ i : Fin K,
      HasDerivAt (fun t : ℝ => smaxVec (fun j => z j + t * v j) i) (smaxJacApp p v i) 0) ∧
    (∑ i : Fin K, v i * smaxJacApp p v i = discVar p v ∧ 0 ≤ discVar p v) ∧
    (discVar p v ≤ (1 / 4) * (vMax - vMin) ^ 2) ∧
    (discVar p v ≤ (1 / 2) * ∑ i : Fin K, (v i) ^ 2) ∧
    (∑ i : Fin K, (smaxJacApp p v i) ^ 2 ≤ (1 / 4) * ∑ i : Fin K, (v i) ^ 2 ∧
      Real.sqrt (∑ i : Fin K, (smaxJacApp p v i) ^ 2) ≤
        (1 / 2) * Real.sqrt (∑ i : Fin K, (v i) ^ 2))

theorem sparsemax_kkt_uniqueness_and_nonexp {K : ℕ} :
    (∀ z p q : Fin K → ℝ, IsSparsemaxKKT z p → (∀ i, 0 ≤ q i) → ∑ i : Fin K, q i = 1 →
      0 ≤ ∑ i : Fin K, (q i - p i) * (p i - z i) ∧
      (∑ i : Fin K, (p i - z i) ^ 2 + ∑ i : Fin K, (q i - p i) ^ 2 ≤
        ∑ i : Fin K, (q i - z i) ^ 2) ∧
      (∑ i : Fin K, (q i - z i) ^ 2 ≤ ∑ i : Fin K, (p i - z i) ^ 2 → q = p)) ∧
    (∀ z p : Fin K → ℝ, ∀ c : ℝ, IsSparsemaxKKT z p → IsSparsemaxKKT (fun i => z i + c) p) ∧
    (∀ z z' p p' : Fin K → ℝ, IsSparsemaxKKT z p → IsSparsemaxKKT z' p' →
      ∑ i : Fin K, (p i - p' i) ^ 2 ≤ ∑ i : Fin K, (p i - p' i) * (z i - z' i) ∧
      ∑ i : Fin K, (p i - p' i) ^ 2 ≤ ∑ i : Fin K, (z i - z' i) ^ 2 ∧
      Real.sqrt (∑ i : Fin K, (p i - p' i) ^ 2) ≤ Real.sqrt (∑ i : Fin K, (z i - z' i) ^ 2))

theorem unitproj_tangent_jacobian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) (v : E) :
    let u := unitProj x
    let Jv := ‖x‖⁻¹ • (v - inner ℝ u v • u)
    HasDerivAt (fun t : ℝ => unitProj (x + t • v)) Jv 0 ∧
    ‖x‖⁻¹ • (x - inner ℝ u x • u) = 0 ∧
    inner ℝ u Jv = 0 ∧
    ‖Jv‖ ^ 2 = (‖x‖⁻¹) ^ 2 * (‖v‖ ^ 2 - (inner ℝ u v) ^ 2) ∧
    ‖Jv‖ ≤ ‖v‖ / ‖x‖

theorem softmax_sparsemax_unitproj_a23_witness :
    (let p := smaxVec (![0, 0] : Fin 2 → ℝ)
     let v : Fin 2 → ℝ := ![1, -1]
     smaxJacApp p v 0 = 1 / 2 ∧ smaxJacApp p v 1 = -(1 / 2) ∧
     discVar p v = 1 ∧
     Real.sqrt (∑ i : Fin 2, (smaxJacApp p v i) ^ 2) =
       (1 / 2) * Real.sqrt (∑ i : Fin 2, (v i) ^ 2)) ∧
    (let z : Fin 3 → ℝ := ![2, 3 / 2, 0]
     let p : Fin 3 → ℝ := ![3 / 4, 1 / 4, 0]
     let u : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
     IsSparsemaxKKT z p ∧ p 2 = 0 ∧
     ∑ i : Fin 3, (p i - z i) ^ 2 < ∑ i : Fin 3, (u i - z i) ^ 2) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     let v : EuclideanSpace ℝ (Fin 2) := e ![-4, 3]
     let u := unitProj x
     let Jv := ‖x‖⁻¹ • (v - inner ℝ u v • u)
     ‖x‖⁻¹ • (x - inner ℝ u x • u) = 0 ∧
     Jv 0 = -(4 / 5) ∧ Jv 1 = 3 / 5 ∧ ‖Jv‖ = 1)

```

### `A24` — A24 (`A01 × A03 × A05 × A16 × A18 × A22 × A23 × D23 × M24` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 16): — `Attention` Output Convex-Hull & `TV` Sensitivity, `RMSN
*File*: `TheoryLab/NNSubRiemannian/A24AttnConvexHullRMSAndCausal.lean` (373 lines | 4 theorems, 0 lemmas, 4 defs)

```lean
theorem attn_convex_hull_value_and_tv_sensitivity {T d : ℕ} (hT : 1 ≤ T)
    (z w : Fin T → ℝ) (V V' : Fin T → EuclideanSpace ℝ (Fin d)) (B B' : ℝ)
    (hV : ∀ j, ‖V j‖ ≤ B) (hVV' : ∀ j, ‖V j - V' j‖ ≤ B') :
    ‖smaxAttnOut z V‖ ≤ B ∧
    ‖smaxAttnOut z V - smaxAttnOut z V'‖ ≤ B' ∧
    ‖smaxAttnOut z V - smaxAttnOut w V‖ ≤ 2 * B * tvDist (smaxVec z) (smaxVec w) ∧
    (∀ c : ℝ, smaxAttnOut (fun j => z j + c) V = smaxAttnOut z V)

theorem rmsnorm_eps_contraction_and_leakage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) :
    (∀ x : E, ‖rmsNormEpsVec ε x‖ < 1) ∧
    (∀ x : E, HasDerivAt (fun t : ℝ => rmsNormEpsVec ε ((1 + t) • x))
      ((ε / (‖x‖ ^ 2 + ε)) • rmsNormEpsVec ε x) 0) ∧
    (∀ x : E, x ≠ 0 →
      Tendsto (fun e : ℝ => ‖rmsNormEpsVec e x‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))

theorem causal_softmax_isolation_and_shift {T d : ℕ} (z : Fin T → ℝ)
    (V : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    (∀ j : Fin T, i < j → causalSmax z i j = 0) ∧
    ((∀ j : Fin T, 0 ≤ causalSmax z i j) ∧ ∑ j : Fin T, causalSmax z i j = 1) ∧
    (∀ c : ℝ, causalSmax (fun j => z j + c) i = causalSmax z i) ∧
    (∀ (z' : Fin T → ℝ) (V' : Fin T → EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin T, j ≤ i → z' j = z j) → (∀ j : Fin T, j ≤ i → V' j = V j) →
      causalSmax z' i = causalSmax z i ∧ causalAttnOut z' V' i = causalAttnOut z V i) ∧
    (∀ B : ℝ, (∀ j : Fin T, j ≤ i → ‖V j‖ ≤ B) → ‖causalAttnOut z V i‖ ≤ B)

theorem attn_rmsnorm_causal_a24_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let V : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![0, 5], e ![-4, 3]]
     ‖smaxAttnOut (![0, 1, 2] : Fin 3 → ℝ) V‖ ≤ 5 ∧
     ‖smaxAttnOut (![0, 1, 2] : Fin 3 → ℝ) V - smaxAttnOut (![2, 1, 0] : Fin 3 → ℝ) V‖ ≤
       10 * tvDist (smaxVec (![0, 1, 2] : Fin 3 → ℝ)) (smaxVec (![2, 1, 0] : Fin 3 → ℝ))) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     ‖rmsNormEpsVec (1 / 4) x‖ < 1 ∧
     HasDerivAt (fun t : ℝ => rmsNormEpsVec (1 / 4) ((1 + t) • x))
       ((1 / 101 : ℝ) • rmsNormEpsVec (1 / 4) x) 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : Fin 4 → ℝ := ![1, 2, 0, 0]
     let z' : Fin 4 → ℝ := ![1, 2, 0, 1000]
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![2, 2], e ![0, 0]]
     let V' : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![2, 2], e ![999, 999]]
     causalSmax z 1 3 = 0 ∧ causalAttnOut z' V' 1 = causalAttnOut z V 1)

```

### `A25` — A25 (`A01 × A03 × A05 × A16 × A23 × A24 × O25 × D24 × M25` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 17): — `Multi-Head` Concatenated Attention `√H` Convex-Hull & `
*File*: `TheoryLab/NNSubRiemannian/A25MultiHeadPreNormAndRoPECausal.lean` (501 lines | 7 theorems, 0 lemmas, 5 defs)

```lean
theorem mha_convex_hull_value_and_tv_sensitivity {H T d_v d_o : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T)
    (z w : Fin H → Fin T → ℝ)
    (V V' : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o)))
    (L : Fin H → ℝ) (B B' : ℝ)
    (hL_nn : ∀ h, 0 ≤ L h)
    (hWO : ∀ h u, ‖W_O h u‖ ≤ L h * ‖u‖)
    (hV : ∀ h j, ‖V h j‖ ≤ B)
    (hVV' : ∀ h j, ‖V h j - V' h j‖ ≤ B') :
    ‖mhaOut z V W_O‖ ≤ (∑ h : Fin H, L h) * B ∧
    ‖mhaOut z V W_O - mhaOut z V' W_O‖ ≤ (∑ h : Fin H, L h) * B' ∧
    ‖mhaOut z V W_O - mhaOut w V W_O‖ ≤
      2 * B * ∑ h : Fin H, L h * tvDist (smaxVec (z h)) (smaxVec (w h)) ∧
    (∀ c : Fin H → ℝ, mhaOut (fun h j => z h j + c h) V W_O = mhaOut z V W_O)

theorem mha_concat_sqrt_hull {H T d_v d_o : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T)
    (z : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o))
    {L_tot B : ℝ} (hL : 0 ≤ L_tot)
    (hWO : ∀ u, ‖W_O_cat u‖ ≤ L_tot * ‖u‖)
    (hV : ∀ h j, ‖V h j‖ ≤ B) :
    ‖concatHeads z V‖ ≤ Real.sqrt (H : ℝ) * B ∧
    ‖W_O_cat (concatHeads z V)‖ ≤ L_tot * Real.sqrt (H : ℝ) * B

theorem prenorm_causal_stack_growth_and_isolation {T d : ℕ} {ε α : ℝ} (hε : 0 < ε)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (B : ℕ → ℝ)
    (hV_bound : ∀ ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ B ℓ)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z ℓ u' i j = z ℓ u i j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V ℓ u' j = V ℓ u j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let h := prenormCausalStack ε α z V h₀
    let h' := prenormCausalStack ε α z V h₀'
    (∀ ℓ i, ‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + |α| * B ℓ) ∧
    (∀ L i, ‖h L i‖ ≤ ‖h₀ i‖ + |α| * ∑ ℓ ∈ Finset.range L, B ℓ) ∧
    (∀ L i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' L j = h L j)

theorem prenorm_causal_stack_invL_uniform_bound {T d L : ℕ} {ε B_max : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (B : ℕ → ℝ) (hB : ∀ ℓ, ℓ < L → B ℓ ≤ B_max)
    (hV_bound : ∀ ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ B ℓ)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z ℓ u' i j = z ℓ u i j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V ℓ u' j = V ℓ u j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    ‖prenormCausalStack ε (1 / (L : ℝ)) z V h₀ L i‖ ≤ ‖h₀ i‖ + B_max

theorem rope_causal_attn_invariance {T d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E →ₗᵢ[ℝ] E) (s : ℝ)
    (q k : Fin T → E) (V : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    let z : Fin T → ℝ := fun j => s * inner ℝ (q i) (k j)
    let zR : Fin T → ℝ := fun j => s * inner ℝ (R (q i)) (R (k j))
    (∀ j : Fin T, inner ℝ (R (q i)) (R (k j)) = inner ℝ (q i) (k j)) ∧
    causalSmax zR i = causalSmax z i ∧
    causalAttnOut zR V i = causalAttnOut z V i ∧
    (∀ (k' : Fin T → E) (V' : Fin T → EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin T, j ≤ i → k' j = k j) → (∀ j : Fin T, j ≤ i → V' j = V j) →
      causalSmax (fun j => s * inner ℝ (R (q i)) (R (k' j))) i = causalSmax z i ∧
      causalAttnOut (fun j => s * inner ℝ (R (q i)) (R (k' j))) V' i = causalAttnOut z V i)

theorem rope_relative_pos_causal_invariance {T d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R_pos : ℤ → (E ≃ₗᵢ[ℝ] E))
    (hadd : ∀ a b : ℤ, ∀ x : E, R_pos a (R_pos b x) = R_pos (a + b) x)
    (hzero : ∀ x : E, R_pos 0 x = x)
    (s : ℝ) (q k : Fin T → E) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (pos : Fin T → ℤ) (i : Fin T) :
    (∀ p r : ℤ, ∀ u v : E, inner ℝ (R_pos p u) (R_pos r v) = inner ℝ (R_pos (p - r) u) v) ∧
    (∀ Δ : ℤ,
      causalSmax (fun j => s * inner ℝ (R_pos (pos i + Δ) (q i)) (R_pos (pos j + Δ) (k j))) i =
        causalSmax (fun j => s * inner ℝ (R_pos (pos i) (q i)) (R_pos (pos j) (k j))) i ∧
      causalAttnOut (fun j => s * inner ℝ (R_pos (pos i + Δ) (q i)) (R_pos (pos j + Δ) (k j))) V i =
        causalAttnOut (fun j => s * inner ℝ (R_pos (pos i) (q i)) (R_pos (pos j) (k j))) V i)

theorem mha_prenorm_rope_a25_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![2, 0]]
     let V : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![![e ![3, 4], e ![0, 5]], ![e ![-4, 3], e ![5, 0]]]
     let W_O : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ => (1 / 2 : ℝ) • LinearMap.id
     ‖mhaOut z V W_O‖ ≤ 5 ∧ ‖concatHeads z V‖ ≤ Real.sqrt 2 * 5) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ u i j => inner ℝ (u i) (u j)
     let V : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun _ u j => (4 : ℝ) • u j
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     let h := prenormCausalStack (1 / 4) (1 / 4) z V h₀
     let h' := prenormCausalStack (1 / 4) (1 / 4) z V h₀'
     (∀ i : Fin 3, ‖h 4 i‖ ≤ ‖h₀ i‖ + 4) ∧ h' 4 0 = h 4 0 ∧ h' 4 1 = h 4 1) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 2], e ![3, -1]]
     let k : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![2, -1], e ![1, 4]]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1]]
     causalSmax (fun j => inner ℝ (rot90Equiv (q 1)) (rot90Equiv (k j))) 1 =
       causalSmax (fun j => inner ℝ (q 1) (k j)) 1 ∧
     causalAttnOut (fun j => inner ℝ (rot90Equiv (q 1)) (rot90Equiv (k j))) V 1 =
       causalAttnOut (fun j => inner ℝ (q 1) (k j)) V 1)

```

### `A26` — A26 (`A04 × A07 × A11 × A22 × A23 × A24 × A25` | Deepens `A-1`, `A-3`, `A-4`, `A-5` — opens Round 18, 136th Lean file): — `Log-Softmax` / Cross-Entropy `2`-Lipschitz Margin Bounds,
*File*: `TheoryLab/NNSubRiemannian/A26LogSmaxFullBlockAndMoE.lean` (494 lines | 5 theorems, 0 lemmas, 5 defs)

```lean
theorem log_softmax_shift_and_lipschitz {V : ℕ} (hV : 1 ≤ V)
    (z w p : Fin V → ℝ) {δ : ℝ}
    (hdiff : ∀ j : Fin V, |z j - w j| ≤ δ)
    (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1) :
    (∀ c : ℝ, ∀ i : Fin V, logSmax (fun j => z j + c) i = logSmax z i) ∧
    (∀ c : ℝ, ceLoss p (fun j => z j + c) = ceLoss p z) ∧
    (∀ i : Fin V, Real.exp (logSmax z i) = smaxVec z i ∧ logSmax z i ≤ 0) ∧
    (∀ iStar : Fin V, (∀ j : Fin V, z j ≤ z iStar) → -Real.log (V : ℝ) ≤ logSmax z iStar) ∧
    |lseVec z - lseVec w| ≤ δ ∧
    (∀ i : Fin V, |logSmax z i - logSmax w i| ≤ 2 * δ) ∧
    |ceLoss p z - ceLoss p w| ≤ 2 * δ

theorem full_transformer_block_stack_bound {T d : ℕ} {ε α β : ℝ} (hε : 0 < ε)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B_attn B_mlp : ℕ → ℝ)
    (hV_bound : ∀ ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ B_attn ℓ)
    (hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ B_mlp ℓ)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z ℓ u' i j = z ℓ u i j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V ℓ u' j = V ℓ u j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let h := fullBlockStack ε α β z V mlp h₀
    let h' := fullBlockStack ε α β z V mlp h₀'
    (∀ ℓ i, ‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + |α| * B_attn ℓ + |β| * B_mlp ℓ) ∧
    (∀ L i, ‖h L i‖ ≤ ‖h₀ i‖ + |α| * (∑ ℓ ∈ Finset.range L, B_attn ℓ) +
      |β| * (∑ ℓ ∈ Finset.range L, B_mlp ℓ)) ∧
    (∀ L i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' L j = h L j)

theorem full_transformer_block_invL_bound {T d L : ℕ} {ε B_attn_max B_mlp_max : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B_attn B_mlp : ℕ → ℝ)
    (hBa : ∀ ℓ, ℓ < L → B_attn ℓ ≤ B_attn_max)
    (hBm : ∀ ℓ, ℓ < L → B_mlp ℓ ≤ B_mlp_max)
    (hV_bound : ∀ ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ B_attn ℓ)
    (hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ B_mlp ℓ)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z ℓ u' i j = z ℓ u i j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V ℓ u' j = V ℓ u j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    ‖fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) z V mlp h₀ L i‖ ≤
      ‖h₀ i‖ + B_attn_max + B_mlp_max

theorem moe_gating_hull_and_margin_gap {E d : ℕ} (hE : 1 ≤ E)
    (g g' : Fin E → ℝ) (f : Fin E → EuclideanSpace ℝ (Fin d))
    (eStar : Fin E) {B_e Δ : ℝ} (hF : ∀ e, ‖f e‖ ≤ B_e)
    (hgap : ∀ e : Fin E, e ≠ eStar → g e + Δ ≤ g eStar) :
    ‖moeOut g f‖ ≤ B_e ∧
    ‖moeOut g f - moeOut g' f‖ ≤ 2 * B_e * tvDist (smaxVec g) (smaxVec g') ∧
    1 / (1 + ((E : ℝ) - 1) * Real.exp (-Δ)) ≤ smaxVec g eStar ∧
    ‖moeOut g f - f eStar‖ ≤ 2 * B_e * (1 - smaxVec g eStar)

theorem logsmax_fullblock_moe_a26_witness :
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 1, 2, 3]
     let w : Fin 4 → ℝ := ![1 / 4, 3 / 4, 9 / 4, 11 / 4]
     |ceLoss p z - ceLoss p w| ≤ 1 / 2 ∧ -Real.log 4 ≤ logSmax z 3) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ u i j => inner ℝ (u i) (u j)
     let V : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun _ u j => (2 : ℝ) • u j
     let mlp : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun _ u => (2 : ℝ) • u
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     let h := fullBlockStack (1 / 4) (1 / 4) (1 / 4) z V mlp h₀
     let h' := fullBlockStack (1 / 4) (1 / 4) (1 / 4) z V mlp h₀'
     (∀ i : Fin 3, ‖h 4 i‖ ≤ ‖h₀ i‖ + 4) ∧ h' 4 0 = h 4 0 ∧ h' 4 1 = h 4 1) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let g : Fin 4 → ℝ := ![Real.log 3, 0, 0, 0]
     let f : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![0, 5], e ![-4, 3], e ![5, 0]]
     (1 / 2 : ℝ) ≤ smaxVec g 0 ∧ ‖moeOut g f - f 0‖ ≤ 5)

```

### `A27` — A27 (`A01 × A04 × A05 × A11 × A23 × A25 × A26` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 19, 140th Lean file milestone!): — Gemma-2 `Soft-Capped` Cross-Entropy, Tem
*File*: `TheoryLab/NNSubRiemannian/A27SoftcapCETempKLAndMHAStack.lean` (667 lines | 5 theorems, 0 lemmas, 7 defs)

```lean
theorem softcap_ce_bounds_and_lipschitz {V : ℕ} (hV : 1 ≤ V) {c δ : ℝ} (hc : 0 < c)
    (z w p : Fin V → ℝ)
    (hdiff : ∀ j : Fin V, |z j - w j| ≤ δ)
    (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1) :
    let zs : Fin V → ℝ := fun j => logitSoftcap27 c (z j)
    let ws : Fin V → ℝ := fun j => logitSoftcap27 c (w j)
    (∀ j : Fin V, |zs j| < c) ∧
    (∀ x y : ℝ, |logitSoftcap27 c x - logitSoftcap27 c y| ≤ |x - y|) ∧
    0 ≤ ceLoss p zs ∧
    ceLoss p zs ≤ Real.log (V : ℝ) + 2 * c ∧
    (∀ i : Fin V, |logSmax zs i - logSmax ws i| ≤ 2 * δ) ∧
    |ceLoss p zs - ceLoss p ws| ≤ 2 * δ

theorem temp_ce_and_entropy_kl_decomp {V : ℕ} (hV : 1 ≤ V) {β δ : ℝ} (hβ : 0 < β)
    (p z w : Fin V → ℝ)
    (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (hdiff : ∀ j : Fin V, |z j - w j| ≤ δ) :
    ceLoss p z = finEnt p + klDiv p (smaxVec z) ∧
    0 ≤ klDiv p (smaxVec z) ∧
    finEnt p ≤ ceLoss p z ∧
    (∀ c : ℝ, ceLoss p (fun j => β * (z j + c)) = ceLoss p (fun j => β * z j)) ∧
    (∀ iStar : Fin V, (∀ j : Fin V, z j ≤ z iStar) →
      -Real.log (V : ℝ) ≤ logSmax (fun j => β * z j) iStar) ∧
    |ceLoss p (fun j => β * z j) - ceLoss p (fun j => β * w j)| ≤ 2 * β * δ

theorem full_mha_mlp_stack_bound {H T d d_v L : ℕ} {ε B_v B_mlp : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : ℕ → Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (L_head : Fin H → ℝ) (hLh_nn : ∀ hd, 0 ≤ L_head hd)
    (hWO : ∀ ℓ hd u, ‖W_O ℓ hd u‖ ≤ L_head hd * ‖u‖)
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hV_bound : ∀ ℓ u hd j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u hd j‖ ≤ B_v)
    (hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ B_mlp)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → V ℓ u' hd j = V ℓ u hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let L_tot : ℝ := ∑ hd : Fin H, L_head hd
    let h := fullMHABlockStack ε α α z V W_O mlp h₀
    let h' := fullMHABlockStack ε α α z V W_O mlp h₀'
    (∀ ℓ i, ‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + α * (L_tot * B_v + B_mlp)) ∧
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot * B_v + B_mlp) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j)

theorem full_mha_mlp_concat_stack_bound {H T d d_v L : ℕ} {ε L_tot_cat B_v B_mlp : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hLcat : 0 ≤ L_tot_cat) (hBv : 0 ≤ B_v)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWO : ∀ ℓ u, ‖W_O_cat ℓ u‖ ≤ L_tot_cat * ‖u‖)
    (mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hV_bound : ∀ ℓ u hd j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u hd j‖ ≤ B_v)
    (hmlp_bound : ∀ ℓ u, ‖u‖ < 1 → ‖mlp ℓ u‖ ≤ B_mlp)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → V ℓ u' hd j = V ℓ u hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let h := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀
    let h' := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀'
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * Real.sqrt (H : ℝ) * B_v + B_mlp) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j)

theorem softcap_temp_mha_a27_witness :
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 1, 2, 100]
     let w : Fin 4 → ℝ := ![1 / 4, 3 / 4, 9 / 4, 399 / 4]
     ceLoss p (fun j => logitSoftcap27 2 (z j)) ≤ Real.log 4 + 4 ∧
     |ceLoss p (fun j => logitSoftcap27 2 (z j)) - ceLoss p (fun j => logitSoftcap27 2 (w j))| ≤ 1 / 2) ∧
    (let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let z0 : Fin 2 → ℝ := ![0, 0]
     let z1 : Fin 2 → ℝ := ![1, 0]
     finEnt p = Real.log 2 ∧
     klDiv p (smaxVec z0) = 0 ∧
     ceLoss p z0 = Real.log 2 ∧
     finEnt p < ceLoss p z1) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_O : ℕ → Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ _ => (1 / 2 : ℝ) • LinearMap.id
     let z : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ u i _ j => inner ℝ (u i) (u j)
     let V : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun _ u _ j => (2 : ℝ) • u j
     let mlp : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun _ u => (2 : ℝ) • u
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ i : Fin 3,
       ‖fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O mlp h₀ 4 i‖ ≤ ‖h₀ i‖ + 4) ∧
     (∀ j : Fin 3, j ≤ 1 →
       fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O mlp h₀' 4 j =
         fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) z V W_O mlp h₀ 4 j))

```

### `A28` — A28 (`A11 × A24 × A25 × A26 × A27 × M20 × D15` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 20, 144th Lean file): — `Label-Smoothing` Cross-Entropy & Entropy Bounds, C
*File*: `TheoryLab/NNSubRiemannian/A28LabelSmoothCausalCapAndSwiGLU.lean` (361 lines | 5 theorems, 0 lemmas, 4 defs)

```lean
theorem label_smoothing_ce_and_stability {V : ℕ} (hV : 1 ≤ V) {α c δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c)
    (p z w : Fin V → ℝ)
    (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (hdiff : ∀ j : Fin V, |z j - w j| ≤ δ) :
    let ps := smoothLabel α p
    (∀ i : Fin V, 0 ≤ ps i) ∧
    (∑ i : Fin V, ps i = 1) ∧
    ceLoss ps z = (1 - α) * ceLoss p z + α * (-(∑ i : Fin V, logSmax z i) / (V : ℝ)) ∧
    ceLoss ps z = finEnt ps + klDiv ps (smaxVec z) ∧
    0 ≤ klDiv ps (smaxVec z) ∧
    |ceLoss ps z - ceLoss ps w| ≤ 2 * δ ∧
    ceLoss ps (fun j => logitSoftcap27 c (z j)) ≤ Real.log (V : ℝ) + 2 * c

theorem causal_softcap_max_weight_cap {T : ℕ} {c : ℝ} (hc : 0 < c)
    (z : Fin T → ℝ) (i j : Fin T) (hi : 1 ≤ i.val) (hj : j ≤ i) :
    let zs : Fin T → ℝ := fun k => logitSoftcap27 c (z k)
    causalSmax zs i j ≤ Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) ∧
    Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) < 1

theorem swiglu_ffn_dim_free_bound {d d_ff : ℕ}
    (W_gate W_up : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff))
    (W_down : EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {G U D : ℝ} (hG : 0 ≤ G) (_hU : 0 ≤ U) (hD : 0 ≤ D)
    (hWg : ∀ u, ‖W_gate u‖ ≤ G * ‖u‖)
    (hWu : ∀ u, ‖W_up u‖ ≤ U * ‖u‖)
    (hWd : ∀ w, ‖W_down w‖ ≤ D * ‖w‖) :
    (∀ x : ℝ, |silu28 x| ≤ |x|) ∧
    (∀ g v : EuclideanSpace ℝ (Fin d_ff), ‖swigluVec28 g v‖ ≤ ‖g‖ * ‖v‖) ∧
    (∀ u : EuclideanSpace ℝ (Fin d), ‖swigluFFN W_gate W_up W_down u‖ ≤ D * G * U * ‖u‖ ^ 2)

theorem full_mha_concat_swiglu_stack_bound {H T d d_v d_ff L : ℕ}
    {ε L_tot_cat B_v G U D : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hLcat : 0 ≤ L_tot_cat) (hBv : 0 ≤ B_v)
    (hG : 0 ≤ G) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWO : ∀ ℓ u, ‖W_O_cat ℓ u‖ ≤ L_tot_cat * ‖u‖)
    (W_gate W_up : ℕ → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff)))
    (W_down : ℕ → (EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWg : ∀ ℓ u, ‖W_gate ℓ u‖ ≤ G * ‖u‖)
    (hWu : ∀ ℓ u, ‖W_up ℓ u‖ ≤ U * ‖u‖)
    (hWd : ∀ ℓ w, ‖W_down ℓ w‖ ≤ D * ‖w‖)
    (hV_bound : ∀ ℓ u hd j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u hd j‖ ≤ B_v)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → V ℓ u' hd j = V ℓ u hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun ℓ u => swigluFFN (W_gate ℓ) (W_up ℓ) (W_down ℓ) u
    let h := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀
    let h' := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀'
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j)

theorem label_smooth_softcap_swiglu_a28_witness :
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 1, 2, 3]
     let w : Fin 4 → ℝ := ![1 / 4, 3 / 4, 9 / 4, 11 / 4]
     (∑ i : Fin 4, smoothLabel (1 / 4) p i = 1) ∧
     |ceLoss (smoothLabel (1 / 4) p) z - ceLoss (smoothLabel (1 / 4) p) w| ≤ 1 / 2) ∧
    (let z : Fin 3 → ℝ := ![0, 0, 100]
     causalSmax (fun k => logitSoftcap27 1 (z k)) 2 2 ≤ Real.exp 2 / (Real.exp 2 + 2) ∧
     Real.exp 2 / (Real.exp 2 + 2) < 1) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_O_cat : ℕ → (EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ =>
         { toFun

```

### `A29` — A29 (`A04 × A08 × A22 × A26 × A28 × M22` | Deepens `A-1`, `A-4`, `A-5` — opens Round 21, 148th Lean file): — `PaLM/OLMo` `Z-Loss` Logit-Drift Regularizer, Exact `CE` Softmax Gradie
*File*: `TheoryLab/NNSubRiemannian/A29ZLossCEGradAndGQAStack.lean` (418 lines | 4 theorems, 1 lemmas, 2 defs)

```lean
theorem palm_olmo_zloss_geometry {V : ℕ} (hV : 1 ≤ V) {α_z : ℝ} (hα : 0 < α_z)
    (z : Fin V → ℝ) :
    |lseVec z| ≤ Real.sqrt (zLoss α_z z / α_z) ∧
    (∀ c : ℝ, zLoss α_z (fun j => z j + c) = α_z * (lseVec z + c) ^ 2) ∧
    zLoss α_z (fun j => z j - lseVec z) = 0 ∧
    (∀ c : ℝ, c ≠ -lseVec z → 0 < zLoss α_z (fun j => z j + c)) ∧
    (∀ j : Fin V,
      HasDerivAt (fun t : ℝ => zLoss α_z (Function.update z j (z j + t)))
        (2 * α_z * lseVec z * smaxVec z j) 0) ∧
    ∑ j : Fin V, |2 * α_z * lseVec z * smaxVec z j| = 2 * α_z * |lseVec z|

theorem ce_softmax_grad_and_bounds {V : ℕ} (hV : 1 ≤ V)
    (p z : Fin V → ℝ) (hp_nn : ∀ i : Fin V, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1) :
    (∀ j : Fin V,
      HasDerivAt (fun t : ℝ => ceLoss p (Function.update z j (z j + t)))
        (smaxVec z j - p j) 0) ∧
    (∑ j : Fin V, (smaxVec z j - p j) = 0) ∧
    (∑ j : Fin V, |smaxVec z j - p j| = 2 * tvDist (smaxVec z) p) ∧
    (2 * tvDist (smaxVec z) p ≤ 2) ∧
    (∑ j : Fin V, (smaxVec z j - p j) ^ 2 ≤ 2) ∧
    ((∀ j : Fin V, smaxVec z j - p j = 0) ↔ smaxVec z = p)

theorem gqa_concat_swiglu_stack_bound {H H_kv T d d_v d_ff L : ℕ}
    (hH : 1 ≤ H) (hdv : 1 ≤ d_v)
    (grp : Fin H → Fin H_kv)
    {ε L_tot_cat B_v G U D : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hLcat : 0 ≤ L_tot_cat) (hBv : 0 ≤ B_v)
    (hG : 0 ≤ G) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V_kv : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWO : ∀ ℓ u, ‖W_O_cat ℓ u‖ ≤ L_tot_cat * ‖u‖)
    (W_gate W_up : ℕ → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff)))
    (W_down : ℕ → (EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWg : ∀ ℓ u, ‖W_gate ℓ u‖ ≤ G * ‖u‖)
    (hWu : ∀ ℓ u, ‖W_up ℓ u‖ ≤ U * ‖u‖)
    (hWd : ∀ ℓ w, ‖W_down ℓ w‖ ≤ D * ‖w‖)
    (hV_bound : ∀ ℓ u hk j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V_kv ℓ u hk j‖ ≤ B_v)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hk : Fin H_kv, ∀ j : Fin T, j ≤ i → V_kv ℓ u' hk j = V_kv ℓ u hk j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V := gqaLift grp V_kv
    let mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun ℓ u => swigluFFN (W_gate ℓ) (W_up ℓ) (W_down ℓ) u
    let h := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀
    let h' := fullMHACatBlockStack ε α α z V W_O_cat mlp h₀'
    (((H_kv * d_v : ℕ) : ℝ) / ((H * d_v : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j)

theorem zloss_cegrad_gqa_a29_witness :
    (let z : Fin 4 → ℝ := ![2, 2, 2, 2]
     lseVec z = 2 + Real.log 4 ∧
     zLoss (1 / 4) (fun j => z j - lseVec z) = 0 ∧
     ∑ j : Fin 4, |2 * (1 / 4 : ℝ) * lseVec z * smaxVec z j| = (2 + Real.log 4) / 2) ∧
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     ∑ j : Fin 4, |smaxVec z j - p j| = 3 / 2 ∧
     ∑ j : Fin 4, (smaxVec z j - p j) ^ 2 = 3 / 4 ∧
     2 * tvDist (smaxVec z) p ≤ 2) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O_cat : ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ =>
         { toFun

```

### `A30` — A30 (`A04 × A12 × A23 × A28 × A29` | Deepens `A-1`, `A-4`, `A-5` — **30th `A` milestone, opens Round 22, 152nd Lean file!**): — Softmax `CE` Exact Fisher–Hessian `Var_p(v)` PSD/Pop
*File*: `TheoryLab/NNSubRiemannian/A30CEFisherSWAAndGQAStack.lean` (732 lines | 4 theorems, 2 lemmas, 6 defs)

```lean
theorem ce_fisher_hessian_and_zloss_shift_curvature {V : ℕ} (hV : 1 ≤ V)
    {α_z : ℝ} (hα : 0 < α_z)
    (p_tgt z v : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1) :
    let p := smaxVec z
    let μ : ℝ := ∑ j : Fin V, p j * v j
    (∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ceLoss p_tgt (fun k => z k + s * v k))
        (∑ i : Fin V, (smaxVec (fun k => z k + t * v k) i - p_tgt i) * v i) t) ∧
    HasDerivAt
      (fun t : ℝ => ∑ i : Fin V, (smaxVec (fun k => z k + t * v k) i - p_tgt i) * v i)
      (ceFisherQuad z v) 0 ∧
    (ceFisherQuad z v = ∑ i : Fin V, p i * (v i - μ) ^ 2) ∧
    (∀ c : ℝ, ceFisherQuad z (fun _ => c) = 0) ∧
    (0 ≤ ceFisherQuad z v) ∧
    (ceFisherQuad z v ≤ (1 / 2) * ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ c : ℝ,
      HasDerivAt (fun s : ℝ => zLoss α_z (fun j => z j + s)) (2 * α_z * (lseVec z + c)) c ∧
      HasDerivAt (fun s : ℝ => 2 * α_z * (lseVec z + s)) (2 * α_z) c ∧
      0 < 2 * α_z)

theorem swa_causal_softmax_isolation_and_window {T d : ℕ} (W : ℕ) (z : Fin T → ℝ)
    (V : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    (∀ j : Fin T, (i < j ∨ j.val + W < i.val) → swaCausalSmax W z i j = 0) ∧
    ((∀ j : Fin T, 0 ≤ swaCausalSmax W z i j) ∧ ∑ j : Fin T, swaCausalSmax W z i j = 1) ∧
    (∀ c : ℝ, swaCausalSmax W (fun j => z j + c) i = swaCausalSmax W z i) ∧
    (∀ (z' : Fin T → ℝ) (V' : Fin T → EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z' j = z j) →
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → V' j = V j) →
      swaCausalSmax W z' i = swaCausalSmax W z i ∧
      swaCausalAttnOut W z' V' i = swaCausalAttnOut W z V i) ∧
    (∀ B : ℝ, (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → ‖V j‖ ≤ B) →
      ‖swaCausalAttnOut W z V i‖ ≤ B)

theorem swa_gqa_swiglu_stack_bound {H H_kv T d d_v d_ff L : ℕ} (W : ℕ)
    (hT : 1 ≤ T) (hH : 1 ≤ H) (hdv : 1 ≤ d_v)
    (grp : Fin H → Fin H_kv)
    {ε L_tot_cat B_v G U D : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hLcat : 0 ≤ L_tot_cat) (hBv : 0 ≤ B_v)
    (hG : 0 ≤ G) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (V_kv : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWO : ∀ ℓ u, ‖W_O_cat ℓ u‖ ≤ L_tot_cat * ‖u‖)
    (W_gate W_up : ℕ → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff)))
    (W_down : ℕ → (EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hWg : ∀ ℓ u, ‖W_gate ℓ u‖ ≤ G * ‖u‖)
    (hWu : ∀ ℓ u, ‖W_up ℓ u‖ ≤ U * ‖u‖)
    (hWd : ∀ ℓ w, ‖W_down ℓ w‖ ≤ D * ‖w‖)
    (hV_bound : ∀ ℓ u hk j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V_kv ℓ u hk j‖ ≤ B_v)
    (hz_window : ∀ ℓ u u' i,
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z ℓ u' i hd j = z ℓ u i hd j)
    (hV_window : ∀ ℓ u u' (i : Fin T),
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hk : Fin H_kv, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → V_kv ℓ u' hk j = V_kv ℓ u hk j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V := gqaLift grp V_kv
    let mlp : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun ℓ u => swigluFFN (W_gate ℓ) (W_up ℓ) (W_down ℓ) u
    let h := swaMHACatBlockStack W ε α α z V W_O_cat mlp h₀
    let h' := swaMHACatBlockStack W ε α α z V W_O_cat mlp h₀'
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
      ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) ≤
      ((W + 1 : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (∀ i : Fin T, ‖h L i‖ ≤ ‖h₀ i‖ + L_tot_cat * Real.sqrt (H : ℝ) * B_v + D * G * U) ∧
    (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' K j = h K j) ∧
    (∀ K i, (∀ j : Fin T, (i.val ≤ j.val + K * W ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
      h' K i = h K i)

theorem ce_fisher_swa_gqa_a30_witness :
    (let z : Fin 2 → ℝ := ![0, 0]
     let v : Fin 2 → ℝ := ![1, -1]
     ceFisherQuad z v = 1 ∧
     ceFisherQuad z v = (1 / 2) * ∑ i : Fin 2, (v i) ^ 2) ∧
    (let z : Fin 4 → ℝ := ![2, 2, 2, 2]
     ∀ c : ℝ,
       HasDerivAt (fun s : ℝ => zLoss (1 / 4) (fun j => z j + s))
         ((1 / 2) * (lseVec z + c)) c ∧
       HasDerivAt (fun s : ℝ => (1 / 2) * (lseVec z + s)) (1 / 2) c) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O_cat : ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ =>
         { toFun

```

### `A31` — A31 (`A30 × O31 × A29 × A26 × A24` | Deepens `A-1`, `A-4`, `A-5` — **opens Round 23, 156th Lean file!**): — `SWA` Attention Score-to-Output Exact Jacobian (`B_v / √2` Popoviciu Lip
*File*: `TheoryLab/NNSubRiemannian/A31SWAScoreJacobianAndTempFisher.lean` (509 lines | 3 theorems, 1 lemmas, 1 defs)

```lean
theorem swa_attn_score_jacobian_and_lipschitz {T d : ℕ} (W : ℕ) (i : Fin T)
    (z u : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d)) {B_v : ℝ}
    (hV : ∀ j ∈ swaWin W i, ‖V j‖ ≤ B_v) :
    let Win := swaWin W i
    let p : Fin T → ℝ := swaCausalSmax W z i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let y : EuclideanSpace ℝ (Fin d) := swaCausalAttnOut W z V i
    let D : EuclideanSpace ℝ (Fin d) := ∑ j ∈ Win, (p j * (u j - μ)) • V j
    (∀ t : ℝ,
      let pt := swaCausalSmax W (fun k => z k + t * u k) i
      let μt := ∑ k ∈ Win, pt k * u k
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => z k + s * u k) V i)
        (∑ j ∈ Win, (pt j * (u j - μt)) • V j) t) ∧
    (D = ∑ j ∈ Win, (p j * (u j - μ)) • (V j - y)) ∧
    ((∀ c : ℝ, u = (fun _ => c) → D = 0)) ∧
    ((∀ j ∈ Win, u j = 0) → D = 0) ∧
    (‖D‖ ≤ B_v * Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2)) ∧
    (B_v * Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2) ≤
      (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2))

theorem temp_ce_fisher_and_zloss_scaling {V : ℕ} (hV : 1 ≤ V)
    {β α_z : ℝ} (hβ : 0 < β) (hα : 0 < α_z)
    (p_tgt z v : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1) :
    let zβ : Fin V → ℝ := fun k => β * z k
    let vβ : Fin V → ℝ := fun k => β * v k
    (ceFisherQuad zβ vβ = β ^ 2 * ceFisherQuad zβ v) ∧
    (∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ceLoss p_tgt (fun k => β * (z k + s * v k)))
        (∑ i : Fin V, (smaxVec (fun k => zβ k + t * vβ k) i - p_tgt i) * vβ i) t) ∧
    HasDerivAt
      (fun t : ℝ => ∑ i : Fin V, (smaxVec (fun k => zβ k + t * vβ k) i - p_tgt i) * vβ i)
      (β ^ 2 * ceFisherQuad zβ v) 0 ∧
    (0 ≤ β ^ 2 * ceFisherQuad zβ v) ∧
    (β ^ 2 * ceFisherQuad zβ v ≤ (β ^ 2 / 2) * ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ c : ℝ,
      HasDerivAt (fun s : ℝ => zLoss α_z (fun j => β * (z j + s)))
        (2 * α_z * β * (lseVec zβ + β * c)) c ∧
      HasDerivAt (fun s : ℝ => 2 * α_z * β * (lseVec zβ + β * s))
        (2 * α_z * β ^ 2) c ∧
      0 < 2 * α_z * β ^ 2) ∧
    (ceFisherQuad zβ vβ + zLossHessQuad α_z zβ vβ =
      β ^ 2 * (ceFisherQuad zβ v + zLossHessQuad α_z zβ v)) ∧
    (0 ≤ 1 + 2 * α_z * lseVec zβ →
      0 ≤ ceFisherQuad zβ vβ + zLossHessQuad α_z zβ vβ) ∧
    (2 * α_z * |lseVec zβ| ≤ 1 →
      0 ≤ ceFisherQuad zβ vβ + zLossHessQuad α_z zβ vβ)

theorem swa_jac_temp_fisher_a31_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let Win := swaWin (T := 4) 1 2
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![999, 999], e ![1, 0], e ![-1, 0], e ![999, 999]]
     let p := swaCausalSmax 1 z 2
     let μ := ∑ j ∈ Win, p j * u j
     let D := ∑ j ∈ Win, (p j * (u j - μ)) • V j
     HasDerivAt (fun s : ℝ => swaCausalAttnOut 1 (fun k => z k + s * u k) V 2) D 0 ∧
     D = e ![1, 0] ∧
     ‖D‖ = 1 ∧
     (1 / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) = 1 ∧
     ‖D‖ = (1 / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (let z : Fin 2 → ℝ := ![0, 0]
     let v : Fin 2 → ℝ := ![1, -1]
     let z2 : Fin 2 → ℝ := fun k => (2 : ℝ) * z k
     (2 : ℝ) ^ 2 * ceFisherQuad z2 v = 4 ∧
     (2 : ℝ) ^ 2 * ceFisherQuad z2 v = ((2 : ℝ) ^ 2 / 2) * ∑ i : Fin 2, (v i) ^ 2)

```

### `A32` — A32 (`A31 × A30 × A27 × A24` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **opens Round 24, 160th Lean file milestone!**): — Soft-Capped `SWA` Score Jacobian (`sech²` Outlier Damp
*File*: `TheoryLab/NNSubRiemannian/A32SoftcapSWAJacAndRMSNormJac.lean` (539 lines | 3 theorems, 2 lemmas, 0 defs)

```lean
theorem softcap_swa_score_jacobian_and_damping {T d : ℕ} (W : ℕ) (i : Fin T)
    {c B_v κ : ℝ} (hc : 0 < c)
    (z u : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (hV : ∀ j ∈ swaWin W i, ‖V j‖ ≤ B_v)
    (hκ : ∀ j ∈ swaWin W i, 1 / Real.cosh (z j / c) ^ 2 ≤ κ) :
    let Win := swaWin W i
    let zsc : Fin T → ℝ := fun k => logitSoftcap27 c (z k)
    let psc : Fin T → ℝ := swaCausalSmax W zsc i
    let w : Fin T → ℝ := fun k => (1 / Real.cosh (z k / c) ^ 2) * u k
    let μsc : ℝ := ∑ j ∈ Win, psc j * w j
    let Dsc : EuclideanSpace ℝ (Fin d) := ∑ j ∈ Win, (psc j * (w j - μsc)) • V j
    HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => logitSoftcap27 c (z k + s * u k)) V i)
      Dsc 0 ∧
    (‖Dsc‖ ≤ (B_v / Real.sqrt 2) * κ * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (‖Dsc‖ ≤ (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ x : ℝ, 1 / Real.cosh x ^ 2 ≤ 4 * Real.exp (-2 * |x|)) ∧
    (∀ j : Fin T,
      psc j ≤ Real.exp (2 * c) / (Real.exp (2 * c) + ((Win.card : ℝ) - 1)))

theorem rmsnorm_eps_jacobian_and_contraction {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ε : ℝ} (hε : 0 < ε) (x v : E) :
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let D : E := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    HasDerivAt (fun s : ℝ => rmsNormEpsVec ε (x + s • v)) D 0 ∧
    (inner ℝ x v = 0 → D = r⁻¹ • v ∧ ‖D‖ = ‖v‖ / r) ∧
    (v = x → D = (ε / r ^ 3) • x ∧ ‖D‖ = ε * ‖x‖ / r ^ 3 ∧ (x ≠ 0 → ‖D‖ < ‖x‖ / r)) ∧
    (‖v - ((r ^ 2)⁻¹ * inner ℝ x v) • x‖ ^ 2 =
      ‖v‖ ^ 2 - ((‖x‖ ^ 2 + 2 * ε) / r ^ 4) * (inner ℝ x v) ^ 2) ∧
    (‖D‖ ≤ ‖v‖ / r) ∧
    (‖v‖ / r ≤ ‖v‖ / Real.sqrt ε)

theorem softcap_swa_rmsnorm_a32_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let Win := swaWin (T := 4) 1 2
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![999, 999], e ![1, 0], e ![-1, 0], e ![999, 999]]
     let zsc : Fin 4 → ℝ := fun k => logitSoftcap27 1 (z k)
     let psc := swaCausalSmax 1 zsc 2
     let w : Fin 4 → ℝ := fun k => (1 / Real.cosh (z k / 1) ^ 2) * u k
     let μsc := ∑ j ∈ Win, psc j * w j
     let Dsc := ∑ j ∈ Win, (psc j * (w j - μsc)) • V j
     HasDerivAt (fun s : ℝ => swaCausalAttnOut 1 (fun k => logitSoftcap27 1 (z k + s * u k)) V 2)
       Dsc 0 ∧
     Dsc = e ![1, 0] ∧
     ‖Dsc‖ = 1 ∧
     (∀ j : Fin 4, psc j ≤ Real.exp 2 / (Real.exp 2 + 1) ∧ Real.exp 2 / (Real.exp 2 + 1) < 1) ∧
     1 / Real.cosh (10 : ℝ) ^ 2 ≤ 4 * Real.exp (-20) ∧
     4 * Real.exp (-20) < (1 : ℝ) / 1000) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![1, 0]
     let v_orth : EuclideanSpace ℝ (Fin 2) := e ![0, 1]
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let D_orth := r⁻¹ • (v_orth - ((r ^ 2)⁻¹ * inner ℝ x v_orth) • x)
     let D_rad := r⁻¹ • (x - ((r ^ 2)⁻¹ * inner ℝ x x) • x)
     ‖D_orth‖ = 1 / Real.sqrt 2 ∧
     D_rad = (1 / (2 * Real.sqrt 2)) • x ∧
     ‖D_rad‖ = 1 / (2 * Real.sqrt 2) ∧
     ‖D_rad‖ < ‖D_orth‖)

```

### `A33` — A33 (`A32 × A28 × A24` | Deepens `A-1`, `A-3`, `A-4`, `A-5` — **opens Round 25, 164th Lean file!**): — `SiLU` Exact Derivative & `5/4`-Lipschitz Law, Dimension-Free `SwiGLU` Direct
*File*: `TheoryLab/NNSubRiemannian/A33SiLUDerivSwiGLUJacAndPreNorm.lean` (409 lines | 4 theorems, 0 lemmas, 2 defs)

```lean
theorem silu_deriv_and_lipschitz :
    (∀ x : ℝ, HasDerivAt silu28 (siluDeriv33 x) x) ∧
    (∀ x : ℝ, |x * sigmoid33 x * (1 - sigmoid33 x)| ≤ 1 / 4) ∧
    (∀ x : ℝ, -(1 / 4 : ℝ) ≤ siluDeriv33 x ∧ siluDeriv33 x ≤ 5 / 4) ∧
    (∀ x : ℝ, |siluDeriv33 x| ≤ 5 / 4) ∧
    (∀ x y : ℝ, |silu28 x - silu28 y| ≤ (5 / 4) * |x - y|)

theorem swiglu_ffn_directional_jacobian {d d_ff : ℕ}
    (W_gate W_up : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff))
    (W_down : EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {G U D : ℝ} (hG : 0 ≤ G) (_hU : 0 ≤ U) (hD : 0 ≤ D)
    (hWg : ∀ x, ‖W_gate x‖ ≤ G * ‖x‖)
    (hWu : ∀ x, ‖W_up x‖ ≤ U * ‖x‖)
    (hWd : ∀ w, ‖W_down w‖ ≤ D * ‖w‖)
    (u v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let g := W_gate u
    let dg := W_gate v
    let p := W_up u
    let dp := W_up v
    let dmid : EuclideanSpace ℝ (Fin d_ff) :=
      e (fun k => siluDeriv33 (g k) * dg k * p k + silu28 (g k) * dp k)
    let Dffn : EuclideanSpace ℝ (Fin d) := W_down dmid
    HasDerivAt (fun s : ℝ => swigluFFN W_gate W_up W_down (u + s • v)) Dffn 0 ∧
    ‖Dffn‖ ≤ (9 / 4) * D * G * U * ‖u‖ * ‖v‖

theorem prenorm_residual_jacobian_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (D_F : E) {ε α L_F : ℝ} {L : ℕ}
    (hε : 0 < ε) (hLF : 0 ≤ L_F) (hL : 1 ≤ L) (x v : E)
    (hF_deriv : HasDerivAt (fun s : ℝ => F (rmsNormEpsVec ε (x + s • v))) D_F 0)
    (hF_bound : ‖D_F‖ ≤ L_F * ‖(Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ •
      (v - ((Real.sqrt (‖x‖ ^ 2 + ε) ^ 2)⁻¹ * inner ℝ x v) • x)‖) :
    HasDerivAt (fun s : ℝ => (x + s • v) + α • F (rmsNormEpsVec ε (x + s • v)))
      (v + α • D_F) 0 ∧
    (‖v + α • D_F‖ ≤ (1 + |α| * L_F / Real.sqrt ε) * ‖v‖) ∧
    ((1 + L_F / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (L_F / Real.sqrt ε))

theorem silu_swiglu_prenorm_a33_witness :
    (siluDeriv33 0 = 1 / 2 ∧ ∀ x y : ℝ, |silu28 x - silu28 y| ≤ (5 / 4) * |x - y|) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
     let W_gu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
       { toFun

```

### `A34` — A34 (`A01 × A05 × A24 × A31 × A32` | Deepens `A-1`, `A-2`, `A-3`, `A-5` — **opens Round 26, 168th Lean file!**): — `QK-Norm` Attention Score Jacobian & Radial Damping, `RoPE` `SO(2
*File*: `TheoryLab/NNSubRiemannian/A34QKNormRoPEJacAndSWA.lean` (614 lines | 4 theorems, 0 lemmas, 3 defs)

```lean
theorem qknorm_logit_exact_jacobian_and_damping {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (q k u v : E) :
    let rq : ℝ := Real.sqrt (‖q‖ ^ 2 + ε)
    let rk : ℝ := Real.sqrt (‖k‖ ^ 2 + ε)
    let qhat : E := rmsNormEpsVec ε q
    let khat : E := rmsNormEpsVec ε k
    let Dq : E := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
    let Dk : E := rk⁻¹ • (v - ((rk ^ 2)⁻¹ * inner ℝ k v) • k)
    let dz : ℝ := (inner ℝ Dq khat + inner ℝ qhat Dk) / s
    HasDerivAt (fun t : ℝ =>
      inner ℝ (rmsNormEpsVec ε (q + t • u)) (rmsNormEpsVec ε (k + t • v)) / s) dz 0 ∧
    |dz| ≤ (‖u‖ / rq + ‖v‖ / rk) / s ∧
    |dz| ≤ (‖u‖ + ‖v‖) / (s * Real.sqrt ε) ∧
    (u = q → v = 0 → |dz| ≤ (ε * ‖q‖ / rq ^ 3) / s) ∧
    (u = 0 → v = k → |dz| ≤ (ε * ‖k‖ / rk ^ 3) / s)

theorem rope_angular_deriv_and_shift_sensitivity {F : ℕ}
    (ω : Fin F → ℝ) {ω_max : ℝ} (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max) :
    (∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2), ‖ropeF ω Δ q‖ = ‖q‖) ∧
    (∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      HasDerivAt (fun t : ℝ => ropeF ω t q) (ropeGenF ω Δ q) Δ) ∧
    (∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      inner ℝ (ropeF ω Δ q) (ropeGenF ω Δ q) = 0) ∧
    (∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      ‖ropeGenF ω Δ q‖ ≤ ω_max * ‖q‖) ∧
    (∀ Δ Δ' : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      ‖ropeF ω Δ q - ropeF ω Δ' q‖ ≤ ω_max * |Δ - Δ'| * ‖q‖) ∧
    (∀ Δ Δ' : ℝ, ∀ q k : EuclideanSpace ℝ (Fin F × Fin 2),
      |inner ℝ (ropeF ω Δ q) k - inner ℝ (ropeF ω Δ' q) k| ≤
        ω_max * |Δ - Δ'| * ‖q‖ * ‖k‖)

theorem qknorm_rope_swa_output_jacobian_bound {T F d_v : ℕ} (W : ℕ) (i : Fin T)
    (ω : Fin F → ℝ) {ω_max ε s B_v : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (pos : Fin T → ℝ)
    (q u : EuclideanSpace ℝ (Fin F × Fin 2))
    (k v : Fin T → EuclideanSpace ℝ (Fin F × Fin 2))
    (V : Fin T → EuclideanSpace ℝ (Fin d_v))
    (hV : ∀ j ∈ swaWin W i, ‖V j‖ ≤ B_v) :
    let Win := swaWin W i
    let rq : ℝ := Real.sqrt (‖q‖ ^ 2 + ε)
    let rk : Fin T → ℝ := fun j => Real.sqrt (‖k j‖ ^ 2 + ε)
    let Dq : EuclideanSpace ℝ (Fin F × Fin 2) := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
    let Dk : Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
    let zt : ℝ → Fin T → ℝ := fun t j =>
      inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q + t • u)))
        (rmsNormEpsVec ε (k j + t • v j)) / s
    let dz : Fin T → ℝ := fun j =>
      (inner ℝ (ropeF ω (pos i - pos j) Dq) (rmsNormEpsVec ε (k j)) +
        inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε q)) (Dk j)) / s
    let p : Fin T → ℝ := swaCausalSmax W (zt 0) i
    let μ : ℝ := ∑ j ∈ Win, p j * dz j
    let Dout : EuclideanSpace ℝ (Fin d_v) := ∑ j ∈ Win, (p j * (dz j - μ)) • V j
    HasDerivAt (fun t : ℝ => swaCausalAttnOut W (zt t) V i) Dout 0 ∧
    (‖Dout‖ ≤ (B_v / (s * Real.sqrt 2)) *
      Real.sqrt (∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2)) ∧
    (‖Dout‖ ≤ (B_v / (s * Real.sqrt (2 * ε))) *
      Real.sqrt (∑ j ∈ Win, (‖u‖ + ‖v j‖) ^ 2)) ∧
    (∀ Δ Δ' : ℝ, ∀ j : Fin T,
      |inner ℝ (ropeF ω Δ (rmsNormEpsVec ε q)) (rmsNormEpsVec ε (k j)) / s -
        inner ℝ (ropeF ω Δ' (rmsNormEpsVec ε q)) (rmsNormEpsVec ε (k j)) / s| ≤
        ω_max * |Δ - Δ'| / s)

theorem qknorm_rope_swa_a34_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
     let k : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
     let rq := Real.sqrt (‖q‖ ^ 2 + 1)
     let rk := Real.sqrt (‖k‖ ^ 2 + 1)
     let Dq_o := rq⁻¹ • (k - ((rq ^ 2)⁻¹ * inner ℝ q k) • q)
     let Dq_r := rq⁻¹ • (q - ((rq ^ 2)⁻¹ * inner ℝ q q) • q)
     |(inner ℝ Dq_o (rmsNormEpsVec 1 k) + inner ℝ (rmsNormEpsVec 1 q) (0 : EuclideanSpace ℝ (Fin 2))) /
       Real.sqrt 2| ≤ 1 / 2 ∧
     |(inner ℝ Dq_r (rmsNormEpsVec 1 k) + inner ℝ (rmsNormEpsVec 1 q) (0 : EuclideanSpace ℝ (Fin 2))) /
       Real.sqrt 2| ≤ 1 / 4) ∧
    (let e22 := (WithLp.equiv 2 (Fin 2 × Fin 2 → ℝ)).symm
     let ω : Fin 2 → ℝ := ![1, 1 / 4]
     let q : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
       e22 fun p => if p = (0, 0) ∨ p = (1, 1) then 1 else 0
     ∀ Δ Δ' : ℝ,
       ‖ropeF ω Δ q‖ = ‖q‖ ∧
       inner ℝ (ropeF ω Δ q) (ropeGenF ω Δ q) = 0 ∧
       ‖ropeGenF ω Δ q‖ ≤ ‖q‖ ∧
       ‖ropeF ω Δ q - ropeF ω Δ' q‖ ≤ |Δ - Δ'| * ‖q‖) ∧
    (let e12 := (WithLp.equiv 2 (Fin 1 × Fin 2 → ℝ)).symm
     let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let ω : Fin 1 → ℝ := ![1]
     let q : EuclideanSpace ℝ (Fin 1 × Fin 2) := e12 fun p => if p.2 = 0 then 1 else 0
     let u : EuclideanSpace ℝ (Fin 1 × Fin 2) := e12 fun p => if p.2 = 1 then 1 else 0
     let k : Fin 4 → EuclideanSpace ℝ (Fin 1 × Fin 2) := fun _ => u
     let v : Fin 4 → EuclideanSpace ℝ (Fin 1 × Fin 2) := fun _ => q
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![0, 0], e2 ![1, 0], e2 ![0, 1], e2 ![0, 0]]
     let pos : Fin 4 → ℝ := ![0, 1, 2, 3]
     let Win := swaWin (T := 4) 1 2
     let rq := Real.sqrt (‖q‖ ^ 2 + 1)
     let rk : Fin 4 → ℝ := fun j => Real.sqrt (‖k j‖ ^ 2 + 1)
     let Dq := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
     let Dk : Fin 4 → EuclideanSpace ℝ (Fin 1 × Fin 2) :=
       fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
     let z0 : Fin 4 → ℝ := fun j =>
       inner ℝ (ropeF ω (pos 2 - pos j) (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k j)) / Real.sqrt 2
     let dz : Fin 4 → ℝ := fun j =>
       (inner ℝ (ropeF ω (pos 2 - pos j) Dq) (rmsNormEpsVec 1 (k j)) +
         inner ℝ (ropeF ω (pos 2 - pos j) (rmsNormEpsVec 1 q)) (Dk j)) / Real.sqrt 2
     let p := swaCausalSmax 1 z0 2
     let μ := ∑ j ∈ Win, p j * dz j
     ‖∑ j ∈ Win, (p j * (dz j - μ)) • V j‖ ≤ 1 ∧
     ∀ Δ Δ' : ℝ,
       |inner ℝ (ropeF ω Δ (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k 1)) / Real.sqrt 2 -
         inner ℝ (ropeF ω Δ' (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k 1)) / Real.sqrt 2| ≤
         |Δ - Δ'| / Real.sqrt 2)

```

### `A35` — A35 (`A12 × A14 × A15 × A31 × A32 × A33` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **opens Round 27, 172nd Lean file!**): — `LayerNorm-ε` vs `RMSNorm-ε` Shift-Annihilation Dich
*File*: `TheoryLab/NNSubRiemannian/A35LayerNormQuickGELUAndALiBi.lean` (383 lines | 4 theorems, 0 lemmas, 6 defs)

```lean
theorem layernorm_eps_jacobian_and_shift_annihilation {d : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let xc := meanCenter35 x
    let vc := meanCenter35 v
    let rc := Real.sqrt (‖xc‖ ^ 2 + ε)
    let Dln := rc⁻¹ • (vc - ((rc ^ 2)⁻¹ * inner ℝ xc vc) • xc)
    let Drms0 := (Real.sqrt (‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ε))⁻¹ •
      (onesVec35 d - ((Real.sqrt (‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ε) ^ 2)⁻¹ *
        inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (onesVec35 d)) • (0 : EuclideanSpace ℝ (Fin d)))
    inner ℝ xc (onesVec35 d) = 0 ∧
    meanCenter35 xc = xc ∧
    ‖xc‖ ≤ ‖x‖ ∧
    HasDerivAt (fun t : ℝ => layerNormEps35 ε (x + t • v)) Dln 0 ∧
    (∀ c : ℝ, v = c • onesVec35 d → Dln = 0) ∧
    ‖Dln‖ ≤ ‖v‖ / rc ∧
    ‖Dln‖ ≤ ‖v‖ / Real.sqrt ε ∧
    ‖Drms0‖ = Real.sqrt (d : ℝ) / Real.sqrt ε

theorem quickgelu_deriv_lipschitz_and_relu_gap {β : ℝ} (hβ : 0 < β) :
    (∀ x : ℝ, HasDerivAt (quickGelu35 β) (siluDeriv33 (β * x)) x) ∧
    (∀ x : ℝ, |siluDeriv33 (β * x)| ≤ 5 / 4) ∧
    (∀ x y : ℝ, |quickGelu35 β x - quickGelu35 β y| ≤ (5 / 4) * |x - y|) ∧
    (∀ x : ℝ, |quickGelu35 β x - max x 0| ≤ 1 / β)

theorem alibi_slope_swa_output_jacobian {T d_v : ℕ} (W : ℕ) (i : Fin T)
    (pos z₀ : Fin T → ℝ) (m δ_m B_v : ℝ)
    (V : Fin T → EuclideanSpace ℝ (Fin d_v))
    (hpos : ∀ j ∈ swaWin W i, 0 ≤ pos i - pos j ∧ pos i - pos j ≤ (W : ℝ))
    (hV : ∀ j ∈ swaWin W i, ‖V j‖ ≤ B_v) :
    let Win := swaWin W i
    let z_m : Fin T → ℝ := fun j => z₀ j - m * (pos i - pos j)
    let u : Fin T → ℝ := fun j => -(δ_m * (pos i - pos j))
    let p : Fin T → ℝ := swaCausalSmax W z_m i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let Dout : EuclideanSpace ℝ (Fin d_v) := ∑ j ∈ Win, (p j * (u j - μ)) • V j
    HasDerivAt (fun τ : ℝ =>
      swaCausalAttnOut W (fun j => z₀ j - (m + τ * δ_m) * (pos i - pos j)) V i) Dout 0 ∧
    ‖Dout‖ ≤ (B_v * (W : ℝ) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) * |δ_m|

theorem layernorm_quickgelu_alibi_a35_witness :
    (let x : EuclideanSpace ℝ (Fin 3) := 0
     let v : EuclideanSpace ℝ (Fin 3) := onesVec35 3
     let rc := Real.sqrt (‖meanCenter35 x‖ ^ 2 + 1)
     let Dln := rc⁻¹ • (meanCenter35 v - ((rc ^ 2)⁻¹ * inner ℝ (meanCenter35 x) (meanCenter35 v)) • meanCenter35 x)
     let r0 := Real.sqrt (‖x‖ ^ 2 + 1)
     let Drms := r0⁻¹ • (v - ((r0 ^ 2)⁻¹ * inner ℝ x v) • x)
     Dln = 0 ∧ ‖Drms‖ = Real.sqrt 3) ∧
    ((∀ x y : ℝ, |quickGelu35 (17 / 10) x - quickGelu35 (17 / 10) y| ≤ (5 / 4) * |x - y|) ∧
     (∀ x : ℝ, |quickGelu35 (17 / 10) x - max x 0| ≤ 10 / 17)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let pos : Fin 4 → ℝ := ![0, 1, 2, 3]
     let z₀ : Fin 4 → ℝ := ![0, 0, 0, 0]
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![0, 0], e2 ![1, 0], e2 ![0, 1], e2 ![0, 0]]
     let Win := swaWin (T := 4) 1 2
     let z_m : Fin 4 → ℝ := fun j => z₀ j - (1 / 2) * (pos 2 - pos j)
     let u : Fin 4 → ℝ := fun j => -((1 : ℝ) * (pos 2 - pos j))
     let p := swaCausalSmax 1 z_m 2
     let μ := ∑ j ∈ Win, p j * u j
     ‖∑ j ∈ Win, (p j * (u j - μ)) • V j‖ ≤ 1)

```

### `A36` — A36 (`A-7` | Level-2 Frontier: Generative Flow Matching & Rectified Flow Geometry): — Conditional Flow Matching Unbiasedness, Benamou-Brenier Straight-Line Optimality, — 1-Step Rec
*File*: `TheoryLab/NNSubRiemannian/A36FlowMatchingAndRectifiedFlow.lean` (651 lines | 5 theorems, 3 lemmas, 5 defs)

```lean
theorem cfm_pythagorean_unbiasedness_and_gradient
    [Fintype ι] [Fintype α] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (pos : ι → α) (u : ι → E) :
    (∀ v : α → E, cfmLoss w pos u v = fmLoss w pos u v + condVar w pos u) ∧
    0 ≤ condVar w pos u ∧
    (∀ v : α → E, condVar w pos u ≤ cfmLoss w pos u v) ∧
    (∀ v : α → E, cfmLoss w pos u v = condVar w pos u ↔
      ∀ a : α, 0 < fiberWeight w pos a → v a = condVel w pos u a) ∧
    (∀ v h : α → E,
      HasDerivAt (fun s : ℝ => cfmLoss w pos u (fun a => v a + s • h a))
        (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫) 0 ∧
      HasDerivAt (fun s : ℝ => fmLoss w pos u (fun a => v a + s • h a))
        (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫) 0) ∧
    (0 < condVar w pos u ↔ ∃ i : ι, 0 < w i ∧ u i ≠ condVel w pos u (pos i))

theorem cfm_linear_interpolant_identity [Fintype ι] [DecidableEq E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x₀ x₁ : ι → E) (t : ℝ) (v : E → E) :
    let xt : ι → E := fun i => (1 - t) • x₀ i + t • x₁ i
    let u : ι → E := fun i => x₁ i - x₀ i
    let img := (Finset.univ.image xt)
    let p : E → ℝ := fun x => ∑ i ∈ Finset.univ.filter (fun i => xt i = x), w i
    let vStar : E → E := fun x => (p x)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i => xt i = x), w i • u i
    (∑ i : ι, w i * ‖v (xt i) - u i‖ ^ 2) =
      (∑ x ∈ img, p x * ‖v x - vStar x‖ ^ 2) +
      (∑ i : ι, w i * ‖vStar (xt i) - u i‖ ^ 2)

theorem benamou_brenier_straight_line_optimality
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (γ γ' : ℝ → E) (x₀ x₁ : E)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hcont : ContinuousOn γ' (Set.Icc (0 : ℝ) 1))
    (h0 : γ 0 = x₀) (h1 : γ 1 = x₁) :
    (∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) =
      ‖x₁ - x₀‖ ^ 2 + ∫ t in (0 : ℝ)..1, ‖γ' t - (x₁ - x₀)‖ ^ 2 ∧
    ‖x₁ - x₀‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2 ∧
    ((∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) = ‖x₁ - x₀‖ ^ 2 ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = (1 - t) • x₀ + t • x₁) ∧
    ‖x₁ - x₀‖ ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ∧
    (∫ t in (0 : ℝ)..1, ‖γ' t‖) ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2

theorem reflow_kinetic_energy_contraction {K : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (w : Fin K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (x₀ x₁ : Fin K → E) (γ γ' : Fin K → ℝ → E) (cVar : ℝ → ℝ)
    (hderiv : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (γ k) (γ' k t) t)
    (hcont : ∀ k, ContinuousOn (γ' k) (Set.Icc (0 : ℝ) 1))
    (hcVar_cont : ContinuousOn cVar (Set.Icc (0 : ℝ) 1))
    (hcVar_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cVar t)
    (hmatch : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ k : Fin K, w k * ‖γ' k t‖ ^ 2 = (∑ k : Fin K, w k * ‖x₁ k - x₀ k‖ ^ 2) - cVar t) :
    let costOrig := ∑ k : Fin K, w k * ‖x₁ k - x₀ k‖ ^ 2
    let costReflow := ∑ k : Fin K, w k * ‖γ k 1 - γ k 0‖ ^ 2
    let bendDeficit := ∑ k : Fin K, w k * ∫ t in (0 : ℝ)..1, ‖γ' k t - (γ k 1 - γ k 0)‖ ^ 2
    let crossDeficit := ∫ t in (0 : ℝ)..1, cVar t
    costReflow + bendDeficit + crossDeficit = costOrig ∧
    costReflow ≤ costOrig ∧
    ((∃ k, 0 < w k ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, γ k t ≠ (1 - t) • γ k 0 + t • γ k 1) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < cVar t) →
      costReflow < costOrig)

theorem l1_vs_l2_cfm_separation_and_a36_witness :
    let e : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![p.1, p.2]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e (-1, 1), e (-1, -1)]
    let x₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e (1, -1), e (1, 1)]
    let x₁' : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e (1, 1), e (1, -1)]
    let xt : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => (1 / 2 : ℝ) • x₀ i + (1 / 2 : ℝ) • x₁ i
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => x₁ i - x₀ i
    let vStar : EuclideanSpace ℝ (Fin 2) := e (2, 0)
    (∀ i : Fin 2, xt i = 0) ∧
    (∑ i : Fin 2, w i * ‖vStar - u i‖ ^ 2) = 4 ∧
    (∀ δ : ℝ, ∑ i : Fin 2, w i * ‖e (2, δ) - u i‖ ^ 2 = 4 + δ ^ 2) ∧
    (∑ i : Fin 2, w i * ‖x₁ i - x₀ i‖ ^ 2) = 8 ∧
    (∑ i : Fin 2, w i * ‖x₁' i - x₀ i‖ ^ 2) = 4 ∧
    (let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e (2 * t - 1, 4 * t * (1 - t))
     let γ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e (2, 4 - 8 * t)
     γ 0 = e (-1, 0) ∧ γ 1 = e (1, 0) ∧
     (∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) = 28 / 3 ∧
     ‖γ 1 - γ 0‖ ^ 2 = 4) ∧
    (let u3 : Fin 3 → ℝ := ![0, 0, 1]
     (∑ i : Fin 3, (1 / 3 : ℝ) * (u3 i - 1 / 3) ^ 2) = 2 / 9 ∧
     (∑ i : Fin 3, (1 / 3 : ℝ) * (u3 i - 0) ^ 2) = 1 / 3 ∧
     (∑ i : Fin 3, (1 / 3 : ℝ) * |u3 i - 0|) = 1 / 3 ∧
     (∑ i : Fin 3, (1 / 3 : ℝ) * |u3 i - 1 / 3|) = 4 / 9)

```

### `A37` — A37 (`A-6` | Level-2 Frontier): Permutation-Invariant Attention vs. Recurrent State-Tracking Separation
*File*: `TheoryLab/NNSubRiemannian/A37AttentionVsRNNStateTracking.lean` (502 lines | 4 theorems, 0 lemmas, 9 defs)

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

### `A38` — A38 (`A-8` | Level-2 Frontier: Equivariant, Geometric, Graph & Multimodal Architectures): — DeepSets `S_n` Equivariance Characterization, Reynolds Group Averaging, GNN Oversmoothin
*File*: `TheoryLab/NNSubRiemannian/A38EquivariantGNNAndWL.lean` (512 lines | 6 theorems, 0 lemmas, 6 defs)

```lean
theorem deepSets_sn_equivariance_iff {n : ℕ} (hn : 2 ≤ n) (W : Matrix (Fin n) (Fin n) ℝ) :
    (∀ (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ), W *ᵥ (x ∘ π) = (W *ᵥ x) ∘ π) ↔
      ∃ a b : ℝ, W = deepSetsMat a b

theorem reynolds_projection_and_closure {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (ρ : G → Matrix (Fin n) (Fin n) ℝ)
    (hρ_mul : ∀ g h, ρ (g * h) = ρ g * ρ h)
    (hρ_one : ρ 1 = 1)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    let Wbar : Matrix (Fin n) (Fin n) ℝ :=
      (1 / (Fintype.card G : ℝ)) • ∑ g : G, ρ g⁻¹ * W * ρ g
    (∀ h : G, Wbar * ρ h = ρ h * Wbar) ∧
    ((∀ h : G, W * ρ h = ρ h * W) → Wbar = W) ∧
    (∀ (f₁ f₂ : (Fin n → ℝ) → (Fin n → ℝ)) (r : (Fin n → ℝ) → ℝ),
      (∀ g x, f₁ (ρ g *ᵥ x) = ρ g *ᵥ f₁ x) →
      (∀ g x, f₂ (ρ g *ᵥ x) = ρ g *ᵥ f₂ x) →
      (∀ g x, r (ρ g *ᵥ x) = r x) →
      (∀ g x, f₂ (f₁ (ρ g *ᵥ x)) = ρ g *ᵥ f₂ (f₁ x)) ∧
      (∀ g x, r (f₁ (ρ g *ᵥ x)) = r (f₁ x)))

theorem gnn_dirichlet_energy_oversmoothing {n : ℕ} (hn : 0 < n)
    (w P : Matrix (Fin n) (Fin n) ℝ)
    (hw_nn : ∀ i j, 0 ≤ w i j) (hw_sym : ∀ i j, w i j = w j i)
    (dMax : ℝ) (hd : ∀ i, ∑ j : Fin n, w i j ≤ dMax)
    (hP_row : P *ᵥ constVec 1 = constVec 1)
    (hP_col : ∀ j, ∑ i : Fin n, P i j = 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hgap : ∀ u : Fin n → ℝ, ∑ i : Fin n, u i = 0 →
      sqNorm (P *ᵥ u) ≤ (1 - γ) ^ 2 * sqNorm u)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h0 : Fin n → ℝ) :
    let step : (Fin n → ℝ) → (Fin n → ℝ) := fun h => (1 - α) • h + α • (P *ᵥ h)
    let c : ℝ := (∑ i : Fin n, h0 i) / (n : ℝ)
    (∀ ℓ : ℕ, ∑ i : Fin n, (step^[ℓ] h0) i = ∑ i : Fin n, h0 i) ∧
    (∀ ℓ : ℕ, sqNorm (step^[ℓ] h0 - constVec c) ≤ (1 - α * γ) ^ (2 * ℓ) * sqNorm (h0 - constVec c)) ∧
    (∀ ℓ : ℕ, dirichletEnergy w (step^[ℓ] h0) ≤
      2 * dMax * (1 - α * γ) ^ (2 * ℓ) * sqNorm (h0 - constVec c)) ∧
    (0 < α * γ → Tendsto (fun ℓ : ℕ => dirichletEnergy w (step^[ℓ] h0)) atTop (nhds 0))

theorem wl1_c6_vs_two_triangles_impossibility {β : Type*} [AddCommMonoid β] :
    (adjC6ᵀ = adjC6 ∧ adj2K3ᵀ = adj2K3) ∧
    ((∀ i : Fin 6, adjC6 i i = 0) ∧ (∀ i : Fin 6, adj2K3 i i = 0)) ∧
    ((∀ i : Fin 6, ∑ j : Fin 6, adjC6 i j = 2) ∧ (∀ i : Fin 6, ∑ j : Fin 6, adj2K3 i j = 2)) ∧
    (∀ (upd : β → β → β) (c₀ : β),
      let mp := fun (A : Matrix (Fin 6) (Fin 6) ℝ) (h : Fin 6 → β) (i : Fin 6) =>
        upd (h i) (∑ j : Fin 6, if A i j = 1 then h j else 0)
      ∀ L : ℕ, ∃ cL : β,
        (∀ i : Fin 6, (mp adjC6)^[L] (fun _ => c₀) i = cL) ∧
        (∀ i : Fin 6, (mp adj2K3)^[L] (fun _ => c₀) i = cL)) ∧
    (Matrix.trace (adjC6 * adjC6 * adjC6) = 0 ∧ Matrix.trace (adj2K3 * adj2K3 * adj2K3) = 12)

theorem clip_modality_gap_invariance {K d : ℕ} (u v : Fin K → Fin d → ℝ) (Δ : Fin d → ℝ)
    (τ : ℝ) (horth : ∀ j : Fin K, dotProduct Δ (v j) = 0) :
    let uShift := fun i => u i + Δ
    let clipLoss := fun (a b : Fin K → Fin d → ℝ) =>
      ∑ i : Fin K, -Real.log
        (Real.exp (dotProduct (a i) (b i) / τ) /
          ∑ j : Fin K, Real.exp (dotProduct (a i) (b j) / τ))
    (∀ i j : Fin K, dotProduct (uShift i) (v j) = dotProduct (u i) (v j)) ∧
    clipLoss uShift v = clipLoss u v

theorem equivariant_gnn_wl_clip_a38_witness :
    (∀ (π : Equiv.Perm (Fin 5)) (x : Fin 5 → ℝ),
      deepSetsMat 2 3 *ᵥ (x ∘ π) = (deepSetsMat 2 3 *ᵥ x) ∘ π) ∧
    (¬ ∀ (π : Equiv.Perm (Fin 5)) (x : Fin 5 → ℝ),
      (fun i j : Fin 5 => if i = 0 ∧ j = 1 then (1 : ℝ) else 0) *ᵥ (x ∘ π) =
        ((fun i j : Fin 5 => if i = 0 ∧ j = 1 then (1 : ℝ) else 0) *ᵥ x) ∘ π) ∧
    (let wK3 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j then 0 else 1
     let PK3 : Matrix (Fin 3) (Fin 3) ℝ := fun _ _ => (1 / 3 : ℝ)
     let step : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun h => (1 / 2 : ℝ) • h + (1 / 2 : ℝ) • (PK3 *ᵥ h)
     ∀ ℓ : ℕ, dirichletEnergy wK3 (step^[ℓ] ![1, -1, 0]) ≤ 8 * (1 / 4 : ℝ) ^ ℓ) ∧
    (let u : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0]]
     let Δ : Fin 3 → ℝ := ![0, 0, 10]
     ∀ i j : Fin 2, dotProduct (u i + Δ) (u j) = dotProduct (u i) (u j))

```

### `A39` — A39 (`A-9` | Level-2 Frontier: Test-Time Compute, Looped / Universal Transformers & Adaptive Depth): — DEQ Fixed-Point Implicit Differentiation & `O(1)`-Memory Neumann Backward, — 
*File*: `TheoryLab/NNSubRiemannian/A39LoopedDEQAndCoTScratchpad.lean` (1107 lines | 5 theorems, 1 lemmas, 15 defs)

```lean
theorem deq_banach_fixed_point_and_implicit_grad
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℝ) (hL0 : 0 ≤ L) (hL1 : L < 1) :
    (∀ f : E → E, (∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) →
      ∃ zStar : E,
        f zStar = zStar ∧
        (∀ z : E, f z = z → z = zStar) ∧
        (∀ z₀ : E, ∀ t : ℕ, ‖f^[t] z₀ - zStar‖ ≤ L ^ t * ‖z₀ - zStar‖) ∧
        (∀ z₀ : E, Tendsto (fun t : ℕ => f^[t] z₀) atTop (nhds zStar)) ∧
        (∀ z : E, ‖z - zStar‖ ≤ ‖f z - z‖ / (1 - L))) ∧
    (∀ z₀ : ℝ, |(L * z₀ - z₀)| / (1 - L) = |z₀ - 0|) ∧
    (∀ J : E →L[ℝ] E, ‖J‖ ≤ L →
      (∀ K : ℕ, ∀ v : E, (1 - J) (neumannSum J K v) = v - (J ^ K) v) ∧
      (∀ K : ℕ, ∀ v : E, neumannSum J K ((1 - J) v) = v - (J ^ K) v) ∧
      (∀ v w : E, (1 - J) w = v →
        ‖w‖ ≤ ‖v‖ / (1 - L) ∧
        (∀ K : ℕ, ‖neumannSum J K v - w‖ ≤ L ^ K / (1 - L) * ‖v‖) ∧
        Tendsto (fun K : ℕ => neumannSum J K v) atTop (nhds w))) ∧
    (∀ (F : E × ℝ → E) (zStar : ℝ → E) (θ₀ : ℝ) (F' : E × ℝ →L[ℝ] E) (dz : E),
      HasFDerivAt F F' (zStar θ₀, θ₀) →
      HasDerivAt zStar dz θ₀ →
      (∀ θ : ℝ, zStar θ = F (zStar θ, θ)) →
      let J := F'.comp (ContinuousLinearMap.inl ℝ E ℝ)
      let b := F' (0, 1)
      (1 - J) dz = b) ∧
    (∀ (pair : E → E → ℝ) (J Jadj : E →L[ℝ] E) (g dz b lamStar : E),
      (∀ x y, pair (Jadj x) y = pair x (J y)) →
      (∀ x y z, pair (x - y) z = pair x z - pair y z) →
      (∀ x y z, pair x (y - z) = pair x y - pair x z) →
      (1 - J) dz = b →
      lamStar = Jadj lamStar + g →
      pair g dz = pair lamStar b)

theorem looped_transformer_linear_solver_and_chebyshev_depth
    {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hU : IsOrthMat U)
    (lam : Fin n → ℝ) (b h₀ : Fin n → ℝ) (lamMin lamMax η : ℝ)
    (hmin_pos : 0 < lamMin) (hmin_le_max : lamMin ≤ lamMax)
    (hlam_lo : ∀ i, lamMin ≤ lam i) (hlam_hi : ∀ i, lam i ≤ lamMax)
    (hη0 : 0 < η) (hη_hi : η < 2 / lamMax) :
    let A := U * Matrix.diagonal lam * U.transpose
    let hStar := (U * Matrix.diagonal (fun i => (lam i)⁻¹) * U.transpose).mulVec b
    let step : (Fin n → ℝ) → (Fin n → ℝ) := fun h => h - η • (A.mulVec h - b)
    let ρ := max |1 - η * lamMin| |1 - η * lamMax|
    A.mulVec hStar = b ∧
    step hStar = hStar ∧
    0 ≤ ρ ∧ ρ < 1 ∧
    (∀ t : ℕ, vecNormSq (step^[t] h₀ - hStar) ≤ ρ ^ (2 * t) * vecNormSq (h₀ - hStar)) ∧
    Tendsto (fun t : ℕ => vecNormSq (step^[t] h₀ - hStar)) atTop (nhds 0) ∧
    (let ηOpt := 2 / (lamMin + lamMax)
     let κ := lamMax / lamMin
     lamMin ≤ lamMax →
       0 < ηOpt ∧ ηOpt < 2 / lamMax ∧
       max |1 - ηOpt * lamMin| |1 - ηOpt * lamMax| = (κ - 1) / (κ + 1) ∧
       (lamMin = lamMax → max |1 - ηOpt * lamMin| |1 - ηOpt * lamMax| = 0)) ∧
    (∀ t : ℕ, ∀ θ : ℝ, chebLoop t (Real.cos θ) = Real.cos ((2 ^ t : ℝ) * θ)) ∧
    (∀ t : ℕ, (chebPoly t).natDegree = 2 ^ t ∧ ∀ x : ℝ, (chebPoly t).eval x = chebLoop t x)

theorem cot_scratchpad_parity_and_bellman_ford :
    (∀ (d : ℕ) (x : Fin d → Bool), scratchpadParity x = paritySign x) ∧
    (∀ (d : ℕ), 2 ≤ d → ∀ (w₀ : ℝ) (w : Fin d → ℝ),
      (2 : ℝ)⁻¹ ^ d * ∑ x : Fin d → Bool,
        (w₀ + ∑ i : Fin d, w i * bitSign (x i) - paritySign x) ^ 2 =
      w₀ ^ 2 + ∑ i : Fin d, w i ^ 2 + 1) ∧
    (∀ (n : ℕ) (w : Fin n → Fin n → WithTop ℝ) (src : Fin n),
      (∀ u v, 0 ≤ w u v) → (∀ u, w u u = 0) →
      (∀ t v, bfDist w src (t + 1) v ≤ bfDist w src t v) ∧
      (∀ (t : ℕ) (v : Fin n), t ≥ 1 →
        (∀ p : List (Fin n), p.length ≤ t - 1 → bfDist w src t v ≤ walkCost w src v p)) ∧
      (∀ (hn : 1 ≤ n) (t : ℕ) (v : Fin n), n - 1 ≤ t →
        bfDist w src t v = bfDist w src (n - 1) v)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let w : Fin n → Fin n → WithTop ℝ := fun u v =>
        if u = v then 0 else if u.val + 1 = v.val then (1 : WithTop ℝ) else ⊤
      (∀ t : ℕ, t < n - 1 → bfDist w ⟨0, by omega⟩ t ⟨n - 1, by omega⟩ = ⊤) ∧
      bfDist w ⟨0, by omega⟩ (n - 1) ⟨n - 1, by omega⟩ = ((n - 1 : ℕ) : WithTop ℝ))

theorem adaptive_depth_halting_compute_tradeoff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q tE tH L ε : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (htE0 : 0 < tE) (htEH : tE < tH)
    (hL0 : 0 ≤ L) (hL1 : L < 1) :
    tH - actAvgCompute q tE tH = (tH - tE) * (1 - q) ∧
    actAvgCompute q tE tH < tH ∧
    1 - actAvgCompute q tE tH / tH = (1 - q) * (1 - tE / tH) ∧
    0 < 1 - actAvgCompute q tE tH / tH ∧
    1 - actAvgCompute q tE tH / tH < 1 ∧
    (∀ (f : E → E) (zStar z₀ : E) (t : ℕ),
      (∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) →
      f zStar = zStar →
      ‖f^[t + 1] z₀ - f^[t] z₀‖ ≤ (1 - L) * ε →
      ‖f^[t] z₀ - zStar‖ ≤ ε)

theorem looped_deq_cot_a39_witness :
    (|(1 / 2 : ℝ) * 4 - 4| / (1 - 1 / 2) = |(4 : ℝ) - 0|) ∧
    (let J : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then (if i = 0 then 1 / 2 else -1 / 3) else 0
     let g : Fin 2 → ℝ := ![1, 1]
     let b : Fin 2 → ℝ := ![1, 2]
     let dz : Fin 2 → ℝ := ![2, 3 / 2]
     let lam : Fin 2 → ℝ := ![2, 3 / 4]
     (∀ i, dz i - ∑ j, J i j * dz j = b i) ∧
     (∀ i, lam i = (∑ j, J j i * lam j) + g i) ∧
     (∑ i, g i * dz i = 7 / 2 ∧ ∑ i, lam i * b i = 7 / 2)) ∧
    (max |(1 : ℝ) - (1 / 2) * 1| |(1 : ℝ) - (1 / 2) * 3| = 1 / 2) ∧
    ((chebPoly 3).natDegree = 8 ∧ ∀ θ : ℝ, chebLoop 3 (Real.cos θ) = Real.cos (8 * θ)) ∧
    ((∀ x : Fin 8 → Bool, scratchpadParity x = paritySign x) ∧
     (∀ (w₀ : ℝ) (w : Fin 8 → ℝ),
       1 ≤ (2 : ℝ)⁻¹ ^ 8 * ∑ x : Fin 8 → Bool,
         (w₀ + ∑ i : Fin 8, w i * bitSign (x i) - paritySign x) ^ 2)) ∧
    (let w : Fin 4 → Fin 4 → WithTop ℝ := fun u v =>
       if u = v then 0 else if u.val + 1 = v.val then (1 : WithTop ℝ) else ⊤
     bfDist w 0 2 3 = ⊤ ∧ bfDist w 0 3 3 = (3 : WithTop ℝ)) ∧
    (actAvgCompute (1 / 5) 2 10 = 18 / 5 ∧
      10 - actAvgCompute (1 / 5) 2 10 = 32 / 5 ∧
      1 - actAvgCompute (1 / 5) 2 10 / 10 = 16 / 25)

```

### `A40` — A40 (`A-7` | Level-2 Deepening toward `SOLID`: Generative Models & Continuous-Time Flows): — Exact Tweedie Formula, Hyvärinen Score-Matching Equivalence, Probability-Flow ODE Conti
*File*: `TheoryLab/NNSubRiemannian/A40ScoreMatchingTweedieAndPFODE.lean` (615 lines | 4 theorems, 0 lemmas, 14 defs)

```lean
theorem tweedie_formula_and_score_velocity_bridge :
    (∀ {K : ℕ} (w μ : Fin K → ℝ) (α α' σ σ' x : ℝ),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k → α ≠ 0 → 0 < σ →
      HasDerivAt (fun y => Real.log (gmmPdf w μ α σ y)) (gmmScore w μ α σ x) x ∧
      gmmPostMean w μ α σ x = (x + σ ^ 2 * gmmScore w μ α σ x) / α ∧
      gmmVel w μ α α' σ σ' x = (α' / α) * x - σ * (σ' - (α' / α) * σ) * gmmScore w μ α σ x) ∧
    (∀ {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (α σ : ℝ) (x : Fin d → ℝ) (i : Fin d),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k → α ≠ 0 → 0 < σ →
      HasDerivAt (fun t => Real.log (gmmKerD w μ α σ (Function.update x i t)))
        (gmmScoreD w μ α σ x i) (x i) ∧
      gmmPostMeanD w μ α σ x i = (x i + σ ^ 2 * gmmScoreD w μ α σ x i) / α)

theorem esm_dsm_ism_equivalence :
    (∀ {K : ℕ} (w μ : Fin K → ℝ) (α σ x sVal : ℝ),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k → 0 < σ →
      dsmIntegrand w μ α σ x sVal =
        gmmPdf w μ α σ x * (sVal - gmmScore w μ α σ x) ^ 2 + gmmCondScoreVar w μ α σ x ∧
      0 ≤ gmmCondScoreVar w μ α σ x ∧
      gmmCondScoreVar w μ α σ x ≤ dsmIntegrand w μ α σ x sVal ∧
      (dsmIntegrand w μ α σ x sVal = gmmCondScoreVar w μ α σ x ↔ sVal = gmmScore w μ α σ x)) ∧
    (∀ (p score s s' : ℝ → ℝ) (a b : ℝ),
      (∀ x, HasDerivAt p (p x * score x) x) →
      (∀ x, HasDerivAt s (s' x) x) →
      Continuous p → Continuous score → Continuous s → Continuous s' →
      (∫ x in a..b, p x * (s x - score x) ^ 2) =
        (∫ x in a..b, p x * (s x ^ 2 + 2 * s' x)) +
        (∫ x in a..b, p x * score x ^ 2) - 2 * (p b * s b - p a * s a)) ∧
    (∀ (p s : ℝ → ℝ),
      Tendsto (fun R : ℝ => p R * s R) atTop (nhds 0) →
      Tendsto (fun R : ℝ => p (-R) * s (-R)) atTop (nhds 0) →
      Tendsto (fun R : ℝ => 2 * (p R * s R - p (-R) * s (-R))) atTop (nhds 0))

theorem pfode_continuity_and_vp_fokker_planck_pde :
    (∀ {K : ℕ} (w μ : Fin K → ℝ) (α σ : ℝ → ℝ) (α' σ' t x : ℝ),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k →
      HasDerivAt α α' t → HasDerivAt σ σ' t → 0 < σ t →
      ∃ pt dxvp : ℝ,
        HasDerivAt (fun τ => gmmPdf w μ (α τ) (σ τ) x) pt t ∧
        HasDerivAt (fun y => gmmVel w μ (α t) α' (σ t) σ' y * gmmPdf w μ (α t) (σ t) y) dxvp x ∧
        pt + dxvp = 0) ∧
    (∀ {K : ℕ} (w μ : Fin K → ℝ) (β t x : ℝ),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k → 0 < β → 0 < t →
      let α := vpAlpha β t
      let σ := vpSigma β t
      let α' := -(1 / 2) * β * α
      let σ' := (1 / 2) * β * α ^ 2 / σ
      HasDerivAt (vpAlpha β) α' t ∧
      HasDerivAt (vpSigma β) σ' t ∧
      α ^ 2 + σ ^ 2 = 1 ∧
      σ * (σ' - (α' / α) * σ) = (1 / 2) * β ∧
      gmmVel w μ α α' σ σ' x = -(1 / 2) * β * (x + gmmScore w μ α σ x) ∧
      ∃ pt ddrift ddiff : ℝ,
        HasDerivAt (fun τ => gmmPdf w μ (vpAlpha β τ) (vpSigma β τ) x) pt t ∧
        HasDerivAt (fun y => (1 / 2) * β * y * gmmPdf w μ α σ y) ddrift x ∧
        HasDerivAt (fun y => ∑ k : Fin K, w k * (-((y - α * μ k) / σ ^ 2) * gauss1d (α * μ k) σ y))
          ddiff x ∧
        pt = ddrift + (1 / 2) * β * ddiff) ∧
    (∀ (α σ : ℝ), 0 < α → 0 < σ →
      0 < snrFlowTime α σ ∧ snrFlowTime α σ < 1 ∧
      snrFlowTime α σ / (1 - snrFlowTime α σ) = α / σ)

theorem score_tweedie_pfode_a40_witness :
    (∀ α σ x : ℝ, α ≠ 0 → 0 < σ →
      let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let μ : Fin 2 → ℝ := ![-1, 1]
      gmmPostMean w μ α σ x = Real.tanh (α * x / σ ^ 2) ∧
      gmmScore w μ α σ x = (-x + α * Real.tanh (α * x / σ ^ 2)) / σ ^ 2) ∧
    (gmmScore ![1 / 2, 1 / 2] ![-1, 1] 1 1 0 = 0 ∧
      gmmPostMean ![1 / 2, 1 / 2] ![-1, 1] 1 1 0 = 0 ∧
      gmmCondScoreVar ![1 / 2, 1 / 2] ![-1, 1] 1 1 0 =
        gmmPdf ![1 / 2, 1 / 2] ![-1, 1] 1 1 0) ∧
    (snrFlowTime 3 1 = 3 / 4 ∧ snrFlowTime 3 1 / (1 - snrFlowTime 3 1) = 3)

```

### `A41` — A41 (`A-8` | Level-2 Deepening toward `SOLID`: Equivariant, Geometric, Graph & Multimodal Architectures): — `SO(2)`/`SO(3)` Schur Equivariance & Cross-Product Parity Separation, — 
*File*: `TheoryLab/NNSubRiemannian/A41SO3SchurAPPNP2WLAndProcrustes.lean` (883 lines | 4 theorems, 0 lemmas, 13 defs)

```lean
theorem so2_and_so3_equivariance_schur_law :
    (∀ W : Matrix (Fin 2) (Fin 2) ℝ,
      ((∀ θ : ℝ, W * rot2 θ = rot2 θ * W) ↔ ∃ a b : ℝ, W = a • 1 + b • J2) ∧
      ((W * J2 = J2 * W) ↔ ∃ a b : ℝ, W = a • 1 + b • J2)) ∧
    ((Rx3ᵀ * Rx3 = 1 ∧ Rx3.det = 1) ∧
     (Ry3ᵀ * Ry3 = 1 ∧ Ry3.det = 1) ∧
     (Rz3ᵀ * Rz3 = 1 ∧ Rz3.det = 1)) ∧
    (∀ W : Matrix (Fin 3) (Fin 3) ℝ,
      ((∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 → W * R = R * W) ↔
        ∃ c : ℝ, W = c • 1) ∧
      ((W * Rx3 = Rx3 * W ∧ W * Ry3 = Ry3 * W ∧ W * Rz3 = Rz3 * W) ↔
        ∃ c : ℝ, W = c • 1)) ∧
    (∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 →
      (∀ u v : Fin 3 → ℝ, dotProduct (R *ᵥ u) (R *ᵥ v) = dotProduct u v) ∧
      (R.det = 1 →
        (∀ u v : Fin 3 → ℝ, cross3 (R *ᵥ u) (R *ᵥ v) = R *ᵥ cross3 u v) ∧
        (∀ w u v : Fin 3 → ℝ,
          (Matrix.of ![R *ᵥ w, R *ᵥ u, R *ᵥ v]).det = (Matrix.of ![w, u, v]).det))) ∧
    (let P : Matrix (Fin 3) (Fin 3) ℝ := -(1 : Matrix (Fin 3) (Fin 3) ℝ)
     Pᵀ * P = 1 ∧ P.det = -1 ∧
     (∀ u v : Fin 3 → ℝ,
       cross3 (P *ᵥ u) (P *ᵥ v) = cross3 u v ∧ P *ᵥ cross3 u v = -(cross3 u v)))

theorem appnp_teleport_anti_oversmoothing_and_2wl_separation :
    (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (h₀ : Fin n → ℝ),
      (∀ t : ℕ, (appnpStep α P h₀)^[t] h₀ =
        ((1 - α) ^ t) • (P ^ t *ᵥ h₀) +
        α • ∑ k ∈ Finset.range t, ((1 - α) ^ k) • (P ^ k *ᵥ h₀)) ∧
      (0 < α → α ≤ 1 → (∀ u : Fin n → ℝ, sqNorm (P *ᵥ u) ≤ sqNorm u) →
        ∃ hStar : Fin n → ℝ,
          appnpStep α P h₀ hStar = hStar ∧
          (∀ h', appnpStep α P h₀ h' = h' → h' = hStar) ∧
          (∀ t : ℕ, sqNorm ((appnpStep α P h₀)^[t] h₀ - hStar) ≤
            (1 - α) ^ (2 * t) * sqNorm (h₀ - hStar)) ∧
          Tendsto (fun t : ℕ => sqNorm ((appnpStep α P h₀)^[t] h₀ - hStar)) atTop (nhds 0))) ∧
    (∀ {n : ℕ} (hn : 0 < n) (w : Matrix (Fin n) (Fin n) ℝ) (hw_nn : ∀ i j, 0 ≤ w i j)
      (α β : ℝ), 0 < α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
      ∀ h₀ : Fin n → ℝ,
        let r := (1 - α) * (1 - β)
        let lamStar := α / (1 - r)
        let P := completeProp n β
        (α ≤ lamStar ∧ lamStar ≤ 1) ∧
        (∀ t : ℕ, dirichletEnergy w ((appnpStep α P h₀)^[t] h₀) =
          (lamStar + (1 - lamStar) * r ^ t) ^ 2 * dirichletEnergy w h₀) ∧
        (∀ t : ℕ, α ^ 2 * dirichletEnergy w h₀ ≤
          dirichletEnergy w ((appnpStep α P h₀)^[t] h₀)) ∧
        Tendsto (fun t : ℕ => dirichletEnergy w ((appnpStep α P h₀)^[t] h₀))
          atTop (nhds (lamStar ^ 2 * dirichletEnergy w h₀))) ∧
    ((∀ A : Matrix (Fin 6) (Fin 6) ℝ, A.IsSymm → wl2TriCount A = Matrix.trace (A * A * A)) ∧
     (∀ i j : Fin 6, adjC6 i j = 1 → wl2Common adjC6 i j = 0) ∧
     (∀ i j : Fin 6, adj2K3 i j = 1 → wl2Common adj2K3 i j = 1) ∧
     wl2TriCount adjC6 = 0 ∧ wl2TriCount adj2K3 = 12)

theorem symmetric_clip_gap_and_orthogonal_procrustes :
    (∀ {m d : ℕ} (u v : Fin m → Fin d → ℝ) (ΔI ΔT : Fin d → ℝ) (c : ℝ),
      (∀ j : Fin m, dotProduct ΔI (v j) = 0) →
      (∀ i : Fin m, dotProduct ΔT (u i) = 0) →
      dotProduct ΔI ΔT = c →
      let S := fun i j => dotProduct (u i) (v j)
      let S' := fun i j => dotProduct (u i + ΔI) (v j + ΔT)
      (∀ i j, S' i j = S i j + c) ∧
      (∀ i j, smax (S' i) j = smax (S i) j) ∧
      (∀ j i, smax (fun k => S' k j) i = smax (fun k => S k j) i) ∧
      symClipLoss S' = symClipLoss S) ∧
    (∀ {d : ℕ} (QStar S : Matrix (Fin d) (Fin d) ℝ),
      QStarᵀ * QStar = 1 →
      S.IsHermitian →
      (∀ x : Fin d → ℝ, 0 ≤ dotProduct x (S *ᵥ x)) →
      let A := QStar * S
      ∀ Q : Matrix (Fin d) (Fin d) ℝ, Qᵀ * Q = 1 →
        Matrix.trace (Qᵀ * A) ≤ Matrix.trace S ∧
        Matrix.trace (QStarᵀ * A) = Matrix.trace S ∧
        ((∀ x : Fin d → ℝ, x ≠ 0 → 0 < dotProduct x (S *ᵥ x)) →
          (Matrix.trace (Qᵀ * A) = Matrix.trace S ↔ Q = QStar)))

theorem equivariant_appnp_wl2_clip_a41_witness :
    ((∀ θ : ℝ, ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (4 : ℝ) • J2) * rot2 θ =
        rot2 θ * ((3 : ℝ) • 1 + (4 : ℝ) • J2)) ∧
     Matrix.diagonal (![2, 1] : Fin 2 → ℝ) * J2 ≠ J2 * Matrix.diagonal ![2, 1]) ∧
    (Matrix.diagonal (![1, 1, 2] : Fin 3 → ℝ) * Rx3 ≠ Rx3 * Matrix.diagonal ![1, 1, 2] ∧
     cross3 (Rz3 *ᵥ ![1, 0, 0]) (Rz3 *ᵥ ![0, 1, 0]) = Rz3 *ᵥ cross3 ![1, 0, 0] ![0, 1, 0] ∧
     cross3 ((-(1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ![1, 0, 0])
            ((-(1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ![0, 1, 0]) ≠
       (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ cross3 ![1, 0, 0] ![0, 1, 0]) ∧
    (let wK3 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j then 0 else 1
     let h₀ : Fin 3 → ℝ := ![1, -1, 0]
     dirichletEnergy wK3 h₀ = 6 ∧
     (∀ t : ℕ, 1 ≤ t → dirichletEnergy wK3 ((appnpStep (1 / 2) (completeProp 3 1) h₀)^[t] h₀) = 3 / 2) ∧
     (∀ t : ℕ, (8 / 3 : ℝ) ≤ dirichletEnergy wK3 ((appnpStep (1 / 2) (completeProp 3 (1 / 2)) h₀)^[t] h₀))) ∧
    (adjC6 0 1 = 1 ∧ adj2K3 0 1 = 1 ∧
     wl2Common adjC6 0 1 = 0 ∧ wl2Common adj2K3 0 1 = 1 ∧
     wl2TriCount adjC6 = 0 ∧ wl2TriCount adj2K3 = 12) ∧
    (let u : Fin 2 → Fin 4 → ℝ := ![![1, 0, 0, 0], ![0, 1, 0, 0]]
     let v : Fin 2 → Fin 4 → ℝ := ![![1, 0, 0, 0], ![0, 1, 0, 0]]
     let ΔI : Fin 4 → ℝ := ![0, 0, 5, 0]
     let ΔT : Fin 4 → ℝ := ![0, 0, 5, 7]
     (∀ i j, dotProduct (u i + ΔI) (v j + ΔT) = dotProduct (u i) (v j) + 25) ∧
     symClipLoss (fun i j => dotProduct (u i + ΔI) (v j + ΔT)) =
       symClipLoss (fun i j => dotProduct (u i) (v j))) ∧
    (let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
     let A : Matrix (Fin 2) (Fin 2) ℝ := J2 * S
     Matrix.trace (J2ᵀ * A) = 4 ∧
     Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * A) = 0 ∧
     Matrix.trace ((Matrix.diagonal (![1, -1] : Fin 2 → ℝ))ᵀ * A) = 0 ∧
     (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Qᵀ * Q = 1 →
       Matrix.trace (Qᵀ * A) ≤ 4 ∧ (Matrix.trace (Qᵀ * A) = 4 ↔ Q = J2)))

```

### `A42` — A42 (`A-6` | Level-2 Deepening): Dyck-1 / `a^n b^n` vs. Finite-State Automata, Associative Recall & `IP₂` Lindsey Communication Lower Bound, and Telgarsky ReLU Sawtooth Depth–Width
*File*: `TheoryLab/NNSubRiemannian/A42DyckAssociativeRecallIP2AndTelgarsky.lean` (1555 lines | 4 theorems, 0 lemmas, 29 defs)

```lean
theorem causal_attention_dyck1_anbn_vs_fsa :
    (∀ t : ℕ, layer1Bos t = 1 / ((t + 1 : ℕ) : ℝ)) ∧
    (∀ w : List Bool,
      (dyckScore w = 0 ↔ isDyck1 w) ∧
      (dyckScoreSum w = 0 ↔ isDyck1 w) ∧
      (¬ isDyck1 w →
        1 / ((w.length + 1 : ℕ) : ℝ) ≤ dyckScoreSum w ∧
        1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ dyckScore w)) ∧
    (∀ w : List Bool,
      (anbnScore w = 0 ↔ isAnBn w) ∧
      (anbnScoreSum w = 0 ↔ isAnBn w) ∧
      (¬ isAnBn w →
        1 / ((w.length + 1 : ℕ) : ℝ) ≤ anbnScoreSum w ∧
        1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ anbnScore w)) ∧
    (∀ (Q : ℕ) (step : Fin Q → Bool → Fin Q) (q₀ : Fin Q) (accept : Fin Q → Bool),
      ¬ (∀ w : List Bool, accept (w.foldl step q₀) = true ↔ isDyck1 w) ∧
      ¬ (∀ w : List Bool, accept (w.foldl step q₀) = true ↔ isAnBn w))

theorem associative_recall_and_ip2_lindsey_lower_bound (k : ℕ) :
    (∀ (M : ℕ) (enc : (Fin k → Bool) → Fin M) (dec : Fin M → Fin k → Bool),
      (kvExactRecallGood enc dec).card ≤ M ∧
      ((kvExactRecallGood enc dec).card : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ) / ((2 ^ k : ℕ) : ℝ) ∧
      ((∀ v : Fin k → Bool, dec (enc v) = v) → 2 ^ k ≤ M)) ∧
    (∀ (hk : 2 ≤ k) (δ : ℝ), 0 < δ → δ < 1 →
      ∀ β : ℝ, Real.log ((((k : ℝ) - 1) * (1 - δ)) / δ) ≤ β →
        1 - δ ≤ softmaxMatchWeight k β) ∧
    (∀ (hk : 1 ≤ k), 2 / 3 ≤ softmaxMatchWeight k (Real.log (2 * (k : ℝ)))) ∧
    ((hadamard k).transpose = hadamard k ∧
     (hadamard k).transpose * hadamard k = ((2 ^ k : ℕ) : ℝ) • 1 ∧
     (hadamard k).rank = 2 ^ k ∧
     ∀ (u v : (Fin k → Bool) → ℝ),
       (∑ x, ∑ y, u x * hadamard k x y * v y) ^ 2 ≤
         ((2 ^ k : ℕ) : ℝ) * (∑ x, u x ^ 2) * (∑ y, v y ^ 2)) ∧
    (∀ (M R : ℕ) (p : ℝ), 1 / 2 ≤ p →
      ∀ (μ : Fin R → ℝ)
        (q : Fin R → (Fin k → Bool) → Fin M → ℝ)
        (out : Fin R → Fin M → (Fin k → Bool) → ℝ),
        (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
        (∀ r x m, 0 ≤ q r x m) → (∀ r x, ∑ m, q r x m = 1) →
        (∀ r m y, |out r m y| ≤ 1) →
        (2 * p - 1) * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
          ∑ r, μ r * (∑ x, ∑ y, hadamard k x y * (∑ m, q r x m * out r m y)) →
        (2 * p - 1) ^ 2 * ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ)) ∧
    (∀ (M : ℕ) (p : ℝ), 1 / 2 ≤ p →
      ∀ (msg : (Fin k → Bool) → Fin M) (out : Fin M → (Fin k → Bool) → ℝ),
        (∀ m y, out m y = 1 ∨ out m y = -1) →
        p * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
          ((Finset.univ.filter (fun z : (Fin k → Bool) × (Fin k → Bool) =>
            out (msg z.1) z.2 = hadamard k z.1 z.2)).card : ℝ) →
        (2 * p - 1) ^ 2 * ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ)) ∧
    (∀ (r : ℕ) (A B p : ℝ), 0 ≤ A → 0 ≤ B → 1 / 2 ≤ p →
      ∀ (a b : (Fin k → Bool) → Fin r → ℝ),
        (∀ x, ∑ j, (a x j) ^ 2 ≤ A ^ 2) →
        (∀ y, ∑ j, (b y j) ^ 2 ≤ B ^ 2) →
        (2 * p - 1) * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
          ∑ x, ∑ y, hadamard k x y * (∑ j, a x j * b y j) →
        (2 * p - 1) * Real.sqrt ((2 ^ k : ℕ) : ℝ) ≤ A * B)

theorem telgarsky_relu_sawtooth_depth_width_separation (L : ℕ) (hL : 1 ≤ L) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, sawtooth L x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ m : ℕ, m ≤ 2 ^ L → sawtooth L ((m : ℝ) / ((2 ^ L : ℕ) : ℝ)) = if Even m then 0 else 1) ∧
    (∀ (K : ℕ), K < 2 ^ (L - 1) →
      ∀ (a w b : Fin K → ℝ) (c : ℝ),
        ∃ m : ℕ, m ≤ 2 ^ L ∧
          (m : ℝ) / ((2 ^ L : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 / 2 : ℝ) ≤ |shallowReLU a w b c ((m : ℝ) / ((2 ^ L : ℕ) : ℝ)) -
            sawtooth L ((m : ℝ) / ((2 ^ L : ℕ) : ℝ))|)

theorem expressivity_a42_witness :
    let w1 := [true, true, false, false]
    let w2 := [true, false, true, false]
    let w3 := [false, true]
    (isDyck1 w1 ∧ isAnBn w1 ∧ dyckScore w1 = 0 ∧ anbnScore w1 = 0) ∧
    (isDyck1 w2 ∧ ¬ isAnBn w2 ∧ dyckScore w2 = 0 ∧ (1 / 25 : ℝ) ≤ anbnScore w2) ∧
    (¬ isDyck1 w3 ∧ ¬ isAnBn w3 ∧ (1 / 9 : ℝ) ≤ dyckScore w3 ∧ (1 / 9 : ℝ) ≤ anbnScore w3) ∧
    (∀ (M : ℕ) (enc : (Fin 4 → Bool) → Fin M) (dec : Fin M → Fin 4 → Bool),
      M < 16 → ((kvExactRecallGood enc dec).card : ℝ) / 16 < 1) ∧
    ((9 / 10 : ℝ) < softmaxMatchWeight 4 4) ∧
    ((hadamard 3).transpose * hadamard 3 = (8 : ℝ) • 1 ∧ (hadamard 3).rank = 8 ∧
      (∀ (M R : ℕ) (μ : Fin R → ℝ)
        (q : Fin R → (Fin 3 → Bool) → Fin M → ℝ)
        (out : Fin R → Fin M → (Fin 3 → Bool) → ℝ),
        (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
        (∀ r x m, 0 ≤ q r x m) → (∀ r x, ∑ m, q r x m = 1) →
        (∀ r m y, |out r m y| ≤ 1) →
        (1 / 2 : ℝ) * 64 ≤
          ∑ r, μ r * (∑ x, ∑ y, hadamard 3 x y * (∑ m, q r x m * out r m y)) →
        (2 : ℝ) ≤ (M : ℝ)) ∧
      (∀ (r : ℕ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
        ∀ (a b : (Fin 3 → Bool) → Fin r → ℝ),
        (∀ x, ∑ j, (a x j) ^ 2 ≤ A ^ 2) →
        (∀ y, ∑ j, (b y j) ^ 2 ≤ B ^ 2) →
        (1 / 2 : ℝ) * 64 ≤ ∑ x, ∑ y, hadamard 3 x y * (∑ j, a x j * b y j) →
        Real.sqrt 2 ≤ A * B)) ∧
    (∀ (K : ℕ), K < 8 → ∀ (a w b : Fin K → ℝ) (c : ℝ),
      ∃ m : ℕ, m ≤ 16 ∧ (1 / 2 : ℝ) ≤ |shallowReLU a w b c ((m : ℝ) / 16) - sawtooth 4 ((m : ℝ) / 16)|) ∧
    (∀ (K : ℕ), K < 512 → ∀ (a w b : Fin K → ℝ) (c : ℝ),
      ∃ m : ℕ, m ≤ 1024 ∧ (1 / 2 : ℝ) ≤ |shallowReLU a w b c ((m : ℝ) / 1024) - sawtooth 10 ((m : ℝ) / 1024)|)

```

### `A43` — A43 (`A-9` | Level-2 Deepening): Contractive DEQ Parameter Sensitivity, — Anchored vs. Collapsing Looped Attention & PonderNet Geometric Halting Budget Law
*File*: `TheoryLab/NNSubRiemannian/A43DEQSensitivityAnchoredAttentionAndPonderNet.lean` (849 lines | 4 theorems, 0 lemmas, 10 defs)

```lean
theorem contractive_deq_param_sensitivity_and_ift
    {Θ E : Type*} [SeminormedAddCommGroup Θ] [SeminormedAddCommGroup E]
    (f : Θ → E → E) (zStar : Θ → E) {L Lθ : ℝ}
    (hL0 : 0 ≤ L) (hL1 : L < 1) (hLθ : 0 ≤ Lθ)
    (hcontr : ∀ θ z₁ z₂, ‖f θ z₁ - f θ z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip : ∀ θ₁ θ₂ z, ‖f θ₁ z - f θ₂ z‖ ≤ Lθ * ‖θ₁ - θ₂‖)
    (hfix : ∀ θ, f θ (zStar θ) = zStar θ) :
    (∀ θ z, f θ z = z → ‖z - zStar θ‖ = 0) ∧
    (∀ θ₁ θ₂, ‖zStar θ₁ - zStar θ₂‖ ≤ (Lθ / (1 - L)) * ‖θ₁ - θ₂‖) ∧
    (∀ θ₁ θ₂ (k : ℕ),
      ‖(f θ₂)^[k] (zStar θ₁) - zStar θ₂‖ ≤ L ^ k * ((Lθ / (1 - L)) * ‖θ₁ - θ₂‖)) ∧
    (∀ (θ : ℕ → Θ) (z : ℕ → E) (η G : ℝ), 0 ≤ η → 0 ≤ G →
      (∀ t, z (t + 1) = f (θ (t + 1)) (z t)) →
      (∀ t, ‖θ (t + 1) - θ t‖ ≤ η * G) →
      ∀ t : ℕ, ‖z t - zStar (θ t)‖ ≤
        L ^ t * ‖z 0 - zStar (θ 0)‖ + Lθ * η * G / (1 - L) ^ 2) ∧
    (∀ θ₁ θ₂, 0 < ‖θ₁ - θ₂‖ → ‖zStar θ₁ - zStar θ₂‖ / ‖θ₁ - θ₂‖ ≤ Lθ / (1 - L)) ∧
    (∀ (g : ℝ → ℝ) (J b θ h : ℝ), J ≠ 1 → h ≠ 0 →
      (∀ u, g u = J * g u + u * b) →
      (g (θ + h) - g θ) / h = (1 - J)⁻¹ * b)

theorem looped_attention_anchoring_vs_collapse
    {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hAnn : ∀ i j, 0 ≤ A i j) (hArow : ∀ i, ∑ j : Fin n, A i j = 1) :
    (∀ γ : ℝ, 0 < γ → (∀ i j, γ ≤ A i j) →
      (n : ℝ) * γ ≤ 1 ∧
      (∀ v : Fin n → ℝ, vecSpan hn (attnMul A v) ≤ (1 - (n : ℝ) * γ) * vecSpan hn v) ∧
      (∀ h0 : Fin n → ℝ, ∀ t : ℕ,
        vecSpan hn ((attnMul A)^[t] h0) ≤ (1 - (n : ℝ) * γ) ^ t * vecSpan hn h0) ∧
      (∀ h0 : Fin n → ℝ, Tendsto (fun t : ℕ => vecSpan hn ((attnMul A)^[t] h0)) atTop (𝓝 0))) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 →
      (∀ h0 v₁ v₂ : Fin n → ℝ,
        supNorm hn (fun i => anchorStep α A h0 v₁ i - anchorStep α A h0 v₂ i) ≤
          (1 - α) * supNorm hn (fun i => v₁ i - v₂ i)) ∧
      (∀ h0 hStar v0 : Fin n → ℝ, anchorStep α A h0 hStar = hStar →
        (∀ t : ℕ, supNorm hn (fun i => (anchorStep α A h0)^[t] v0 i - hStar i) ≤
          (1 - α) ^ t * supNorm hn (fun i => v0 i - hStar i)) ∧
        Tendsto (fun t : ℕ => supNorm hn (fun i => (anchorStep α A h0)^[t] v0 i - hStar i))
          atTop (𝓝 0)) ∧
      (∀ h0 h0' hStar hStar' : Fin n → ℝ,
        anchorStep α A h0 hStar = hStar →
        anchorStep α A h0' hStar' = hStar' →
        (α / (2 - α)) * supNorm hn (fun i => h0 i - h0' i) ≤
          supNorm hn (fun i => hStar i - hStar' i))) ∧
    (∀ α β : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
      let Alazy : Matrix (Fin n) (Fin n) ℝ :=
        fun i j => (if i = j then 1 - β else 0) + β / (n : ℝ)
      let c := fun t : ℕ => α / (α + β - α * β) +
        (1 - α / (α + β - α * β)) * ((1 - α) * (1 - β)) ^ t
      (∀ h0 : Fin n → ℝ,
        (α = 0 → ∀ t : ℕ, dirEnergy ((attnMul Alazy)^[t] h0) = (1 - β) ^ (2 * t) * dirEnergy h0) ∧
        (0 < α → ∀ t : ℕ, 0 < α + β - α * β →
          dirEnergy ((anchorStep α Alazy h0)^[t] h0) = (c t) ^ 2 * dirEnergy h0 ∧
          α ^ 2 * dirEnergy h0 ≤ dirEnergy ((anchorStep α Alazy h0)^[t] h0))))

theorem pondernet_geometric_halting_budget_and_kl_reg :
    (∀ (lam : ℕ → ℝ) (N : ℕ),
      (∑ k ∈ Finset.range N, ponderProb lam k) + ponderSurvive lam N = 1) ∧
    (∀ (lam : ℕ → ℝ), (∀ k, 0 ≤ lam k ∧ lam k ≤ 1) →
      ∀ N : ℕ, 0 ≤ ponderSurvive lam N ∧ ponderSurvive lam N ≤ 1 ∧
        ∀ k, 0 ≤ ponderProb lam k) ∧
    (∀ (p : ℝ), 0 < p → p ≤ 1 →
      (∀ k : ℕ, ponderSurvive (fun _ => p) k = (1 - p) ^ k) ∧
      (∀ N : ℕ,
        (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => p) k) +
          (N : ℝ) * (1 - p) ^ N = (1 - (1 - p) ^ N) / p) ∧
      Tendsto (fun N : ℕ =>
        ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => p) k) atTop (𝓝 (1 / p))) ∧
    (∀ (lam : ℕ → ℝ) (pPrior : ℝ) (N : ℕ),
      0 < pPrior → pPrior < 1 →
      (∀ k, 0 ≤ lam k ∧ lam k < 1) →
      let klTot := ∑ k ∈ Finset.range N, ponderSurvive lam k * bernKL (lam k) pPrior
      0 ≤ klTot ∧ (klTot = 0 ↔ ∀ k < N, lam k = pPrior)) ∧
    (∀ (E0 β : ℝ), 0 < E0 → 0 < β →
      (β < E0 →
        let pStar := Real.sqrt (β / E0)
        0 < pStar ∧ pStar < 1 ∧ 1 / pStar = Real.sqrt (E0 / β) ∧
        E0 * pStar + β / pStar = 2 * Real.sqrt (E0 * β) ∧
        ∀ p : ℝ, 0 < p → p ≤ 1 → p ≠ pStar →
          E0 * pStar + β / pStar < E0 * p + β / p) ∧
      (E0 ≤ β → ∀ p : ℝ, 0 < p → p < 1 →
        E0 * 1 + β / 1 < E0 * p + β / p))

theorem deq_looped_ponder_a43_witness :
    ‖(2 : ℝ) * 1 - 2 * 0‖ ≤ (1 / (1 - 1 / 2)) * ‖(1 : ℝ) - 0‖ ∧
    ‖(fun z : ℝ => z / 2 + 1)^[3] 0 - 2‖ ≤ (1 / 2 : ℝ) ^ 3 * 2 ∧
    (let A : Matrix (Fin 3) (Fin 3) ℝ :=
       ![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4], ![1 / 4, 1 / 4, 1 / 2]]
     (∀ h0 : Fin 3 → ℝ, ∀ t : ℕ,
       vecSpan (by norm_num) ((attnMul A)^[t] h0) ≤ (1 / 4 : ℝ) ^ t * vecSpan (by norm_num) h0) ∧
     (∀ hStar hStar' : Fin 3 → ℝ,
       anchorStep (1 / 2) A ![1, 0, 0] hStar = hStar →
       anchorStep (1 / 2) A ![0, 0, 0] hStar' = hStar' →
       (1 / 3 : ℝ) ≤ supNorm (by norm_num) (fun i => hStar i - hStar' i))) ∧
    ponderProb (fun _ => 1 / 4) 0 + ponderProb (fun _ => 1 / 4) 1 +
      ponderSurvive (fun _ => 1 / 4) 2 = 1 ∧
    Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ponderProb (fun _ => 1 / 4) k) atTop (𝓝 4) ∧
    Real.sqrt ((1 : ℝ) / 16) = 1 / 4 ∧
    (16 : ℝ) * (1 / 4) + 1 / (1 / 4) = 8 ∧
    (8 : ℝ) < 16 * 1 + 1 / 1

```

### `A44` — A44 (`A-10` | New Level-2 Frontier: Mechanistic Interpretability, Superposition & Concept Erasure): — Welch Bound & Superposition Phase Transition, Mutual-Coherence `ℓ₁` / SAE Reco
*File*: `TheoryLab/NNSubRiemannian/A44SuperpositionSAERecoveryAndLEACE.lean` (1201 lines | 4 theorems, 0 lemmas, 15 defs)

```lean
theorem welch_bound_and_superposition_phase :
    (∀ (m d : ℕ) (hd : 0 < d) (W : Fin m → Fin d → ℝ),
      (∀ i : Fin m, gramEntry W i i = 1) →
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2) -
          (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) =
        ∑ r : Fin d, ∑ s : Fin d,
          (frameEntry W r s - if r = s then (m : ℝ) / (d : ℝ) else 0) ^ 2 ∧
      (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) ≤
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 ∧
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (gramEntry W i j) ^ 2 =
          (m : ℝ) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) ↔
        ∀ r s : Fin d, frameEntry W r s = if r = s then (m : ℝ) / (d : ℝ) else 0)) ∧
    (∀ (m d : ℕ) (hd : 0 < d) (hdm : d < m) (W : Fin m → Fin d → ℝ) (μ : ℝ),
      0 ≤ μ → (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → |gramEntry W i j| ≤ μ) →
      let wVal := Real.sqrt (((m : ℝ) - (d : ℝ)) / ((d : ℝ) * ((m : ℝ) - 1)))
      wVal ≤ μ ∧
      (μ = wVal ↔
        (∀ r s : Fin d, frameEntry W r s = if r = s then (m : ℝ) / (d : ℝ) else 0) ∧
        (∀ i j : Fin m, i ≠ j → |gramEntry W i j| = μ))) ∧
    (∀ (m d : ℕ) (W : Fin m → Fin d → ℝ) (k : Fin m) (t : ℝ),
      (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → gramEntry W i j ≤ 0) →
      0 ≤ t →
      superposLoss W (fun i => if i = k then t else 0) = 0) ∧
    (∀ (d : ℕ) (hd : 0 < d),
      (∀ i : Fin (d + 1), ∑ j : Fin (d + 1), simplexVec d i j = 0) ∧
      (∀ i j : Fin (d + 1), gramEntry (simplexVec d) i j = if i = j then 1 else -1 / (d : ℝ)) ∧
      (∀ i j : Fin (2 * d),
        gramEntry (antipodalDict d) i j =
          if i = j then 1 else if i.val % d = j.val % d then -1 else 0)) ∧
    (let pCrit := (Real.sqrt 33 - 3) / 6
     (∀ p : ℝ, superposRiskMB p = (3 / 2) * p ^ 2 + (3 / 2) * p ^ 3) ∧
     (∀ p : ℝ, orthRiskMB p = p) ∧
     (0 < pCrit ∧ pCrit < 1 / 2) ∧
     (∀ p : ℝ, 0 < p → p < pCrit → superposRiskMB p < orthRiskMB p) ∧
     superposRiskMB pCrit = orthRiskMB pCrit ∧
     (∀ p : ℝ, pCrit < p → p ≤ 1 → orthRiskMB p < superposRiskMB p))

theorem mutual_coherence_exact_l1_and_sae_recovery :
    (∀ (m d : ℕ) (W : Fin m → Fin d → ℝ) (μ : ℝ) (h : Fin m → ℝ),
      0 ≤ μ → (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → |gramEntry W i j| ≤ μ) →
      (∀ r : Fin d, dictMul W h r = 0) → h ≠ 0 →
      let S := Finset.univ.filter (fun i : Fin m => h i ≠ 0)
      1 ≤ μ * ((S.card : ℝ) - 1)) ∧
    (∀ (m d : ℕ) (W : Fin m → Fin d → ℝ) (μ : ℝ) (z z' : Fin m → ℝ),
      0 ≤ μ → (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → |gramEntry W i j| ≤ μ) →
      let S := Finset.univ.filter (fun i : Fin m => z i ≠ 0)
      (2 * (S.card : ℝ) - 1) * μ < 1 →
      (∀ r : Fin d, dictMul W z' r = dictMul W z r) →
      z' ≠ z →
      ∑ i : Fin m, |z i| < ∑ i : Fin m, |z' i|) ∧
    (∀ (m d : ℕ) (W : Fin m → Fin d → ℝ) (μ : ℝ) (z : Fin m → ℝ) (b zMin zMax : ℝ),
      0 ≤ μ → 0 ≤ zMax → 0 ≤ b →
      (∀ i : Fin m, gramEntry W i i = 1) →
      (∀ i j : Fin m, i ≠ j → |gramEntry W i j| ≤ μ) →
      (∀ i : Fin m, 0 ≤ z i ∧ z i ≤ zMax) →
      let S := Finset.univ.filter (fun i : Fin m => z i ≠ 0)
      let zHat := fun i : Fin m => relu ((∑ r : Fin d, W i r * dictMul W z r) - b)
      (∀ i ∈ S, zMin ≤ z i) →
      ((S.card : ℝ) * μ * zMax ≤ b → ∀ i : Fin m, i ∉ S → zHat i = 0) ∧
      (1 ≤ S.card → b + ((S.card : ℝ) - 1) * μ * zMax < zMin →
        ∀ i ∈ S, 0 < zHat i ∧ |zHat i - z i| ≤ b + ((S.card : ℝ) - 1) * μ * zMax) ∧
      (μ = 0 → 0 < b → b < zMin →
        (∀ i ∈ S, zHat i = z i - b ∧ zHat i < z i) ∧
        (∀ θ : ℝ, 0 < θ → θ < zMin →
          ∀ i : Fin m, jumpReLU θ (∑ r : Fin d, W i r * dictMul W z r) = z i)))

theorem leace_oblique_concept_erasure_and_linear_mediation :
    (∀ (n d : ℕ) (hn : 0 < n) (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (u : Fin d → ℝ),
      let c := covXy X y
      c ≠ 0 →
      (∀ r : Fin d, ∑ s : Fin d, covXX X r s * u s = c r) →
      let α := ∑ r : Fin d, u r * c r
      let vStar := fun r : Fin d => u r / α
      0 < α ∧
      (∀ v : Fin d → ℝ,
        (∀ r : Fin d, covXy (fun t => rank1Erase c v (X t)) y r = 0) ↔
          ∑ r : Fin d, v r * c r = 1) ∧
      (∀ v : Fin d → ℝ, ∑ r : Fin d, v r * c r = 1 →
        ∀ x : Fin d → ℝ, rank1Erase c v (rank1Erase c v x) = rank1Erase c v x) ∧
      (∀ v : Fin d → ℝ, ∑ r : Fin d, v r * c r = 1 →
        avgDistSq X c v = avgDistSq X c vStar +
          (∑ r : Fin d, (c r) ^ 2) *
            ((∑ t : Fin n, (∑ r : Fin d, (v r - vStar r) * X t r) ^ 2) / (n : ℝ)) ∧
        avgDistSq X c vStar ≤ avgDistSq X c v ∧
        (avgDistSq X c v = avgDistSq X c vStar ↔
          ∀ r : Fin d, ∑ s : Fin d, covXX X r s * (v s - vStar s) = 0)) ∧
      (∀ β : Fin d → ℝ,
        (∑ t : Fin n, (y t - ∑ r : Fin d, β r * rank1Erase c vStar (X t) r) ^ 2) / (n : ℝ) =
        (∑ t : Fin n, (y t) ^ 2) / (n : ℝ) +
          (∑ t : Fin n, (∑ r : Fin d, β r * rank1Erase c vStar (X t) r) ^ 2) / (n : ℝ) ∧
        (∑ t : Fin n, (y t) ^ 2) / (n : ℝ) ≤
          (∑ t : Fin n, (y t - ∑ r : Fin d, β r * rank1Erase c vStar (X t) r) ^ 2) / (n : ℝ))) ∧
    (∀ (L d : ℕ) (h0 h0' u : Fin d → ℝ) (a m a' m' : Fin L → Fin d → ℝ) (S : Finset (Fin L)),
      let hClean := fun r : Fin d => h0 r + ∑ ℓ : Fin L, (a ℓ r + m ℓ r)
      let hPatch := fun r : Fin d =>
        h0' r + ∑ ℓ : Fin L, ((if ℓ ∈ S then a' ℓ r else a ℓ r) + (if ℓ ∈ S then m' ℓ r else m ℓ r))
      (∑ r : Fin d, u r * (hPatch r - hClean r)) =
        (∑ r : Fin d, u r * (h0' r - h0 r)) +
        ∑ ℓ ∈ S, ((∑ r : Fin d, u r * (a' ℓ r - a ℓ r)) + (∑ r : Fin d, u r * (m' ℓ r - m ℓ r))))

theorem mech_interp_a44_witness :
    ((∀ i j : Fin 3, i ≠ j → |gramEntry wMB i j| = 1 / 2) ∧
     (∀ r s : Fin 2, frameEntry wMB r s = if r = s then 3 / 2 else 0) ∧
     (∀ k : Fin 3, superposLoss wMB (fun i => if i = k then (1 : ℝ) else 0) = 0) ∧
     superposRiskMB (1 / 4) = 15 / 128 ∧ superposRiskMB (1 / 4) < orthRiskMB (1 / 4) ∧
     superposRiskMB (1 / 2) = 9 / 16 ∧ orthRiskMB (1 / 2) < superposRiskMB (1 / 2)) ∧
    ((∀ z' : Fin 3 → ℝ,
        (∀ r : Fin 2, dictMul wMB z' r = dictMul wMB ![1, 0, 0] r) →
        z' ≠ ![1, 0, 0] →
        (1 : ℝ) < ∑ i : Fin 3, |z' i|) ∧
     ((∀ r : Fin 2, dictMul wMB ![0, 0, -1] r = dictMul wMB ![1, 1, 0] r) ∧
      (∑ i : Fin 3, |(![0, 0, -1] : Fin 3 → ℝ) i|) = 1 ∧
      (∑ i : Fin 3, |(![1, 1, 0] : Fin 3 → ℝ) i|) = 2)) ∧
    (let X : Fin 4 → Fin 2 → ℝ := ![![1, 2], ![-1, -2], ![1, 0], ![-1, 0]]
     let y : Fin 4 → ℝ := ![1, -1, 1, -1]
     let c : Fin 2 → ℝ := ![1, 1]
     let vStar : Fin 2 → ℝ := ![1, 0]
     let vOrth : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     (∀ r : Fin 2, covXy X y r = c r) ∧
     (∀ r : Fin 2, covXy (fun t => rank1Erase c vStar (X t)) y r = 0) ∧
     (∀ r : Fin 2, covXy (fun t => rank1Erase c vOrth (X t)) y r = 0) ∧
     avgDistSq X c vStar = 2 ∧
     avgDistSq X c vOrth = 5 / 2)

```

### `A45` — A45 (`A-11` | New Level-2 Frontier: Approximation Theory, Barron Spaces & Depth-Rate Separations): — Maurey–Barron `O(1/m)` Rate, Kolmogorov `m`-Width, Yarotsky `4^{-(K+1)}` ReLU D
*File*: `TheoryLab/NNSubRiemannian/A45ApproximationBarronAndYarotsky.lean` (1454 lines | 4 theorems, 0 lemmas, 7 defs)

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

### `A46` — A46 (`A-12` | NEW Level-2 Frontier: Modern Hopfield Networks, Dense Associative Memory & Attention Equivalence)
*File*: `TheoryLab/NNSubRiemannian/A46ModernHopfieldAndAssociativeMemory.lean` (1454 lines | 6 theorems, 11 lemmas, 11 defs)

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

### `A47` — A47 (`A-13` | NEW Level-2 Frontier: Spectral Graph Theory, Expanders & Electrical Flows)
*File*: `TheoryLab/NNSubRiemannian/A47ExpanderMixingAlonBoppanaAndResistance.lean` (2420 lines | 3 theorems, 46 lemmas, 24 defs)

```lean
theorem expander_mixing_and_alon_boppana :
    (∀ {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (d lam : ℝ),
      IsRegularAdj A d → 0 ≤ lam →
      (∀ z : Fin n → ℝ, ∑ u, z u = 0 → |quadBilin A z z| ≤ lam * normSq z) →
      ∀ S T : Finset (Fin n),
        |edgeWeight A S T - (d / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)| ≤
          lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
            (1 - (S.card : ℝ) / (n : ℝ)) * (1 - (T.card : ℝ) / (n : ℝ)))) ∧
    (∀ {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (d lam2 : ℝ),
      IsRegularAdj A d →
      (∀ z : Fin n → ℝ, ∑ u, z u = 0 → quadBilin A z z ≤ lam2 * normSq z) →
      ∀ S : Finset (Fin n),
        edgeWeight A S S - (d / (n : ℝ)) * (S.card : ℝ) ^ 2 ≤
          lam2 * (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ))) ∧
    (∀ {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (d lamMin : ℝ),
      IsRegularAdj A d → 0 < d → lamMin ≤ 0 →
      (∀ z : Fin n → ℝ, ∑ u, z u = 0 → lamMin * normSq z ≤ quadBilin A z z) →
      (2 ≤ n → (∀ u, A u u = 0) → lamMin ≤ -d / ((n : ℝ) - 1)) ∧
      ∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, A u v = 0) →
        (S.card : ℝ) ≤ (n : ℝ) * (-lamMin) / (d - lamMin)) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d r : ℕ),
      IsSimpleRegular A d → 2 ≤ d → 1 ≤ r →
      ∀ u₀ v₀ : Fin n, ¬ distLe A (2 * r + 1) u₀ v₀ →
        ∃ g : Fin n → ℝ, ∑ u, g u = 0 ∧ 0 < normSq g ∧
          (2 * Real.sqrt ((d : ℝ) - 1) - (2 * Real.sqrt ((d : ℝ) - 1) - 1) / (r : ℝ)) *
            normSq g ≤ quadBilin A g g)

theorem effective_resistance_and_foster_theorem {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsWeightedGraph W) :
    (∀ u v, effRes hW u v = effRes hW v u) ∧
    (∀ u v, 0 ≤ effRes hW u v) ∧
    (∀ u v, sameComp W u v → (effRes hW u v = 0 ↔ u = v)) ∧
    (∀ u v w, sameComp W u v → sameComp W v w →
      effRes hW u w ≤ effRes hW u v + effRes hW v w) ∧
    (∀ s t, sameComp W s t → ∀ f : Matrix (Fin n) (Fin n) ℝ,
      (∀ u v, f u v = -f v u) →
      (∀ u v, W u v = 0 → f u v = 0) →
      (∀ x, ∑ y : Fin n, f x y = stdBasis s x - stdBasis t x) →
      let φ := spectralPinverse (graphLap_isHermitian hW) *ᵥ
        (fun x => stdBasis s x - stdBasis t x)
      let fStar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun u v => W u v * (φ u - φ v)
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v) ^ 2 / W u v) =
        effRes hW s t + (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v - fStar u v) ^ 2 / W u v) ∧
      effRes hW s t ≤ (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v) ^ 2 / W u v)) ∧
    (∀ W₂ : Matrix (Fin n) (Fin n) ℝ, ∀ hW₂ : IsWeightedGraph W₂,
      (∀ u v, W u v ≤ W₂ u v) →
      ∀ s t, sameComp W s t → effRes hW₂ s t ≤ effRes hW s t) ∧
    ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, W u v * effRes hW u v =
      Matrix.trace (graphLap W * spectralPinverse (graphLap_isHermitian hW)) ∧
     (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, W u v * effRes hW u v =
      (n : ℝ) - (numComps W : ℝ))

theorem spectral_graph_a47_witness :
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let W := completeAdj n
      have hW : IsWeightedGraph W

```

### `A49` — A49 — Harmonic Analysis, Circulant/CNN Equivariance, Donoho–Stark Uncertainty, Aliasing & Haar/FNO (`A-14`)
*File*: `TheoryLab/NNSubRiemannian/A49HarmonicCirculantAliasingAndHaar.lean` (1267 lines | 4 theorems, 18 lemmas, 16 defs)

```lean
theorem dft_unitary_convolution_and_circulant_iff {N : ℕ} [NeZero N] :
    (∀ x : ZMod N → ℂ, idft N (dft N x) = x) ∧
    (∀ y : ZMod N → ℂ, dft N (idft N y) = y) ∧
    (∀ x y : ZMod N → ℂ,
      ∑ k : ZMod N, dft N x k * starRingEnd ℂ (dft N y k) =
        (N : ℂ) * ∑ n : ZMod N, x n * starRingEnd ℂ (y n)) ∧
    (∀ x : ZMod N → ℂ,
      ∑ k : ZMod N, ‖dft N x k‖ ^ 2 = (N : ℝ) * ∑ n : ZMod N, ‖x n‖ ^ 2) ∧
    (∀ h x : ZMod N → ℂ, ∀ k : ZMod N,
      dft N (circConv N h x) k = dft N h k * dft N x k) ∧
    (∀ (h x : ZMod N → ℂ) (m M : ℝ),
      0 ≤ m → (∀ k, m ≤ ‖dft N h k‖) → (∀ k, ‖dft N h k‖ ≤ M) →
      m ^ 2 * ∑ n : ZMod N, ‖x n‖ ^ 2 ≤ ∑ n : ZMod N, ‖circConv N h x n‖ ^ 2 ∧
      ∑ n : ZMod N, ‖circConv N h x n‖ ^ 2 ≤ M ^ 2 * ∑ n : ZMod N, ‖x n‖ ^ 2) ∧
    (∀ (h : ZMod N → ℂ) (k₀ : ZMod N),
      (∀ n, circConv N h (fun j => eChar N (k₀ * j)) n = dft N h k₀ * eChar N (k₀ * n)) ∧
      ∑ n : ZMod N, ‖circConv N h (fun j => eChar N (k₀ * j)) n‖ ^ 2 =
        ‖dft N h k₀‖ ^ 2 * ∑ n : ZMod N, ‖eChar N (k₀ * n)‖ ^ 2) ∧
    (∀ L : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ),
      (∀ x, L (shift1 N x) = shift1 N (L x)) ↔
      ∃ h : ZMod N → ℂ, ∀ x, L x = circConv N h x) ∧
    (∀ L : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ),
      (∀ x, L (shift1 N x) = shift1 N (L x)) →
      ∀ k₀ : ZMod N, L (fun j => eChar N (k₀ * j)) =
        dft N (L (fun j => if j = 0 then 1 else 0)) k₀ • (fun j => eChar N (k₀ * j)))

theorem donoho_stark_uncertainty_and_tightness {N : ℕ} [NeZero N] :
    (∀ x : ZMod N → ℂ, (∃ n, x n ≠ 0) →
      N ≤ zSuppCard x * zSuppCard (dft N x) ∧
      2 * Real.sqrt (N : ℝ) ≤ (zSuppCard x : ℝ) + (zSuppCard (dft N x) : ℝ)) ∧
    (∀ m d : ℕ, 0 < m → 0 < d → N = m * d →
      zSuppCard (diracComb N d) = m ∧
      zSuppCard (dft N (diracComb N d)) = d ∧
      zSuppCard (diracComb N d) * zSuppCard (dft N (diracComb N d)) = N)

theorem nyquist_aliasing_folding_and_fno_truncation :
    (∀ {N s M : ℕ} [NeZero N] [NeZero M] (hs : 0 < s) (hN : N = s * M)
      (x : ZMod N → ℂ) (q : ZMod M),
      dft M (subSample N s M x) q =
        (1 / (s : ℂ)) * ∑ j : Fin s, dft N x ((q.val + j.val * M : ℕ) : ZMod N)) ∧
    (∀ {N s M : ℕ} [NeZero N] [NeZero M] (hs : 0 < s) (hN : N = s * M)
      (B : Finset (ZMod N))
      (hband : ∀ k₁ ∈ B, ∀ k₂ ∈ B, k₁.val % M = k₂.val % M → k₁ = k₂)
      (x : ZMod N → ℂ),
      (∀ k, k ∉ B → dft N x k = 0) →
      (∀ k ∈ B, dft N x k = (s : ℂ) * dft M (subSample N s M x) (k.val : ZMod M)) ∧
      (∀ n : ZMod N,
        x n = (1 / (M : ℂ)) * ∑ k ∈ B,
          dft M (subSample N s M x) (k.val : ZMod M) * eChar N (k * n))) ∧
    (∀ {N s M : ℕ} [NeZero N] [NeZero M] (hs : 2 ≤ s) (hN : N = s * M) (q : ZMod M),
      let u : ZMod N → ℂ := fun n => eChar N ((q.val : ZMod N) * n)
      let v : ZMod N → ℂ := fun n => eChar N (((q.val + M : ℕ) : ZMod N) * n)
      subSample N s M u = subSample N s M v ∧
      ∑ n : ZMod N, u n * starRingEnd ℂ (v n) = 0 ∧
      ∑ n : ZMod N, ‖u n - v n‖ ^ 2 = 2 * (N : ℝ)) ∧
    (∀ {N : ℕ} [NeZero N] (K : Finset (ZMod N)) (x y : ZMod N → ℂ),
      fnoProj N K (fnoProj N K x) = fnoProj N K x ∧
      ∑ n : ZMod N, fnoProj N K x n * starRingEnd ℂ (y n) =
        ∑ n : ZMod N, x n * starRingEnd ℂ (fnoProj N K y n) ∧
      ∑ n : ZMod N, ‖x n - fnoProj N K x n‖ ^ 2 =
        (1 / (N : ℝ)) * ∑ k ∈ Finset.univ.filter (· ∉ K), ‖dft N x k‖ ^ 2 ∧
      ∑ n : ZMod N, ‖x n‖ ^ 2 =
        ∑ n : ZMod N, ‖fnoProj N K x n‖ ^ 2 + ∑ n : ZMod N, ‖x n - fnoProj N K x n‖ ^ 2) ∧
    (∀ {m : ℕ} (b : Fin m → ℝ) (x y : ℝ),
      nerfDot (nerfEnc b x) (nerfEnc b y) = ∑ j : Fin m, Real.cos (b j * (x - y)) ∧
      nerfDot (nerfEnc b x) (nerfEnc b x) = (m : ℝ))

theorem haar_mra_orthogonal_unet_and_a49_witness :
    (∀ (M : ℕ) (x : Fin (2 * M) → ℝ),
      haarSynth M (haarCoarse M x) (haarDetail M x) = x ∧
      (∑ k : Fin M, ((haarCoarse M x k) ^ 2 + (haarDetail M x k) ^ 2)) =
        ∑ i : Fin (2 * M), (x i) ^ 2 ∧
      (∑ i : Fin (2 * M), (x i - haarSynth M (haarCoarse M x) 0 i) ^ 2) =
        ∑ k : Fin M, (haarDetail M x k) ^ 2) ∧
    (∀ (M : ℕ),
      let alt : Fin (2 * M) → ℝ := fun i => if i.val % 2 = 0 then 1 else -1
      haarCoarse M alt = 0 ∧
      haarSynth M (haarCoarse M alt) 0 = 0 ∧
      ∑ i : Fin (2 * M), (alt i - haarSynth M (haarCoarse M alt) 0 i) ^ 2 = (2 * M : ℝ)) ∧
    (∀ (L : ℕ) (x : Fin (2 ^ L) → ℝ),
      (haarPyramidRoot L x) ^ 2 + haarPyramidDetailEnergy L x =
        ∑ i : Fin (2 ^ L), (x i) ^ 2) ∧
    (zSuppCard (diracComb 6 3) = 2 ∧
     zSuppCard (dft 6 (diracComb 6 3)) = 3 ∧
     zSuppCard (diracComb 6 3) * zSuppCard (dft 6 (diracComb 6 3)) = 6) ∧
    (let u : ZMod 4 → ℂ := fun n => eChar 4 (((1 : ZMod 2).val : ZMod 4) * n)
     let v : ZMod 4 → ℂ := fun n => eChar 4 ((((1 : ZMod 2).val + 2 : ℕ) : ZMod 4) * n)
     subSample 4 2 2 u = subSample 4 2 2 v ∧
     ∑ n : ZMod 4, ‖u n - v n‖ ^ 2 = 8) ∧
    (let h : ZMod 4 → ℂ := fun n => if n = 0 ∨ n = 1 then (1 / 2 : ℂ) else 0
     dft 4 h 0 = 1 ∧ dft 4 h 2 = 0) ∧
    (let x : Fin (2 ^ 2) → ℝ := fun i =>
       match i.val with | 0 => 1 | 1 => -1 | 2 => 3 | _ => 1
     (haarPyramidRoot 2 x) ^ 2 = 4 ∧
     haarPyramidDetailEnergy 2 x = 8 ∧
     ∑ i : Fin (2 ^ 2), (x i) ^ 2 = 12)

```

### `A50` — A50 (`A-15` | NEW Level-2 Frontier: Hamiltonian/Symplectic Neural Nets, Continuous Adjoint ODEs & RealNVP Flows)
*File*: `TheoryLab/NNSubRiemannian/A50HamiltonianSymplecticAdjointAndRealNVP.lean` (1404 lines | 4 theorems, 28 lemmas, 30 defs)

```lean
theorem hamiltonian_conservation_and_liouville
    {d : ℕ} (H : (Fin d ⊕ Fin d → ℝ) → ℝ) (gH : (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ))
    (γ : ℝ → Fin d ⊕ Fin d → ℝ) (s : Set ℝ)
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hH_diff : ∀ t ∈ s, HasFDerivAt H (dotCLM (gH (γ t))) (γ t))
    (hγ_ode : ∀ t ∈ s, HasDerivAt γ (hamField d gH (γ t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    (∀ τ ∈ s, HasDerivAt (fun r => H (γ r)) 0 τ) ∧
    H (γ t) = H (γ t₀) ∧
    (∀ (Hmat : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
       (u v : ℝ → Fin d ⊕ Fin d → ℝ)
       (Φ : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ),
      (∀ τ ∈ s, (Hmat τ)ᵀ = Hmat τ) →
      (∀ τ ∈ s, ∀ i, HasDerivAt (fun r => u r i) (((sympJ d * Hmat τ) *ᵥ u τ) i) τ) →
      (∀ τ ∈ s, ∀ i, HasDerivAt (fun r => v r i) (((sympJ d * Hmat τ) *ᵥ v τ) i) τ) →
      (∀ τ ∈ s, ∀ i j, HasDerivAt (fun r => Φ r i j) ((sympJ d * Hmat τ * Φ τ) i j) τ) →
      Φ t₀ = 1 →
      (∀ τ ∈ s, HasDerivAt (fun r => sympForm d (u r) (v r)) 0 τ) ∧
      sympForm d (u t) (v t) = sympForm d (u t₀) (v t₀) ∧
      IsSymplectic d (Φ t)) ∧
    (∀ (z : Fin d ⊕ Fin d → ℝ), ContDiffAt ℝ 2 H z →
      Matrix.trace (sympJ d * hessMat H z) = 0 ∧
      (∑ i : Fin d, partDeriv (Sum.inl i) (fun w => partDeriv (Sum.inr i) H w) z +
       ∑ i : Fin d, partDeriv (Sum.inr i) (fun w => -partDeriv (Sum.inl i) H w) z) = 0) ∧
    (∀ {N D : ℕ} (m : Fin N → ℝ) (φ φ' : Fin N → Fin N → ℝ → ℝ)
       (q p : ℝ → Fin N → Fin D → ℝ),
      (∀ i, 0 < m i) →
      (∀ i j r, φ i j r = φ j i r) →
      (∀ i j r, φ' i j r = φ' j i r) →
      (∀ i j r, HasDerivAt (φ i j) (φ' i j r) r) →
      (∀ τ ∈ s, ∀ i α, HasDerivAt (fun r => q r i α) (p τ i α / m i) τ) →
      (∀ τ ∈ s, ∀ i α, HasDerivAt (fun r => p r i α) (nBodyForce φ' (q τ) i α) τ) →
      (∀ τ ∈ s, HasDerivAt (fun r => nBodyEnergy m φ (q r) (p r)) 0 τ) ∧
      nBodyEnergy m φ (q t) (p t) = nBodyEnergy m φ (q t₀) (p t₀) ∧
      (∀ α, nBodyLinMom (p t) α = nBodyLinMom (p t₀) α) ∧
      (∀ α β, nBodyAngMom (q t) (p t) α β = nBodyAngMom (q t₀) (p t₀) α β))

theorem leapfrog_symplectic_vs_euler_blowup
    {d : ℕ} (h : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (z : Fin d ⊕ Fin d → ℝ)
    (A₀ A₁ : Matrix (Fin d) (Fin d) ℝ)
    (hF₀ : HasFDerivAt F (matCLM A₀) (fun j => z (Sum.inl j)))
    (hF₁ : HasFDerivAt F (matCLM A₁)
      (fun j => driftStep h (kickStep (h / 2) F z) (Sum.inl j)))
    (hA₀ : A₀ᵀ = A₀) (hA₁ : A₁ᵀ = A₁) :
    let DF := kickJac (h / 2) A₁ * driftJac d h * kickJac (h / 2) A₀
    HasFDerivAt (leapfrogStep h F) (matCLM DF) z ∧
    IsSymplectic d DF ∧
    DF.det = 1 ∧
    (∀ t : ℕ, IsSymplectic d (DF ^ t) ∧ (DF ^ t).det = 1) ∧
    leapfrogStep (-h) F (leapfrogStep h F z) = z ∧
    flipP (leapfrogStep h F (flipP (leapfrogStep h F z))) = z ∧
    (∀ (ω h' : ℝ) (z₀ : ℝ × ℝ), 0 < ω →
      (∀ t : ℕ, shadowHarmH ω h' ((leapfrogHarm ω h')^[t] z₀) = shadowHarmH ω h' z₀) ∧
      (|h'| * ω < 2 → ∀ t : ℕ,
        (1 - h' ^ 2 * ω ^ 2 / 4) * harmH ω z₀ ≤ harmH ω ((leapfrogHarm ω h')^[t] z₀) ∧
        harmH ω ((leapfrogHarm ω h')^[t] z₀) ≤ harmH ω z₀ / (1 - h' ^ 2 * ω ^ 2 / 4)) ∧
      (h' * ω = 2 → ∀ t : ℕ,
        ((leapfrogHarm ω h')^[t + 1] (1, ω)).1 = (-1 : ℝ) ^ t * (2 * (t : ℝ) + 1) ∧
        ((leapfrogHarm ω h')^[t + 1] (1, ω)).2 = (-1 : ℝ) ^ (t + 1) * ω) ∧
      (2 < |h'| * ω → ∃ v : ℝ × ℝ, 0 < harmH ω v ∧
        Tendsto (fun t : ℕ => harmH ω ((leapfrogHarm ω h')^[t] v)) atTop atTop) ∧
      (eulerHarmMat ω h').det = 1 + h' ^ 2 * ω ^ 2 ∧
      (∀ t : ℕ, harmH ω ((eulerHarm ω h')^[t] z₀) = (1 + h' ^ 2 * ω ^ 2) ^ t * harmH ω z₀) ∧
      (h' ≠ 0 → 0 < harmH ω z₀ →
        Tendsto (fun t : ℕ => harmH ω ((eulerHarm ω h')^[t] z₀)) atTop atTop))

theorem continuous_adjoint_and_realnvp_flows
    {d p : ℕ} (T : ℝ)
    (Jx : ℝ → Matrix (Fin d) (Fin d) ℝ) (Jθ : ℝ → Matrix (Fin d) (Fin p) ℝ)
    (δx a : ℝ → Fin d → ℝ) (gL : Fin d → ℝ) (δθ : Fin p → ℝ)
    (hδx0 : δx 0 = 0) (haT : a T = gL)
    (hδx : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i,
      HasDerivAt (fun r => δx r i) ((Jx t *ᵥ δx t + Jθ t *ᵥ δθ) i) t)
    (ha : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i,
      HasDerivAt (fun r => a r i) ((-(Jx t)ᵀ *ᵥ a t) i) t)
    (hint : IntervalIntegrable (fun t => dotProduct (a t) (Jθ t *ᵥ δθ))
      MeasureTheory.volume 0 T) :
    (∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun r => dotProduct (a r) (δx r)) (dotProduct (a t) (Jθ t *ᵥ δθ)) t) ∧
    dotProduct gL (δx T) = ∫ t in (0 : ℝ)..T, dotProduct (a t) (Jθ t *ᵥ δθ) ∧
    dotProduct gL (δx T) = -∫ t in T..(0 : ℝ), dotProduct (a t) (Jθ t *ᵥ δθ) ∧
    (∀ (K : ℕ) (h : ℝ) (JxD : ℕ → Matrix (Fin d) (Fin d) ℝ)
       (JθD : ℕ → Matrix (Fin d) (Fin p) ℝ),
      dotProduct gL (resFwd h JxD JθD δθ K) =
      dotProduct (∑ k ∈ Finset.range K, h • ((JθD k)ᵀ *ᵥ resAdj h JxD gL K (k + 1))) δθ) ∧
    (∀ {d₁ d₂ : ℕ} (s t : (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
       (Js Jt : Matrix (Fin d₂) (Fin d₁) ℝ) (x y : Fin d₁ ⊕ Fin d₂ → ℝ),
      realNVPInv s t (realNVP s t x) = x ∧
      realNVP s t (realNVPInv s t y) = y ∧
      (HasFDerivAt s (matCLM Js) (fun i => x (Sum.inl i)) →
       HasFDerivAt t (matCLM Jt) (fun i => x (Sum.inl i)) →
       HasFDerivAt (realNVP s t) (matCLM (realNVPJac s Js Jt x)) x ∧
       (realNVPJac s Js Jt x).det = ∏ j : Fin d₂, Real.exp (s (fun i => x (Sum.inl i)) j) ∧
       0 < (realNVPJac s Js Jt x).det ∧
       Real.log |(realNVPJac s Js Jt x).det| = ∑ j : Fin d₂, s (fun i => x (Sum.inl i)) j) ∧
      (realNVPJac (fun _ : Fin d₁ → ℝ => (0 : Fin d₂ → ℝ)) 0 Jt x).det = 1 ∧
      Real.log |(realNVPJac (fun _ : Fin d₁ → ℝ => (0 : Fin d₂ → ℝ)) 0 Jt x).det| = 0) ∧
    (∀ {d₁ d₂ : ℕ} (L : ℕ)
       (sLayers : Fin L → (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
       (JsLayers JtLayers : Fin L → Matrix (Fin d₂) (Fin d₁) ℝ)
       (σLayers : Fin L → Equiv.Perm (Fin d₁ ⊕ Fin d₂))
       (xs : Fin L → Fin d₁ ⊕ Fin d₂ → ℝ)
       (pZ : ℝ), 0 < pZ →
      let Jtot := (List.finRange L).foldl
        (fun acc k => permMat (σLayers k) * realNVPJac (sLayers k) (JsLayers k) (JtLayers k) (xs k) * acc) 1
      Real.log (pZ * |Jtot.det|) =
      Real.log pZ + ∑ k : Fin L, ∑ j : Fin d₂, sLayers k (fun i => xs k (Sum.inl i)) j)

theorem symplectic_realnvp_a50_witness :
    ((∀ t : ℕ, shadowHarmH 1 1 ((leapfrogHarm 1 1)^[t] (1, 0)) = 3 / 8 ∧
      (3 / 8 : ℝ) ≤ harmH 1 ((leapfrogHarm 1 1)^[t] (1, 0)) ∧
      harmH 1 ((leapfrogHarm 1 1)^[t] (1, 0)) ≤ 2 / 3) ∧
     (∀ t : ℕ, harmH 1 ((eulerHarm 1 1)^[t] (1, 0)) = (2 : ℝ) ^ t / 2) ∧
     harmH 1 ((eulerHarm 1 1)^[10] (1, 0)) = 512) ∧
    (let JxD : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun k => if k = 0 then ![![0, 1], ![-1, 0]] else ![![1, 0], ![0, 2]]
     let JθD : ℕ → Matrix (Fin 2) (Fin 1) ℝ :=
       fun k => if k = 0 then ![![1], ![0]] else ![![0], ![1]]
     let gL : Fin 2 → ℝ := ![1, 1]
     let δθ : Fin 1 → ℝ := ![1]
     dotProduct gL (resFwd (1 / 2) JxD JθD δθ 2) = 5 / 4 ∧
     dotProduct (∑ k ∈ Finset.range 2, (1 / 2 : ℝ) • ((JθD k)ᵀ *ᵥ resAdj (1 / 2) JxD gL 2 (k + 1))) δθ = 5 / 4) ∧
    (let s : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u => ![u 0, -u 1]
     let t : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u => ![u 0 + 1, u 1 ^ 2]
     let x : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 2] ![3, 4]
     realNVPInv s t (realNVP s t x) = x ∧
     (realNVPJac s ![![1, 0], ![0, -1]] ![![1, 0], ![0, 4]] x).det = Real.exp (-1) ∧
     Real.log |(realNVPJac s ![![1, 0], ![0, -1]] ![![1, 0], ![0, 4]] x).det| = -1 ∧
     (realNVPJac (fun _ : Fin 2 → ℝ => (0 : Fin 2 → ℝ)) 0 0 x).det = 1) ∧
    (let m : Fin 2 → ℝ := fun _ => 1
     let φ : Fin 2 → Fin 2 → ℝ → ℝ := fun i j r => if i = j then 0 else r / 4
     let φ' : Fin 2 → Fin 2 → ℝ → ℝ := fun i j _ => if i = j then 0 else 1 / 4
     let q : ℝ → Fin 2 → Fin 2 → ℝ := fun τ i =>
       if i = 0 then ![Real.cos τ, Real.sin τ] else ![-Real.cos τ, -Real.sin τ]
     let p : ℝ → Fin 2 → Fin 2 → ℝ := fun τ i =>
       if i = 0 then ![-Real.sin τ, Real.cos τ] else ![Real.sin τ, -Real.cos τ]
     ∀ τ : ℝ,
       (∀ i α, HasDerivAt (fun r => q r i α) (p τ i α / m i) τ) ∧
       (∀ i α, HasDerivAt (fun r => p r i α) (nBodyForce φ' (q τ) i α) τ) ∧
       nBodyEnergy m φ (q τ) (p τ) = 2 ∧
       (∀ α, nBodyLinMom (p τ) α = 0) ∧
       nBodyAngMom (q τ) (p τ) 0 1 = 2)

```

### `A51` — A51 (`A-16` | NEW Level-2 Frontier: Boolean Walsh–Fourier Analysis, Bonami–Beckner Hypercontractivity, Noise Stability & Kalai's Fourier Proof of Arrow's Impossibility Theorem)
*File*: `TheoryLab/NNSubRiemannian/A51BooleanFourierHypercontractivityAndArrow.lean` (1617 lines | 4 theorems, 31 lemmas, 24 defs)

```lean
theorem boolean_fourier_parseval_and_poincare :
    (∀ {n : ℕ} (f g : (Fin n → Bool) → ℝ),
      bInner f g = ∑ S : Finset (Fin n), bHat f S * bHat g S) ∧
    (∀ {n : ℕ} (f : (Fin n → Bool) → ℝ),
      bExp (fun x => f x ^ 2) = ∑ S : Finset (Fin n), bHat f S ^ 2) ∧
    (∀ {n : ℕ} (f : (Fin n → Bool) → ℝ),
      bVar f = ∑ S ∈ Finset.univ.erase ∅, bHat f S ^ 2) ∧
    (∀ {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ),
      bInf i f = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), bHat f S ^ 2) ∧
    (∀ {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → Bool),
      bInf i (fun x => sgnB (f x)) =
        ((2 : ℝ) ^ n)⁻¹ * ((Finset.univ.filter fun x : Fin n → Bool =>
          f (setCoord i x false) ≠ f (setCoord i x true)).card : ℝ)) ∧
    (∀ {n : ℕ} (f : (Fin n → Bool) → ℝ),
      bTotalInf f = ∑ S : Finset (Fin n), (S.card : ℝ) * bHat f S ^ 2) ∧
    (∀ {n : ℕ} (f : (Fin n → Bool) → ℝ), bVar f ≤ bTotalInf f) ∧
    (∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
      (∀ S : Finset (Fin n), 2 ≤ S.card → bHat (fun x => sgnB (f x)) S = 0) →
      (∀ x, f x = false) ∨ (∀ x, f x = true) ∨
        ∃ i : Fin n, (∀ x, f x = x i) ∨ (∀ x, f x = !x i))

theorem noise_stability_and_bonami_hypercontractivity :
    (∀ {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool),
      noiseOp ρ f x = ∑ y : Fin n → Bool, noiseKernel ρ x y * f y) ∧
    (∀ {n : ℕ} (ρ : ℝ) (x y : Fin n → Bool),
      -1 ≤ ρ → ρ ≤ 1 → 0 ≤ noiseKernel ρ x y ∧ ∑ z : Fin n → Bool, noiseKernel ρ x z = 1) ∧
    (∀ {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ),
      noiseStab ρ f = ∑ S : Finset (Fin n), ρ ^ S.card * bHat f S ^ 2) ∧
    (∀ {n : ℕ} (ρ σ : ℝ) (f : (Fin n → Bool) → ℝ),
      0 ≤ ρ → ρ ≤ σ → noiseStab ρ f ≤ noiseStab σ f) ∧
    (∀ {n : ℕ} (f : (Fin n → Bool) → ℝ),
      bExp (fun x => noiseOp ((Real.sqrt 3)⁻¹) f x ^ 4) ≤ (bExp (fun x => f x ^ 2)) ^ 2) ∧
    (∀ {n d : ℕ} (f : (Fin n → Bool) → ℝ),
      (∀ S : Finset (Fin n), d < S.card → bHat f S = 0) →
      bExp (fun x => f x ^ 4) ≤ (9 : ℝ) ^ d * (bExp (fun x => f x ^ 2)) ^ 2) ∧
    (∀ {n : ℕ} (A : Finset (Fin n → Bool)),
      let indA : (Fin n → Bool) → ℝ := fun x => if x ∈ A then 1 else 0
      let μ : ℝ := (A.card : ℝ) / (2 : ℝ) ^ n
      noiseStab (1 / 3) indA ≤ Real.sqrt (μ ^ 3))

theorem kalai_arrow_impossibility_theorem :
    (∀ {n : ℕ} (f g h : (Fin n → Bool) → Bool),
      let fR : (Fin n → Bool) → ℝ := fun x => sgnB (f x)
      let gR : (Fin n → Bool) → ℝ := fun x => sgnB (g x)
      let hR : (Fin n → Bool) → ℝ := fun x => sgnB (h x)
      condorcetCycleProb f g h =
        (1 / 4 : ℝ) + (1 / 4 : ℝ) * ∑ S : Finset (Fin n),
          (-1 / 3 : ℝ) ^ S.card *
            (bHat fR S * bHat gR S + bHat gR S * bHat hR S + bHat hR S * bHat fR S)) ∧
    (∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
      let fR : (Fin n → Bool) → ℝ := fun x => sgnB (f x)
      condorcetCycleProb f f f =
        (3 / 4 : ℝ) * ∑ S : Finset (Fin n),
          ((1 / 3 : ℝ) + (-1 / 3 : ℝ) ^ S.card) * bHat fR S ^ 2 ∧
      condorcetCycleProb f f f ≥
        bHat fR ∅ ^ 2 + (2 / 9 : ℝ) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card), bHat fR S ^ 2) ∧
    (∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
      condorcetCycleProb f f f = 0 ↔
        ∃ i : Fin n, (∀ x, f x = x i) ∨ (∀ x, f x = !x i)) ∧
    (∀ {n : ℕ} (f g h : (Fin n → Bool) → Bool),
      f (fun _ => false) = false → f (fun _ => true) = true →
      g (fun _ => false) = false → g (fun _ => true) = true →
      h (fun _ => false) = false → h (fun _ => true) = true →
      (∀ p : Fin n → Fin 6,
        ¬(f (fun i => voteX (p i)) = g (fun i => voteY (p i)) ∧
          g (fun i => voteY (p i)) = h (fun i => voteZ (p i)))) →
      ∃! i : Fin n, (∀ x, f x = x i) ∧ (∀ y, g y = y i) ∧ (∀ z, h z = z i))

theorem boolean_fourier_arrow_a51_witness :
    let maj3R : (Fin 3 → Bool) → ℝ := fun x => sgnB (maj3 x)
    let par3R : (Fin 3 → Bool) → ℝ := fun x => sgnB (parity3 x)
    let Aand : Finset (Fin 2 → Bool) := Finset.univ.filter fun x => and2 x = true
    let indAnd : (Fin 2 → Bool) → ℝ := fun x => if x ∈ Aand then 1 else 0
    (bVar maj3R = 1 ∧ bTotalInf maj3R = 3 / 2 ∧
     noiseStab (1 / 3) maj3R = 7 / 27 ∧
     condorcetCycleProb maj3 maj3 maj3 = 1 / 18) ∧
    (bTotalInf par3R = 3 ∧ noiseStab (1 / 3) par3R = 1 / 27 ∧
     condorcetCycleProb parity3 parity3 parity3 = 2 / 9) ∧
    (Aand.card = 1 ∧ noiseStab (1 / 3) indAnd = 1 / 9 ∧
     noiseStab (1 / 3) indAnd ≤ Real.sqrt (((1 / 4 : ℝ) ^ 3))) ∧
    (and2 (fun _ => false) = false ∧ and2 (fun _ => true) = true ∧
     or2 (fun _ => false) = false ∧ or2 (fun _ => true) = true ∧
     ∃ p : Fin 2 → Fin 6,
       and2 (fun i => voteX (p i)) = and2 (fun i => voteY (p i)) ∧
       and2 (fun i => voteY (p i)) = or2 (fun i => voteZ (p i)))

```

### `A52` — A52 (`A-17` | NEW Level-2 Frontier: RKHS/Kernel Geometry, Zaslavsky ReLU Linear-Region Bounds, Tropical Rational Equivalence & Achlioptas/JL Embeddings)
*File*: `TheoryLab/NNSubRiemannian/A52RKHSZaslavskyTropicalAndJL.lean` (1913 lines | 15 theorems, 13 lemmas, 20 defs)

```lean
theorem schur_hadamard_psd {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSymPSD A) (hB : IsSymPSD B) : IsSymPSD (hadamard A B)

theorem gaussian_rbf_kernel_psd {n d : ℕ} (x : Fin n → Fin d → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsSymPSD (fun i j => Real.exp (-γ * ∑ r : Fin d, (x i r - x j r) ^ 2))

theorem aronszajn_representer_theorem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (x : Fin n → H) (ℓ : (Fin n → ℝ) → ℝ) (g : ℝ → ℝ) (hg : StrictMono g)
    (fstar : H)
    (hmin : ∀ f : H,
      ℓ (fun i => inner ℝ fstar (x i)) + g (‖fstar‖ ^ 2) ≤
      ℓ (fun i => inner ℝ f (x i)) + g (‖f‖ ^ 2)) :
    fstar ∈ Submodule.span ℝ (Set.range x)

theorem krr_optimal_and_unique_pred {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsSymPSD K) {lam : ℝ} (hlam : 0 < lam) (y : Fin n → ℝ) :
    IsUnit (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    let αstar := (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.mulVec y
    ∀ α : Fin n → ℝ,
      ((∑ i, (K.mulVec αstar i - y i) ^ 2) + lam * ∑ i, ∑ j, αstar i * K i j * αstar j ≤
       (∑ i, (K.mulVec α i - y i) ^ 2) + lam * ∑ i, ∑ j, α i * K i j * α j) ∧
      ((∑ i, (K.mulVec αstar i - y i) ^ 2) + lam * ∑ i, ∑ j, αstar i * K i j * αstar j =
       (∑ i, (K.mulVec α i - y i) ^ 2) + lam * ∑ i, ∑ j, α i * K i j * α j →
       K.mulVec α = K.mulVec αstar)

theorem zmod_bochner_iff {N : ℕ} [NeZero N] (h : ZMod N → ℂ)
    (hherm : ∀ k : ZMod N, h (-k) = starRingEnd ℂ (h k)) :
    (∀ x : ZMod N → ℂ, 0 ≤ (∑ n : ZMod N, circConv N h x n * starRingEnd ℂ (x n)).re) ↔
      (∀ k : ZMod N, (dft N h k).im = 0 ∧ 0 ≤ (dft N h k).re)

theorem rkhs_schur_bochner_and_representer :
    (∀ {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ},
      IsSymPSD A → IsSymPSD B → IsSymPSD (hadamard A B)) ∧
    (∀ {n d : ℕ} (x : Fin n → Fin d → ℝ) {γ : ℝ}, 0 ≤ γ →
      IsSymPSD (fun i j => Real.exp (-γ * ∑ r : Fin d, (x i r - x j r) ^ 2))) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
      (x : Fin n → H) (ℓ : (Fin n → ℝ) → ℝ) (g : ℝ → ℝ), StrictMono g →
      ∀ fstar : H,
        (∀ f : H, ℓ (fun i => inner ℝ fstar (x i)) + g (‖fstar‖ ^ 2) ≤
          ℓ (fun i => inner ℝ f (x i)) + g (‖f‖ ^ 2)) →
        fstar ∈ Submodule.span ℝ (Set.range x)) ∧
    (∀ {N : ℕ} [NeZero N] (h : ZMod N → ℂ),
      (∀ k, h (-k) = starRingEnd ℂ (h k)) →
      ((∀ x : ZMod N → ℂ, 0 ≤ (∑ n, circConv N h x n * starRingEnd ℂ (x n)).re) ↔
        (∀ k, (dft N h k).im = 0 ∧ 0 ≤ (dft N h k).re)))

theorem hyperplane_regions_le_buck :
    ∀ (m d : ℕ) (H : Fin m → (Fin d → ℝ) × ℝ), (signVecs m d H).card ≤ buck m d

theorem hyperplane_regions_1d_tight {m : ℕ} (t : Fin m → ℝ) (ht : StrictMono t) :
    let H : Fin m → (Fin 1 → ℝ) × ℝ := fun i => (fun _ => 1, -t i)
    (signVecs m 1 H).card = m + 1

theorem tent_iter_alternating_extrema :
    ∀ L : ℕ, ∀ k : ℕ, k ≤ 2 ^ L →
      tent^[L] ((k : ℝ) / (2 : ℝ) ^ L) = if Even k then 0 else 1

theorem zaslavsky_and_relu_linear_regions :
    (∀ (m d : ℕ) (H : Fin m → (Fin d → ℝ) × ℝ), (signVecs m d H).card ≤ buck m d) ∧
    (∀ {m : ℕ} (t : Fin m → ℝ), StrictMono t →
      (signVecs m 1 (fun i => (fun _ => 1, -t i))).card = m + 1) ∧
    (∀ L k : ℕ, k ≤ 2 ^ L → tent^[L] ((k : ℝ) / (2 : ℝ) ^ L) = if Even k then 0 else 1)

theorem relu_tropical_rational_equiv {d : ℕ} :
    (∀ f : ReLUNet d, ∃ P Q : TropPoly d, ∀ x : Fin d → ℝ, f.eval x = P.eval x - Q.eval x) ∧
    (∀ P Q : TropPoly d, ∃ f : ReLUNet d, ∀ x : Fin d → ℝ, f.eval x = P.eval x - Q.eval x) ∧
    (∀ P : TropPoly d,
      (∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ x y,
        P.eval (fun i => t * x i + (1 - t) * y i) ≤ t * P.eval x + (1 - t) * P.eval y) ∧
      (∀ x, ∃ ab ∈ P.terms, P.eval x = vdot ab.1 x + ab.2))

theorem rademacher_subgaussian_mgf :
    ∀ {d : ℕ} (x : Fin d → ℝ) (s : ℝ),
      ((1 : ℝ) / (2 : ℝ) ^ d) * ∑ r : Fin d → Bool, Real.exp (s * ∑ j : Fin d, rSign (r j) * x j) =
        ∏ j : Fin d, Real.cosh (s * x j) ∧
      ∏ j : Fin d, Real.cosh (s * x j) ≤ Real.exp (s ^ 2 * (∑ j : Fin d, (x j) ^ 2) / 2)

theorem achlioptas_unbiased_and_variance {k d : ℕ} (hk : 1 ≤ k) (x : Fin d → ℝ) :
    let Ω := Fin k → Fin d → Bool
    let w : ℝ := 1 / (2 : ℝ) ^ (k * d)
    let s2 : ℝ := ∑ j : Fin d, (x j) ^ 2
    let s4 : ℝ := ∑ j : Fin d, (x j) ^ 4
    w * ∑ R : Ω, achlioptasNormSq R x = s2 ∧
    w * ∑ R : Ω, (achlioptasNormSq R x - s2) ^ 2 = (2 / (k : ℝ)) * (s2 ^ 2 - s4) ∧
    (2 / (k : ℝ)) * (s2 ^ 2 - s4) ≤ (2 / (k : ℝ)) * s2 ^ 2

theorem achlioptas_jl_chebyshev_existence {N d k : ℕ} (x : Fin N → Fin d → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hk : ((N * (N - 1) : ℕ) : ℝ) < (k : ℝ) * ε ^ 2) :
    ∃ R : Fin k → Fin d → Bool, ∀ i j : Fin N,
      (1 - ε) * (∑ r : Fin d, (x i r - x j r) ^ 2) ≤
        achlioptasNormSq R (fun r => x i r - x j r) ∧
      achlioptasNormSq R (fun r => x i r - x j r) ≤
        (1 + ε) * (∑ r : Fin d, (x i r - x j r) ^ 2)

theorem achlioptas_jl_and_a52_witness :
    (let pts : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]
     IsSymPSD (fun i j => Real.exp (-1 * ∑ r : Fin 2, (pts i r - pts j r) ^ 2))) ∧
    (let H : Fin 3 → (Fin 2 → ℝ) × ℝ :=
       ![(fun i => if i = 0 then 1 else 0, 0),
         (fun i => if i = 1 then 1 else 0, 0),
         (fun _ => 1, -1)]
     (signVecs 3 2 H).card = 7 ∧ buck 3 2 = 7) ∧
    (let P : TropPoly 1 := (TropPoly.coord 0).tmax ⟨{(fun _ => -1, 0)}, Finset.singleton_nonempty _⟩
     let Q : TropPoly 1 := TropPoly.const 0
     ∀ x : Fin 1 → ℝ, P.eval x - Q.eval x = |x 0|) ∧
    (let x : Fin 2 → ℝ := ![1, 1]
     let w : ℝ := 1 / (2 : ℝ) ^ (4 * 2)
     w * ∑ R : Fin 4 → Fin 2 → Bool, achlioptasNormSq R x = 2 ∧
     w * ∑ R : Fin 4 → Fin 2 → Bool, (achlioptasNormSq R x - 2) ^ 2 = 1 ∧
     (1 : ℝ) < (2 / (4 : ℝ)) * (2 : ℝ) ^ 2)

```

### `A54` — A54 (`A-18` | NEW Level-2 Frontier: Simplicial Hodge Decomposition & Euler–Poincaré, Finite-Group Representation Theory for `G`-CNNs, Forman/Ollivier–Ricci Graph Curvature & Bonnet
*File*: `TheoryLab/NNSubRiemannian/A54HodgeSchurCurvatureAndKalman.lean` (1889 lines | 5 theorems, 6 lemmas, 17 defs)

```lean
theorem hodge_decomp_and_euler_poincare :
    (∀ {n₀ n₁ n₂ : ℕ} (B₁ : Matrix (Fin n₀) (Fin n₁) ℝ) (B₂ : Matrix (Fin n₁) (Fin n₂) ℝ),
      B₁ * B₂ = 0 →
      (hodgeLap1 B₁ B₂).IsSymm ∧
      (∀ x, 0 ≤ dotProduct x ((hodgeLap1 B₁ B₂).mulVec x)) ∧
      hodgeDown B₁ * hodgeUp B₂ = 0 ∧
      hodgeUp B₂ * hodgeDown B₁ = 0 ∧
      (∀ x, (hodgeLap1 B₁ B₂).mulVec x = 0 ↔ B₁.mulVec x = 0 ∧ B₂ᵀ.mulVec x = 0) ∧
      (∀ x : Fin n₁ → ℝ,
        ∃ (u v h : Fin n₁ → ℝ),
          u ∈ LinearMap.range B₁ᵀ.mulVecLin ∧
          v ∈ LinearMap.range B₂.mulVecLin ∧
          (hodgeLap1 B₁ B₂).mulVec h = 0 ∧
          x = u + v + h ∧
          dotProduct u v = 0 ∧ dotProduct u h = 0 ∧ dotProduct v h = 0 ∧
          dotProduct x x = dotProduct u u + dotProduct v v + dotProduct h h ∧
          ∀ u' v' h', u' ∈ LinearMap.range B₁ᵀ.mulVecLin → v' ∈ LinearMap.range B₂.mulVecLin →
            (hodgeLap1 B₁ B₂).mulVec h' = 0 → x = u' + v' + h' → u' = u ∧ v' = v ∧ h' = h) ∧
      ((n₀ : ℤ) - (n₁ : ℤ) + (n₂ : ℤ) =
        (Module.finrank ℝ (LinearMap.ker (B₁ * B₁ᵀ).mulVecLin) : ℤ) -
        (Module.finrank ℝ (LinearMap.ker (hodgeLap1 B₁ B₂).mulVecLin) : ℤ) +
        (Module.finrank ℝ (LinearMap.ker (B₂ᵀ * B₂).mulVecLin) : ℤ))) ∧
    (∀ {L : ℕ} (dims : ℕ → ℕ) (r β : ℕ → ℕ),
      r 0 = 0 → r (L + 1) = 0 →
      (∀ k ≤ L, dims k = r k + r (k + 1) + β k) →
      ∑ k ∈ Finset.range (L + 1), (-1 : ℤ) ^ k * (dims k : ℤ) =
      ∑ k ∈ Finset.range (L + 1), (-1 : ℤ) ^ k * (β k : ℤ))

theorem group_equivariant_maschke_schur_and_dim.{u} {G : Type u} [Group G] [Fintype G] :
    (∀ {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℝ),
      let MG : Matrix (Fin d) (Fin d) ℝ :=
        ((1 : ℝ) / (Fintype.card G : ℝ)) • ∑ g : G, (ρ g)ᵀ * ρ g
      MG.IsSymm ∧
      (∀ v : Fin d → ℝ, v ≠ 0 → 0 < dotProduct v (MG.mulVec v)) ∧
      (∀ g : G, (ρ g)ᵀ * MG * ρ g = MG) ∧
      (∀ W : Submodule ℝ (Fin d → ℝ), (∀ g : G, ∀ w ∈ W, (ρ g).mulVec w ∈ W) →
        ∃ W' : Submodule ℝ (Fin d → ℝ),
          (∀ g : G, ∀ v ∈ W', (ρ g).mulVec v ∈ W') ∧ IsCompl W W')) ∧
    (∀ {d₁ d₂ : ℕ}
      (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ),
      IsComplexIrrep ρ → IsComplexIrrep σ →
      ∀ T : Matrix (Fin d₂) (Fin d₁) ℂ, (∀ g : G, T * ρ g = σ g * T) →
      T = 0 ∨ (Function.Bijective T.mulVecLin ∧ d₁ = d₂)) ∧
    (∀ {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ),
      IsComplexIrrep ρ →
      ∀ T : Matrix (Fin d) (Fin d) ℂ, (∀ g : G, T * ρ g = ρ g * T) →
      ∃ c : ℂ, T = c • 1) ∧
    (∀ {d₁ d₂ : ℕ}
      (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ),
      IsComplexIrrep ρ → IsComplexIrrep σ → IsUnitaryRep ρ → IsUnitaryRep σ →
      (¬∃ S : Matrix (Fin d₂) (Fin d₁) ℂ, Function.Bijective S.mulVecLin ∧ ∀ g, S * ρ g = σ g * S) →
      (∀ a i : Fin d₂, ∀ b j : Fin d₁, ∑ g : G, σ g a i * star (ρ g b j) = 0) ∧
      ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, (σ g).trace * star (ρ g).trace = 0) ∧
    (∀ {d : ℕ}
      (ρ : G →* Matrix (Fin d) (Fin d) ℂ),
      IsComplexIrrep ρ → IsUnitaryRep ρ →
      (∀ a i b j : Fin d,
        ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, ρ g a i * star (ρ g b j) =
          if a = b ∧ i = j then (1 : ℂ) / (d : ℂ) else 0) ∧
      ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, (ρ g).trace * star (ρ g).trace = 1) ∧
    (∀ {d₁ d₂ : ℕ}
      (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ),
      IsUnitaryRep ρ → IsUnitaryRep σ →
      (Module.finrank ℂ (LinearMap.range (reynoldsLin ρ σ)) : ℂ) =
        ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, (σ g).trace * star (ρ g).trace ∧
      ∀ T : Matrix (Fin d₂) (Fin d₁) ℂ,
        T ∈ LinearMap.range (reynoldsLin ρ σ) ↔ (∀ g : G, T * ρ g = σ g * T))

theorem forman_ollivier_ricci_and_bonnet_myers.{u} {V : Type u} [Fintype V] :
    (∀ {n : ℕ}, 2 ≤ n → ∀ u v : Fin n, u ≠ v → formanRicciTri (knAdj n) u v = (n : ℤ)) ∧
    (∀ {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n),
      triCount adj u v = 0 → 2 ≤ gdeg adj u → 2 ≤ gdeg adj v → formanRicciTri adj u v ≤ 0) ∧
    (∀ {d : ℕ} (hd : 3 ≤ d),
      formanRicciTri (dumbbellAdj d) ⟨0, by omega⟩ ⟨d, by omega⟩ = 4 - 2 * (d : ℤ) ∧
      formanRicciTri (dumbbellAdj d) ⟨0, by omega⟩ ⟨1, by omega⟩ = (d : ℤ) - 1) ∧
    (∀ (d : V → V → ℝ) (μ ν : V → ℝ) (π : V → V → ℝ) (f : V → ℝ),
      IsCoupling μ ν π → (∀ x y, |f x - f y| ≤ d x y) →
      ∑ x, (μ x - ν x) * f x ≤ ∑ x, ∑ y, π x y * d x y) ∧
    (∀ (d : V → V → ℝ) (μ : V → V → ℝ)
      (κ₀ Jmax : ℝ) (L : ℕ) (v : Fin (L + 1) → V),
      0 < κ₀ →
      (∀ x, d x x = 0) → (∀ x y, d x y = d y x) → (∀ x y z, d x z ≤ d x y + d y z) →
      (∀ x y, 0 ≤ μ x y) → (∀ x, ∑ y, μ x y = 1) →
      (∀ x, jumpLen d μ x ≤ Jmax) →
      d (v 0) (v (Fin.last L)) = (L : ℝ) →
      (∀ i : Fin L, ∃ π, IsCoupling (μ (v i.castSucc)) (μ (v i.succ)) π ∧
        ∑ a, ∑ b, π a b * d a b ≤ 1 - κ₀) →
      d (v 0) (v (Fin.last L)) ≤ 2 * Jmax / κ₀) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ u v : Fin n, u ≠ v →
      let dK : Fin n → Fin n → ℝ := fun a b => if a = b then 0 else 1
      let μK : Fin n → Fin n → ℝ := fun a b => if a = b then 0 else 1 / ((n : ℝ) - 1)
      (∃ π, IsCoupling (μK u) (μK v) π ∧ ∑ a, ∑ b, π a b * dK a b = 1 / ((n : ℝ) - 1)) ∧
      (∀ π, IsCoupling (μK u) (μK v) π → 1 / ((n : ℝ) - 1) ≤ ∑ a, ∑ b, π a b * dK a b) ∧
      1 - (1 / ((n : ℝ) - 1)) = ((n : ℝ) - 2) / ((n : ℝ) - 1)) ∧
    (∀ {d : ℕ}, 2 ≤ d →
      let dT : Fin (2 * d) → Fin (2 * d) → ℝ := fun a b =>
        if a = b then 0
        else if a.val < d ∧ b.val < d then
          if a.val = 0 ∨ b.val = 0 then 1 else 2
        else if d ≤ a.val ∧ d ≤ b.val then
          if a.val = d ∨ b.val = d then 1 else 2
        else
          (if a.val < d then (if a.val = 0 then 0 else 1) else (if a.val = d then 0 else 1)) +
          1 +
          (if b.val < d then (if b.val = 0 then 0 else 1) else (if b.val = d then 0 else 1))
      let μu : Fin (2 * d) → ℝ := fun x =>
        if x.val = d ∨ (0 < x.val ∧ x.val < d) then 1 / (d : ℝ) else 0
      let μv : Fin (2 * d) → ℝ := fun x =>
        if x.val = 0 ∨ (d < x.val ∧ x.val < 2 * d) then 1 / (d : ℝ) else 0
      (∃ π, IsCoupling μu μv π ∧ ∑ a, ∑ b, π a b * dT a b = 3 - 4 / (d : ℝ)) ∧
      (∀ π, IsCoupling μu μv π → 3 - 4 / (d : ℝ) ≤ ∑ a, ∑ b, π a b * dT a b) ∧
      1 - (3 - 4 / (d : ℝ)) = 4 / (d : ℝ) - 2)

theorem kalman_controllability_and_cayley_hamilton {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T ≥ n, ∀ x : Fin n → ℝ,
      (∃ u : ℕ → Fin m → ℝ, ssmState A B u T = x) ↔
      (∃ u : ℕ → Fin m → ℝ, ssmState A B u n = x)) ∧
    (∀ T : ℕ,
      (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((ctrlGramian A B T).mulVec v)) ↔
      (∀ x : Fin n → ℝ, ∃ u : ℕ → Fin m → ℝ, ssmState A B u T = x)) ∧
    (∀ T : ℕ,
      let Wc := ctrlGramian A B T
      (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (Wc.mulVec v)) →
      ∀ xf : Fin n → ℝ,
      let uStar : ℕ → Fin m → ℝ := fun k =>
        if k < T then (A ^ (T - 1 - k) * B)ᵀ.mulVec (Wc⁻¹.mulVec xf) else 0
      ssmState A B uStar T = xf ∧
      (∑ k : Fin T, dotProduct (uStar k.val) (uStar k.val)) = dotProduct xf (Wc⁻¹.mulVec xf) ∧
      ∀ u : ℕ → Fin m → ℝ, ssmState A B u T = xf →
        ∑ k : Fin T, dotProduct (u k.val) (u k.val) =
          dotProduct xf (Wc⁻¹.mulVec xf) +
          ∑ k : Fin T, dotProduct (u k.val - uStar k.val) (u k.val - uStar k.val) ∧
        (∑ k : Fin T, dotProduct (u k.val) (u k.val) = dotProduct xf (Wc⁻¹.mulVec xf) ↔
          ∀ k : Fin T, u k.val = uStar k.val)) ∧
    (∀ T : ℕ,
      obsGramian A C T = ctrlGramian Aᵀ Cᵀ T ∧
      ((∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((obsGramian A C T).mulVec v)) ↔
       (∀ x₀ : Fin n → ℝ, (∀ k : Fin T, C.mulVec ((A ^ k.val).mulVec x₀) = 0) → x₀ = 0)))

theorem hodge_schur_curvature_kalman_a54_witness :
    (let B₁ : Matrix (Fin 3) (Fin 3) ℝ := ![![-1, 0, 1], ![1, -1, 0], ![0, 1, -1]]
     let B₂_hollow : Matrix (Fin 3) (Fin 0) ℝ := fun _ => Fin.elim0
     let B₂_filled : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![1], ![1]]
     B₁ * B₂_filled = 0 ∧
     (hodgeLap1 B₁ B₂_hollow).mulVec ![1, 1, 1] = 0 ∧
     (hodgeLap1 B₁ B₂_filled).mulVec ![1, 1, 1] ≠ 0 ∧
     Module.finrank ℝ (LinearMap.ker (hodgeLap1 B₁ B₂_hollow).mulVecLin) = 1 ∧
     Module.finrank ℝ (LinearMap.ker (hodgeLap1 B₁ B₂_filled).mulVecLin) = 0) ∧
    (let ρTriv : Multiplicative (ZMod 2) →* Matrix (Fin 1) (Fin 1) ℂ :=
       { toFun

```

### `A55` — A55 (`A-19` | NEW Level-2 Frontier: Cellular Sheaf Laplacians & Anti-Oversmoothing, 1-Lipschitz Orthogonal Layers (`Cayley` / `Householder QR` / `GroupSort`), Tensor Decomposition 
*File*: `TheoryLab/NNSubRiemannian/A55SheafCayleyQRTensorAndFrames.lean` (1579 lines | 4 theorems, 0 lemmas, 11 defs)

```lean
theorem cellular_sheaf_laplacian_and_twisted_cycle :
    (∀ (n m d : ℕ) (src tgt : Fin m → Fin n) (Fsrc Ftgt : Fin m → Matrix (Fin d) (Fin d) ℝ),
      let L := sheafLaplacian src tgt Fsrc Ftgt
      L.IsSymm ∧
      (∀ x : Fin n × Fin d → ℝ,
        x ⬝ᵥ L.mulVec x =
          ∑ e : Fin m, ∑ a : Fin d,
            ((Ftgt e).mulVec (stalkSlice x (tgt e)) a -
              (Fsrc e).mulVec (stalkSlice x (src e)) a) ^ 2) ∧
      (∀ x : Fin n × Fin d → ℝ, 0 ≤ x ⬝ᵥ L.mulVec x) ∧
      (∀ x : Fin n × Fin d → ℝ,
        L.mulVec x = 0 ↔
          ∀ e : Fin m, (Fsrc e).mulVec (stalkSlice x (src e)) =
            (Ftgt e).mulVec (stalkSlice x (tgt e)))) ∧
    (∀ {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (hL : L.IsHermitian)
       (η μ lamMax : ℝ) (x₀ h : Fin N → ℝ),
      0 < η → 0 < μ → μ ≤ lamMax → η * lamMax < 2 →
      (∀ i : Fin N, hL.eigenvalues i = 0 ∨
        (μ ≤ hL.eigenvalues i ∧ hL.eigenvalues i ≤ lamMax)) →
      L.mulVec h = 0 →
      (∀ v : Fin N → ℝ, L.mulVec v = 0 → v ⬝ᵥ (x₀ - h) = 0) →
      let ρ := max |1 - η * μ| |1 - η * lamMax|
      let step := fun x : Fin N → ℝ => (1 - η • L).mulVec x
      ρ < 1 ∧
      ∀ t : ℕ,
        step^[t] x₀ - h = step^[t] (x₀ - h) ∧
        (step^[t] x₀ - h) ⬝ᵥ (step^[t] x₀ - h) ≤ ρ ^ (2 * t) * ((x₀ - h) ⬝ᵥ (x₀ - h))) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℝ),
      let src : Fin n → Fin n := id
      let tgt : Fin n → Fin n := fun e => ⟨(e.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      let Fsrc : Fin n → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
      let Ftgt : Fin n → Matrix (Fin 2) (Fin 2) ℝ :=
        fun e => if e.val + 1 = n then M else 1
      let L := sheafLaplacian src tgt Fsrc Ftgt
      (∀ x : Fin n × Fin 2 → ℝ,
        L.mulVec x = 0 ↔
          (∀ v : Fin n, stalkSlice x v = stalkSlice x ⟨0, by omega⟩) ∧
          M.mulVec (stalkSlice x ⟨0, by omega⟩) = stalkSlice x ⟨0, by omega⟩) ∧
      ((∀ v : Fin 2 → ℝ, M.mulVec v = v → v = 0) →
        ∀ x : Fin n × Fin 2 → ℝ, L.mulVec x = 0 → x = 0) ∧
      (M = 1 → ∀ c : Fin 2 → ℝ,
        L.mulVec (fun p => c p.2) = 0))

theorem cayley_householder_qr_and_groupsort :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Aᵀ = -A →
      let Q := cayley A
      IsUnit (1 + A) ∧
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      1 + Q = (2 : ℝ) • (1 + A)⁻¹ ∧
      IsUnit (1 + Q) ∧
      cayley Q = A ∧
      ∀ (H : Matrix (Fin n) (Fin n) ℝ),
        ∀ i j : Fin n,
          HasDerivAt (fun t : ℝ => cayley (A + t • H) i j)
            (((-2 : ℝ) • ((1 + A)⁻¹ * H * (1 + A)⁻¹)) i j) 0) ∧
    (∀ (m : ℕ) (v : Fin m → ℝ), v ≠ 0 →
      (householder v).IsSymm ∧ householder v * householder v = 1 ∧
      (householder v)ᵀ * householder v = 1 ∧ (householder v).mulVec v = -v ∧
      ∀ w : Fin m → ℝ, v ⬝ᵥ w = 0 → (householder v).mulVec w = w) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin m) (Fin n) ℝ),
        Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = Q * R ∧
        ∀ (i : Fin m) (j : Fin n), j.val < i.val → R i j = 0) ∧
    (∀ a b c d : ℝ,
      (maxMin (a, b)).1 ^ 2 + (maxMin (a, b)).2 ^ 2 = a ^ 2 + b ^ 2 ∧
      ((maxMin (a, b)).1 - (maxMin (c, d)).1) ^ 2 +
        ((maxMin (a, b)).2 - (maxMin (c, d)).2) ^ 2 ≤ (a - c) ^ 2 + (b - d) ^ 2 ∧
      max |(maxMin (a, b)).1 - (maxMin (c, d)).1| |(maxMin (a, b)).2 - (maxMin (c, d)).2| ≤
        max |a - c| |b - d| ∧
      (maxMin (a, -a)).1 = |a|)

theorem tensor_hosvd_border_rank_and_strassen :
    (∀ (d : ℕ) (n : Fin d → ℕ) (Ps : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) ℝ)
       (T : (∀ j : Fin d, Fin (n j)) → ℝ) (ε : ℝ),
      (∀ k, (Ps k)ᵀ = Ps k ∧ Ps k * Ps k = Ps k) →
      (∀ k, tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) ≤ ε ^ 2) →
      tFrobSq (fun idx => T idx - tuckerProjAux Ps d T idx) ≤
        ∑ k : Fin d, tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) ∧
      (0 ≤ ε →
        Real.sqrt (tFrobSq (fun idx => T idx - tuckerProjAux Ps d T idx)) ≤
          Real.sqrt (d : ℝ) * ε)) ∧
    ((∀ i j k : Fin 2,
      Tendsto (fun ε : ℝ => ε⁻¹ *
        ((if i = 0 then 1 else ε) * (if j = 0 then 1 else ε) * (if k = 0 then 1 else ε) -
         (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0) * (if k = 0 then 1 else 0)))
        (𝓝[>] (0 : ℝ)) (𝓝 (wTensor i j k))) ∧
     ¬ ∃ u1 v1 w1 u2 v2 w2 : Fin 2 → ℝ,
        ∀ i j k : Fin 2, wTensor i j k = u1 i * v1 j * w1 k + u2 i * v2 j * w2 k) ∧
    (∀ {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R),
      strassenMul A B = A * B) ∧
    (∀ k : ℕ, 1 ≤ k → 7 ^ k < 8 ^ k)

theorem parseval_frames_naimark_and_a55_witness :
    (∀ (m d : ℕ) (f : Fin m → Fin d → ℝ) (A B : ℝ),
      0 < A → A ≤ B →
      (∀ x : Fin d → ℝ, A * (x ⬝ᵥ x) ≤ ∑ k : Fin m, (f k ⬝ᵥ x) ^ 2 ∧
        ∑ k : Fin m, (f k ⬝ᵥ x) ^ 2 ≤ B * (x ⬝ᵥ x)) →
      let F : Matrix (Fin m) (Fin d) ℝ := fun k i => f k i
      let S : Matrix (Fin d) (Fin d) ℝ := Fᵀ * F
      let fdual : Fin m → Fin d → ℝ := fun k => S⁻¹.mulVec (f k)
      S.IsSymm ∧ IsUnit S ∧
      (∀ x : Fin d → ℝ, ∑ k : Fin m, (fdual k ⬝ᵥ x) • f k = x) ∧
      (∀ x : Fin d → ℝ, ∑ k : Fin m, (f k ⬝ᵥ x) • fdual k = x) ∧
      (∀ x : Fin d → ℝ, B⁻¹ * (x ⬝ᵥ x) ≤ ∑ k : Fin m, (fdual k ⬝ᵥ x) ^ 2 ∧
        ∑ k : Fin m, (fdual k ⬝ᵥ x) ^ 2 ≤ A⁻¹ * (x ⬝ᵥ x)) ∧
      (∀ (x : Fin d → ℝ) (c : Fin m → ℝ), ∑ k : Fin m, c k • f k = x →
        ∑ k : Fin m, (c k) ^ 2 =
          ∑ k : Fin m, (fdual k ⬝ᵥ x) ^ 2 + ∑ k : Fin m, (c k - fdual k ⬝ᵥ x) ^ 2)) ∧
    (∀ (m d : ℕ) (F : Matrix (Fin m) (Fin d) ℝ), Fᵀ * F = 1 →
      d ≤ m ∧
      ∃ G : Matrix (Fin m) (Fin (m - d)) ℝ,
        Gᵀ * G = 1 ∧ Fᵀ * G = 0 ∧ F * Fᵀ + G * Gᵀ = 1) ∧
    (let src3 : Fin 3 → Fin 3 := id
     let tgt3 : Fin 3 → Fin 3 := fun e => ⟨(e.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩
     let L_tw := sheafLaplacian src3 tgt3 (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
       (fun e => if e.val + 1 = 3 then (-1 : Matrix (Fin 2) (Fin 2) ℝ) else 1)
     let L_un := sheafLaplacian src3 tgt3 (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
       (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
     (∀ x, L_tw.mulVec x = 0 → x = 0) ∧
     L_un.mulVec (fun p => (![1, 2] : Fin 2 → ℝ) p.2) = 0 ∧
     cayley ![![(0 : ℝ), -1], ![1, 0]] = ![![0, 1], ![-1, 0]] ∧
     ((maxMin (-1, 1)).1 ^ 2 + (maxMin (-1, 1)).2 ^ 2 = 2 ∧
       (max (0 : ℝ) (-1)) ^ 2 + (max (0 : ℝ) 1) ^ 2 = 1) ∧
     (let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![3, 4]]
      let B : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![1, 5]]
      strassenMul A B = ![![4, 10], ![10, 20]] ∧ A * B ≠ B * A) ∧
     (let F : Matrix (Fin 3) (Fin 2) ℝ :=
        ![![Real.sqrt (2 / 3), 0],
          ![-Real.sqrt (2 / 3) / 2, Real.sqrt 2 / 2],
          ![-Real.sqrt (2 / 3) / 2, -Real.sqrt 2 / 2]]
      let G : Matrix (Fin 3) (Fin 1) ℝ :=
        ![![Real.sqrt (1 / 3)], ![Real.sqrt (1 / 3)], ![Real.sqrt (1 / 3)]]
      Fᵀ * F = 1 ∧ Gᵀ * G = 1 ∧ Fᵀ * G = 0 ∧ F * Fᵀ + G * Gᵀ = 1))

```

### `A56` — A56 (`A-20` | NEW Level-2 Frontier: Hyperbolic / Poincaré Ball & Gromov `2 log 2`-Hyperbolicity, Converse Cayley `O(n) \ {-1} → so(n)` [Closing `A55` Gap!] + Rodrigues & Quaternion
*File*: `TheoryLab/NNSubRiemannian/A56HyperbolicQuaternionStiefelChebyshev.lean` (2527 lines | 5 theorems, 0 lemmas, 28 defs)

```lean
theorem hyperbolic_lorentz_poincare_and_gromov :
    (∀ {d : ℕ} (u v w : Fin (d + 1) → ℝ),
      IsHyperboloid u → IsHyperboloid v → IsHyperboloid w →
      lorentzInner u v ≤ -1 ∧
      0 ≤ hypDist u v ∧ (hypDist u v = 0 ↔ u = v) ∧
      hypDist u v = hypDist v u ∧
      hypDist u w ≤ hypDist u v + hypDist v w) ∧
    (∀ {d : ℕ} (u : Fin (d + 1) → ℝ), IsHyperboloid u →
      ∑ i : Fin d, (lorentzToPoincare u i) ^ 2 < 1 ∧
      poincareToLorentz (lorentzToPoincare u) = u) ∧
    (∀ {d : ℕ} (x y : Fin d → ℝ),
      ∑ i : Fin d, x i ^ 2 < 1 → ∑ i : Fin d, y i ^ 2 < 1 →
      IsHyperboloid (poincareToLorentz x) ∧
      lorentzToPoincare (poincareToLorentz x) = x ∧
      hypDist (poincareToLorentz x) (poincareToLorentz y) = poincareDist x y) ∧
    (∀ {d : ℕ} (u v z w : Fin (d + 1) → ℝ),
      IsHyperboloid u → IsHyperboloid v → IsHyperboloid z → IsHyperboloid w →
      Real.sinh (hypDist u z / 2) * Real.sinh (hypDist v w / 2) ≤
        Real.sinh (hypDist u v / 2) * Real.sinh (hypDist z w / 2) +
        Real.sinh (hypDist u w / 2) * Real.sinh (hypDist v z / 2)) ∧
    (∀ {d : ℕ} (u v z w : Fin (d + 1) → ℝ),
      IsHyperboloid u → IsHyperboloid v → IsHyperboloid z → IsHyperboloid w →
      hypDist u z + hypDist v w ≤
        max (hypDist u v + hypDist z w) (hypDist u w + hypDist z v) + 4 * Real.log 2) ∧
    (∀ {k : ℕ} (w : Fin k → ℝ), (∀ i, 0 ≤ w i) → IsGromovHyperbolic (starDist w) 0) ∧
    (∀ δ : ℝ, 0 ≤ δ → ¬ IsGromovHyperbolic eucDist2 δ)

theorem converse_cayley_rodrigues_and_quaternion_so3 :
    (∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ),
      Qᵀ * Q = 1 → IsUnit (1 + Q) →
      let A := A55.cayley Q
      Aᵀ = -A ∧ IsUnit (1 + A) ∧ A55.cayley A = Q ∧ Q.det = 1) ∧
    (∀ u v : Fin 3 → ℝ,
      (hat3 u)ᵀ = -hat3 u ∧
      (hat3 u).mulVec v = cross3 u v ∧
      hat3 u * hat3 v - hat3 v * hat3 u = hat3 (cross3 u v)) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = -A → ∃! u : Fin 3 → ℝ, hat3 u = A) ∧
    (∀ (u : Fin 3 → ℝ) (θ θ₁ θ₂ : ℝ), u ⬝ᵥ u = 1 →
      (∀ v : Fin 3 → ℝ, (rodrigues u θ).mulVec v =
        Real.cos θ • v + Real.sin θ • cross3 u v + ((1 - Real.cos θ) * (u ⬝ᵥ v)) • u) ∧
      (rodrigues u θ)ᵀ * rodrigues u θ = 1 ∧ (rodrigues u θ).det = 1 ∧
      rodrigues u 0 = 1 ∧
      rodrigues u θ₁ * rodrigues u θ₂ = rodrigues u (θ₁ + θ₂) ∧
      (rodrigues u θ).mulVec u = u ∧
      (rodrigues u θ).trace = 1 + 2 * Real.cos θ) ∧
    (∀ p q : Quat4,
      qNormSq (qMul p q) = qNormSq p * qNormSq q ∧
      quatToMat (qMul p q) = quatToMat p * quatToMat q) ∧
    (∀ q : Quat4, qNormSq q = 1 →
      (quatToMat q)ᵀ * quatToMat q = 1 ∧ (quatToMat q).det = 1 ∧
      (quatToMat q = 1 ↔ q = (1, 0, 0, 0) ∨ q = (-1, 0, 0, 0))) ∧
    (∀ q₁ q₂ : Quat4, qNormSq q₁ = 1 → qNormSq q₂ = 1 →
      (quatToMat q₁ = quatToMat q₂ ↔ q₁ = q₂ ∨ q₁ = qNeg q₂)) ∧
    (∀ (u : Fin 3 → ℝ) (θ : ℝ), u ⬝ᵥ u = 1 →
      quatToMat (Real.cos (θ / 2), Real.sin (θ / 2) * u 0,
        Real.sin (θ / 2) * u 1, Real.sin (θ / 2) * u 2) = rodrigues u θ)

theorem stiefel_and_grassmannian_geometry :
    (∀ {n p : ℕ} (U G H Z : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U →
      IsStiefelTan U (stiefelProj U G) ∧
      stiefelProj U (stiefelProj U G) = stiefelProj U G ∧
      frobInner (stiefelProj U G) H = frobInner G (stiefelProj U H) ∧
      (IsStiefelTan U Z →
        frobInner (G - stiefelProj U G) Z = 0 ∧
        frobInner G Z = frobInner (stiefelProj U G) Z) ∧
      frobNormSq G = frobNormSq (stiefelProj U G) + frobNormSq (G - stiefelProj U G)) ∧
    (∀ {n p : ℕ} (Q W : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin p) (Fin p) ℝ),
      IsStiefel Q → IsStiefel W → S.IsHermitian →
      (∀ v : Fin p → ℝ, 0 ≤ v ⬝ᵥ S.mulVec v) →
      frobNormSq (Q - Q * S) ≤ frobNormSq (W - Q * S) ∧
      ((∀ v : Fin p → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S.mulVec v) →
        (frobNormSq (Q - Q * S) = frobNormSq (W - Q * S) ↔ W = Q))) ∧
    (∀ {n p : ℕ} (U V : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ),
      Rᵀ * R = 1 → (U * R) * (U * R)ᵀ = U * Uᵀ) ∧
    (∀ {n p : ℕ} (U V : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U → IsStiefel V →
      (U * Uᵀ = V * Vᵀ ↔ ∃ R : Matrix (Fin p) (Fin p) ℝ, Rᵀ * R = 1 ∧ V = U * R)) ∧
    (∀ {n p : ℕ} (U V W : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U → IsStiefel V → IsStiefel W →
      grassDistSq U V = (p : ℝ) - frobNormSq (Uᵀ * V) ∧
      0 ≤ grassDistSq U V ∧ grassDistSq U V ≤ (p : ℝ) ∧
      (grassDistSq U V = 0 ↔ U * Uᵀ = V * Vᵀ) ∧
      (grassDistSq U V = (p : ℝ) ↔ Uᵀ * V = 0) ∧
      Real.sqrt (grassDistSq U W) ≤ Real.sqrt (grassDistSq U V) + Real.sqrt (grassDistSq V W)) ∧
    (∀ {n p : ℕ} (U Z : Matrix (Fin n) (Fin p) ℝ),
      IsStiefel U → IsStiefelTan U Z →
      let Vpart := U * (Uᵀ * Z)
      let Hpart := Z - Vpart
      Z = Vpart + Hpart ∧ (Uᵀ * Z)ᵀ = -(Uᵀ * Z) ∧ Uᵀ * Hpart = 0 ∧
      frobInner Vpart Hpart = 0)

theorem chebyshev_minimax_and_christoffel_darboux :
    (∀ (n : ℕ) (θ : ℝ), (chebT n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (chebT n).natDegree = n ∧ (chebT n).leadingCoeff = (2 : ℝ) ^ (n - 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(chebT n).eval x| ≤ 1) ∧
      (∀ k : ℕ, k ≤ n → (chebT n).eval (Real.cos ((k : ℝ) * Real.pi / n)) = (-1 : ℝ) ^ k)) ∧
    (∀ (n : ℕ) (p : Polynomial ℝ), 1 ≤ n → p.Monic → p.natDegree = n →
      (∃ x ∈ Set.Icc (-1 : ℝ) 1, 1 / (2 : ℝ) ^ (n - 1) ≤ |p.eval x|) ∧
      ((∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1 / (2 : ℝ) ^ (n - 1)) →
        p = Polynomial.C (1 / (2 : ℝ) ^ (n - 1)) * chebT n)) ∧
    (∀ (n : ℕ) (p : Polynomial ℝ) (y : ℝ), 1 ≤ n → p.natDegree ≤ n →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) → 1 ≤ |y| →
      |p.eval y| ≤ |(chebT n).eval y|) ∧
    (∀ (α β : ℕ → ℝ) (h0 : ℝ), 0 < h0 → (∀ k : ℕ, 0 < β (k + 1)) →
      ∀ (n : ℕ) (x y : ℝ),
        (x - y) * ∑ k ∈ Finset.range (n + 1),
            (orthPoly α β k).eval x * (orthPoly α β k).eval y / orthNorm h0 β k =
          ((orthPoly α β (n + 1)).eval x * (orthPoly α β n).eval y -
            (orthPoly α β n).eval x * (orthPoly α β (n + 1)).eval y) / orthNorm h0 β n) ∧
    (∀ (α β : ℕ → ℝ) (h0 : ℝ), 0 < h0 → (∀ k : ℕ, 0 < β (k + 1)) →
      ∀ (n : ℕ) (x : ℝ),
        0 < ∑ k ∈ Finset.range (n + 1), ((orthPoly α β k).eval x) ^ 2 / orthNorm h0 β k ∧
        ∑ k ∈ Finset.range (n + 1), ((orthPoly α β k).eval x) ^ 2 / orthNorm h0 β k =
          ((orthPoly α β (n + 1)).derivative.eval x * (orthPoly α β n).eval x -
            (orthPoly α β n).derivative.eval x * (orthPoly α β (n + 1)).eval x) /
              orthNorm h0 β n ∧
        ((orthPoly α β (n + 1)).eval x = 0 → (orthPoly α β (n + 1)).derivative.eval x ≠ 0)) ∧
    (∀ (N i j : ℕ), 1 ≤ N → i < N → j < N →
      ∑ k : Fin N,
        (chebT i).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * N))) *
        (chebT j).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * N))) =
        if i = j then (if i = 0 then (N : ℝ) else (N : ℝ) / 2) else 0)

theorem hyperbolic_quat_stiefel_cheb_a56_witness :
    (let x : Fin 1 → ℝ := ![1 / 2]
     poincareToLorentz x = ![5 / 3, 4 / 3] ∧
     hypDist (Fin.cons 1 (fun _ => 0)) (poincareToLorentz x) = Real.log 3) ∧
    (let e2 : Fin 3 → ℝ := ![0, 0, 1]
     rodrigues e2 (Real.pi / 2) = ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] ∧
     quatToMat (Real.sqrt 2 / 2, 0, 0, Real.sqrt 2 / 2) = rodrigues e2 (Real.pi / 2) ∧
     (rodrigues e2 (Real.pi / 2)).trace = 1) ∧
    (let U : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![0], ![0]]
     let V : Matrix (Fin 3) (Fin 1) ℝ := ![![0], ![1], ![0]]
     grassDistSq U V = 1) ∧
    ((chebT 2).eval 1 = 1 ∧ (chebT 2).eval 0 = -1 ∧ (chebT 2).eval (-1) = 1 ∧
     (chebT 2).eval 2 = 7 ∧
     (∑ k : Fin 2,
       (chebT 1).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / 4)) *
       (chebT 0).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / 4)) = 0) ∧
     (∑ k : Fin 2,
       (chebT 1).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / 4)) ^ 2 = 1))

```

### `A57` — A57 (`A-21` | NEW Level-2 Frontier — Opening Tier-21 Pillar `A`, 252nd Lean File!)
*File*: `TheoryLab/NNSubRiemannian/A57SSMTustinLovaszOMPKruskalFFT.lean` (2184 lines | 4 theorems, 0 lemmas, 22 defs)

```lean
theorem ssm_tustin_jury_lyapunov_and_hankel :
    (∀ {Δ : ℝ} {s : ℂ}, 0 < Δ →
      (s.re ≤ 0 → 1 - ((Δ / 2 : ℝ) : ℂ) * s ≠ 0) ∧
      (1 - ((Δ / 2 : ℝ) : ℂ) * s ≠ 0 →
        (s.re < 0 ↔ ‖tustinScalar Δ s‖ < 1) ∧
        (s.re = 0 ↔ ‖tustinScalar Δ s‖ = 1) ∧
        (0 < s.re ↔ 1 < ‖tustinScalar Δ s‖))) ∧
    (∀ {n m : ℕ} (Δ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
      (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin n) ℝ),
      0 < Δ → IsUnit (1 - (Δ / 2) • A).det →
      (A * W + W * Aᵀ + B * Bᵀ = 0 ↔
        tustinMatA Δ A * W * (tustinMatA Δ A)ᵀ - W +
          tustinMatB Δ A B * (tustinMatB Δ A B)ᵀ = 0)) ∧
    (∀ a₁ a₀ : ℝ,
      (∀ z : ℂ, z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
        |a₀| < 1 ∧ 0 < 1 + a₁ + a₀ ∧ 0 < 1 - a₁ + a₀) ∧
    (∀ {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ),
      (∀ T : ℕ, A * A54.ctrlGramian A B T * Aᵀ - A54.ctrlGramian A B T + B * Bᵀ =
        (A ^ T * B) * (A ^ T * B)ᵀ) ∧
      ((∃ M ρ : ℝ, 0 ≤ M ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ t : ℕ, ∀ i j : Fin n, |(A ^ t) i j| ≤ M * ρ ^ t) →
        ∃ Wc Wo : Matrix (Fin n) (Fin n) ℝ,
          (∀ i j, HasSum (fun t : ℕ => ((A ^ t * B) * (A ^ t * B)ᵀ) i j) (Wc i j)) ∧
          (∀ i j, HasSum (fun t : ℕ => ((C * A ^ t)ᵀ * (C * A ^ t)) i j) (Wo i j)) ∧
          A * Wc * Aᵀ - Wc + B * Bᵀ = 0 ∧
          (∀ W : Matrix (Fin n) (Fin n) ℝ, A * W * Aᵀ - W + B * Bᵀ = 0 → W = Wc) ∧
          Wcᵀ = Wc ∧
          (∀ x : Fin n → ℝ, 0 ≤ dotProduct x (Wc.mulVec x)) ∧
          HasSum (fun t : ℕ => frobNormSq (C * A ^ t * B)) (Matrix.trace (C * Wc * Cᵀ)) ∧
          Matrix.trace (C * Wc * Cᵀ) = Matrix.trace (Bᵀ * Wo * B))) ∧
    (∀ {n : ℕ} (Wc Wo T : Matrix (Fin n) (Fin n) ℝ), IsUnit T.det →
      let Wc' := T * Wc * Tᵀ
      let Wo' := (Tᵀ)⁻¹ * Wo * T⁻¹
      Wc' * Wo' = T * (Wc * Wo) * T⁻¹ ∧
      (Wc' * Wo').trace = (Wc * Wo).trace ∧
      (Wc' * Wo').det = (Wc * Wo).det ∧
      (Wc' * Wo').charpoly = (Wc * Wo).charpoly) ∧
    (∀ {a b c : ℝ}, |a| < 1 → b ≠ 0 → c ≠ 0 →
      let T := Real.sqrt (|c| / |b|)
      let σH := |b * c| / (1 - a ^ 2)
      T ^ 2 * (b ^ 2 / (1 - a ^ 2)) = σH ∧
      T⁻¹ ^ 2 * (c ^ 2 / (1 - a ^ 2)) = σH ∧
      HasSum (fun t : ℕ => |c * a ^ t * b|) (|b * c| / (1 - |a|)) ∧
      |b * c| / (1 - |a|) = σH * (1 + |a|) ∧
      |b * c| / (1 - |a|) ≤ 2 * σH)

theorem lovasz_theta_shannon_capacity_and_c5 :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}
      (adj : V → V → Bool) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthoRepV adj u c → (indepNumV adj : ℝ) ≤ lovaszValV u c) ∧
    (∀ {V : Type*} [Fintype V] [Nonempty V] {k : ℕ}
      (adj : V → V → Bool) (col : V → Fin k),
      (∀ i j : V, i ≠ j → col i = col j → adj i j = true) →
      ∃ (u : V → Fin k → ℝ) (c : Fin k → ℝ),
        IsOrthoRepV adj u c ∧ lovaszValV u c = (k : ℝ)) ∧
    (∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
      [Nonempty V₁] [Nonempty V₂] {d₁ d₂ : ℕ}
      (adj₁ : V₁ → V₁ → Bool) (adj₂ : V₂ → V₂ → Bool)
      (u₁ : V₁ → Fin d₁ → ℝ) (c₁ : Fin d₁ → ℝ)
      (u₂ : V₂ → Fin d₂ → ℝ) (c₂ : Fin d₂ → ℝ),
      IsOrthoRepV adj₁ u₁ c₁ → IsOrthoRepV adj₂ u₂ c₂ →
      ∃ (u : V₁ × V₂ → Fin (d₁ * d₂) → ℝ) (c : Fin (d₁ * d₂) → ℝ),
        IsOrthoRepV (strongProdV adj₁ adj₂) u c ∧
        lovaszValV u c ≤ lovaszValV u₁ c₁ * lovaszValV u₂ c₂) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}
      (adj : V → V → Bool) (u : V → Fin d → ℝ) (c : Fin d → ℝ) (k : ℕ),
      IsOrthoRepV adj u c →
      (indepNumV (strongPowV adj k) : ℝ) ≤ (lovaszValV u c) ^ k ∧
      (1 ≤ k → (indepNumV (strongPowV adj k) : ℝ) ^ (1 / (k : ℝ)) ≤ lovaszValV u c)) ∧
    (∀ {n : ℕ} (adj : Fin n → Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℝ)
      (d lam_min : ℝ), 0 < n → A47.IsRegularAdj A d →
      (∀ u, A u u = 0) →
      (∀ u v, u ≠ v → adj u v = false → A u v = 0) →
      0 ≤ d → lam_min < 0 →
      (∀ x : Fin n → ℝ, lam_min * A47.normSq x ≤ A47.quadBilin A x x) →
      let t := (n : ℝ) / (d - lam_min)
      let B : Matrix (Fin n) (Fin n) ℝ := fun u v => 1 - t * A u v
      (∀ u, B u u = 1) ∧
      (∀ u v, u ≠ v → adj u v = false → B u v = 1) ∧
      (∀ x : Fin n → ℝ, A47.quadBilin B x x ≤
        ((n : ℝ) * (-lam_min) / (d - lam_min)) * A47.normSq x) ∧
      (indepNumV adj : ℝ) ≤ (n : ℝ) * (-lam_min) / (d - lam_min)) ∧
    ((∃ (u : ZMod 5 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
        IsOrthoRepV c5Adj u c ∧ lovaszValV u c = Real.sqrt 5) ∧
      indepNumV c5Adj = 2 ∧
      indepNumV (strongProdV c5Adj c5Adj) = 5 ∧
      (∀ k : ℕ, 1 ≤ k → indepNumV (strongPowV c5Adj (2 * k)) = 5 ^ k) ∧
      IsGreatest {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧
        r = (indepNumV (strongPowV c5Adj k) : ℝ) ^ (1 / (k : ℝ))} (Real.sqrt 5))

theorem omp_erc_coherence_and_khatri_rao.{u} :
    (∀ {d m : ℕ} (D : Matrix (Fin d) (Fin m) ℝ) (S : Finset (Fin m)) (c : {i : Fin m // i ∈ S} → ℝ),
      S.Nonempty → IsUnit (gramSub D S).det →
      (∀ j : Fin m, j ∉ S → ∑ i : {i : Fin m // i ∈ S}, |ercVec D S j i| < 1) →
      let r := (colSubmat D S).mulVec c
      r ≠ 0 →
      (∃ i ∈ S, 0 < |dotProduct (fun k => D k i) r|) ∧
      (∀ j : Fin m, j ∉ S → ∃ i ∈ S,
        |dotProduct (fun k => D k j) r| < |dotProduct (fun k => D k i) r|)) ∧
    (∀ {d m : ℕ} (D : Matrix (Fin d) (Fin m) ℝ) (S : Finset (Fin m)) (μ : ℝ),
      0 ≤ μ → (∀ i : Fin m, colGram D i i = 1) →
      (∀ i j : Fin m, i ≠ j → |colGram D i j| ≤ μ) →
      (2 * (S.card : ℝ) - 1) * μ < 1 →
      IsUnit (gramSub D S).det ∧
      (∀ j : Fin m, j ∉ S → ∑ i : {i : Fin m // i ∈ S}, |ercVec D S j i| < 1)) ∧
    (∀ {K : Type u} [Field K] {m₁ m₂ R kA kB : ℕ}
      (A : Matrix (Fin m₁) (Fin R) K) (B : Matrix (Fin m₂) (Fin R) K),
      1 ≤ kA → 1 ≤ kB → HasKRank A kA → HasKRank B kB →
      HasKRank (khatriRao A B) (min R (kA + kB - 1))) ∧
    (∀ {K : Type u} [Field K] {m₁ m₂ m₃ : ℕ}
      (a b : Fin 2 → Fin m₁ → K) (c d : Fin 2 → Fin m₂ → K) (e f : Fin 2 → Fin m₃ → K),
      LinearIndependent K a → LinearIndependent K b →
      LinearIndependent K c → LinearIndependent K d →
      LinearIndependent K e → LinearIndependent K f →
      (∀ i j k, a 0 i * c 0 j * e 0 k + a 1 i * c 1 j * e 1 k =
        b 0 i * d 0 j * f 0 k + b 1 i * d 1 j * f 1 k) →
      ((∀ i j k, b 0 i * d 0 j * f 0 k = a 0 i * c 0 j * e 0 k) ∧
        (∀ i j k, b 1 i * d 1 j * f 1 k = a 1 i * c 1 j * e 1 k)) ∨
      ((∀ i j k, b 0 i * d 0 j * f 0 k = a 1 i * c 1 j * e 1 k) ∧
        (∀ i j k, b 1 i * d 1 j * f 1 k = a 0 i * c 0 j * e 0 k)))

theorem wht_cooley_tukey_butterfly_and_a57_witness :
    (∀ k : ℕ,
      (sylvester k)ᵀ = sylvester k ∧
      sylvester k * (sylvester k)ᵀ = ((2 ^ k : ℕ) : ℝ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) ∧
      (∀ x : Fin (2 ^ k) → ℝ, fwht k x = (sylvester k).mulVec x) ∧
      fwhtOps k = k * 2 ^ k) ∧
    (∀ (k : ℕ) (x : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ k)),
      fftRadix2 k x j =
        A49.dft (2 ^ k) (fun n => x ⟨n.val, ZMod.val_lt n⟩) (j.val : ZMod (2 ^ k))) ∧
    (∀ k : ℕ, 2 * fftOps k = k * 2 ^ k ∧ (1 ≤ k → fftOps k < (2 ^ k) ^ 2)) ∧
    (tustinScalar 2 (-1) = 0 ∧ ‖tustinScalar 2 Complex.I‖ = 1 ∧
      ((|(1 / 4 : ℝ)| < 1 ∧ 0 < 1 + (1 / 2 : ℝ) + 1 / 4 ∧ 0 < 1 - (1 / 2 : ℝ) + 1 / 4) ∧
        ¬ (|(1 : ℝ)| < 1 ∧ 0 < 1 + (2 : ℝ) + 1 ∧ 0 < 1 - (2 : ℝ) + 1)) ∧
      ((Real.sqrt (|(1 / 2 : ℝ)| / |(3 : ℝ)|)) ^ 2 * ((3 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2)) = 2)) ∧
    (fwhtOps 3 = 24 ∧ 24 < (2 ^ 3) ^ 2 ∧ fftOps 2 = 4 ∧ 4 < (2 ^ 2) ^ 2) ∧
    (Real.sqrt 5 ^ 2 = 5 ∧ (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (3 : ℝ))

```
