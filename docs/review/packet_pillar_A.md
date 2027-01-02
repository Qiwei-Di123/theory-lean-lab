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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `8683304`, committed `2027-01-02 13:12:37 +0000`)
- **Generated**: `2027-01-02 13:19 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 380 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `380` Lean files (`415,891` lines), **`2847`** public `theorem` declarations, **`2107`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=62 (Architecture) | `O`=70 (Optimizers) | `D`=63 (Dynamics & Generalization) | `M`=59 (Macro Effective Theory) | Base=95

---
## All 62 Modules in Pillar `A` — Exact Lean Theorem Signatures (Proof Bodies Stripped)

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

### `A24` — A36 (`A-7` | Level-2 Frontier: Generative Flow Matching & Rectified Flow Geometry): — Conditional Flow Matching Unbiasedness, Benamou-Brenier Straight-Line Optimality, — 1-Step Rec
*File*: `TheoryLab/NNSubRiemannian/A24FlowMatchingAndRectifiedFlow.lean` (651 lines | 5 theorems, 3 lemmas, 5 defs)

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

### `A25` — A37 (`A-6` | Level-2 Frontier): Permutation-Invariant Attention vs. Recurrent State-Tracking Separation
*File*: `TheoryLab/NNSubRiemannian/A25AttentionVsRNNStateTracking.lean` (502 lines | 4 theorems, 0 lemmas, 9 defs)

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

### `A26` — A38 (`A-8` | Level-2 Frontier: Equivariant, Geometric, Graph & Multimodal Architectures): — DeepSets `S_n` Equivariance Characterization, Reynolds Group Averaging, GNN Oversmoothin
*File*: `TheoryLab/NNSubRiemannian/A26EquivariantGNNAndWL.lean` (512 lines | 6 theorems, 0 lemmas, 6 defs)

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

### `A27` — A39 (`A-9` | Level-2 Frontier: Test-Time Compute, Looped / Universal Transformers & Adaptive Depth): — DEQ Fixed-Point Implicit Differentiation & `O(1)`-Memory Neumann Backward, — 
*File*: `TheoryLab/NNSubRiemannian/A27LoopedDEQAndCoTScratchpad.lean` (1107 lines | 5 theorems, 1 lemmas, 15 defs)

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

### `A28` — A40 (`A-7` | Level-2 Deepening toward `SOLID`: Generative Models & Continuous-Time Flows): — Exact Tweedie Formula, Hyvärinen Score-Matching Equivalence, Probability-Flow ODE Conti
*File*: `TheoryLab/NNSubRiemannian/A28ScoreMatchingTweedieAndPFODE.lean` (615 lines | 4 theorems, 0 lemmas, 14 defs)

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

### `A29` — A41 (`A-8` | Level-2 Deepening toward `SOLID`: Equivariant, Geometric, Graph & Multimodal Architectures): — `SO(2)`/`SO(3)` Schur Equivariance & Cross-Product Parity Separation, — 
*File*: `TheoryLab/NNSubRiemannian/A29SO3SchurAPPNP2WLAndProcrustes.lean` (883 lines | 4 theorems, 0 lemmas, 13 defs)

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

### `A30` — A42 (`A-6` | Level-2 Deepening): Dyck-1 / `a^n b^n` vs. Finite-State Automata, Associative Recall & `IP₂` Lindsey Communication Lower Bound, and Telgarsky ReLU Sawtooth Depth–Width
*File*: `TheoryLab/NNSubRiemannian/A30DyckAssociativeRecallIP2AndTelgarsky.lean` (1555 lines | 4 theorems, 0 lemmas, 29 defs)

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

### `A31` — A43 (`A-9` | Level-2 Deepening): Contractive DEQ Parameter Sensitivity, — Anchored vs. Collapsing Looped Attention & PonderNet Geometric Halting Budget Law
*File*: `TheoryLab/NNSubRiemannian/A31DEQSensitivityAnchoredAttentionAndPonderNet.lean` (849 lines | 4 theorems, 0 lemmas, 10 defs)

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

### `A32` — A44 (`A-10` | New Level-2 Frontier: Mechanistic Interpretability, Superposition & Concept Erasure): — Welch Bound & Superposition Phase Transition, Mutual-Coherence `ℓ₁` / SAE Reco
*File*: `TheoryLab/NNSubRiemannian/A32SuperpositionSAERecoveryAndLEACE.lean` (1201 lines | 4 theorems, 0 lemmas, 15 defs)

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

### `A33` — A45 (`A-11` | New Level-2 Frontier: Approximation Theory, Barron Spaces & Depth-Rate Separations): — Maurey–Barron `O(1/m)` Rate, Kolmogorov `m`-Width, Yarotsky `4^{-(K+1)}` ReLU D
*File*: `TheoryLab/NNSubRiemannian/A33ApproximationBarronAndYarotsky.lean` (1454 lines | 4 theorems, 0 lemmas, 7 defs)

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

### `A34` — A46 (`A-12` | NEW Level-2 Frontier: Modern Hopfield Networks, Dense Associative Memory & Attention Equivalence)
*File*: `TheoryLab/NNSubRiemannian/A34ModernHopfieldAndAssociativeMemory.lean` (1454 lines | 6 theorems, 11 lemmas, 11 defs)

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

### `A35` — A35 (P0 Flagship #1, Stage 1): Training-Order Variance from Vertical Holonomy
*File*: `TheoryLab/NNSubRiemannian/A35HolonomyOrderVariance.lean` (2736 lines | 10 theorems, 11 lemmas, 6 defs)

```lean
theorem eulerEpoch_sub_reverse_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) {θ₀ : E}
    (hYs : ∀ Y ∈ Ys, DifferentiableAt ℝ Y θ₀) :
    Filter.Tendsto
      (fun η : ℝ => (η ^ 2)⁻¹ • (eulerEpoch Ys η θ₀ - eulerEpoch Ys.reverse η θ₀))
      (nhdsWithin 0 {0}ᶜ) (nhds (pairBrackets Ys θ₀))

theorem pairBrackets_ofFn_eq_sum_pairs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {N : ℕ} (Ys : Fin N → E → E) {θ₀ : E},
      (∀ i : Fin N, DifferentiableAt ℝ (Ys i) θ₀) →
      pairBrackets (List.ofFn Ys) θ₀ =
        ∑ a : Fin N, ∑ c : Fin N, if a < c then lieBracket (Ys a) (Ys c) θ₀ else 0
  | 0, _, _, _ => by simp [pairBrackets]
  | n + 1, Ys, θ₀, hYs => by
      rw [List.ofFn_succ, pairBrackets,
        pairBrackets_ofFn_eq_sum_pairs (fun i : Fin n => Ys i.succ) (fun i => hYs i.succ)]
      have hsf : sumFields (List.ofFn (fun i : Fin n => Ys i.succ)) =
          fun x => ∑ i : Fin n, Ys i.succ x

theorem nearestPoint_fderiv_eq_vertProj
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {P : E → E} {θ₀ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ₀))
    (hP0 : P θ₀ = θ₀)
    (hP_diff : DifferentiableAt ℝ P θ₀)
    (hP_mem : ∀ᶠ x in nhds θ₀, Φ (P x) = Φ θ₀)
    (hP_min : ∃ δ > 0, ∀ x ∈ Metric.ball θ₀ δ, ∀ y ∈ Metric.ball θ₀ δ,
      Φ y = Φ θ₀ → ‖x - P x‖ ≤ ‖x - y‖) :
    fderiv ℝ P θ₀ = (vertSpace Φ θ₀).starProjection

theorem lossGradField_vertProj_lieBracket
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {ℓ₁ ℓ₂ : F → ℝ} {θ₀ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hℓ₁ : ContDiffAt ℝ 2 ℓ₁ (Φ θ₀)) (hℓ₂ : ContDiffAt ℝ 2 ℓ₂ (Φ θ₀)) :
    vertProj Φ θ₀ (lieBracket (lossGradField Φ ℓ₁) (lossGradField Φ ℓ₂) θ₀) =
      -(2 : ℝ) • vertCouplingMinus Φ θ₀ (-gradient ℓ₁ (Φ θ₀)) (-gradient ℓ₂ (Φ θ₀))

theorem projected_epoch_reversal_holonomy_limit
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {N : ℕ} {Φ : E → F} {P : E → E} {θ₀ : E}
    (ℓ : Fin N → F → ℝ) (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ₀))
    (hℓ : ∀ i : Fin N, ContDiffAt ℝ 2 (ℓ i) (Φ θ₀))
    (hP0 : P θ₀ = θ₀)
    (hP_c1 : ContDiffAt ℝ 1 P θ₀)
    (hP_mem : ∀ᶠ x in nhds θ₀, Φ (P x) = Φ θ₀)
    (hP_min : ∃ δ > 0, ∀ x ∈ Metric.ball θ₀ δ, ∀ y ∈ Metric.ball θ₀ δ,
      Φ y = Φ θ₀ → ‖x - P x‖ ≤ ‖x - y‖)
    (π : Equiv.Perm (Fin N)) :
    let Fs : Fin N → E → E := fun i => lossGradField Φ (ℓ i)
    let us : Fin N → F := fun i => -gradient (ℓ i) (Φ θ₀)
    let bij : Fin N → Fin N → ℝ := fun i j => holonomyCoeff Φ θ₀ a b (us i) (us j)
    Filter.Tendsto
      (fun η : ℝ => (η ^ 2)⁻¹ *
        (ntk2 Φ (P (eulerEpoch (permFields Fs π) η θ₀)) a b -
         ntk2 Φ (P (eulerEpoch (permFields Fs (revOrder π)) η θ₀)) a b))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (orderedPairSum bij π))

theorem projected_epoch_order_variance_limit
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {N : ℕ} (hN : 1 ≤ N) {Φ : E → F} {P : E → E} {θ₀ : E}
    (ℓ : Fin N → F → ℝ) (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ₀))
    (hℓ : ∀ i : Fin N, ContDiffAt ℝ 2 (ℓ i) (Φ θ₀))
    (hP0 : P θ₀ = θ₀)
    (hP_c1 : ContDiffAt ℝ 1 P θ₀)
    (hP_mem : ∀ᶠ x in nhds θ₀, Φ (P x) = Φ θ₀)
    (hP_min : ∃ δ > 0, ∀ x ∈ Metric.ball θ₀ δ, ∀ y ∈ Metric.ball θ₀ δ,
      Φ y = Φ θ₀ → ‖x - P x‖ ≤ ‖x - y‖) :
    let Fs : Fin N → E → E := fun i => lossGradField Φ (ℓ i)
    let us : Fin N → F := fun i => -gradient (ℓ i) (Φ θ₀)
    let bij : Fin N → Fin N → ℝ := fun i j => holonomyCoeff Φ θ₀ a b (us i) (us j)
    let Δ : Equiv.Perm (Fin N) → ℝ → ℝ := fun π h =>
      ntk2 Φ (P (eulerEpoch (permFields Fs π) (h / (N : ℝ)) θ₀)) a b -
      ntk2 Φ (P (eulerEpoch (permFields Fs (revOrder π)) (h / (N : ℝ)) θ₀)) a b
    Filter.Tendsto
      (fun h : ℝ => (h ^ 4)⁻¹ * permUnifExpect N (fun π => (Δ π h) ^ 2))
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((1 / (3 * (N : ℝ) ^ 4)) *
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) +
         (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2))))

theorem tanh_unprojected_vs_projected_opposite_sign_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    let v₀ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0 | 2 => -(2 / 3 : ℝ)
    let ℓ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => (2⁻¹ : ℝ) * (y 0 - 1) ^ 2
    let ℓ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => (2⁻¹ : ℝ) * (y 1 - 3 / 2) ^ 2
    let F₁ := lossGradField tanhWitnessPhi ℓ₁
    let F₂ := lossGradField tanhWitnessPhi ℓ₂
    let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun θ => ntk2 tanhWitnessPhi θ e₀ e₀
    ContDiff ℝ 2 tanhWitnessPhi ∧
    v₀ ∈ vertSpace tanhWitnessPhi tanhWitnessPoint ∧
    fderiv ℝ q tanhWitnessPoint
      (lieBracket (horizField tanhWitnessPhi e₀) (horizField tanhWitnessPhi e₁) tanhWitnessPoint) = 0 ∧
    fderiv ℝ q tanhWitnessPoint
      (vertProj tanhWitnessPhi tanhWitnessPoint
        (lieBracket (horizField tanhWitnessPhi e₀) (horizField tanhWitnessPhi e₁) tanhWitnessPoint)) = 9 / 13 ∧
    fderiv ℝ q tanhWitnessPoint (lieBracket F₁ F₂ tanhWitnessPoint) = -(3 / 4 : ℝ) ∧
    fderiv ℝ q tanhWitnessPoint
      (vertProj tanhWitnessPhi tanhWitnessPoint (lieBracket F₁ F₂ tanhWitnessPoint)) = 9 / 13 ∧
    holonomyCoeff tanhWitnessPhi tanhWitnessPoint e₀ e₀
      (-gradient ℓ₁ (tanhWitnessPhi tanhWitnessPoint))
      (-gradient ℓ₂ (tanhWitnessPhi tanhWitnessPoint)) = 9 / 13

theorem euler_epoch_transposition_remainder_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {Fs : Fin N → E → E} {g : E → ℝ} {θ₀ : E}
    {r M L₁ L₂ G₁ G₂ h : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
    (hh_pos : 0 < h) (hh_le : h ≤ min 1 (r / (M + 1)))
    (hF_diff : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, DifferentiableAt ℝ (Fs i) x)
    (hF_bd : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ‖Fs i x‖ ≤ M)
    (hDF_bd : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ‖fderiv ℝ (Fs i) x‖ ≤ L₁)
    (hDF_lip : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ (Fs i) x - fderiv ℝ (Fs i) y‖ ≤ L₂ * ‖x - y‖)
    (hg_diff : ∀ x ∈ Metric.ball θ₀ r, DifferentiableAt ℝ g x)
    (hDg_bd : ∀ x ∈ Metric.ball θ₀ r, ‖fderiv ℝ g x‖ ≤ G₁)
    (hDg_lip : ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ G₂ * ‖x - y‖) :
    let η := h / (N : ℝ)
    let bij : Fin N → Fin N → ℝ := fun i j => fderiv ℝ g θ₀ (lieBracket (Fs i) (Fs j) θ₀)
    let Δ : Equiv.Perm (Fin N) → ℝ := fun π =>
      g (eulerEpoch (permFields Fs π) η θ₀) - g (eulerEpoch (permFields Fs (revOrder π)) η θ₀)
    |permUnifExpect N (fun π => (Δ π) ^ 2) -
      (h ^ 4 / (3 * (N : ℝ) ^ 4)) *
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) +
         (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2))| ≤
      stage2Const M L₁ L₂ G₁ G₂ * (h ^ 5 / (N : ℝ))

theorem projected_epoch_order_variance_quantitative_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {N : ℕ} (hN : 1 ≤ N) {Φ : E → F} {P : E → E} {θ₀ : E}
    (ℓ : Fin N → F → ℝ) (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ θ₀)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ₀))
    (hℓ : ∀ i : Fin N, ContDiffAt ℝ 2 (ℓ i) (Φ θ₀))
    (hP0 : P θ₀ = θ₀)
    (hP_diff_0 : DifferentiableAt ℝ P θ₀)
    (hP_mem : ∀ᶠ x in nhds θ₀, Φ (P x) = Φ θ₀)
    (hP_min : ∃ δ > 0, ∀ x ∈ Metric.ball θ₀ δ, ∀ y ∈ Metric.ball θ₀ δ,
      Φ y = Φ θ₀ → ‖x - P x‖ ≤ ‖x - y‖)
    {r M L₁ L₂ G₁ G₂ h : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
    (hh_pos : 0 < h) (hh_le : h ≤ min 1 (r / (M + 1)))
    (hF_diff : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, DifferentiableAt ℝ (lossGradField Φ (ℓ i)) x)
    (hF_bd : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ‖lossGradField Φ (ℓ i) x‖ ≤ M)
    (hDF_bd : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ‖fderiv ℝ (lossGradField Φ (ℓ i)) x‖ ≤ L₁)
    (hDF_lip : ∀ i : Fin N, ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ (lossGradField Φ (ℓ i)) x - fderiv ℝ (lossGradField Φ (ℓ i)) y‖ ≤ L₂ * ‖x - y‖)
    (hg_diff : ∀ x ∈ Metric.ball θ₀ r, DifferentiableAt ℝ (fun z => ntk2 Φ (P z) a b) x)
    (hDg_bd : ∀ x ∈ Metric.ball θ₀ r, ‖fderiv ℝ (fun z => ntk2 Φ (P z) a b) x‖ ≤ G₁)
    (hDg_lip : ∀ x ∈ Metric.ball θ₀ r, ∀ y ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ (fun z => ntk2 Φ (P z) a b) x - fderiv ℝ (fun z => ntk2 Φ (P z) a b) y‖ ≤
        G₂ * ‖x - y‖) :
    let Fs : Fin N → E → E := fun i => lossGradField Φ (ℓ i)
    let us : Fin N → F := fun i => -gradient (ℓ i) (Φ θ₀)
    let bij : Fin N → Fin N → ℝ := fun i j => holonomyCoeff Φ θ₀ a b (us i) (us j)
    let Δ : Equiv.Perm (Fin N) → ℝ := fun π =>
      ntk2 Φ (P (eulerEpoch (permFields Fs π) (h / (N : ℝ)) θ₀)) a b -
      ntk2 Φ (P (eulerEpoch (permFields Fs (revOrder π)) (h / (N : ℝ)) θ₀)) a b
    |permUnifExpect N (fun π => (Δ π) ^ 2) -
      (h ^ 4 / (3 * (N : ℝ) ^ 4)) *
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then (bij i j) ^ 2 else 0) +
         (∑ i : Fin N, (∑ j : Fin N, bij i j) ^ 2))| ≤
      stage2Const M L₁ L₂ G₁ G₂ * (h ^ 5 / (N : ℝ))

theorem a35_stage2_sharpness_witness (h : ℝ) (hh_pos : 0 < h) (hh_le : h ≤ 1 / 3) :
    let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0
    let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1 | 2 => 0
    let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1
    let Fs : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun i x =>
      match i with | 0 => e0 | 1 => x 0 • e1 + (x 0) ^ 2 • e2
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => x 1 + x 2
    let θ₀ : EuclideanSpace ℝ (Fin 3) := 0
    let bij : Fin 2 → Fin 2 → ℝ := fun i j => fderiv ℝ g θ₀ (lieBracket (Fs i) (Fs j) θ₀)
    let Δ : Equiv.Perm (Fin 2) → ℝ := fun π =>
      g (eulerEpoch (permFields Fs π) (h / 2) θ₀) -
      g (eulerEpoch (permFields Fs (revOrder π)) (h / 2) θ₀)
    permUnifExpect 2 (fun π => (Δ π) ^ 2) = h ^ 4 / 16 + h ^ 5 / 16 + h ^ 6 / 64 ∧
    (h ^ 4 / (3 * (2 : ℝ) ^ 4)) *
      ((∑ i : Fin 2, ∑ j : Fin 2, if i < j then (bij i j) ^ 2 else 0) +
       (∑ i : Fin 2, (∑ j : Fin 2, bij i j) ^ 2)) = h ^ 4 / 16 ∧
    |permUnifExpect 2 (fun π => (Δ π) ^ 2) - h ^ 4 / 16| ≤
      stage2Const 2 3 2 2 0 * (h ^ 5 / 2)

```

### `A36` — A36 (`A-3` | `A03 × A06 × E05 × E08`): — Trained Deep Residual Stack Signal & Gradient Conditioning Along Gradient Flow and Finite-Step GD
*File*: `TheoryLab/NNSubRiemannian/A36TrainedResNetConditioning.lean` (1959 lines | 12 theorems, 25 lemmas, 9 defs)

```lean
theorem prod_sub_one_specLe {L d : ℕ} (B : Fin L → Matrix (Fin d) (Fin d) ℝ) {b : ℝ}
    (_hb : 0 ≤ b) (hB : ∀ k, SpecLe (B k) b) :
    (∀ (i : ℕ) (hi : i ≤ L),
      SpecLe (prefixProd (L

theorem prefixProd_taylor_frob_le {L d : ℕ} (A Δ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    {a b f : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (hA : ∀ k, SpecLe (A k) a) (hΔs : ∀ k, SpecLe (Δ k) b) (hΔf : ∀ k, frobNorm (Δ k) ≤ f) :
    ∀ (i : ℕ) (hi : i ≤ L),
      frobNorm (prefixProd (L

theorem prefixProd_taylor_spec_le {L d : ℕ} (A Δ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ k, SpecLe (A k) a) (hΔ : ∀ k, SpecLe (Δ k) b) :
    ∀ (i : ℕ) (hi : i ≤ L),
      SpecLe (prefixProd (L

theorem resFlow_balanced_conditioning {m d : ℕ} (α : ℝ)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ)
    (U : ℝ → Matrix (Fin d) (Fin d) ℝ)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hinit : W t₀ = 0)
    (hflow : ∀ τ ∈ s, ∀ k a b,
      HasDerivAt (fun r => W r k a b) (resHorizStep α (W τ) (U τ) k a b) τ)
    {cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : cLo ≤ cHi)
    (hR : ∀ v : Fin d → ℝ,
      cLo ^ 2 * dotProduct v v ≤
        dotProduct ((resRealize α (W t)).mulVec v) ((resRealize α (W t)).mulVec v) ∧
      dotProduct ((resRealize α (W t)).mulVec v) ((resRealize α (W t)).mulVec v) ≤
        cHi ^ 2 * dotProduct v v) :
    (∀ j : Fin m, resImbalance α (W t) j = 0) ∧
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ m + 1) (v : Fin d → ℝ),
      cLo ^ (2 * (ℓ : ℝ) / ((m + 1 : ℕ) : ℝ)) * dotProduct v v ≤
        dotProduct ((prefixProd (L

theorem hasDerivAt_resLoss_entry {L d : ℕ} (α : ℝ) (Y : Matrix (Fin d) (Fin d) ℝ)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) (k₀ : Fin L) (a₀ b₀ : Fin d) :
    HasDerivAt (fun τ : ℝ => resLoss α Y (fun k =>
        if k = k₀ then W k + τ • Matrix.single a₀ b₀ (1 : ℝ) else W k))
      (resGrad α Y W k₀ a₀ b₀) 0

theorem resGD_scaling_invariance {L d : ℕ} (hL : 0 < L)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (s : ℝ) (Y : Matrix (Fin d) (Fin d) ℝ) :
    ∀ t : ℕ,
      resWeights α₁ (resGDTraj (L

theorem resGD_uniform_depth_convergence_and_conditioning {L d : ℕ} (hL : 0 < L)
    {α δ s : ℝ} (hα : 0 < α) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 40) (hs0 : 0 < s) (hs : s ≤ 1 / 2)
    (Y : Matrix (Fin d) (Fin d) ℝ) (hY : SpecLe (Y - 1) δ) :
    let η := s / ((L : ℝ) * α ^ 2)
    let W := resGDTraj (L := L) α η Y
    ∀ t : ℕ,
      SpecLe (resRealize α (W t) - Y) ((1 - s / 2) ^ t * δ) ∧
      frobNorm (resRealize α (W t) - Y) ≤ (1 - s / 2) ^ t * frobNorm (1 - Y) ∧
      (∀ k : Fin L, SpecLe (W t k) (1 / (16 * (L : ℝ) * α))) ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (v : Fin d → ℝ),
        (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤
          Real.sqrt (dotProduct ((prefixProd (L

theorem hasFDerivAt_nonlinearResFlow {L d : ℕ} (α : ℝ) (σ σ' : ℝ → ℝ)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (W : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    ∀ (ℓ₁ n : ℕ) (h : ℓ₁ + n ≤ L) (x : Fin d → ℝ),
      HasFDerivAt (nonlinearResFlow α σ W ℓ₁ n h)
        ((nonlinearResJac α σ σ' W ℓ₁ n h x).mulVecLin.toContinuousLinearMap) x

theorem nonlinearRes_signal_and_jacobian_conditioning {L d : ℕ} (hL : 0 < L)
    (α : ℝ) (hα : 0 < α) (σ σ' : ℝ → ℝ)
    (hσ0 : σ 0 = 0) (hσd : ∀ z, HasDerivAt σ (σ' z) z)
    {Lσ R : ℝ} (hLσ : 0 ≤ Lσ) (hR : 0 ≤ R) (hRL : R * Lσ ≤ 1 / 16)
    (hσb : ∀ z, |σ' z| ≤ Lσ)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ k, SpecLe (W k) (R / (α * (L : ℝ)))) :
    let c := R * Lσ
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (x : Fin d → ℝ),
      (14 / 15 : ℝ) * Real.sqrt (dotProduct x x) ≤
        Real.sqrt (dotProduct (nonlinearResFlow α σ W 0 ℓ (by omega) x)
          (nonlinearResFlow α σ W 0 ℓ (by omega) x)) ∧
      Real.sqrt (dotProduct (nonlinearResFlow α σ W 0 ℓ (by omega) x)
          (nonlinearResFlow α σ W 0 ℓ (by omega) x)) ≤
        (16 / 15 : ℝ) * Real.sqrt (dotProduct x x)) ∧
    (∀ (ℓ₁ n : ℕ) (h : ℓ₁ + n ≤ L) (x v : Fin d → ℝ),
      let J := nonlinearResJac α σ σ' W ℓ₁ n h x
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ∧
      Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v) ∧
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ∧
      Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v))

theorem tanhRes_signal_and_jacobian_conditioning {L d : ℕ} (hL : 0 < L)
    (α : ℝ) (hα : 0 < α) (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ k, SpecLe (W k) (1 / (16 * α * (L : ℝ)))) :
    let σ' := fun z : ℝ => (Real.cosh z ^ 2)⁻¹
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (x : Fin d → ℝ),
      (14 / 15 : ℝ) * Real.sqrt (dotProduct x x) ≤
        Real.sqrt (dotProduct (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)
          (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)) ∧
      Real.sqrt (dotProduct (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)
          (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)) ≤
        (16 / 15 : ℝ) * Real.sqrt (dotProduct x x)) ∧
    (∀ (ℓ₁ n : ℕ) (h : ℓ₁ + n ≤ L) (x v : Fin d → ℝ),
      let J := nonlinearResJac α Real.tanh σ' W ℓ₁ n h x
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ∧
      Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v) ∧
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ∧
      Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v))

theorem resGD_unscaled_alpha_one_explosion {L d : ℕ} (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) :
    resRealize (L

theorem a36_trained_resnet_witness :
    let E01 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 40 : ℝ) • E01
    let W2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := resGDTraj (1 / 2) 1 Y 2
    SpecLe (Y - 1) (1 / 40) ∧
    (∀ (L : ℕ), 0 < L → ∀ t : ℕ,
      SpecLe (resRealize (L

```

### `A37` — A37 (`A-5` | `A07 × E08`): — Non-Commuting Selective-SSM (Mamba/DeltaNet) Stability & Learned Softmax MoE Routing Dynamics
*File*: `TheoryLab/NNSubRiemannian/A37SelectiveSSMAndLearnedMoE.lean` (1614 lines | 14 theorems, 5 lemmas, 7 defs)

```lean
theorem selSSM_state_expansion {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (u : ℕ → Fin N → ℝ) (t : ℕ) :
    selState A u t = ∑ j ∈ Finset.Iic t, (selProd A j t).mulVec (u j)

theorem selProd_scalar_eq_causalDecay {N : ℕ} (a : ℕ → ℝ) {j t : ℕ} (hjt : j ≤ t) :
    selProd (fun m => a (m + 1) • (1 : Matrix (Fin N) (Fin N) ℝ)) j t =
      causalDecay a t j • (1 : Matrix (Fin N) (Fin N) ℝ)

theorem selSSM_contraction_and_bibo {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (hA : ∀ t, SpecLe (A t) ρ) :
    (∀ j t, j ≤ t → SpecLe (selProd A j t) (ρ ^ (t - j))) ∧
    (∀ (u u' : ℕ → Fin N → ℝ) (s t : ℕ), s ≤ t →
      (∀ m, s < m → m ≤ t → u m = u' m) →
      dotProduct (selState A u t - selState A u' t) (selState A u t - selState A u' t) ≤
        ρ ^ (2 * (t - s)) *
          dotProduct (selState A u s - selState A u' s) (selState A u s - selState A u' s)) ∧
    (∀ (u : ℕ → Fin N → ℝ) (U : ℝ) (t : ℕ), 0 ≤ U →
      (∀ j ≤ t, Real.sqrt (dotProduct (u j) (u j)) ≤ U) →
      Real.sqrt (dotProduct (selState A u t) (selState A u t)) ≤ U / (1 - ρ))

theorem deltaNet_specLe_and_action {N : ℕ} {α β : ℝ} (k : Fin N → ℝ)
    (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hk : dotProduct k k ≤ 1) :
    SpecLe (deltaNetMat α β k) α ∧
    (∀ v : Fin N → ℝ, dotProduct k v = 0 → (deltaNetMat α β k).mulVec v = α • v) ∧
    (dotProduct k k = 1 → (deltaNetMat α β k).mulVec k = (α * (1 - β)) • k)

theorem selSSM_common_lyapunov_stability {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) {m M γ : ℝ}
    (hm : 0 < m) (hM : m ≤ M) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlo : ∀ v : Fin N → ℝ, m * dotProduct v v ≤ dotProduct v (P.mulVec v))
    (hhi : ∀ v : Fin N → ℝ, dotProduct v (P.mulVec v) ≤ M * dotProduct v v)
    (hdec : ∀ t (v : Fin N → ℝ),
      dotProduct ((A t).mulVec v) (P.mulVec ((A t).mulVec v)) ≤
        γ ^ 2 * dotProduct v (P.mulVec v)) :
    (∀ j t, j ≤ t → SpecLe (selProd A j t) (Real.sqrt (M / m) * γ ^ (t - j))) ∧
    (∀ (u : ℕ → Fin N → ℝ) (U : ℝ) (t : ℕ), 0 ≤ U →
      (∀ j ≤ t, Real.sqrt (dotProduct (u j) (u j)) ≤ U) →
      Real.sqrt (dotProduct (selState A u t) (selState A u t)) ≤
        Real.sqrt (M / m) * U / (1 - γ))

theorem spectral_radius_lt_one_noncommuting_explosion :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 2], ![0, 0]]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![2, 0]]
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t => if Even t then A₁ else A₀
    A₀ * A₀ = 0 ∧ A₁ * A₁ = 0 ∧ A₀ * A₁ ≠ A₁ * A₀ ∧
    ∀ k : ℕ, (selProd A 0 (2 * k)).mulVec ![1, 0] = ![(4 : ℝ) ^ k, 0] ∧
      dotProduct ((selProd A 0 (2 * k)).mulVec ![1, 0])
        ((selProd A 0 (2 * k)).mulVec ![1, 0]) = (16 : ℝ) ^ k

theorem hasDerivAt_moeTaskLoss_plus_aux {E : ℕ} (hE : 0 < E) (lam : ℝ)
    (r s : Fin E → ℝ) (e : Fin E) :
    let p := moeRouter s
    let rBar := ∑ k : Fin E, p k * r k
    let pBar := ∑ k : Fin E, p k * p k
    HasDerivAt
      (fun t : ℝ =>
        moeTaskLoss r (moeRouter (Function.update s e (s e + t))) +
          lam * moeAuxLoss p (moeRouter (Function.update s e (s e + t))))
      (-(p e * (r e - rBar)) + lam * (E : ℝ) * p e * (p e - pBar)) 0

theorem moe_no_aux_self_reinforcing_collapse {E : ℕ} (hE : 2 ≤ E) {η : ℝ} (hη : 0 < η)
    (s₀ : Fin E → ℝ) (e₀ : Fin E) (hlead : ∀ e : Fin E, e ≠ e₀ → s₀ e < s₀ e₀) :
    let s : ℕ → Fin E → ℝ := fun t => (moeNoAuxSelfStep η)^[t] s₀
    (∀ t e, e ≠ e₀ → s t e < s t e₀ ∧ s t e₀ - s t e < s (t + 1) e₀ - s (t + 1) e) ∧
    (∀ M : ℝ, ∃ T : ℕ, ∀ t ≥ T, ∀ e : Fin E, e ≠ e₀ → M ≤ s t e₀ - s t e) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, 1 - ε ≤ moeRouter (s t) e₀) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ T : ℕ, ∀ t ≥ T, (E : ℝ) * (1 - ε) ^ 2 ≤ moeAuxLoss (moeRouter (s t)) (moeRouter (s t)))

theorem moeKL_l2_sandwich {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) :
    let p := moeRouter s
    (2 * (E : ℝ))⁻¹ * ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 ≤ moeKL s ∧
    moeKL s ≤ ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 / p k ∧
    0 ≤ moeKL s ∧
    (moeKL s = 0 ↔ ∀ k : Fin E, p k = (E : ℝ)⁻¹)

theorem moe_aux_global_exp_convergence {E : ℕ} (hE : 0 < E) (s₀ : Fin E → ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη_le : η ≤ (4 * (E : ℝ))⁻¹) :
    let s : ℕ → Fin E → ℝ := fun t => (moeRouterStep η 1 0)^[t] s₀
    let c₀ : ℝ := ((E : ℝ)⁻¹) ^ E * Real.exp (-(E : ℝ) * moeKL s₀)
    0 < c₀ ∧ 0 ≤ 1 - η * (E : ℝ) * c₀ ^ 2 / 2 ∧
    (∀ t, moeKL (s (t + 1)) ≤ moeKL (s t) -
      (η * (E : ℝ) / 2) * ∑ k : Fin E, moeRouter (s t) k *
        (moeRouter (s t) k - ∑ j : Fin E, moeRouter (s t) j * moeRouter (s t) j) ^ 2) ∧
    (∀ t k, c₀ ≤ moeRouter (s t) k) ∧
    (∀ t, moeKL (s t) ≤ (1 - η * (E : ℝ) * c₀ ^ 2 / 2) ^ t * moeKL s₀) ∧
    (∀ t, moeAuxLoss (moeRouter (s t)) (moeRouter (s t)) - 1 ≤
      2 * (E : ℝ) ^ 2 * (1 - η * (E : ℝ) * c₀ ^ 2 / 2) ^ t * moeKL s₀)

theorem moe_aux_starved_expert_revival {E : ℕ} (hE : 2 ≤ E) {η lam R : ℝ}
    (hη : 0 < η) (hR : 0 ≤ R) (hlam : 2 * R < lam)
    (r s : Fin E → ℝ) (hrange : ∀ i j : Fin E, r i - r j ≤ R)
    (j : Fin E) (hstarve : moeRouter s j ≤ (2 * (E : ℝ))⁻¹) :
    s j + η * moeRouter s j * (lam / 2 - R) ≤ moeRouterStep η lam r s j ∧
    s j < moeRouterStep η lam r s j

theorem moe_aux_stationary_balance {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (_hR : 0 ≤ R)
    (r s : Fin E → ℝ) (hrange : ∀ i j : Fin E, r i - r j ≤ R)
    (hstat : moeRouterStep η lam r s = s) :
    (∀ e : Fin E, (1 - R / lam) * (E : ℝ)⁻¹ ≤ moeRouter s e) ∧
    (∀ i j : Fin E, moeRouter s i - moeRouter s j ≤ R / (lam * (E : ℝ)))

theorem a37_selective_ssm_witness :
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 2], ![0, 0]]
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![1/4, 5/4], ![0, 0]]
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i => if i = 0 then B₀ else B₁
    (dotProduct ((selProd (fun t => if Even t then ![![0, 0], ![2, 0]] else ![![0, 2], ![0, 0]])
        0 10).mulVec ![1, 0])
      ((selProd (fun t => if Even t then ![![0, 0], ![2, 0]] else ![![0, 2], ![0, 0]])
        0 10).mulVec ![1, 0]) = 1048576) ∧
    (B₀ * B₁ ≠ B₁ * B₀ ∧
      1 < dotProduct (B₀.mulVec ![0, 1]) (B₀.mulVec ![0, 1]) ∧
      1 < dotProduct (B₁.mulVec ![0, 1]) (B₁.mulVec ![0, 1]) ∧
      ∀ (σ : ℕ → Fin 2) (j t : ℕ), j ≤ t →
        SpecLe (selProd (fun m => B (σ m)) j t) (4 * (1 / 2 : ℝ) ^ (t - j))) ∧
    (SpecLe (deltaNetMat (1 / 2) 1 ![1, 0]) (1 / 2) ∧
      (deltaNetMat (1 / 2) 1 ![1, 0]).mulVec ![1, 0] = 0 ∧
      (deltaNetMat (1 / 2) 1 ![1, 0]).mulVec ![0, 1] = ![0, 1 / 2] ∧
      (deltaNetMat (1 / 2) 2 ![1, 0]).mulVec ![1, 0] = ![-1 / 2, 0])

theorem a37_learned_moe_witness :
    let c₀ : ℝ := ((2 : ℝ)⁻¹) ^ 2 * Real.exp (-2 * moeKL (![1, 0] : Fin 2 → ℝ))
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ T : ℕ, ∀ t ≥ T,
        1 - ε ≤ moeRouter ((moeNoAuxSelfStep 1)^[t] ![1, 0]) 0 ∧
        2 * (1 - ε) ^ 2 ≤ moeAuxLoss (moeRouter ((moeNoAuxSelfStep 1)^[t] ![1, 0]))
          (moeRouter ((moeNoAuxSelfStep 1)^[t] ![1, 0]))) ∧
    (0 < c₀ ∧ ∀ t : ℕ,
      moeKL ((moeRouterStep (1 / 8) 1 0)^[t] ![1, 0]) ≤
        (1 - c₀ ^ 2 / 8) ^ t * moeKL (![1, 0] : Fin 2 → ℝ) ∧
      moeAuxLoss (moeRouter ((moeRouterStep (1 / 8) 1 0)^[t] ![1, 0]))
        (moeRouter ((moeRouterStep (1 / 8) 1 0)^[t] ![1, 0])) - 1 ≤
        8 * (1 - c₀ ^ 2 / 8) ^ t * moeKL (![1, 0] : Fin 2 → ℝ)) ∧
    (moeRouter (![2, 0] : Fin 2 → ℝ) 1 ≤ (4 : ℝ)⁻¹ ∧
      (![2, 0] : Fin 2 → ℝ) 1 < moeRouterStep (1 / 10) 3 ![1, 0] ![2, 0] 1 ∧
      ∀ s : Fin 2 → ℝ, moeRouterStep (1 / 10) 3 ![1, 0] s = s →
        (∀ e : Fin 2, (1 / 3 : ℝ) ≤ moeRouter s e) ∧
        (∀ i j : Fin 2, moeRouter s i - moeRouter s j ≤ (1 / 6 : ℝ)))

```

### `A38` — A38 (`A-4` | `A11 × M31`): — SwiGLU Exact Gate–Value Balance, SiLU Euler Asymmetry & Multi-Feature Specialization Dynamics
*File*: `TheoryLab/NNSubRiemannian/A38SwiGLUBalanceAndSpecialization.lean` (382 lines | 8 theorems, 2 lemmas, 4 defs)

```lean
theorem silu_sub_neg_eq_id (z : ℝ) : silu z - silu (-z) = z

theorem swiglu_antipodal_pair_eq_mul (u v : ℝ) :
    swiglu u v + swiglu (-u) (-v) = u * v

theorem silu_euler_residual_identity (z : ℝ) :
    z * siluDeriv z - silu z = z ^ 2 * sigmoid z * (1 - sigmoid z) ∧
    0 ≤ z * siluDeriv z - silu z ∧
    (z ≠ 0 → 0 < z * siluDeriv z - silu z)

theorem swiglu_tail_bounds :
    (∀ z : ℝ, 0 < z → z / 2 < silu z ∧ silu z < z) ∧
    (∀ z : ℝ, z < 0 → silu z < 0 ∧ |silu z| ≤ |z| * Real.exp z)

theorem swiglu_balance_and_gate_excess_ode {m d N : ℕ} (lam : ℝ)
    (X : Fin N → Fin d → ℝ)
    {a : ℝ → Fin m → ℝ} {Wg Wv : ℝ → Fin m → Fin d → ℝ} {u : ℝ → Fin N → ℝ}
    (ha : ∀ t, 0 ≤ t → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * swiglu (vdot (Wg t j) (X α)) (vdot (Wv t j) (X α))) t)
    (hWv : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => Wv s j k)
        (-lam * Wv t j k + a t j * ∑ α : Fin N, u t α * silu (vdot (Wg t j) (X α)) * X α k) t)
    (hWg : ∀ t, 0 ≤ t → ∀ j k,
      HasDerivAt (fun s => Wg s j k)
        (-lam * Wg t j k +
          a t j * ∑ α : Fin N, u t α * siluDeriv (vdot (Wg t j) (X α)) * vdot (Wv t j) (X α) * X α k) t)
    (j : Fin m) :
    (∀ t : ℝ, 0 ≤ t →
      (∑ k : Fin d, Wv t j k ^ 2) - a t j ^ 2 =
        Real.exp (-(2 * lam) * t) * ((∑ k : Fin d, Wv 0 j k ^ 2) - a 0 j ^ 2)) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s => (∑ k : Fin d, Wg s j k ^ 2) - ∑ k : Fin d, Wv s j k ^ 2)
        (-(2 * lam) * ((∑ k : Fin d, Wg t j k ^ 2) - ∑ k : Fin d, Wv t j k ^ 2) +
          2 * a t j * ∑ α : Fin N, u t α * vdot (Wv t j) (X α) *
            (vdot (Wg t j) (X α) ^ 2 * sigmoid (vdot (Wg t j) (X α)) *
              (1 - sigmoid (vdot (Wg t j) (X α))))) t)

theorem swiglu_multi_feature_specialization {k d : ℕ} (v : Fin k → Fin d → ℝ)
    (horth : ∀ r₁ r₂ : Fin k, vdot (v r₁) (v r₂) = if r₁ = r₂ then 1 else 0)
    (c a s : Fin k → ℝ) :
    (∀ x : Fin d → ℝ, pairedSwiGLU v a s x = ∑ r : Fin k, (a r * s r ^ 2) * vdot (v r) x ^ 2) ∧
    (∀ r₀ : Fin k, pairedSwiGLU v a s (v r₀) = a r₀ * s r₀ ^ 2) ∧
    (∀ r₀ : Fin k,
      HasDerivAt (fun ar => multiFeatureSwiGLULoss v c (Function.update a r₀ ar) s)
        (-(s r₀ ^ 2 * (c r₀ - a r₀ * s r₀ ^ 2))) (a r₀)) ∧
    (∀ r₀ : Fin k,
      HasDerivAt (fun sr => multiFeatureSwiGLULoss v c a (Function.update s r₀ sr))
        (-(2 * a r₀ * s r₀ * (c r₀ - a r₀ * s r₀ ^ 2))) (s r₀))

theorem swiglu_paired_feature_balance_decay {lam : ℝ} {a s R : ℝ → ℝ}
    (ha : ∀ t, 0 ≤ t → HasDerivAt a (-lam * a t + R t * s t ^ 2) t)
    (hs : ∀ t, 0 ≤ t → HasDerivAt s (-lam * s t + 2 * R t * a t * s t) t) :
    ∀ t : ℝ, 0 ≤ t →
      s t ^ 2 - 2 * a t ^ 2 = Real.exp (-(2 * lam) * t) * (s 0 ^ 2 - 2 * a 0 ^ 2)

theorem a38_swiglu_witness :
    (swiglu 2 3 + swiglu (-2) (-3) = 6) ∧
    (0 < 1 * siluDeriv 1 - silu 1) ∧
    ((5 / 2 : ℝ) < silu 5 ∧ silu 5 < 5 ∧ silu (-5) < 0 ∧ |silu (-5)| ≤ 5 * Real.exp (-5)) ∧
    (let v : Fin 2 → Fin 2 → ℝ := fun r i => if r = i then 1 else 0
     pairedSwiGLU v ![1, 2] ![1, 1] (v 0) = 1 ∧
     pairedSwiGLU v ![1, 2] ![1, 1] (v 1) = 2 ∧
     HasDerivAt (fun ar => multiFeatureSwiGLULoss v ![2, 3] (Function.update ![1, 1] 0 ar) ![1, 1]) (-1) 1 ∧
     HasDerivAt (fun sr => multiFeatureSwiGLULoss v ![2, 3] ![1, 1] (Function.update ![1, 1] 0 sr)) (-2) 1)

```

### `A39` — A39 (`A-3` | `A06 × A36 × O40`): — Real `RMSNorm_ε` Pre-Norm vs. Post-Norm Gradient-Vanishing Dichotomy & Curse of Depth
*File*: `TheoryLab/NNSubRiemannian/A39PrePostRMSNormEpsDichotomy.lean` (1433 lines | 17 theorems, 6 lemmas, 10 defs)

```lean
theorem rmsNormEps_norm_sq_eq {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖rmsNormEps ε v‖ ^ 2 = ((d : ℝ) * ‖v‖ ^ 2) / (‖v‖ ^ 2 + (d : ℝ) * ε) ∧
    ‖rmsNormEps ε v‖ ^ 2 < (d : ℝ)

theorem hasFDerivAt_rmsNormEps {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (rmsNormEps (d := d) ε) (rmsNormEpsDerivCLM ε v) v

theorem rmsNormEpsDeriv_norm_le {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v h : EuclideanSpace ℝ (Fin d)) :
    ‖rmsNormEpsDeriv ε v h‖ ≤ (Real.sqrt (d : ℝ) / Real.sqrt (‖v‖ ^ 2 + (d : ℝ) * ε)) * ‖h‖

theorem rmsNormEpsDerivCLM_opNorm_le {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖rmsNormEpsDerivCLM ε v‖ ≤ Real.sqrt (d : ℝ) / Real.sqrt (‖v‖ ^ 2 + (d : ℝ) * ε)

theorem rmsNormEpsDeriv_radial_and_perp {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    let s := ‖v‖ ^ 2 + (d : ℝ) * ε
    let μPerp := Real.sqrt (d : ℝ) / Real.sqrt s
    let μRad := rmsNormEpsLeakage ε v * μPerp
    (rmsNormEpsDeriv ε v v = μRad • v) ∧
    (∀ h : EuclideanSpace ℝ (Fin d), inner ℝ v h = 0 → rmsNormEpsDeriv ε v h = μPerp • h) ∧
    (v ≠ 0 → 0 < μRad ∧ μRad < μPerp)

theorem postNormEps_forward_invariant {d : ℕ} {ε α b : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hx₀ : (1 - ε) * (d : ℝ) ≤ ‖x₀‖ ^ 2)
    (halign : ∀ ℓ, 0 ≤ inner ℝ (postNormEpsState ε α F x₀ ℓ)
      (F ℓ (postNormEpsState ε α F x₀ ℓ)))
    (hα : 0 ≤ α)
    (hnorm : ∀ ℓ, b ^ 2 * (d : ℝ) ≤ ‖F ℓ (postNormEpsState ε α F x₀ ℓ)‖ ^ 2) :
    ∀ ℓ : ℕ,
      (1 - ε) * (d : ℝ) ≤ ‖postNormEpsState ε α F x₀ ℓ‖ ^ 2 ∧
      (1 ≤ ℓ → ‖postNormEpsState ε α F x₀ ℓ‖ ^ 2 < (d : ℝ)) ∧
      (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
        ‖postNormEpsState ε α F x₀ ℓ + α • F ℓ (postNormEpsState ε α F x₀ ℓ)‖ ^ 2 +
          (d : ℝ) * ε

theorem postNormEps_zero_branch_exact {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : ‖x₀‖ ^ 2 = (d : ℝ)) :
    let F0 : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ => 0
    let u : ℕ → ℝ := fun ℓ => ‖postNormEpsState ε 1 F0 x₀ ℓ‖ ^ 2 / (d : ℝ)
    (∀ L : ℕ, 0 < u L ∧ (u L)⁻¹ = ∑ k ∈ Finset.range (L + 1), ε ^ k) ∧
    (ε < 1 → ∀ L : ℕ,
      u L = (1 - ε) / (1 - ε ^ (L + 1)) ∧
      ∏ k ∈ Finset.range L,
        (rmsNormEpsLeakage ε (postNormEpsState ε 1 F0 x₀ k) *
          (Real.sqrt (d : ℝ) / Real.sqrt (‖postNormEpsState ε 1 F0 x₀ k‖ ^ 2 + (d : ℝ) * ε))) ≤
        ε ^ L) ∧
    (ε = 1 → ∀ L : ℕ, u L = 1 / ((L : ℝ) + 1)) ∧
    (1 < ε → ∀ L : ℕ, u L ≤ (ε⁻¹) ^ L)

theorem hasFDerivAt_postNormEpsState {d : ℕ} {ε α : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hDF : ∀ k x, HasFDerivAt (F k) (DF k x) x) :
    ∀ (n ℓ : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (postNormEpsFlow ε α F ℓ n) (postNormEpsJac ε α F DF ℓ n x) x

theorem postNormEps_jacobian_exp_vanishing {d : ℕ} {ε α b L_F : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hα : 0 ≤ α) (hLF : 0 ≤ L_F)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    ∀ (n ℓ : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      (∀ k < n,
        (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
          ‖postNormEpsFlow ε α F ℓ k x + α • F (ℓ + k) (postNormEpsFlow ε α F ℓ k x)‖ ^ 2 +
            (d : ℝ) * ε) →
      (∀ k < n, ‖DF (ℓ + k) (postNormEpsFlow ε α F ℓ k x)‖ ≤ L_F) →
      let q := (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)
      ‖postNormEpsJac ε α F DF ℓ n x‖ ≤ q ^ n ∧
      ‖ContinuousLinearMap.adjoint (postNormEpsJac ε α F DF ℓ n x)‖ ≤ q ^ n

theorem postNormEps_param_grad_vanishing {d : ℕ} {ε α b L_F : ℝ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hLF : 0 ≤ L_F)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hDF : ∀ k x, HasFDerivAt (F k) (DF k x) x)
    (x₀ gL : EuclideanSpace ℝ (Fin d)) (ℓ L : ℕ) (hℓL : ℓ < L)
    (Bℓ : P → EuclideanSpace ℝ (Fin d)) (DBℓ : P →L[ℝ] EuclideanSpace ℝ (Fin d)) (θ₀ : P)
    (hB : HasFDerivAt Bℓ DBℓ θ₀)
    (hB_eq : Bℓ θ₀ = F ℓ (postNormEpsState ε α F x₀ ℓ))
    (hden : ∀ k, ℓ ≤ k → k < L →
      (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
        ‖postNormEpsState ε α F x₀ k + α • F k (postNormEpsState ε α F x₀ k)‖ ^ 2 + (d : ℝ) * ε)
    (hlip : ∀ k, ℓ < k → k < L → ‖DF k (postNormEpsState ε α F x₀ k)‖ ≤ L_F) :
    let xℓ := postNormEpsState ε α F x₀ ℓ
    let obj : P → ℝ := fun θ =>
      inner ℝ gL (postNormEpsFlow ε α F (ℓ + 1) (L - 1 - ℓ) (rmsNormEps ε (xℓ + α • Bℓ θ)))
    let gradCLM := (innerSL ℝ gL).comp
      ((postNormEpsJac ε α F DF (ℓ + 1) (L - 1 - ℓ) (postNormEpsState ε α F x₀ (ℓ + 1))).comp
        ((rmsNormEpsDerivCLM ε (xℓ + α • F ℓ xℓ)).comp (α • DBℓ)))
    let q := (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)
    HasFDerivAt obj gradCLM θ₀ ∧
    ‖gradCLM‖ ≤ q ^ (L - 1 - ℓ) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) * ‖DBℓ‖ * ‖gL‖

theorem preNormEps_forward_growth_and_damping {d : ℕ} {ε α b B : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hb : 0 ≤ b) (_hB : 0 ≤ B)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ((∀ k, ‖F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))‖ ≤ B * Real.sqrt (d : ℝ)) →
      ∀ ℓ : ℕ, ‖preNormEpsState ε α F x₀ ℓ‖ ≤ ‖x₀‖ + (ℓ : ℝ) * α * B * Real.sqrt (d : ℝ)) ∧
    ((∀ k, inner ℝ (preNormEpsState ε α F x₀ k)
        (F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))) = 0) →
      (∀ k, b * Real.sqrt (d : ℝ) ≤ ‖F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))‖ ∧
        ‖F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))‖ ≤ B * Real.sqrt (d : ℝ)) →
      ∀ ℓ : ℕ,
        ‖x₀‖ ^ 2 + (ℓ : ℝ) * α ^ 2 * b ^ 2 * (d : ℝ) ≤ ‖preNormEpsState ε α F x₀ ℓ‖ ^ 2 ∧
        ‖preNormEpsState ε α F x₀ ℓ‖ ^ 2 ≤ ‖x₀‖ ^ 2 + (ℓ : ℝ) * α ^ 2 * B ^ 2 * (d : ℝ) ∧
        ‖rmsNormEpsDerivCLM ε (preNormEpsState ε α F x₀ ℓ)‖ ≤
          1 / Real.sqrt (‖x₀‖ ^ 2 / (d : ℝ) + (ℓ : ℝ) * α ^ 2 * b ^ 2 + ε))

theorem hasFDerivAt_preNormEpsState {d : ℕ} {ε α : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hDF : ∀ k z, HasFDerivAt (F k) (DF k z) z) :
    ∀ (n ℓ : ℕ) (h : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (preNormEpsFlow ε α F ℓ n) (preNormEpsJac ε α F DF ℓ n h) h

theorem preNormEps_jacobian_two_sided_bounds {d : ℕ} {ε α : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hα : 0 ≤ α)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (γ : ℕ → ℝ) :
    ∀ (n ℓ : ℕ) (h : EuclideanSpace ℝ (Fin d)),
      (∀ k < n, 0 ≤ γ (ℓ + k) ∧ γ (ℓ + k) ≤ 1) →
      (∀ k < n,
        α * ‖DF (ℓ + k) (rmsNormEps ε (preNormEpsFlow ε α F ℓ k h))‖ *
          (Real.sqrt (d : ℝ) /
            Real.sqrt (‖preNormEpsFlow ε α F ℓ k h‖ ^ 2 + (d : ℝ) * ε)) ≤ γ (ℓ + k)) →
      let J := preNormEpsJac ε α F DF ℓ n h
      (∀ v : EuclideanSpace ℝ (Fin d),
        (∏ k ∈ Finset.range n, (1 - γ (ℓ + k))) * ‖v‖ ≤ ‖J v‖ ∧
        ‖J v‖ ≤ (∏ k ∈ Finset.range n, (1 + γ (ℓ + k))) * ‖v‖) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        (∏ k ∈ Finset.range n, (1 - γ (ℓ + k))) * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint J v‖ ∧
        ‖ContinuousLinearMap.adjoint J v‖ ≤ (∏ k ∈ Finset.range n, (1 + γ (ℓ + k))) * ‖v‖)

theorem preNormEps_inv_depth_uniform_conditioning {d L : ℕ} {ε c₀ L_F : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hc₀ : 0 < c₀) (hLF : 0 ≤ L_F)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hγ_lt : L_F / Real.sqrt (c₀ + ε) < 1)
    (hnorm_lo : ∀ k < L, c₀ * (d : ℝ) ≤ ‖preNormEpsState ε (1 / (L : ℝ)) F x₀ k‖ ^ 2)
    (hlip : ∀ k < L, ‖DF k (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ k))‖ ≤ L_F) :
    let γ := L_F / Real.sqrt (c₀ + ε)
    ∀ ℓ ≤ L,
      let J := preNormEpsJac ε (1 / (L : ℝ)) F DF ℓ (L - ℓ) (preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ)
      (∀ v : EuclideanSpace ℝ (Fin d), (1 - γ) * ‖v‖ ≤ ‖J v‖ ∧ ‖J v‖ ≤ Real.exp γ * ‖v‖) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        (1 - γ) * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint J v‖ ∧
        ‖ContinuousLinearMap.adjoint J v‖ ≤ Real.exp γ * ‖v‖)

theorem preNormEps_unscaled_skew_damping {ε : ℝ} (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (hx₀ : ‖x₀‖ ^ 2 = 2) :
    ∀ ℓ : ℕ,
      1 + (ℓ : ℝ) / (1 + ε) ≤ ‖preNormEpsState ε 1 (fun _ => skew2) x₀ ℓ‖ ^ 2 / 2 ∧
      ‖rmsNormEpsDerivCLM ε (preNormEpsState ε 1 (fun _ => skew2) x₀ ℓ)‖ ≤
        1 / Real.sqrt (1 + (ℓ : ℝ) / (1 + ε) + ε)

theorem tanhShift_post_vs_pre_dichotomy :
    let F : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ z => WithLp.toLp 2 ![1, 1] + (1 / 8 : ℝ) • tanhVec2 z
    let DF : ℕ → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))

theorem a39_pre_post_rmsnorm_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let F0 : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ => 0
    let Ftanh : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ z => WithLp.toLp 2 ![1, 1] + (1 / 8 : ℝ) • tanhVec2 z
    let DFtanh : ℕ → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))

```

### `A40` — A40 (`A-5` | `A07 × A37`): — Coupled Task + Load-Balancing MoE Joint Training Trajectories, — Exact `λ_crit` Phase Transition, KL Lyapunov & Starved-Expert Extinction
*File*: `TheoryLab/NNSubRiemannian/A40CoupledMoEJointTraining.lean` (2288 lines | 12 theorems, 3 lemmas, 4 defs)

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

### `A41` — A41 (`A-3` | `A39 × M31`): — Trained Zero-Bias `tanh` + Real `RMSNorm_ε` Pre-Norm vs. Post-Norm Finite-Step GD Trajectories
*File*: `TheoryLab/NNSubRiemannian/A41TrainedTanhPrePostNormGD.lean` (2053 lines | 10 theorems, 22 lemmas, 16 defs)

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

### `A42` — A42 (`A-5` | `A07 × A40`): Multi-Token Input-Dependent Soft-Mixture MoE — & Data-Dependent Selective-SSM (Mamba) Copy-With-Distractors Training Trajectories
*File*: `TheoryLab/NNSubRiemannian/A42MultiTokenMoEAndSelectiveSSM.lean` (1374 lines | 16 theorems, 7 lemmas, 15 defs)

```lean
theorem mtMoeBatchAuxLoss_bounds {N E d : ℕ} (hN : 0 < N) (hE : 0 < E)
    (R : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) :
    1 ≤ mtMoeBatchAuxLoss R x ∧ mtMoeBatchAuxLoss R x ≤ (E : ℝ)

theorem hasDerivAt_mtMoeTaskLoss_expert {N E d : ℕ}
    (R W : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => mtMoeTaskLoss R (Function.update W e₀ (Function.update (W e₀) k₀ t)) x y)
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ * x i k₀)
      (W e₀ k₀)

theorem hasDerivAt_mtMoeTaskLoss_router {N E d : ℕ} (hE : 0 < E)
    (R W : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => mtMoeTaskLoss (Function.update R e₀ (Function.update (R e₀) k₀ t)) W x y)
      ((N : ℝ)⁻¹ * ∑ i : Fin N,
        (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ *
          (dotProduct (W e₀) (x i) - mtMoePred R W x i) * x i k₀)
      (R e₀ k₀)

theorem hasDerivAt_mtMoeBatchAuxLoss_router {N E d : ℕ} (hE : 0 < E)
    (R : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => (2 : ℝ)⁻¹ *
        mtMoeBatchAuxLoss (Function.update R e₀ (Function.update (R e₀) k₀ t)) x)
      (((E : ℝ) / (N : ℝ)) * ∑ i : Fin N,
        mtMoeProb R x i e₀ *
          (mtMoeAvgLoad R x e₀ - ∑ a : Fin E, mtMoeAvgLoad R x a * mtMoeProb R x i a) * x i k₀)
      (R e₀ k₀)

theorem dense_linear_task_switch_lower (ws wc b : ℝ) :
    (2 * (4 : ℝ))⁻¹ * ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2 =
      (2 : ℝ)⁻¹ * (ws ^ 2 + wc ^ 2 + b ^ 2 + 1) ∧
    (2 : ℝ)⁻¹ ≤ (2 * (4 : ℝ))⁻¹ *
      ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2

theorem moe2_task_switch_exact (β w : ℝ) :
    let R : Fin 2 → Fin 2 → ℝ := ![![0, β], ![0, -β]]
    let W : Fin 2 → Fin 2 → ℝ := ![![w, 0], ![-w, 0]]
    (∀ e : Fin 2, mtMoeAvgLoad R switchX e = (1 / 2 : ℝ)) ∧
    mtMoeBatchAuxLoss R switchX = 1 ∧
    mtMoeTaskLoss R W switchX switchY = (2 : ℝ)⁻¹ * (Real.tanh β * w - 1) ^ 2

theorem moe2_zero_wd_global_exp_conv {η β₀ w₀ : ℝ}
    (hβ₀ : 0 < β₀) (hw₀ : 0 ≤ w₀) (hr₀ : Real.tanh β₀ * w₀ ≤ 1)
    (hη_pos : 0 < η) (hη_ub : η * ((Real.tanh β₀)⁻¹ + 1) ^ 2 ≤ 1) (t : ℕ) :
    let p := (moe2Step η 0)^[t] (β₀, w₀)
    let τ₀ := Real.tanh β₀
    β₀ ≤ p.1 ∧ w₀ ≤ p.2 ∧ 0 ≤ 1 - Real.tanh p.1 * p.2 ∧
    1 - Real.tanh p.1 * p.2 ≤ (1 - η * τ₀ ^ 2) ^ t * (1 - τ₀ * w₀) ∧
    (2 : ℝ)⁻¹ * (Real.tanh p.1 * p.2 - 1) ^ 2 ≤
      (1 - η * τ₀ ^ 2) ^ (2 * t) * ((2 : ℝ)⁻¹ * (τ₀ * w₀ - 1) ^ 2)

theorem moe2_with_wd_hard_routing_emergence {η lamW β₀ w₀ : ℝ}
    (hβ₀ : 1 ≤ β₀) (hlam0 : 0 < lamW) (hlam1 : lamW ≤ 1 / 4)
    (hw₀ : 1 / 2 ≤ w₀) (hr₀ : lamW / 4 ≤ 1 - Real.tanh β₀ * w₀)
    (hη_pos : 0 < η) (hη_ub : η ≤ lamW / 16) (t : ℕ) :
    let p := (moe2Step η lamW)^[t] (β₀, w₀)
    1 ≤ p.1 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 4 / 3 ∧
    lamW / 4 ≤ 1 - Real.tanh p.1 * p.2 ∧
    Real.exp (2 * β₀) + (η * lamW / 4) * (t : ℝ) ≤ Real.exp (2 * p.1) ∧
    1 - (Real.exp (2 * β₀) + (η * lamW / 4) * (t : ℝ))⁻¹ ≤ moeRouter ![p.1, -p.1] 0

theorem ltiCopyLoss_exact (T : ℕ) (a b : ℝ) :
    ltiCopyLoss T a b = (b * a ^ T - 1) ^ 2 + b ^ 2 * ∑ k : Fin T, a ^ (2 * k.val)

theorem lti_stable_copy_loss_lower (T : ℕ) (a b : ℝ) (ha : |a| ≤ 1) :
    (T : ℝ) / ((T : ℝ) + 1) ≤ ltiCopyLoss T a b

theorem lti_unstable_sensitivity_blowup (T : ℕ) {a b : ℝ} (hb : b * a ^ T = 1) (s : ℝ) :
    |ltiState (2 * T) a b s (fun _ => 0) - ltiState (2 * T) a b (-s) (fun _ => 0)| =
      2 * |a| ^ T * |s|

theorem selState_bibo_stable (T : ℕ) (α s : ℝ) (d : Fin T → ℝ)
    (hs : |s| ≤ 1) (hd : ∀ k : Fin T, |d k| ≤ 1) :
    |selState T α s d| ≤ 1

theorem selCopyLoss_exact (T : ℕ) (α : ℝ) :
    let p := selSigmoid α
    selCopyLoss T α = (1 - p ^ (T + 1)) ^ 2 + ((1 - p) / (1 + p)) * (1 - p ^ (2 * T))

theorem hasDerivAt_selCopyLoss (T : ℕ) (hT : 1 ≤ T) (α : ℝ) :
    HasDerivAt (selCopyLoss T) (selCopyGrad T α) α ∧ selCopyGrad T α < 0

theorem sel_ssm_gd_global_convergence (T : ℕ) (hT : 1 ≤ T) {η α₀ : ℝ}
    (hη : 0 < η) (hα₀ : 0 ≤ α₀) (t : ℕ) :
    let α := (selStep T η)^[t] α₀
    α₀ ≤ α ∧
    Real.exp (2 * α₀) + (η / 8) * (t : ℝ) ≤ Real.exp (2 * α) ∧
    1 - selSigmoid α ≤ (Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ)))⁻¹ ∧
    selCopyLoss T α ≤ (((T : ℝ) + 1) ^ 2 + 1) /
      Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ))

theorem a42_mtmoe_and_selssm_witness :
    (∀ ws wc b : ℝ, (2 : ℝ)⁻¹ ≤ (2 * (4 : ℝ))⁻¹ *
      ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2) ∧
    (∀ t : ℕ,
      let p := (moe2Step (1 / 16) 0)^[t] (1, 1 / 2)
      mtMoeBatchAuxLoss ![![0, p.1], ![0, -p.1]] switchX = 1 ∧
      (2 : ℝ)⁻¹ * (Real.tanh p.1 * p.2 - 1) ^ 2 ≤
        (1 - (9 / 256 : ℝ)) ^ (2 * t) * ((2 : ℝ)⁻¹ * (Real.tanh 1 * (1 / 2) - 1) ^ 2)) ∧
    (∀ t : ℕ,
      let p := (moe2Step (1 / 64) (1 / 4))^[t] (1, 1 / 2)
      1 - (Real.exp 2 + (t : ℝ) / 1024)⁻¹ ≤ moeRouter ![p.1, -p.1] 0) ∧
    (∀ a b : ℝ, |a| ≤ 1 → (10 / 11 : ℝ) ≤ ltiCopyLoss 10 a b) ∧
    (∀ t : ℕ,
      let α := (selStep 10 1)^[t] 0
      (∀ s d, |s| ≤ 1 → (∀ k : Fin 10, |d k| ≤ 1) → |selState 10 α s d| ≤ 1) ∧
      selCopyLoss 10 α ≤ (122 : ℝ) / Real.sqrt (1 + (t : ℝ) / 8)) ∧
    (∃ t : ℕ, selCopyLoss 10 ((selStep 10 1)^[t] 0) < (1 / 2 : ℝ))

```

### `A43` — A43 (`A-3` | `A39 × A41`): — Multi-Token Self-Attention Transformer Pre-Norm vs. Post-Norm `RMSNorm_ε` Conditioning & PL Theory
*File*: `TheoryLab/NNSubRiemannian/A43MultiTokenAttnPrePostNorm.lean` (1424 lines | 13 theorems, 11 lemmas, 12 defs)

```lean
theorem smProb_l1_sub_le_sharp {T : ℕ} (hT : 0 < T) (s s' : Fin T → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hdiff : ∀ j : Fin T, |s' j - s j| ≤ M) :
    ∑ j : Fin T, |smProb s' j - smProb s j| ≤ M

theorem smProb_l1_sub_le {T : ℕ} (hT : 0 < T) (s s' : Fin T → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hdiff : ∀ j : Fin T, |s' j - s j| ≤ M) :
    ∑ j : Fin T, |smProb s' j - smProb s j| ≤ 2 * M

theorem attnOut_tokMax_le {T d : ℕ} (hT : 0 < T) (B W : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) :
    tokMax hT (attnOut B W Z) ≤ frobNorm W * tokMax hT Z

theorem attnAvg_tokMax_lip {T d : ℕ} (hT : 0 < T) (B : Matrix (Fin d) (Fin d) ℝ)
    (Z Z' : Fin T → Euc d) {R_Z : ℝ} (hRZ : 0 ≤ R_Z)
    (hZ : tokMax hT Z ≤ R_Z) (hZ' : tokMax hT Z' ≤ R_Z) :
    ∀ i : Fin T,
      ‖attnAvg B Z' i - attnAvg B Z i‖ ≤
        (1 + 4 * R_Z ^ 2 * frobNorm B) * tokMax hT (fun j => Z' j - Z j)

theorem attnOut_tokMax_lip {T d : ℕ} (hT : 0 < T) (B W : Matrix (Fin d) (Fin d) ℝ)
    (Z Z' : Fin T → Euc d) {R_Z : ℝ} (hRZ : 0 ≤ R_Z)
    (hZ : tokMax hT Z ≤ R_Z) (hZ' : tokMax hT Z' ≤ R_Z) :
    tokMax hT (fun i => attnOut B W Z' i - attnOut B W Z i) ≤
      frobNorm W * (1 + 4 * R_Z ^ 2 * frobNorm B) * tokMax hT (fun j => Z' j - Z j)

theorem attnOut_param_lipschitz {T d : ℕ} (hT : 0 < T) (B B' W W' : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) {R_Z : ℝ} (hRZ : 0 ≤ R_Z) (hZ : tokMax hT Z ≤ R_Z) :
    tokMax hT (fun i => attnOut B W' Z i - attnOut B W Z i) ≤ frobNorm (W' - W) * R_Z ∧
    tokMax hT (fun i => attnOut B' W Z i - attnOut B W Z i) ≤
      2 * R_Z ^ 3 * frobNorm W * frobNorm (B' - B)

theorem postNorm_attn_jacobian_exp_vanishing {T d L : ℕ} {ε α b_s L_F : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hb : 0 < b_s) (hLF : 0 ≤ L_F)
    (Z_pre : ℕ → Fin T → Euc d)
    (DF : ℕ → (Fin T → Euc d) → (Fin T → Euc d))
    (hnorm_lo : ∀ k < L, ∀ i : Fin T, b_s ^ 2 * (d : ℝ) ≤ ‖Z_pre (k + 1) i‖ ^ 2)
    (hDF_le : ∀ k < L, ∀ v : Fin T → Euc d, tokMax hT (DF k v) ≤ L_F * tokMax hT v) :
    let q : ℝ := (1 + α * L_F) / Real.sqrt (b_s ^ 2 + ε)
    ∀ (ℓ m : ℕ) (v : Fin T → Euc d), ℓ + m ≤ L →
      let recJ : ℕ → (Fin T → Euc d) :=
        Nat.rec v fun j vj =>
          fun i => rmsNormEpsDerivCLM ε (Z_pre (ℓ + j + 1) i) (vj i + α • DF (ℓ + j) vj i)
      tokMax hT (recJ m) ≤ q ^ m * tokMax hT v

theorem postNorm_attn_tanh_saturated_contraction {T : ℕ} (hT : 0 < T)
    (W : Matrix (Fin 2) (Fin 2) ℝ)
    (hW : frobNorm (W - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2)
    (X : Fin T → Euc 2)
    (hX : ∀ i : Fin T, ∀ k : Fin 2, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) :
    let avg : Euc 2 := (T : ℝ)⁻¹ • ∑ j : Fin T, X j
    let post : Fin T → Euc 2 := fun i => X i + matCLM W (tanhVec avg)
    (∀ i : Fin T, ∀ k : Fin 2,
      (4 / 5 : ℝ) ≤ rmsNormEps (1 / 4) (post i) k ∧
      rmsNormEps (1 / 4) (post i) k ≤ 6 / 5) ∧
    (∀ i : Fin T, (133 / 10 : ℝ) ^ 2 * 2 ≤ ‖post i‖ ^ 2) ∧
    (∀ v : Fin T → Euc 2,
      tokMax hT (fun _ => matCLM W (tanhVecDeriv avg ((T : ℝ)⁻¹ • ∑ j : Fin T, v j))) ≤
        (1158 / 100 : ℝ) * tokMax hT v) ∧
    (1 + (1158 / 100 : ℝ)) / Real.sqrt ((133 / 10 : ℝ) ^ 2 + 1 / 4) ≤ 19 / 20

theorem symSoftmax_gram_lower {T : ℕ} (hT : 0 < T) {s : ℝ} (hs : 0 < s) (v : Fin T → ℝ) :
    let a : ℝ := Real.exp s / (Real.exp s + ((T : ℝ) - 1))
    let b : ℝ := 1 / (Real.exp s + ((T : ℝ) - 1))
    let Pv : Fin T → ℝ := fun i => a * v i + b * ∑ j : Fin T, (if j = i then 0 else v j)
    0 < a - b ∧
    (a - b) ^ 2 * (∑ i : Fin T, v i ^ 2) ≤ ∑ i : Fin T, Pv i ^ 2

theorem preNorm_attn_ball_conditioning {T d L : ℕ} {ε R_W M_B : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B)
    (hγ_lt : 2 * R_W * (1 + 4 * (d : ℝ) * M_B) / Real.sqrt ((1 - R_W) ^ 2 + ε) < 1)
    (X₀ : Fin T → Euc d) (hX₀_lo : ∀ i : Fin T, Real.sqrt (d : ℝ) ≤ ‖X₀ i‖)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W) :
    let γ₂ : ℝ := 2 * R_W * (1 + 4 * (d : ℝ) * M_B) / Real.sqrt ((1 - R_W) ^ 2 + ε)
    let X := preNormAttnState ε (1 / (L : ℝ)) B W X₀
    (∀ ℓ ≤ L, ∀ i : Fin T,
      (1 - R_W) * Real.sqrt (d : ℝ) ≤ ‖X ℓ i‖ ∧ ‖X ℓ i‖ ≤ tokMax hT X₀ + R_W * Real.sqrt (d : ℝ)) ∧
    (∀ (ℓ m : ℕ) (X' : Fin T → Euc d), ℓ + m ≤ L →
      let step := fun (Y : Fin T → Euc d) (k : ℕ) =>
        if hk : k < L then fun i => Y i + (1 / (L : ℝ)) • attnOut (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε Y) i
        else Y
      let flow : ℕ → (Fin T → Euc d) → (Fin T → Euc d) := fun r Y =>
        Nat.rec Y (fun j Yj => step Yj (ℓ + j)) r
      (∀ j < m, ∀ i : Fin T, (1 - R_W) * Real.sqrt (d : ℝ) ≤ ‖flow j X' i‖) →
      (1 - γ₂) * tokMax hT (fun i => X' i - X ℓ i) ≤
        tokMax hT (fun i => flow m X' i - flow m (X ℓ) i) ∧
      tokMax hT (fun i => flow m X' i - flow m (X ℓ) i) ≤
        Real.exp γ₂ * tokMax hT (fun i => X' i - X ℓ i))

theorem preNorm_attn_orth_proxy_grad_lower {T d L : ℕ} {ε β R_W : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hTd : T ≤ d)
    (hε : 0 < ε) (hβ : 0 < β) (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1)
    (YStar : Fin T → Euc d)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W)
    (hpert :
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let Lφ := 2 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let δZ := (1 + 4 * (d : ℝ) * (β * Real.sqrt (d : ℝ))) * Lφ * R_W * Real.sqrt (d : ℝ)
      Real.sqrt (T : ℝ) * δZ ≤ s₀ * gap / 2) :
    let X₀ := orthTokens hTd
    let B : Fin L → Matrix (Fin d) (Fin d) ℝ := fun _ => β • (1 : Matrix (Fin d) (Fin d) ℝ)
    let X := preNormAttnState ε (1 / (L : ℝ)) B W X₀
    let r : Fin T → Euc d := fun i => X L i - YStar i
    let G : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ =>
      (1 / (L : ℝ)) • ∑ i : Fin T, outerVec (r i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i)
    let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
    let s := β * ((d : ℝ) / (1 + ε))
    let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
    let μ₀ := (s₀ * gap) ^ 2 / 4
    0 < μ₀ ∧
    (2 * μ₀ / (L : ℝ)) * preNormAttnLoss ε B W X₀ YStar ≤ ∑ ℓ : Fin L, frobNorm (G ℓ) ^ 2

theorem a43_multitoken_attn_pre_post_witness :
    (∀ (T : ℕ) (hT : 0 < T),
      (1 + (1158 / 100 : ℝ)) / Real.sqrt ((133 / 10 : ℝ) ^ 2 + 1 / 4) ≤ 19 / 20 ∧
      ∀ (X : Fin T → Euc 2),
        (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
        ∀ i k, (4 / 5 : ℝ) ≤ rmsNormEps (1 / 4) (X i + matCLM ((20 : ℝ) • 1)
          (tanhVec ((T : ℝ)⁻¹ • ∑ j : Fin T, X j))) k ∧
          rmsNormEps (1 / 4) (X i + matCLM ((20 : ℝ) • 1)
          (tanhVec ((T : ℝ)⁻¹ • ∑ j : Fin T, X j))) k ≤ 6 / 5) ∧
    (∀ (L : ℕ) (hL : 0 < L) (YStar : Fin 2 → Euc 2) (W : Fin L → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ ℓ : Fin L, frobNorm (W ℓ) ≤ 1 / 1000) →
      let X₀ := orthTokens (le_refl 2)
      let B : Fin L → Matrix (Fin 2) (Fin 2) ℝ := fun _ => (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let s₀ := Real.sqrt ((2 : ℝ) / (1 + 1 / 4))
      let s := (1 : ℝ) * ((2 : ℝ) / (1 + 1 / 4))
      let gap := (Real.exp s - 1) / (Real.exp s + ((2 : ℝ) - 1))
      let μ₀ := (s₀ * gap) ^ 2 / 4
      0 < μ₀ ∧
      (2 * μ₀ / (L : ℝ)) * preNormAttnLoss (1 / 4) B W X₀ YStar ≤
        ∑ ℓ : Fin L, frobNorm ((1 / (L : ℝ)) • ∑ i : Fin 2,
          outerVec (preNormAttnState (1 / 4) (1 / (L : ℝ)) B W X₀ L i - YStar i)
            (attnAvg (B ℓ) (rnSeq (1 / 4) (preNormAttnState (1 / 4) (1 / (L : ℝ)) B W X₀ ℓ.val)) i)) ^ 2)

theorem proxy_grad_ne_true_grad_1d_counterexample {ε w y : ℝ} (hε : 0 < ε) :
    let φ : ℝ → ℝ := fun x => x / Real.sqrt (x ^ 2 + ε)
    let X₁ : ℝ → ℝ := fun u => 1 + (u / 2) * φ 1
    let X₂ : ℝ → ℝ := fun u => X₁ u + (w / 2) * φ (X₁ u)
    let L : ℝ → ℝ := fun u => (1 / 2) * (X₂ u - y) ^ 2
    let G₀ : ℝ := (1 / 2) * (X₂ 0 - y) * φ 1
    let φ'1 : ℝ := ε / ((1 + ε) * Real.sqrt (1 + ε))
    HasDerivAt L ((1 + (w / 2) * φ'1) * G₀) 0 ∧
    0 < φ'1 ∧
    (w ≠ 0 → X₂ 0 ≠ y → (1 + (w / 2) * φ'1) * G₀ ≠ G₀)

```

### `A44` — A44 (`A-3` | `A39 × A41 × A43`): — Exact Backpropagation PL, Multi-Step Joint `(B_t, W_t)` Pre-Norm Self-Attention GD — & Non-Uniform Learned-`B` Post-Norm Contraction
*File*: `TheoryLab/NNSubRiemannian/A44PreNormAttnExactGradGD.lean` (4713 lines | 13 theorems, 45 lemmas, 14 defs)

```lean
theorem rmsNormEpsDerivCLM_symm {d : ℕ} (ε : ℝ) (x u v : Euc d) :
    inner ℝ u (rmsNormEpsDerivCLM ε x v) = inner ℝ (rmsNormEpsDerivCLM ε x u) v

theorem rmsNormEpsDerivCLM_opNorm_le_div {d : ℕ} {ε c₀ : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 ≤ c₀) {x : Euc d} (hx : c₀ ^ 2 * (d : ℝ) ≤ ‖x‖ ^ 2) :
    ‖rmsNormEpsDerivCLM ε x‖ ≤ 1 / Real.sqrt (c₀ ^ 2 + ε)

theorem rmsNormEpsDerivCLM_sub_le {d : ℕ} {ε c₀ : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 ≤ c₀)
    {x y : Euc d} (hx : c₀ ^ 2 * (d : ℝ) ≤ ‖x‖ ^ 2) (hy : c₀ ^ 2 * (d : ℝ) ≤ ‖y‖ ^ 2)
    (v : Euc d) :
    ‖rmsNormEpsDerivCLM ε x v - rmsNormEpsDerivCLM ε y v‖ ≤
      (6 / (Real.sqrt (d : ℝ) * (c₀ ^ 2 + ε))) * ‖x - y‖ * ‖v‖

theorem hasDerivAt_attnAvg_curve {T d : ℕ} (hT : 0 < T)
    (Bf : ℝ → Matrix (Fin d) (Fin d) ℝ) (Zf : ℝ → Fin T → Euc d)
    (ΔB : Matrix (Fin d) (Fin d) ℝ) (ΔZ : Fin T → Euc d) {t : ℝ}
    (hB : ∀ p q : Fin d, HasDerivAt (fun τ => Bf τ p q) (ΔB p q) t)
    (hZ : ∀ j : Fin T, HasDerivAt (fun τ => Zf τ j) (ΔZ j) t) (i : Fin T) :
    HasDerivAt (fun τ => attnAvg (Bf τ) (Zf τ) i) (attnAvgDeriv (Bf t) (Zf t) ΔB ΔZ i) t

theorem sum_inner_attnAvgDeriv_eq_adjoint {T d : ℕ}
    (B W : Matrix (Fin d) (Fin d) ℝ) (Z δ ΔZ : Fin T → Euc d) (ΔB : Matrix (Fin d) (Fin d) ℝ) :
    let p := attnProb B Z
    let zbar := attnAvg B Z
    let w : Fin T → Fin T → ℝ := fun i j => p i j * inner ℝ (matCLM Wᵀ (δ i)) (Z j - zbar i)
    ∑ i : Fin T, inner ℝ (δ i) (matCLM W (attnAvgDeriv B Z ΔB ΔZ i)) =
      frobInner (∑ i : Fin T, ∑ j : Fin T, w i j • outerVec (Z i) (Z j)) ΔB +
        ∑ k : Fin T, inner ℝ (attnAdjG B W Z δ k) (ΔZ k)

theorem hasDerivAt_preNormAttnLoss_line {T d L : ℕ} {ε : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (B W ΔB ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (X₀ YStar : Fin T → Euc d) (t : ℝ) :
    let Bt : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => B ℓ + t • ΔB ℓ
    let Wt : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => W ℓ + t • ΔW ℓ
    HasDerivAt
      (fun τ => preNormAttnLoss ε (fun ℓ => B ℓ + τ • ΔB ℓ) (fun ℓ => W ℓ + τ • ΔW ℓ) X₀ YStar)
      (∑ ℓ : Fin L,
        (frobInner (exactGradB ε Bt Wt X₀ YStar ℓ) (ΔB ℓ) +
         frobInner (exactGradW ε Bt Wt X₀ YStar ℓ) (ΔW ℓ))) t

theorem backprop_delta_bounds {T d L : ℕ} {ε R_W M_B C_col : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_nn : 0 ≤ R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B) (hC : 0 ≤ C_col)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W)
    (hX_lo : ∀ k < L, ∀ i : Fin T, (1 - R_W) * Real.sqrt (d : ℝ) ≤
      ‖preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i‖)
    (hcol : ∀ ℓ : Fin L, colMaxProb hT (B ℓ)
      (rnSeq ε (preNormAttnState ε (1 / (L : ℝ)) B W X₀ ℓ.val)) ≤ C_col) :
    let Lφ := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
    let Kg := Real.sqrt C_col + 2 * (d : ℝ) * M_B * (1 + Real.sqrt C_col)
    let γ := Lφ * Kg * R_W
    let r := fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i
    ∀ ℓ ≤ L,
      Real.sqrt (tokNormSq (deltaAt ε B W X₀ YStar ℓ)) ≤ Real.exp γ * Real.sqrt (tokNormSq r) ∧
      Real.sqrt (tokNormSq (fun i => deltaAt ε B W X₀ YStar ℓ i - r i)) ≤
        (Real.exp γ - 1) * Real.sqrt (tokNormSq r)

theorem preNorm_attn_exact_grad_pl_lower {T d L : ℕ} {ε β R_W R_B : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hTd : T ≤ d)
    (hε : 0 < ε) (hβ : 0 < β) (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hRB : 0 ≤ R_B)
    (YStar : Fin T → Euc d)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ - β • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ R_B)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W)
    (hcol_small :
      let Lφ2 := 2 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let δZ := Lφ2 * R_W * Real.sqrt (d : ℝ)
      (T : ℝ) * (2 * (d : ℝ) * R_B + 4 * Real.sqrt (d : ℝ) * (β * Real.sqrt (d : ℝ)) * δZ) ≤ 1)
    (hpert :
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let δZ := (1 + 4 * (d : ℝ) * (β * Real.sqrt (d : ℝ))) * (2 * Lφ1) * R_W * Real.sqrt (d : ℝ) +
                2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_B
      let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
      let γbk := Lφ1 * Kg2 * R_W
      Real.sqrt (T : ℝ) * δZ + Real.sqrt ((T : ℝ) * (d : ℝ)) * (Real.exp γbk - 1) ≤ s₀ * gap / 2) :
    let X₀ := orthTokens hTd
    let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
    let s := β * ((d : ℝ) / (1 + ε))
    let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
    let μ₀ := (s₀ * gap) ^ 2 / 4
    0 < μ₀ ∧
    (2 * μ₀ / (L : ℝ)) * preNormAttnLoss ε B W X₀ YStar ≤
      ∑ ℓ : Fin L, frobNorm (exactGradW ε B W X₀ YStar ℓ) ^ 2 ∧
    (2 * μ₀ / (L : ℝ)) * preNormAttnLoss ε B W X₀ YStar ≤
      ∑ ℓ : Fin L, (frobNorm (exactGradB ε B W X₀ YStar ℓ) ^ 2 +
        frobNorm (exactGradW ε B W X₀ YStar ℓ) ^ 2)

theorem exactGrad_lipschitz_on_ball {T d L : ℕ} {ε R_W M_B R_r : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B) (hRr : 0 ≤ R_r)
    (X₀ YStar : Fin T → Euc d) (hX₀_lo : ∀ i : Fin T, Real.sqrt (d : ℝ) ≤ ‖X₀ i‖)
    (B W B' W' : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W) (hW' : ∀ ℓ : Fin L, frobNorm (W' ℓ) ≤ R_W)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B) (hB' : ∀ ℓ : Fin L, frobNorm (B' ℓ) ≤ M_B)
    (hr_le : Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i)) ≤ R_r)
    (hr'_le : Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ L i - YStar i)) ≤ R_r) :
    paramDist (fun ℓ => exactGradB ε B' W' X₀ YStar ℓ - exactGradB ε B W X₀ YStar ℓ)
      (fun ℓ => exactGradW ε B' W' X₀ YStar ℓ - exactGradW ε B W X₀ YStar ℓ) ≤
    (smoothConst0 T d ε R_W M_B R_r / (L : ℝ)) *
      paramDist (fun ℓ => B' ℓ - B ℓ) (fun ℓ => W' ℓ - W ℓ)

theorem preNorm_attn_gd_descent_step {T d L : ℕ} {ε R_W M_B R_r η : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B) (hRr : 0 ≤ R_r)
    (hη_pos : 0 < η) (hη_le : η ≤ (L : ℝ) / smoothConst0 T d ε R_W M_B R_r)
    (X₀ YStar : Fin T → Euc d) (hX₀_lo : ∀ i : Fin T, Real.sqrt (d : ℝ) ≤ ‖X₀ i‖)
    (hRr_ball : Real.sqrt (T : ℝ) * (tokMax hT X₀ + R_W * Real.sqrt (d : ℝ)) +
      Real.sqrt (tokNormSq YStar) ≤ R_r)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W) (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B)
    (hW' : ∀ ℓ : Fin L, frobNorm (W ℓ - η • exactGradW ε B W X₀ YStar ℓ) ≤ R_W)
    (hB' : ∀ ℓ : Fin L, frobNorm (B ℓ - η • exactGradB ε B W X₀ YStar ℓ) ≤ M_B) :
    let gB := exactGradB ε B W X₀ YStar
    let gW := exactGradW ε B W X₀ YStar
    preNormAttnLoss ε (fun ℓ => B ℓ - η • gB ℓ) (fun ℓ => W ℓ - η • gW ℓ) X₀ YStar ≤
      preNormAttnLoss ε B W X₀ YStar - (η / 2) * paramDistSq gB gW

theorem preNorm_attn_joint_gd_global_convergence {T d L : ℕ} {ε β R_W R_B c_η : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hTd : T ≤ d)
    (hε : 0 < ε) (hβ : 0 < β) (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hRB_pos : 0 < R_B)
    (YStar : Fin T → Euc d)
    (B₀ W₀ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB₀ : ∀ ℓ : Fin L, frobNorm (B₀ ℓ - β • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ R_B / 2)
    (hW₀ : ∀ ℓ : Fin L, frobNorm (W₀ ℓ) ≤ R_W / 2)
    (hcol_small :
      let Lφ2 := 2 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let δZ := Lφ2 * R_W * Real.sqrt (d : ℝ)
      (T : ℝ) * (2 * (d : ℝ) * R_B + 4 * Real.sqrt (d : ℝ) * (β * Real.sqrt (d : ℝ)) * δZ) ≤ 1)
    (hpert :
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let δZ := (1 + 4 * (d : ℝ) * (β * Real.sqrt (d : ℝ))) * (2 * Lφ1) * R_W * Real.sqrt (d : ℝ) +
                2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_B
      let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
      let γbk := Lφ1 * Kg2 * R_W
      Real.sqrt (T : ℝ) * δZ + Real.sqrt ((T : ℝ) * (d : ℝ)) * (Real.exp γbk - 1) ≤ s₀ * gap / 2)
    (hη_pos : 0 < c_η)
    (hη_beta :
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let X₀ := orthTokens hTd
      let R_r := Real.sqrt (T : ℝ) * (tokMax hT X₀ + R_W * Real.sqrt (d : ℝ)) + Real.sqrt (tokNormSq YStar)
      c_η ≤ 1 / smoothConst0 T d ε R_W M_B R_r)
    (hη_mu :
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let μ₀ := (s₀ * gap) ^ 2 / 4
      c_η ≤ 1 / (2 * μ₀))
    (hr₀_W :
      let X₀ := orthTokens hTd
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let μ₀ := (s₀ * gap) ^ 2 / 4
      let q := 1 - c_η * μ₀
      let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
      let C_W := Real.sqrt ((T : ℝ) * (d : ℝ)) * Real.exp (Lφ1 * Kg2 * R_W)
      let r₀ := Real.sqrt (2 * preNormAttnLoss ε B₀ W₀ X₀ YStar)
      c_η * C_W * r₀ / (1 - Real.sqrt q) ≤ R_W / 2)
    (hr₀_B :
      let X₀ := orthTokens hTd
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let μ₀ := (s₀ * gap) ^ 2 / 4
      let q := 1 - c_η * μ₀
      let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
      let C_B := 2 * (d : ℝ) * R_W * Real.sqrt ((T : ℝ) * (d : ℝ)) * Real.exp (Lφ1 * Kg2 * R_W)
      let r₀ := Real.sqrt (2 * preNormAttnLoss ε B₀ W₀ X₀ YStar)
      c_η * C_B * r₀ / (1 - Real.sqrt q) ≤ R_B / 2) :
    let X₀ := orthTokens hTd
    let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
    let s := β * ((d : ℝ) / (1 + ε))
    let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
    let μ₀ := (s₀ * gap) ^ 2 / 4
    let q := 1 - c_η * μ₀
    let traj := jointGDState ε (c_η * (L : ℝ)) B₀ W₀ X₀ YStar
    0 < μ₀ ∧ 0 < q ∧ q < 1 ∧
    (∀ t : ℕ,
      (∀ ℓ : Fin L, frobNorm ((traj t).2 ℓ) ≤ R_W) ∧
      (∀ ℓ : Fin L, frobNorm ((traj t).1 ℓ - β • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ R_B) ∧
      preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar ≤ q ^ t * preNormAttnLoss ε B₀ W₀ X₀ YStar) ∧
    Filter.Tendsto (fun t => preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar) Filter.atTop (nhds 0)

theorem postNorm_attn_learnedB_contraction {T : ℕ} (hT : 0 < T)
    (B W : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : frobNorm B ≤ 1 / 500)
    (hW : frobNorm (W - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2) :
    let layer := fun (X : Fin T → Euc 2) (i : Fin T) =>
      rmsNormEps (1 / 4) (X i + matCLM W (tanhVec (attnAvg B X i)))
    (∀ X : Fin T → Euc 2, (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
      ∀ i k, (4 / 5 : ℝ) ≤ layer X i k ∧ layer X i k ≤ 6 / 5) ∧
    (∀ X X' : Fin T → Euc 2,
      (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
      (∀ i k, (4 / 5 : ℝ) ≤ X' i k ∧ X' i k ≤ 6 / 5) →
      tokMax hT (fun i => layer X' i - layer X i) ≤
        (97 / 100 : ℝ) * tokMax hT (fun i => X' i - X i))

theorem a44_exact_grad_gd_and_learnedB_post_witness :
    (let B_nu : Matrix (Fin 2) (Fin 2) ℝ := (1 / 1000 : ℝ) • Matrix.of ![![1, 0], ![0, -1]]
     let X_nu : Fin 2 → Euc 2 := ![WithLp.toLp 2 ![4 / 5, 6 / 5], WithLp.toLp 2 ![6 / 5, 4 / 5]]
     frobNorm B_nu ≤ 1 / 500 ∧
     attnProb B_nu X_nu 0 0 < attnProb B_nu X_nu 0 1 ∧
     ∀ (T : ℕ) (hT : 0 < T) (X X' : Fin T → Euc 2),
       (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
       (∀ i k, (4 / 5 : ℝ) ≤ X' i k ∧ X' i k ≤ 6 / 5) →
       tokMax hT (fun i =>
         rmsNormEps (1 / 4) (X' i + matCLM ((20 : ℝ) • 1) (tanhVec (attnAvg B_nu X' i))) -
         rmsNormEps (1 / 4) (X i + matCLM ((20 : ℝ) • 1) (tanhVec (attnAvg B_nu X i)))) ≤
       (97 / 100 : ℝ) * tokMax hT (fun i => X' i - X i)) ∧
    (∀ (L : ℕ) (hL : 0 < L),
      let X₀ := orthTokens (le_refl 2)
      let B₀ : Fin L → Matrix (Fin 2) (Fin 2) ℝ := fun _ => (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let W₀ : Fin L → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
      ∃ (c_η q r_max : ℝ), 0 < c_η ∧ 0 < q ∧ q < 1 ∧ 0 < r_max ∧
        ∀ (YStar : Fin 2 → Euc 2),
          Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) ≤ r_max →
          let traj := jointGDState (1 / 4) (c_η * (L : ℝ)) B₀ W₀ X₀ YStar
          (∀ t : ℕ, preNormAttnLoss (1 / 4) (traj t).1 (traj t).2 X₀ YStar ≤
            q ^ t * preNormAttnLoss (1 / 4) B₀ W₀ X₀ YStar) ∧
          Filter.Tendsto (fun t => preNormAttnLoss (1 / 4) (traj t).1 (traj t).2 X₀ YStar)
            Filter.atTop (nhds 0))

```

### `A45` — A45 (`A-ATTN-TRUE-PL` | `A43 × A39 × C04 × O07 × O45`): — Aggregate Token-Frame Conditioning & Finite-Step Asymmetric Polar Training — With True End-to-End Backpropagated Gradients
*File*: `TheoryLab/NNSubRiemannian/A45AttnTruePLAsymPolar.lean` (2281 lines | 6 theorems, 32 lemmas, 11 defs)

```lean
theorem attnFeat_frob_lip {T d : ℕ} {ε : ℝ} (hT : 0 < T) (hd : 0 < d) (hε : 0 < ε)
    (B : Matrix (Fin d) (Fin d) ℝ) (X X' : Fin T → Euc d) :
    Real.sqrt (tokNormSq (fun i => attnFeat ε B X i - attnFeat ε B X' i)) ≤
      featK d T ε (frobNorm B) * Real.sqrt (tokNormSq (fun i => X i - X' i))

theorem hasDerivAt_preNormAttn_inner_W_line {T d L : ℕ} {ε : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (B W ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (X₀ r : Fin T → Euc d) (s : ℝ) :
    let Ws : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => W ℓ + s • ΔW ℓ
    HasDerivAt
      (fun τ => tokInner r (preNormAttnState ε (1 / (L : ℝ)) B (fun ℓ => W ℓ + τ • ΔW ℓ) X₀ L))
      (∑ ℓ : Fin L,
        frobInner (layerGradW (L

theorem preNorm_attn_aggFrame_true_pl {T d L : ℕ} {ε M_B r l u σ : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B)
    (hframe : AggFrameCond ε B X₀ σ)
    (hW : ∀ ℓ, SpecLe (W ℓ) (radiusStar d T ε M_B r l u σ)) :
    (σ ^ 2 / (2 * (L : ℝ))) * preNormAttnLoss ε B W X₀ YStar ≤
      ∑ ℓ : Fin L, frobNorm (exactGradW ε B W X₀ YStar ℓ) ^ 2

theorem asymPolar_one_step_progress {T d L : ℕ} {ε M_B r l u σ h : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u) (hh0 : 0 < h)
    (B W W' : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B)
    (hframe : AggFrameCond ε B X₀ σ)
    (hW : ∀ ℓ, SpecLe (W ℓ) (radiusStar d T ε M_B r l u σ))
    (hW' : ∀ ℓ, SpecLe (W' ℓ) (radiusStar d T ε M_B r l u σ))
    (hstep : AsymPolarStepSpec ε B X₀ YStar r l u h W W')
    (he_gt : 4 * h * featM d T ^ 2 / progQ d T r l u σ <
      Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i))) :
    Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W' X₀ L i - YStar i)) ≤
      Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i)) -
        h * progQ d T r l u σ / 2

theorem preNorm_attn_aggFrame_asymPolar_hitting {T d L : ℕ} {ε M_B r l u σ h : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u) (hh0 : 0 < h)
    (B : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (W : ℕ → Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B)
    (hframe : AggFrameCond ε B X₀ σ)
    (hW0 : ∀ ℓ, W 0 ℓ = 0)
    (hstep : ∀ t, Nonempty (AsymPolarStepSpec ε B X₀ YStar r l u h (W t) (W (t + 1))))
    (he0_pos : 0 < Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)))
    (he0_le : Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) ≤
      progQ d T r l u σ * radiusStar d T ε M_B r l u σ / 4)
    (hh_lt : h < progQ d T r l u σ * Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) /
      (4 * featM d T ^ 2)) :
    let e : ℕ → ℝ := fun t =>
      Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B (W t) X₀ L i - YStar i))
    let τ_bound := ⌈2 * e 0 / (h * progQ d T r l u σ)⌉₊
    ∃ τ ≤ τ_bound,
      e τ ≤ 4 * h * featM d T ^ 2 / progQ d T r l u σ ∧
      (∀ t < τ, 4 * h * featM d T ^ 2 / progQ d T r l u σ < e t ∧
        e (t + 1) ≤ e t - h * progQ d T r l u σ / 2) ∧
      (∀ t ≤ τ, ∀ ℓ, SpecLe (W t ℓ) (radiusStar d T ε M_B r l u σ))

theorem a45_t_gt_d_complementary_attn_witness :
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun ℓ => if ℓ = 0 then 0 else 1
    let X₀ : Fin 2 → Euc 1 := fun i =>
      (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => if i = 0 then 1 else 2)
    (1 < 2) ∧
    (∀ ℓ : Fin 2, ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ∑ i : Fin 2, v i • attnFeat 1 (B ℓ) X₀ i = 0) ∧
    ∃ σ > 0, AggFrameCond 1 B X₀ σ ∧
      ∃ (YStar : Fin 2 → Euc 1) (h : ℝ) (W : ℕ → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
        0 < h ∧
        W 0 = 0 ∧
        (∀ t, Nonempty (AsymPolarStepSpec 1 B X₀ YStar 1 (1 / 2) (1 / 2) h (W t) (W (t + 1)))) ∧
        (∀ t, (∀ ℓ, SpecLe (W t ℓ) (radiusStar 1 2 1 1 1 (1 / 2) (1 / 2) σ)) →
          (σ ^ 2 / 4) * preNormAttnLoss 1 B (W t) X₀ YStar ≤
            ∑ ℓ : Fin 2, frobNorm (exactGradW 1 B (W t) X₀ YStar ℓ) ^ 2) ∧
        ∃ τ ≤ ⌈2 * Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) /
            (h * progQ 1 2 1 (1 / 2) (1 / 2) σ)⌉₊,
          Real.sqrt (tokNormSq (fun i => preNormAttnState 1 (1 / 2) B (W τ) X₀ 2 i - YStar i)) ≤
            4 * h * featM 1 2 ^ 2 / progQ 1 2 1 (1 / 2) (1 / 2) σ ∧
          (∀ t ≤ τ, ∀ ℓ, SpecLe (W t ℓ) (radiusStar 1 2 1 1 1 (1 / 2) (1 / 2) σ))

```

### `A46` — A46 (`A-3` | `A39 × A41 × A43 × A44`): — Arbitrary-Dimension Large-Logit Post-Norm Self-Attention Contraction, — Universal `2 / sinh(2t)` Hilbert-Cone Collapse & Sharp Small-`t` Fa
*File*: `TheoryLab/NNSubRiemannian/A46PostNormGeneralDContraction.lean` (1501 lines | 6 theorems, 21 lemmas, 6 defs)

```lean
theorem postNorm_global_cone_collapse_of_W_eq_alpha_id {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {α : ℝ} (hα : 0 < α) (B : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X₀ : Fin T → Euc d) (hX₀ : ∀ i k, 0 < X₀ i k) :
    ∀ (i : Fin T) (k : Fin d),
      Tendsto (fun ℓ => postNormAttnStack 0 B (fun _ => α • 1) ℓ X₀ i k) atTop (𝓝 1)

theorem postNorm_cone_invariance_general_d {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {ε α : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hα : 20 ≤ α)
    (B W : Matrix (Fin d) (Fin d) ℝ)
    (hW_row : ∀ k : Fin d, ∑ r : Fin d, |(W - α • (1 : Matrix (Fin d) (Fin d) ℝ)) k r| ≤ α / 100)
    {X : Fin T → Euc d} (hX : InPosCone (6 / 5) (99 / 100) X) :
    (∀ i k, (14 : ℝ) ≤ (X i + matCLM W (tanhVec (attnAvg B X i))) k) ∧
    InPosCone (6 / 5) (99 / 100) (postNormAttnLayer ε B W X)

theorem postNorm_attn_learnedB_contraction_general_d {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hα : 20 ≤ α)
    (B W : Matrix (Fin d) (Fin d) ℝ)
    (hB : ‖matCLM B‖ ≤ 1 / (500 * (d : ℝ)))
    (hW_row : ∀ k : Fin d, ∑ r : Fin d, |(W - α • (1 : Matrix (Fin d) (Fin d) ℝ)) k r| ≤ α / 100)
    (hW_op : ‖matCLM (W - α • (1 : Matrix (Fin d) (Fin d) ℝ))‖ ≤ α / 100) :
    (∀ X : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X →
      InPosCone (6 / 5) (99 / 100) (postNormAttnLayer ε B W X)) ∧
    (∀ X X' : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X → InPosCone (6 / 5) (99 / 100) X' →
      tokMax2 hT (fun i => postNormAttnLayer ε B W X' i - postNormAttnLayer ε B W X i) ≤
        (9 / 10 : ℝ) * tokMax2 hT (fun i => X' i - X i))

theorem postNorm_depth_L_token_collapse_and_sensitivity {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hα : 20 ≤ α)
    (B W : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ, ‖matCLM (B ℓ)‖ ≤ 1 / (500 * (d : ℝ)))
    (hW_row : ∀ ℓ (k : Fin d),
      ∑ r : Fin d, |(W ℓ - α • (1 : Matrix (Fin d) (Fin d) ℝ)) k r| ≤ α / 100)
    (hW_op : ∀ ℓ, ‖matCLM (W ℓ - α • (1 : Matrix (Fin d) (Fin d) ℝ))‖ ≤ α / 100)
    (L : ℕ) :
    (∀ X : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X →
      InPosCone (6 / 5) (99 / 100) (postNormAttnStack ε B W L X)) ∧
    (∀ X X' : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X → InPosCone (6 / 5) (99 / 100) X' →
      tokMax2 hT (fun i => postNormAttnStack ε B W L X' i - postNormAttnStack ε B W L X i) ≤
        (9 / 10 : ℝ) ^ L * tokMax2 hT (fun i => X' i - X i)) ∧
    (∀ X : Fin T → Euc d, InPosCone (6 / 5) (99 / 100) X → ∀ i j : Fin T,
      ‖postNormAttnStack ε B W L X i - postNormAttnStack ε B W L X j‖ ≤
        2 * (9 / 10 : ℝ) ^ L * tokMax2 hT (fun r => X r - X ⟨0, hT⟩))

theorem postNorm_small_t_expansion_counterexample :
    ∃ (δ : ℝ), 0 < δ ∧
      let x0 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2, 1 / 2]
      let x1 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2 + δ, 1 / 2 - δ]
      let W : Matrix (Fin 2) (Fin 2) ℝ := (1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let layer := postNormAttnLayer (T := 1) (1 / 4) (0 : Matrix (Fin 2) (Fin 2) ℝ) W
      (3 / 2 : ℝ) * tokMax2 (by norm_num : 0 < 1) (fun i => x1 i - x0 i) <
        tokMax2 (by norm_num : 0 < 1) (fun i => layer x1 i - layer x0 i)

theorem a46_postNorm_general_d_witness :
    let B : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.diagonal (fun k : Fin 4 => ![1, -1, 1 / 2, -1 / 2] k / 2000)
    let W : Matrix (Fin 4) (Fin 4) ℝ :=
      (40 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        Matrix.diagonal (fun k : Fin 4 => ![1, -1, 1 / 2, -1 / 2] k / 4)
    let X₀ : Fin 3 → Euc 4 := fun i =>
      match i with
      | 0 => WithLp.toLp 2 ![1, 1, 1, 1]
      | 1 => WithLp.toLp 2 ![104 / 100, 95 / 100, 1, 1]
      | 2 => WithLp.toLp 2 ![95 / 100, 104 / 100, 1, 1]
    (InPosCone (6 / 5) (99 / 100) X₀ ∧
      attnProb B X₀ 0 0 < attnProb B X₀ 0 1) ∧
    (∀ (L : ℕ) (i j : Fin 3),
      ‖postNormAttnStack (1 / 10) (fun _ => B) (fun _ => W) L X₀ i -
        postNormAttnStack (1 / 10) (fun _ => B) (fun _ => W) L X₀ j‖ ≤
      2 * (9 / 10 : ℝ) ^ L *
        tokMax2 (by norm_num : 0 < 3) (fun r => X₀ r - X₀ 0)) ∧
    (∀ (i : Fin 3) (k : Fin 4),
      Tendsto (fun ℓ =>
        postNormAttnStack 0 (fun _ => B) (fun _ => (1 : ℝ) • 1) ℓ
          (fun _ => WithLp.toLp 2 ![1, 10, 2, 5]) i k) atTop (𝓝 1)) ∧
    (∃ δ : ℝ, 0 < δ ∧
      let x0 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2, 1 / 2]
      let x1 : Fin 1 → Euc 2 := fun _ => WithLp.toLp 2 ![1 / 2 + δ, 1 / 2 - δ]
      let layer := postNormAttnLayer (T := 1) (1 / 4) (0 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (3 / 2 : ℝ) * tokMax2 (by norm_num : 0 < 1) (fun i => x1 i - x0 i) <
        tokMax2 (by norm_num : 0 < 1) (fun i => layer x1 i - layer x0 i))

```

### `A47` — A47 (`A-5` | `C01 × A07 × A42`): — Coupled Multi-Channel Matrix Selective-SSM `(α, W_B, W_C)` & Sparse Top-1 MoE `(R, W)`
*File*: `TheoryLab/NNSubRiemannian/A47MultiChannelSelSSMAndTop1MoE.lean` (970 lines | 14 theorems, 0 lemmas, 15 defs)

```lean
theorem hasDerivAt_multiSelLoss_line_C (T : ℕ) {d : ℕ} (α : Fin d → ℝ)
    (Wc Wb dC : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun s : ℝ => multiSelLoss T α (Wc + s • dC) Wb)
      (matFrobInner (multiSelGradC T α Wc Wb) dC) 0

theorem hasDerivAt_multiSelLoss_line_B (T : ℕ) {d : ℕ} (α : Fin d → ℝ)
    (Wc Wb dB : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun s : ℝ => multiSelLoss T α Wc (Wb + s • dB))
      (matFrobInner (multiSelGradB T α Wc Wb) dB) 0

theorem multiSel_shared_gate_balance_deriv_zero (T : ℕ) {d : ℕ} (α₀ : ℝ)
    (Wc Wb : Matrix (Fin d) (Fin d) ℝ) :
    let α : Fin d → ℝ := fun _ => α₀
    let Ec := multiSelGradC T α Wc Wb
    let Eb := multiSelGradB T α Wc Wb
    Wcᵀ * Ec + Ecᵀ * Wc = Eb * Wbᵀ + Wb * Ebᵀ

theorem multiSel_per_channel_breaks_balance_2x2 :
    let α : Fin 2 → ℝ := ![0, -Real.log 3]
    let Wc : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Wb : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
    let Ec := multiSelGradC 1 α Wc Wb
    let Eb := multiSelGradB 1 α Wc Wb
    (Wcᵀ * Ec + Ecᵀ * Wc - (Eb * Wbᵀ + Wb * Ebᵀ)) 0 1 = -73 / 256 ∧
    (Wcᵀ * Ec + Ecᵀ * Wc - (Eb * Wbᵀ + Wb * Ebᵀ)) 0 1 ≠ 0

theorem jointSelLoss_eq_multiSelLoss_d1 (T : ℕ) (α b c : ℝ) :
    jointSelLoss T α b c = multiSelLoss T (fun _ : Fin 1 => α) (fun _ _ => c) (fun _ _ => b)

theorem hasDerivAt_jointSelLoss_bc_and_balance (T : ℕ) (α b c : ℝ) :
    HasDerivAt (fun x => jointSelLoss T α x c) (c * jointSelGradU T α (b * c)) b ∧
    HasDerivAt (fun y => jointSelLoss T α b y) (b * jointSelGradU T α (b * c)) c ∧
    b * (c * jointSelGradU T α (b * c)) - c * (b * jointSelGradU T α (b * c)) = 0

theorem hasDerivAt_jointSelLoss_alpha (T : ℕ) (_hT : 1 ≤ T) (α b c : ℝ) :
    HasDerivAt (fun z => jointSelLoss T z b c) (jointSelGradAlpha T α b c) α

theorem jointSel_zero_readout_trap (T : ℕ) (η α₀ : ℝ) (t : ℕ) :
    (jointSelStep T η)^[t] (α₀, 0, 0) = (α₀, 0, 0) ∧
    jointSelLoss T α₀ 0 0 = 1 / 2

theorem jointSel_wiener_shrinkage_plateau {T : ℕ} (hT : 4 ≤ T) {η w₀ : ℝ}
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 2) (hw0 : 0 ≤ w₀)
    (hw0_hi : w₀ ^ 2 ≤ 8 * (5 / 8 : ℝ) ^ (T + 1)) (t : ℕ)
    (ht : η * (t : ℝ) * (200 * ((T : ℝ) + 1) * (5 / 8 : ℝ) ^ (2 * T + 2)) ≤ 1 / 2) :
    let s := (jointSelStep T η)^[t] (0, w₀, w₀)
    let M : ℝ := 200 * ((T : ℝ) + 1) * (5 / 8 : ℝ) ^ (2 * T + 2)
    s.2.1 = s.2.2 ∧
    0 ≤ s.2.1 ∧ s.2.1 ^ 2 ≤ 8 * (5 / 8 : ℝ) ^ (T + 1) ∧
    s.1 ≤ η * (t : ℝ) * M ∧
    |jointSelGradAlpha T s.1 s.2.1 s.2.2| ≤ M ∧
    1 / 3 ≤ jointSelLoss T s.1 s.2.1 s.2.2

theorem frozen_vs_joint_gate_starvation {T : ℕ} (hT : 4 ≤ T) :
    let p : ℝ := 1 / 2
    let uStar : ℝ := p ^ (T + 1) / (p ^ (2 * T + 2) + selDistVar T p)
    (1 / 9 : ℝ) ≤ |A42MoESSM.selCopyGrad T 0| ∧
    0 < uStar ∧ uStar ≤ 4 * p ^ (T + 1) ∧
    |jointSelGradAlpha T 0 (Real.sqrt uStar) (Real.sqrt uStar)| ≤
      200 * ((T : ℝ) + 1) * (1 / 4 : ℝ) ^ (T + 1)

theorem top1Moe_dead_expert_zero_grad_trap {r0 β : ℝ} (hcol : |β| < r0) (w0 w1 : ℝ) :
    top1MoeTaskLoss r0 β w0 w1 = (1 / 2 : ℝ) * (w0 ^ 2 + 1) ∧
    (1 / 2 : ℝ) ≤ top1MoeTaskLoss r0 β w0 w1 ∧
    HasDerivAt (fun x => top1MoeTaskLoss r0 β w0 x) 0 w1 ∧
    HasDerivAt (fun x => top1MoeTaskLoss x β w0 w1) 0 r0 ∧
    HasDerivAt (fun x => top1MoeTaskLoss r0 x w0 w1) 0 β

theorem top1Moe_active_routing_exp_conv {r0 β : ℝ} (hact : |r0| < β) (η w0 w1 : ℝ) (t : ℕ) :
    let step : ℝ × ℝ → ℝ × ℝ := fun (u0, u1) => (u0 - η * ((u0 - 1) / 2), u1 - η * ((u1 + 1) / 2))
    let p := step^[t] (w0, w1)
    top1MoeTaskLoss r0 β w0 w1 = (1 / 4 : ℝ) * ((w0 - 1) ^ 2 + (w1 + 1) ^ 2) ∧
    top1MoeTaskLoss r0 β p.1 p.2 = (1 - η / 2) ^ (2 * t) * top1MoeTaskLoss r0 β w0 w1

theorem soft_aux_escapes_dead_expert {r0 : ℝ} (hr0 : 0 < r0) :
    let R : ℝ → Fin 2 → Fin 3 → ℝ := fun r => ![![r / 2, 0, 0], ![-r / 2, 0, 0]]
    let p := A42MoESSM.selSigmoid r0
    A42MoESSM.mtMoeBatchAuxLoss (R r0) switchXAug = 2 * (p ^ 2 + (1 - p) ^ 2) ∧
    1 < A42MoESSM.mtMoeBatchAuxLoss (R r0) switchXAug ∧
    HasDerivAt (fun r => A42MoESSM.mtMoeBatchAuxLoss (R r) switchXAug)
      (4 * (2 * p - 1) * p * (1 - p)) r0 ∧
    0 < 4 * (2 * p - 1) * p * (1 - p)

theorem a47_multichannel_selssm_and_top1_moe_witness :
    (let Wc : Matrix (Fin 2) (Fin 2) ℝ := 1
      let Wb : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
      let Ec : Matrix (Fin 2) (Fin 2) ℝ := multiSelGradC 1 ![0, -Real.log 3] Wc Wb
      let Eb : Matrix (Fin 2) (Fin 2) ℝ := multiSelGradB 1 ![0, -Real.log 3] Wc Wb
      (Wcᵀ * Ec + Ecᵀ * Wc - (Eb * Wbᵀ + Wb * Ebᵀ)) 0 1 = -73 / 256) ∧
    (∀ t : ℕ, t ≤ 10000 →
      let s := (jointSelStep 20 (1 / 2))^[t] (0, (1 / 2 : ℝ) ^ 11, (1 / 2 : ℝ) ^ 11)
      1 / 3 ≤ jointSelLoss 20 s.1 s.2.1 s.2.2) ∧
    (1 / 9 : ℝ) ≤ |A42MoESSM.selCopyGrad 20 0| ∧
    (∀ w0 w1 : ℝ, 1 / 2 ≤ top1MoeTaskLoss 1 (1 / 2) w0 w1 ∧
      HasDerivAt (fun x => top1MoeTaskLoss 1 (1 / 2) w0 x) 0 w1) ∧
    (∀ t : ℕ,
      let p := (fun (u0, u1) => (u0 - (u0 - 1) / 2, u1 - (u1 + 1) / 2))^[t] (0, 0)
      top1MoeTaskLoss 0 1 p.1 p.2 = (1 / 2 : ℝ) ^ (2 * t + 1)) ∧
    1 < A42MoESSM.mtMoeBatchAuxLoss ![![(1 : ℝ) / 2, 0, 0], ![-1 / 2, 0, 0]] switchXAug

```

### `A48` — A48 (`A-4` | `A38 × D-1 × O-2`): — Unpaired SwiGLU Conditional Feature Selection, Norm-vs-Leakage Separation, — Global Gradient-Flow Convergence & Late-Stage Curvature Growth (EoS)
*File*: `TheoryLab/NNSubRiemannian/A48SwiGLUGatedSelectionAndMultiFeature.lean` (1558 lines | 23 theorems, 24 lemmas, 12 defs)

```lean
theorem silu_neg_eq_neg_exp_mul_silu (s : ℝ) :
    silu (-s) = -Real.exp (-s) * silu s

theorem hasDerivAt_swigluEmpLoss_a {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) :
    HasDerivAt (fun t : ℝ => swigluEmpLoss lam x y (Function.update a j t) g v)
      ((1 / (N : ℝ)) * ∑ i : Fin N,
          (swigluNet a g v (x i) - y i) * swiglu (vdot (g j) (x i)) (vdot (v j) (x i)) +
        lam * a j) (a j)

theorem hasDerivAt_swigluEmpLoss_g {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) (k : Fin d) :
    HasDerivAt (fun t : ℝ => swigluEmpLoss lam x y a (Function.update g j (Function.update (g j) k t)) v)
      ((1 / (N : ℝ)) * ∑ i : Fin N,
          (swigluNet a g v (x i) - y i) * a j * siluDeriv (vdot (g j) (x i)) * vdot (v j) (x i) * x i k +
        lam * g j k) (g j k)

theorem hasDerivAt_swigluEmpLoss_v {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) (k : Fin d) :
    HasDerivAt (fun t : ℝ => swigluEmpLoss lam x y a g (Function.update v j (Function.update (v j) k t)))
      ((1 / (N : ℝ)) * ∑ i : Fin N,
          (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * x i k +
        lam * v j k) (v j k)

theorem swiglu_emp_readout_value_balance_identity {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) :
    let gA : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N,
      (swigluNet a g v (x i) - y i) * swiglu (vdot (g j) (x i)) (vdot (v j) (x i)) + lam * a j
    let gV : Fin d → ℝ := fun k => (1 / (N : ℝ)) * ∑ i : Fin N,
      (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * x i k + lam * v j k
    (∑ k : Fin d, v j k * gV k) - a j * gA =
      lam * ((∑ k : Fin d, v j k ^ 2) - a j ^ 2)

theorem swiglu_bilin_odd_even_decomp (s t x1 x2 : ℝ) (hx2 : x2 = 1 ∨ x2 = -1) :
    swiglu (s * x2) (t * x1) =
      (s * t / 2) * (x1 * x2) + s * t * (sigmoid s - 1 / 2) * x1

theorem swiglu_bilin_opt_floor (a s t : ℝ) :
    let α : ℝ := sigmoid s - 1 / 2
    2 * α ^ 2 / (1 + 4 * α ^ 2) ≤ bilinLoss a s t

theorem swiglu_bilin_wd_strict_pos_floor {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧
      ∀ a s t : ℝ, c ≤ bilinLoss a s t + (lam / 2) * (a ^ 2 + s ^ 2 + t ^ 2)

theorem a38_antipodal_zero_loss_norm_six :
    ∀ x1 x2 : ℝ,
      1 * swiglu (1 * x2) (1 * x1) + 1 * swiglu ((-1) * x2) ((-1) * x1) = x1 * x2 ∧
      (1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + (-1) ^ 2 + (-1) ^ 2 = 6

theorem linear_mse_ge_eighth_condSel {d : ℕ} (hd : 2 ≤ d) (b : ℝ) (w : Fin d → ℝ) :
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let mse := (1 / (2 : ℝ) ^ d) * ∑ x : Fin d → Bool,
      (1 / 2 : ℝ) * ((b + ∑ k : Fin d, w k * sgnR (x k)) -
        sgnR (x i0) * (if x i1 then 1 else 0)) ^ 2
    1 / 8 ≤ mse

theorem linear_raw_mse_ge_quarter_condSel {d : ℕ} (hd : 2 ≤ d) (b : ℝ) (w : Fin d → ℝ) :
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let rawMse := (1 / (2 : ℝ) ^ d) * ∑ x : Fin d → Bool,
      ((b + ∑ k : Fin d, w k * sgnR (x k)) - sgnR (x i0) * (if x i1 then 1 else 0)) ^ 2
    1 / 4 ≤ rawMse

theorem swiglu_condSel_nuisance_grad_zero {d : ℕ} (hd : 2 ≤ d) (a s t : ℝ) :
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let g : Fin d → ℝ := Pi.single i1 s
    let v : Fin d → ℝ := Pi.single i0 t
    let r : (Fin d → Bool) → ℝ := fun x =>
      a * swiglu (vdot g (fun k => sgnR (x k))) (vdot v (fun k => sgnR (x k))) -
        sgnR (x i0) * (if x i1 then 1 else 0)
    (∀ k : Fin d, k ≠ i1 →
      ∑ x : Fin d → Bool, r x * a * siluDeriv (vdot g (fun l => sgnR (x l))) *
        vdot v (fun l => sgnR (x l)) * sgnR (x k) = 0) ∧
    (∀ k : Fin d, k ≠ i0 →
      ∑ x : Fin d → Bool, r x * a * silu (vdot g (fun l => sgnR (x l))) * sgnR (x k) = 0) ∧
    ((a = 0 ∨ t = 0) →
      ∀ k : Fin d,
        ∑ x : Fin d → Bool, r x * a * siluDeriv (vdot g (fun l => sgnR (x l))) *
          vdot v (fun l => sgnR (x l)) * sgnR (x k) = 0)

theorem condSelLoss_ge_quarter_of_nonpos {c s : ℝ} (hs : s ≤ 0) :
    1 / 4 ≤ condSelLoss c s

theorem condSelLoss_lower_sigma (c s : ℝ) :
    (1 / 4 : ℝ) * sigmoid (-2 * s) ≤ condSelLoss c s

theorem condSelGradS_at_opt {c s : ℝ} (hs : 0 < s) (hc : c ^ 2 = condSelOptU s) :
    condSelGradS c s = -(1 / 2 : ℝ) * sigmoid (-2 * s) * sigmoid (2 * s)

theorem condSelGradS_neg_of_u_le_opt {c s : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hle : c ^ 2 ≤ condSelOptU s) :
    condSelGradS c s < 0

theorem condSel_no_critical_point {c s : ℝ} (hc : 0 < c) :
    ¬ (condSelGradC c s = 0 ∧ condSelGradS c s = 0)

theorem swiglu_condSel_gf_global_conv {c s : ℝ → ℝ}
    (hc0 : 0 < c 0) (hL0 : condSelLoss (c 0) (s 0) < 1 / 8)
    (hc_ode : ∀ t : ℝ, 0 ≤ t → HasDerivAt c (-condSelGradC (c t) (s t)) t)
    (hs_ode : ∀ t : ℝ, 0 ≤ t → HasDerivAt s (-condSelGradS (c t) (s t)) t) :
    (∀ t : ℝ, 0 ≤ t → condSelLoss (c t) (s t) ≤ condSelLoss (c 0) (s 0)) ∧
    (∀ t : ℝ, 0 ≤ t → 0 < c t ∧ 0 < s t) ∧
    Tendsto s atTop atTop ∧
    Tendsto (fun t => condSelLoss (c t) (s t)) atTop (nhds 0)

theorem condSel_eos_curvature_growth {s : ℝ} (hs : 2 ≤ s) :
    s ≤ condSelHessCC (Real.sqrt (condSelOptU s)) s

theorem multiCondSel_loss_eq_sum {k : ℕ} (w c s : Fin k → ℝ) :
    multiCondSelLoss w c s = ∑ r : Fin k, w r ^ 2 * condSelLoss (c r) (s r)

theorem multiCondSel_linear_floor {k : ℕ} (w : Fin k → ℝ) (b : ℝ) (u v : Fin k → ℝ) :
    (1 / 8 : ℝ) * ∑ r : Fin k, w r ^ 2 ≤
      (1 / (4 : ℝ) ^ k) * ∑ x : Fin k → Bool × Bool,
        (1 / 2 : ℝ) * ((b + ∑ r : Fin k, (u r * sgnR (x r).1 + v r * sgnR (x r).2)) -
          multiCondSelTarget w x) ^ 2

theorem multiCondSel_gf_global_conv {k : ℕ} {w : Fin k → ℝ} (hw : ∀ r, w r ≠ 0)
    {c s : Fin k → ℝ → ℝ}
    (hc0 : ∀ r, 0 < c r 0) (hL0 : ∀ r, condSelLoss (c r 0) (s r 0) < 1 / 8)
    (hc_ode : ∀ r t, 0 ≤ t → HasDerivAt (c r) (-(w r ^ 2 * condSelGradC (c r t) (s r t))) t)
    (hs_ode : ∀ r t, 0 ≤ t → HasDerivAt (s r) (-(w r ^ 2 * condSelGradS (c r t) (s r t))) t) :
    (∀ r, Tendsto (s r) atTop atTop) ∧
    Tendsto (fun t => multiCondSelLoss w (fun r => c r t) (fun r => s r t)) atTop (nhds 0)

theorem a48_swiglu_witness :
    (∀ b : ℝ, ∀ w : Fin 2 → ℝ,
      1 / 8 ≤ (1 / (2 : ℝ) ^ 2) * ∑ x : Fin 2 → Bool,
        (1 / 2 : ℝ) * ((b + ∑ k : Fin 2, w k * sgnR (x k)) -
          sgnR (x ⟨0, by norm_num⟩) * (if x ⟨1, by norm_num⟩ then 1 else 0)) ^ 2) ∧
    (∀ b : ℝ, ∀ w : Fin 2 → ℝ,
      1 / 4 ≤ (1 / (2 : ℝ) ^ 2) * ∑ x : Fin 2 → Bool,
        ((b + ∑ k : Fin 2, w k * sgnR (x k)) -
          sgnR (x ⟨0, by norm_num⟩) * (if x ⟨1, by norm_num⟩ then 1 else 0)) ^ 2) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ a s t : ℝ, c ≤ bilinLoss a s t + (1 / 2 : ℝ) * (a ^ 2 + s ^ 2 + t ^ 2)) ∧
    condSelLoss (Real.sqrt (condSelOptU 3)) 3 < 1 / 400 ∧
    4 ≤ condSelHessCC (Real.sqrt (condSelOptU 4)) 4 ∧
    (∀ c s : Fin 2 → ℝ, multiCondSelLoss ![2, 1] c s =
      4 * condSelLoss (c 0) (s 0) + condSelLoss (c 1) (s 1))

```

### `A49` — A49 (`A-4` | `A48`): — `SwiGLU` Conditional-Selection Sign-Asymmetry Dichotomy, — Phase-0 Escape from `s₀ = 0` (`∀ c₀ > 0, s₀ ≥ 0`), and Wrong-Sign `L > 1/8` Linear-Collapse Trap
*File*: `TheoryLab/NNSubRiemannian/A49SwiGLUSignDichotomyAndPhase0.lean` (729 lines | 7 theorems, 2 lemmas, 6 defs)

```lean
theorem signedCondSel_min_over_p (p : ℝ) {s : ℝ} (hs : s ≠ 0) :
    signedCondSelLoss p s ≥ (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) ∧
    (signedCondSelLoss p s = (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) ↔ p = condSelOptU s)

theorem signedCondSel_strict_gt_eighth_of_nonpos (p : ℝ) {s : ℝ} (hs : s ≤ 0) :
    1 / 8 < signedCondSelLoss p s

theorem signedCondSel_s_zero_grads (a t : ℝ) :
    signedCondSelLoss (a * t) 0 = 1 / 4 ∧
    signedCondSelGradP (a * t) 0 * t = 0 ∧
    signedCondSelGradP (a * t) 0 * a = 0 ∧
    signedCondSelGradS (a * t) 0 = -(a * t) / 4 ∧
    (a = 0 → t = 0 → ∀ s : ℝ,
      signedCondSelLoss (a * t) s = 1 / 4 ∧
      signedCondSelGradP (a * t) s * t = 0 ∧
      signedCondSelGradP (a * t) s * a = 0 ∧
      signedCondSelGradS (a * t) s = 0)

theorem swiglu_wrong_sign_trap_gf {c s : ℝ → ℝ}
    (hc0 : 0 < c 0) (hs0 : s 0 ≤ 0)
    (hc_ode : ∀ t, HasDerivAt c (-negCondSelGradC (c t) (s t)) t)
    (hs_ode : ∀ t, HasDerivAt s (-negCondSelGradS (c t) (s t)) t) :
    (∀ t ≥ 0, 0 < c t) ∧
    (∀ t > 0, s t < 0) ∧
    (∀ t ≥ 0, 1 / 8 < negCondSelLoss (c t) (s t))

theorem swiglu_right_sign_escape_and_global_conv {c s : ℝ → ℝ}
    (hc0 : 0 < c 0) (hs0 : 0 ≤ s 0)
    (hv0 : c 0 ^ 2 * silu (s 0) * (1 + Real.exp (-2 * s 0)) ≤ 1)
    (hc_ode : ∀ t, HasDerivAt c (-condSelGradC (c t) (s t)) t)
    (hs_ode : ∀ t, HasDerivAt s (-condSelGradS (c t) (s t)) t) :
    (∀ t ≥ 0, 0 < c t) ∧
    (∀ t > 0, 0 < s t) ∧
    AntitoneOn (fun t => condSelLoss (c t) (s t)) (Set.Ici 0) ∧
    Tendsto s atTop atTop ∧
    Tendsto (fun t => condSelLoss (c t) (s t)) atTop (nhds 0)

theorem swiglu_phase0_s_zero_global_conv {c s : ℝ → ℝ}
    (hc0 : 0 < c 0) (hs0 : s 0 = 0)
    (hc_ode : ∀ t, HasDerivAt c (-condSelGradC (c t) (s t)) t)
    (hs_ode : ∀ t, HasDerivAt s (-condSelGradS (c t) (s t)) t) :
    (∀ t ≥ 0, 0 < c t) ∧ (∀ t > 0, 0 < s t) ∧
    Tendsto s atTop atTop ∧
    Tendsto (fun t => condSelLoss (c t) (s t)) atTop (nhds 0)

theorem a49_swiglu_phase0_witness :
    signedCondSelLoss ((1 / 2 : ℝ) * (1 / 2)) 0 = 1 / 4 ∧
    signedCondSelGradS ((1 / 2 : ℝ) * (1 / 2)) 0 = -1 / 16 ∧
    signedCondSelGradS ((1 / 2 : ℝ) * (-(1 / 2))) 0 = 1 / 16 ∧
    (∀ s : ℝ, signedCondSelGradP (0 * 0) s * 0 = 0 ∧ signedCondSelGradS (0 * 0) s = 0) ∧
    (∀ p : ℝ, (1 / 5 : ℝ) < signedCondSelLoss p (-1))

```

### `A50` — A50 (`A-5` | `A42 × A47`): — Unconditional `w₀ = 1` Selective-SSM Phase-0 Wiener Shrinkage Into the `Ω((8/5)^{2T}/(η T))` — Starvation Plateau & Coupled DeepSeek-V3 Bias-Balanced /
*File*: `TheoryLab/NNSubRiemannian/A50SelSSMPhase0AndBiasBalMoE.lean` (1120 lines | 6 theorems, 4 lemmas, 4 defs)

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

### `A51` — A51 (`A-5` | `A42 × A50`): — Jointly Evolving 4-Parameter Coupled Soft-Gate MoE `(r₀, β, w₀, w₁)`, — Global Discrete-GD Convergence (Incl. `β₀ = 0` & `w₀ = w₁ = 0` Escape), — Exact
*File*: `TheoryLab/NNSubRiemannian/A51CoupledSoftGateMoEAndRate.lean` (820 lines | 9 theorems, 15 lemmas, 7 defs)

```lean
theorem softMoeSwitchLoss_sd_eq (r0 β s d : ℝ) :
    let tp := gateT (r0 + β)
    let tm := gateT (r0 - β)
    softMoeSwitchLoss r0 β (s + d) (s - d) =
      (1 / 4 : ℝ) * (s + d * tp - 1) ^ 2 +
      (1 / 4 : ℝ) * (s + d * tm + 1) ^ 2 +
      (1 / 4 : ℝ) * d ^ 2 * ((1 - tp ^ 2) + (1 - tm ^ 2))

theorem hasDerivAt_softMoe_all4 (r0 β w0 w1 : ℝ) :
    HasDerivAt (fun r => softMoeSwitchLoss r β w0 w1) (softMoeGradR r0 β w0 w1) r0 ∧
    HasDerivAt (fun b => softMoeSwitchLoss r0 b w0 w1) (softMoeGradB r0 β w0 w1) β ∧
    HasDerivAt (fun u => softMoeSwitchLoss r0 β u w1) (softMoeGradW0 r0 β w0 w1) w0 ∧
    HasDerivAt (fun v => softMoeSwitchLoss r0 β w0 v) (softMoeGradW1 r0 β w0 w1) w1

theorem softMoe_beta_grad_strict_neg_all_bias (r0 β w0 w1 : ℝ)
    (hd : w1 < w0) (hs : |w0 + w1| < 2) :
    softMoeGradB r0 β w0 w1 < 0

theorem softMoe_bias_self_corrects {r0 β w : ℝ} (hr : 0 < r0) (hβ : 0 < β) (hw : 0 < w) :
    0 < softMoeGradR r0 β w (-w) ∧ softMoeGradB r0 β w (-w) < 0

theorem softMoe_saddle_curvature :
    softMoeSwitchLoss 0 0 0 0 = 1 / 2 ∧
    softMoeGradR 0 0 0 0 = 0 ∧ softMoeGradB 0 0 0 0 = 0 ∧
    softMoeGradW0 0 0 0 0 = 0 ∧ softMoeGradW1 0 0 0 0 = 0 ∧
    ∀ ε : ℝ, 0 < ε →
      softMoeSwitchLoss 0 ε (gateT ε) (-gateT ε) < 1 / 2 ∧
      1 / 2 < softMoeSwitchLoss 0 (-ε) (gateT ε) (-gateT ε)

theorem softMoeGDStep_symm_invariance (η β₀ d₀ : ℝ) (k : ℕ) :
    let st := softMoeGDIter η (0, β₀, d₀, -d₀) k
    st.1 = 0 ∧ st.2.2.2 = -st.2.2.1

theorem softMoe_gd_global_conv {η β₀ d₀ : ℝ}
    (hη0 : 0 < η) (hη2 : η < 2) (hβ0 : 0 ≤ β₀) (hd0 : 0 ≤ d₀) (hne : β₀ ≠ 0 ∨ d₀ ≠ 0) :
    let traj := softMoeGDIter η (0, β₀, d₀, -d₀)
    (∀ k, (traj k).1 = 0 ∧ (traj k).2.2.2 = -(traj k).2.2.1) ∧
    (∀ k, 0 ≤ (traj k).2.1 ∧ 0 ≤ (traj k).2.2.1) ∧
    Monotone (fun k => (traj k).2.1) ∧
    Tendsto (fun k => (traj k).2.1) atTop atTop ∧
    Tendsto (fun k => gateT (traj k).2.1) atTop (nhds 1) ∧
    Tendsto (fun k => (traj k).2.2.1) atTop (nhds 1) ∧
    Tendsto (fun k => (traj k).2.2.2) atTop (nhds (-1)) ∧
    Tendsto (fun k => softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2) atTop (nhds 0)

theorem softMoe_gd_two_sided_inv_k_rate {η β₀ d₀ : ℝ}
    (hη0 : 0 < η) (hηh : η ≤ 1 / 2) (hβ0 : 0 ≤ β₀) (hd0 : 0 ≤ d₀) (hd1 : d₀ ≤ 1)
    (hne : β₀ ≠ 0 ∨ d₀ ≠ 0) :
    let traj := softMoeGDIter η (0, β₀, d₀, -d₀)
    let a₀ := (1 + Real.exp β₀) / 2
    (∀ k : ℕ, 1 / (a₀ + 2 * η * (k : ℝ)) ≤ 1 - gateT (traj k).2.1 ∧
      1 / (2 * (a₀ + 2 * η * (k : ℝ))) ≤
        softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2) ∧
    (∃ C > 0, ∀ k : ℕ,
      1 - gateT (traj k).2.1 ≤ C / ((k : ℝ) + 1) ∧
      softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2 ≤ C / ((k : ℝ) + 1))

theorem a51_coupled_soft_moe_witness :
    (let traj := softMoeGDIter (1 / 2) (0, 0, 1 / 2, -(1 / 2))
     Tendsto (fun k => (traj k).2.1) atTop atTop ∧
     Tendsto (fun k => softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2) atTop (nhds 0) ∧
     (∀ k : ℕ, 1 / (2 + 2 * (k : ℝ)) ≤
       softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2) ∧
     (∃ C > 0, ∀ k : ℕ,
       softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2 ≤ C / ((k : ℝ) + 1))) ∧
    (let traj := softMoeGDIter 1 (0, 1, 0, 0)
     Tendsto (fun k => (traj k).2.2.1) atTop (nhds 1) ∧
     Tendsto (fun k => softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2) atTop (nhds 0)) ∧
    (0 < softMoeGradR 100 1 (1 / 2) (-(1 / 2)) ∧ softMoeGradB 100 1 (1 / 2) (-(1 / 2)) < 0)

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

### `A53` — A53 (`A-4` | `A48 × A49 × O52 × O55`): — Discrete-GD `SwiGLU` Exact `balG` Isomorphism, Exact `1 / η` Edge-of-Stability Threshold & — Loss Floors, Closed-Form Readout Period-2 EoS 
*File*: `TheoryLab/NNSubRiemannian/A53SwiGLUDiscreteGDAndEoS.lean` (620 lines | 13 theorems, 3 lemmas, 4 defs)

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

### `A55` — A55 (`A-4` | `A48 × A49 × A53 × A54`): — Wrong-Sign `SwiGLU` Universal `1/8` Barrier, All-`η` Discrete `s = 0` Bounce Wall, — Sharp Jump Threshold, Small-`η` Trapping Region, and R
*File*: `TheoryLab/NNSubRiemannian/A55SwiGLUPostPhase0AndWrongSignWall.lean` (568 lines | 7 theorems, 6 lemmas, 0 defs)

```lean
theorem negCondSelLoss_ge_quarter_of_nonneg (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    1 / 4 ≤ negCondSelLoss c s ∧ (c ≠ 0 → 0 < s → 1 / 4 < negCondSelLoss c s)

theorem negCondSelLoss_gt_eighth_all (c s : ℝ) :
    1 / 8 < negCondSelLoss c s

theorem negCondSel_all_eta_overshoot_and_bounce {η : ℝ} (hη : 0 < η) :
    ∃ c₀ s₀ : ℝ,
      0 < c₀ ∧ s₀ < 0 ∧ c₀ ^ 2 = -condSelOptU s₀ ∧
      let p₁ := negCondSelGDStep η (c₀, s₀)
      let p₂ := negCondSelGDStep η p₁
      p₁.1 = c₀ ∧ 0 < p₁.2 ∧ 1 / 4 < negCondSelLoss p₁.1 p₁.2 ∧
      (η ≤ 8 → p₁.2 ≤ 1 ∧ 0 < negCondSelGradS p₁.1 p₁.2 ∧ p₂.2 < 0)

theorem negCondSel_jump_threshold_iff_2_m1 :
    let η_c := (-negCondSelGradS 2 (-1))⁻¹
    0 < η_c ∧ η_c < 1 / 2 ∧
    (∀ η : ℝ, 0 < (negCondSelGDStep η (2, -1)).2 ↔ η_c < η) ∧
    (negCondSelGDStep η_c (2, -1)).2 = 0 ∧
    (∀ η : ℝ, 0 < η → η < η_c → (negCondSelGDStep η (2, -1)).2 < 0)

theorem negCondSel_small_eta_stays_neg {δ B c s η : ℝ}
    (hδ : 0 < δ) (_hB : 0 ≤ B) (hc : |c| ≤ B) (hs : s ≤ -δ)
    (hη_pos : 0 < η) (hη_lt : η * (B ^ 2 * (B ^ 2 + 1) / δ + B ^ 4) < 1) :
    (negCondSelGDStep η (c, s)).2 < 0

theorem condSel_crosses_threshold_of_le_optU {η M c₀ s₀ : ℝ}
    (hη : 0 < η) (hM : 0 < M) (hc₀ : 0 < c₀) (hs₀ : 0 < s₀)
    (hopt : ∀ t : ℕ, ((condSelGDStep η)^[t] (c₀, s₀)).1 ^ 2 ≤
      condSelOptU (((condSelGDStep η)^[t] (c₀, s₀)).2)) :
    ∃ T : ℕ, M < silu (((condSelGDStep η)^[T] (c₀, s₀)).2)

theorem a55_swiglu_wall_and_crossing_witness :
    (∀ c s : ℝ, 1 / 8 < negCondSelLoss c s) ∧
    (∀ c : ℝ, 1 / 4 ≤ negCondSelLoss c 0) ∧
    (∃ c₀ s₀ : ℝ, 0 < c₀ ∧ s₀ < 0 ∧ c₀ ^ 2 = -condSelOptU s₀ ∧
      0 < (negCondSelGDStep (1 / 100) (c₀, s₀)).2 ∧
      (negCondSelGDStep (1 / 100) (c₀, s₀)).2 ≤ 1 ∧
      1 / 4 < negCondSelLoss (negCondSelGDStep (1 / 100) (c₀, s₀)).1
        (negCondSelGDStep (1 / 100) (c₀, s₀)).2 ∧
      (negCondSelGDStep (1 / 100) (negCondSelGDStep (1 / 100) (c₀, s₀))).2 < 0) ∧
    (let η_c := (-negCondSelGradS 2 (-1))⁻¹;
      0 < η_c ∧ η_c < 1 / 2 ∧
      (negCondSelGDStep η_c (2, -1)).2 = 0 ∧
      (negCondSelGDStep (η_c / 2) (2, -1)).2 < 0 ∧
      0 < (negCondSelGDStep (1 / 2) (2, -1)).2) ∧
    ((∀ t : ℕ, ((condSelGDStep (1 / 2))^[t] (1, 1 / 8)).1 ^ 2 ≤
        condSelOptU (((condSelGDStep (1 / 2))^[t] (1, 1 / 8)).2)) →
      (∃ T : ℕ, 2 < silu (((condSelGDStep (1 / 2))^[T] (1, 1 / 8)).2)) ∧
      (∃ T' : ℕ, 4 < silu (((condSelGDStep (1 / 2))^[T'] (1, 1 / 8)).2)))

```

### `A56` — A56 (`A-4` | `A48 × A53 × A54 × A55`): — Coupled 2D `SwiGLU` Period-2 Vieta Gate-Drift Reversal, Off-Diagonal Hessian EoS Shift, — and Strictly Attracting Coupled 2D Period-2 EoS L
*File*: `TheoryLab/NNSubRiemannian/A56SwiGLUCoupledEoSCycle.lean` (1618 lines | 9 theorems, 12 lemmas, 4 defs)

```lean
theorem condSelAlphaDeriv_pos {s : ℝ} (hs : 0 < s) : 0 < condSelAlphaDeriv s

theorem condSelAlphaDeriv_div_gt_inv {s : ℝ} (hs : 1 ≤ s) :
    1 / s < condSelAlphaDeriv s / condSelAlpha s

theorem condSelGradS_eq_of_y (c s : ℝ) (hs : 0 < s) :
    let y := c ^ 2 * condSelAlpha s
    condSelGradS c s =
      (1 / 2 : ℝ) * (Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2 * ((y - 1) ^ 2 - 1) +
        1 / (1 + Real.exp (-2 * s)) * y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s))

theorem condSel_period2_vieta_and_gate_reversal {η s : ℝ}
    (hη : 0 < η) (hs : 0 < s) (hsuper : 1 < η * silu s) :
    let ζ := η * silu s
    let α := condSelAlpha s
    let Δ := Real.sqrt ((ζ - 1) * (ζ + 3))
    let c₁ := Real.sqrt (((ζ + 1 + Δ) / 2) / (ζ * α))
    let c₂ := Real.sqrt (((ζ + 1 - Δ) / 2) / (ζ * α))
    let y₁ := c₁ ^ 2 * α
    let y₂ := c₂ ^ 2 * α
    condSelReadoutStep η s c₁ = c₂ ∧
    condSelReadoutStep η s c₂ = c₁ ∧
    y₁ + y₂ = 1 + 1 / ζ ∧
    y₁ * y₂ = 1 / ζ ^ 2 ∧
    y₁ * (y₁ - 1) + y₂ * (y₂ - 1) = (ζ - 1) / ζ ^ 2 ∧
    0 < (ζ - 1) / ζ ^ 2 ∧
    (1 ≤ s → 2 * s * Real.exp (-2 * s) ≤ (ζ - 1) / ζ ^ 2 →
      0 < condSelGradS c₁ s + condSelGradS c₂ s)

theorem condSelHessCS_at_opt_eq {s : ℝ} (hs : 0 < s) :
    let cStar := Real.sqrt (condSelOptU s)
    condSelHessCS cStar s = cStar * silu s * (condSelAlphaDeriv s / condSelAlpha s) ∧
    0 < condSelHessCS cStar s

theorem condSel_2d_hess_max_gt_Hcc {s : ℝ} (hs : 0 < s) :
    let cStar := Real.sqrt (condSelOptU s)
    let a := condSelHessCC cStar s
    let b := condSelHessCS cStar s
    let d := condSelHessSS cStar s
    let lmax := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
    a = 2 * silu s ∧
    0 < b ∧
    a < lmax ∧
    (∃ v₁ v₂ : ℝ, v₁ ^ 2 + v₂ ^ 2 = 1 ∧
      a * v₁ ^ 2 + 2 * b * v₁ * v₂ + d * v₂ ^ 2 = lmax) ∧
    (∀ η : ℝ, 2 / lmax < η → η < 2 / a →
      |1 - η * a| < 1 ∧ 1 - η * lmax < -1)

theorem condSel_2d_hess_exceeds_1d_eos_s2 :
    let cStar := Real.sqrt (condSelOptU 2)
    let a := condSelHessCC cStar 2
    let b := condSelHessCS cStar 2
    let d := condSelHessSS cStar 2
    let lmax := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
    |1 - (11 / 20 : ℝ) * a| < 1 ∧ 1 - (11 / 20 : ℝ) * lmax < -1

theorem condSel_coupled_2d_period2_eos_attractor :
    let T := condSelGDStep (3 / 5)
    let pc : ℝ × ℝ := (63356 / 100000, 194455 / 100000)
    let B₀ : Set (ℝ × ℝ) := Metric.closedBall pc (1 / 500)
    ∃ pStar : ℝ × ℝ,
      pStar ∈ B₀ ∧
      T^[2] pStar = pStar ∧
      (∀ q ∈ B₀, T^[2] q = q → q = pStar) ∧
      let p₁ := T pStar
      pStar.1 < 7 / 10 ∧ 4 / 5 < p₁.1 ∧ pStar.2 < p₁.2 ∧
      1 < (3 / 5 : ℝ) * silu pStar.2 ∧ 1 < (3 / 5 : ℝ) * silu p₁.2 ∧
      1 / 100 < condSelLoss pStar.1 pStar.2 ∧ 1 / 100 < condSelLoss p₁.1 p₁.2 ∧
      (∀ p ∈ B₀,
        (∀ k : ℕ, dist (T^[2 * k] p) pStar ≤ (97 / 100 : ℝ) ^ k * dist p pStar) ∧
        Tendsto (fun k => T^[2 * k] p) atTop (nhds pStar) ∧
        Tendsto (fun k => T^[2 * k + 1] p) atTop (nhds p₁))

theorem a56_swiglu_coupled_eos_witness :
    (let cStar := Real.sqrt (condSelOptU 2)
     let a := condSelHessCC cStar 2
     let b := condSelHessCS cStar 2
     let d := condSelHessSS cStar 2
     let lmax := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
     |1 - (11 / 20 : ℝ) * a| < 1 ∧ 1 - (11 / 20 : ℝ) * lmax < -1) ∧
    (let ζ := (1 / 2 : ℝ) * silu 3
     let α := condSelAlpha 3
     let Δ := Real.sqrt ((ζ - 1) * (ζ + 3))
     let c₁ := Real.sqrt (((ζ + 1 + Δ) / 2) / (ζ * α))
     let c₂ := Real.sqrt (((ζ + 1 - Δ) / 2) / (ζ * α))
     1 < ζ ∧
     (c₁ ^ 2 * α) * (c₁ ^ 2 * α - 1) + (c₂ ^ 2 * α) * (c₂ ^ 2 * α - 1) = (ζ - 1) / ζ ^ 2 ∧
     0 < condSelGradS c₁ 3 + condSelGradS c₂ 3) ∧
    (∃ pStar ∈ Metric.closedBall ((63356 / 100000 : ℝ), (194455 / 100000 : ℝ)) (1 / 500),
      (condSelGDStep (3 / 5))^[2] pStar = pStar ∧
      1 < (3 / 5 : ℝ) * silu pStar.2 ∧
      1 / 100 < condSelLoss pStar.1 pStar.2)

```

### `A57` — A57 (`A-4` | `A53 × A54 × A55 × A56`): — Unconditional Coupled 2D `SwiGLU` Ridge-Tube Invariance & Finite-Time Progressive Sharpening — Past `3 / 4 < η * silu s_T` (Discharging `A5
*File*: `TheoryLab/NNSubRiemannian/A57SwiGLUUncondEoSCrossing.lean` (703 lines | 7 theorems, 3 lemmas, 1 defs)

```lean
theorem condSelAlphaDeriv_div_eq {s : ℝ} (hs : 0 < s) :
    condSelAlphaDeriv s / condSelAlpha s =
      1 / s + Real.exp (-s) / (1 + Real.exp (-s)) -
        2 * Real.exp (-2 * s) / (1 + Real.exp (-2 * s))

theorem condSelAlphaDeriv_div_le {s : ℝ} (hs : 0 < s) :
    condSelAlphaDeriv s / condSelAlpha s ≤ 3 / (2 * s)

theorem condSelAlpha_ratio_le {s s' : ℝ} (hs : 1 ≤ s) (hss : s ≤ s') :
    condSelAlpha s' / condSelAlpha s ≤ Real.exp (3 * (s' - s) / (2 * s)) ∧
    (3 * (s' - s) ≤ s → condSelAlpha s' / condSelAlpha s ≤ 1 + 3 * (s' - s) / s)

theorem condSelTube_step {η c s : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hs : 3 ≤ s) (hz_hi : η * silu s ≤ 3 / 4)
    (htube : |c ^ 2 * condSelAlpha s - 1| ≤ condSelTubeRadius s) :
    let p₁ := condSelGDStep η (c, s)
    let q := 1 / (1 + Real.exp (2 * s))
    0 < p₁.1 ∧
    s < p₁.2 ∧
    condSelGradS c s ≤ -q / 8 ∧
    η * q / 8 ≤ p₁.2 - s ∧
    p₁.2 - s ≤ (3 / 4 : ℝ) * η * q ∧
    |p₁.1 ^ 2 * condSelAlpha p₁.2 - 1| ≤ condSelTubeRadius p₁.2

theorem condSelTube_invariant {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hc₀ : 0 < c₀) (hs₀ : 3 ≤ s₀)
    (htube₀ : |c₀ ^ 2 * condSelAlpha s₀ - 1| ≤ condSelTubeRadius s₀) :
    ∀ t : ℕ,
      (∀ j < t, η * silu ((condSelGDStep η)^[j] (c₀, s₀)).2 ≤ 3 / 4) →
      let pt := (condSelGDStep η)^[t] (c₀, s₀)
      0 < pt.1 ∧ s₀ ≤ pt.2 ∧ |pt.1 ^ 2 * condSelAlpha pt.2 - 1| ≤ condSelTubeRadius pt.2

theorem condSel_uncond_crosses_three_quarters_eos {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hc₀ : 0 < c₀) (hs₀ : 3 ≤ s₀)
    (htube₀ : |c₀ ^ 2 * condSelAlpha s₀ - 1| ≤ condSelTubeRadius s₀) :
    let sHi := max s₀ (1 / η)
    let TMax := Nat.ceil ((sHi - s₀) * 8 * (1 + Real.exp (2 * sHi)) / η) + 1
    ∃ T ≤ TMax,
      (3 / 4 : ℝ) < η * silu ((condSelGDStep η)^[T] (c₀, s₀)).2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, s₀)
        0 < pt.1 ∧ s₀ ≤ pt.2 ∧
        |pt.1 ^ 2 * condSelAlpha pt.2 - 1| ≤ condSelTubeRadius pt.2 ∧
        condSelGradS pt.1 pt.2 ≤ -1 / (8 * (1 + Real.exp (2 * pt.2))))

theorem a57_swiglu_uncond_eos_witness :
    let c₀ := Real.sqrt (condSelOptU 3)
    (∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      η * silu 3 < 3 / 4 ∧
      ∃ T : ℕ,
        (3 / 4 : ℝ) < η * silu ((condSelGDStep η)^[T] (c₀, 3)).2 ∧
        (∀ t < T,
          let pt := (condSelGDStep η)^[t] (c₀, 3)
          |pt.1 ^ 2 * condSelAlpha pt.2 - 1| ≤ condSelTubeRadius pt.2 ∧
          condSelGradS pt.1 pt.2 < 0))

```

### `A58` — A58 (`A-4` | `A48 × A49 × A53 × A56 × A57`): — End-to-End Unconditional Coupled 2D `SwiGLU` Phase-0 (`s₀ = 0`) → Ridge-Tube Capture → — `1 - 1 / s_T³ < η * silu s_T` Near-EoS Sharp
*File*: `TheoryLab/NNSubRiemannian/A58SwiGLUPhase0ToEoS.lean` (2924 lines | 7 theorems, 12 lemmas, 2 defs)

```lean
theorem condSel_phase0_reaches_two_thirds {η c₀ : ℝ}
    (hη : 0 < η) (hη_hi : η ≤ 1 / 8) (hc₀ : 0 < c₀) (hc₀_hi : c₀ ≤ 1 / 2) :
    ∃ T : ℕ,
      let pT := (condSelGDStep η)^[T] (c₀, 0)
      2 / 3 ≤ pT.2 ∧ pT.2 ≤ 23 / 30 ∧ c₀ ≤ pT.1 ∧
      pT.1 ^ 2 * condSelAlpha pT.2 ≤ 1 + condSelTubeRadius pT.2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, 0)
        c₀ ≤ pt.1 ∧ 0 ≤ pt.2 ∧ pt.2 < 2 / 3 ∧
        pt.1 ^ 2 * condSelAlpha pt.2 < 1 ∧
        condSelGradS pt.1 pt.2 < 0)

theorem condSel_phase1_enters_s4_tube {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hη_hi : η ≤ 1 / 8) (hc₀ : 0 < c₀) (hs₀ : 2 / 3 ≤ s₀) (hs₀_one : s₀ ≤ 1)
    (hy₀ : c₀ ^ 2 * condSelAlpha s₀ ≤ 1 + condSelTubeRadius s₀) :
    ∃ T : ℕ,
      let pT := (condSelGDStep η)^[T] (c₀, s₀)
      0 < pT.1 ∧ 4 ≤ pT.2 ∧
      1 ≤ pT.1 ^ 2 * condSelAlpha pT.2 ∧
      pT.1 ^ 2 * condSelAlpha pT.2 ≤ 1 + condSelTubeRadius pT.2 ∧
      |pT.1 ^ 2 * condSelAlpha pT.2 - 1| ≤ condSelTubeRadius pT.2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, s₀)
        0 < pt.1 ∧ 2 / 3 ≤ pt.2 ∧ pt.2 < 4 ∧
        pt.1 ^ 2 * condSelAlpha pt.2 ≤ 1 + condSelTubeRadius pt.2 ∧
        condSelGradS pt.1 pt.2 < 0)

theorem condSelRStar_tube_step {η c s : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hs : 4 ≤ s) (hz_hi : η * silu s ≤ 1 - 1 / s ^ 3)
    (htube : |c ^ 2 * condSelAlpha s - 1 - condSelRStar s| ≤ condSelTubeRadius s) :
    let p₁ := condSelGDStep η (c, s)
    let q := 1 / (1 + Real.exp (2 * s))
    0 < p₁.1 ∧
    s < p₁.2 ∧
    condSelGradS c s ≤ -q / 8 ∧
    η * q / 8 ≤ p₁.2 - s ∧
    p₁.2 - s ≤ (3 / 4 : ℝ) * η * q ∧
    |p₁.1 ^ 2 * condSelAlpha p₁.2 - 1 - condSelRStar p₁.2| ≤ condSelTubeRadius p₁.2

theorem condSelRStar_tube_invariant {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hc₀ : 0 < c₀) (hs₀ : 4 ≤ s₀)
    (htube₀ : |c₀ ^ 2 * condSelAlpha s₀ - 1 - condSelRStar s₀| ≤ condSelTubeRadius s₀) :
    ∀ t : ℕ,
      (∀ j < t,
        let pj := (condSelGDStep η)^[j] (c₀, s₀)
        η * silu pj.2 ≤ 1 - 1 / pj.2 ^ 3) →
      let pt := (condSelGDStep η)^[t] (c₀, s₀)
      0 < pt.1 ∧ s₀ ≤ pt.2 ∧
      |pt.1 ^ 2 * condSelAlpha pt.2 - 1 - condSelRStar pt.2| ≤ condSelTubeRadius pt.2

theorem condSel_uncond_crosses_one_sub_inv_cube {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hc₀ : 0 < c₀) (hs₀ : 4 ≤ s₀)
    (htube₀ : |c₀ ^ 2 * condSelAlpha s₀ - 1 - condSelRStar s₀| ≤ condSelTubeRadius s₀) :
    let sHi := max s₀ (50 / (49 * η))
    let TMax := Nat.ceil ((sHi - s₀) * 8 * (1 + Real.exp (2 * sHi)) / η) + 1
    ∃ T ≤ TMax,
      let pT := (condSelGDStep η)^[T] (c₀, s₀)
      1 - 1 / pT.2 ^ 3 < η * silu pT.2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, s₀)
        0 < pt.1 ∧ s₀ ≤ pt.2 ∧
        |pt.1 ^ 2 * condSelAlpha pt.2 - 1 - condSelRStar pt.2| ≤ condSelTubeRadius pt.2 ∧
        condSelGradS pt.1 pt.2 ≤ -1 / (8 * (1 + Real.exp (2 * pt.2))))

theorem condSel_phase0_to_near_eos_main {η c₀ : ℝ}
    (hη : 0 < η) (hη_hi : η ≤ 1 / 8) (hc₀ : 0 < c₀) (hc₀_hi : c₀ ≤ 1 / 2) :
    ∃ T_e T₁ T : ℕ,
      T_e ≤ T₁ ∧ T₁ ≤ T ∧
      let pE := (condSelGDStep η)^[T_e] (c₀, 0)
      let p1 := (condSelGDStep η)^[T₁] (c₀, 0)
      let pT := (condSelGDStep η)^[T] (c₀, 0)
      4 ≤ pE.2 ∧
      |pE.1 ^ 2 * condSelAlpha pE.2 - 1| ≤ condSelTubeRadius pE.2 ∧
      (3 / 4 : ℝ) < η * silu p1.2 ∧
      1 - 1 / pT.2 ^ 3 < η * silu pT.2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, 0)
        0 < pt.1 ∧ condSelGradS pt.1 pt.2 < 0)

theorem a58_swiglu_phase0_to_eos_witness :
    (∀ η : ℝ, 0 < η → η ≤ 1 / 8 →
      ∃ T_e T : ℕ, T_e ≤ T ∧
        4 ≤ ((condSelGDStep η)^[T_e] (1 / 2, 0)).2 ∧
        |((condSelGDStep η)^[T_e] (1 / 2, 0)).1 ^ 2 *
            condSelAlpha ((condSelGDStep η)^[T_e] (1 / 2, 0)).2 - 1| ≤
          condSelTubeRadius ((condSelGDStep η)^[T_e] (1 / 2, 0)).2 ∧
        (63 / 64 : ℝ) < η * silu ((condSelGDStep η)^[T] (1 / 2, 0)).2 ∧
        (∀ t < T, condSelGradS ((condSelGDStep η)^[t] (1 / 2, 0)).1
            ((condSelGDStep η)^[t] (1 / 2, 0)).2 < 0)) ∧
    (∃ T : ℕ,
      (63 / 64 : ℝ) < (1 / 8 : ℝ) * silu ((condSelGDStep (1 / 8))^[T] (1 / 100, 0)).2 ∧
      (∀ t < T, condSelGradS ((condSelGDStep (1 / 8))^[t] (1 / 100, 0)).1
          ((condSelGDStep (1 / 8))^[t] (1 / 100, 0)).2 < 0))

```

### `A59` — A59 (`A-4` | `A48 × A53 × A56 × A58`): — True 2D `SwiGLU` `Θ(1 / s³)` Sub-`1` EoS Ceiling & Strictly Attracting — Both-Sub-`1` Period-2 Limit Cycle (`η = 3/10`)
*File*: `TheoryLab/NNSubRiemannian/A59SwiGLUSub1EoSCycleAndCeiling.lean` (1353 lines | 3 theorems, 4 lemmas, 4 defs)

```lean
theorem condSel_hessian_eos_two_sided_bound {s : ℝ} (hs : 2 ≤ s) :
    let cStar := Real.sqrt (condSelOptU s)
    let a := condSelHessCC cStar s
    let b := condSelHessCS cStar s
    let d := condSelHessSS cStar s
    let lmax := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
    0 < d ∧
    1 - 1 / s ^ 3 < (2 / lmax) * silu s ∧
    (2 / lmax) * silu s < 1 - 1 / (5 * s ^ 3)

theorem condSel_sub1_period2_eos_attractor :
    let T := condSelGDStep (3 / 10)
    let pc : ℝ × ℝ := (524222572 / 1000000000, 3435343679 / 1000000000)
    let Bu : Set (ℝ × ℝ) := Metric.closedBall (toU pc) (1 / 200000)
    let B₀ : Set (ℝ × ℝ) := fromU '' Bu
    ∃ pStar : ℝ × ℝ,
      pStar ∈ B₀ ∧
      T^[2] pStar = pStar ∧
      (∀ q ∈ B₀, T^[2] q = q → q = pStar) ∧
      let p₁ := T pStar
      pStar.1 < 11 / 20 ∧ 11 / 20 < p₁.1 ∧ pStar.2 < p₁.2 ∧
      (3 / 10 : ℝ) * silu pStar.2 < 1 ∧ (3 / 10 : ℝ) * silu p₁.2 < 1 ∧
      1 / 1000 < condSelLoss pStar.1 pStar.2 ∧ 1 / 1000 < condSelLoss p₁.1 p₁.2 ∧
      (∀ p ∈ B₀,
        (∀ k : ℕ, dist (toU (T^[2 * k] p)) (toU pStar) ≤ (99 / 100 : ℝ) ^ k * dist (toU p) (toU pStar)) ∧
        Tendsto (fun k => T^[2 * k] p) atTop (nhds pStar) ∧
        Tendsto (fun k => T^[2 * k + 1] p) atTop (nhds p₁))

theorem a59_swiglu_sub1_vs_super1_dichotomy_witness :
    (let c2 := Real.sqrt (condSelOptU 2)
     let lm2 := (condSelHessCC c2 2 + condSelHessSS c2 2 +
       Real.sqrt ((condSelHessCC c2 2 - condSelHessSS c2 2) ^ 2 + 4 * condSelHessCS c2 2 ^ 2)) / 2
     7 / 8 < (2 / lm2) * silu 2 ∧ (2 / lm2) * silu 2 < 39 / 40) ∧
    (let c4 := Real.sqrt (condSelOptU 4)
     let lm4 := (condSelHessCC c4 4 + condSelHessSS c4 4 +
       Real.sqrt ((condSelHessCC c4 4 - condSelHessSS c4 4) ^ 2 + 4 * condSelHessCS c4 4 ^ 2)) / 2
     63 / 64 < (2 / lm4) * silu 4 ∧ (2 / lm4) * silu 4 < 319 / 320) ∧
    (∃ pStar : ℝ × ℝ,
      (condSelGDStep (3 / 10))^[2] pStar = pStar ∧
      (3 / 10 : ℝ) * silu pStar.2 < 1 ∧
      (3 / 10 : ℝ) * silu (condSelGDStep (3 / 10) pStar).2 < 1 ∧
      1 / 1000 < condSelLoss pStar.1 pStar.2) ∧
    (∃ qStar : ℝ × ℝ,
      (condSelGDStep (3 / 5))^[2] qStar = qStar ∧
      1 < (3 / 5 : ℝ) * silu qStar.2 ∧
      1 < (3 / 5 : ℝ) * silu (condSelGDStep (3 / 5) qStar).2 ∧
      1 / 100 < condSelLoss qStar.1 qStar.2)

```

### `A60` — A60 (`A-5` | General `E`-Expert Upgrade of `A50`): — Optimal-Transport Dual Potential for Arbitrary Top-1 MoE Load Balancing, — Global All-`E` DeepSeek-V3 Proportional Bias-Balance
*File*: `TheoryLab/NNSubRiemannian/A60MultiExpertBiasBalMoE.lean` (1132 lines | 12 theorems, 7 lemmas, 14 defs)

```lean
theorem otPotential_subgradient {N E : ℕ} [NeZero E]
    {s : Fin N → Fin E → ℝ} {b b' : Fin E → ℝ} {r : Fin N → Fin E}
    (hr : IsTop1Route s b r) :
    otPotential s b + ∑ e : Fin E, loadErr r e * (b' e - b e) ≤ otPotential s b'

theorem propBiasStep_sum_conserved {N E : ℕ} (hN : 0 < N) (hE : 0 < E)
    (γ : ℝ) (r : Fin N → Fin E) (b : Fin E → ℝ) :
    ∑ e : Fin E, propBiasStep γ r b e = ∑ e : Fin E, b e

theorem signBiasStep_collapse_drift {N E : ℕ} (hN : 0 < N) (hE : 2 ≤ E)
    (γ : ℝ) (e0 : Fin E) (b : Fin E → ℝ) :
    ∑ e : Fin E, signBiasStep γ (fun _ : Fin N => e0) b e =
      ∑ e : Fin E, b e + γ * ((E : ℝ) - 2)

theorem otPotential_prop_subgrad_rate {N E : ℕ} [NeZero E]
    (hN : 0 < N) {γ : ℝ} (hγ : 0 < γ)
    (s : Fin N → Fin E → ℝ) (b : ℕ → Fin E → ℝ) (r : ℕ → Fin N → Fin E)
    (hr : ∀ t, IsTop1Route s (b t) (r t))
    (hstep : ∀ t, b (t + 1) = propBiasStep γ (r t) (b t))
    (bStar : Fin E → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (otPotential s (b t) - otPotential s bStar) ≤
      (vNormSq (fun e => b 0 e - bStar e) + (T : ℝ) * γ ^ 2 * (1 - 1 / (E : ℝ))) / (2 * γ)

theorem cluster_loadErr_inner_ge {E : ℕ} (hE : 0 < E) {β : ℝ}
    {b : Fin E → ℝ} {r : Fin E → Fin E} (hr : IsTop1Route (clusterAff β) b r) :
    β * misFrac r ≤ ∑ e : Fin E, loadErr r e * b e

theorem cluster_balanced_iff_specialized {E : ℕ} (hE : 0 < E) {β : ℝ} (hβ : 0 < β)
    {b : Fin E → ℝ} {r : Fin E → Fin E} (hr : IsTop1Route (clusterAff β) b r) :
    (∀ e : Fin E, loadErr r e = 0) ↔ (∀ c : Fin E, r c = c)

theorem cluster_loadErr_normSq_le_misFrac {E : ℕ} (hE : 0 < E) (r : Fin E → Fin E) :
    vNormSq (loadErr r) ≤ misFrac r

theorem cluster_prop_moe_global_conv {E : ℕ} (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ0 : 0 < γ) (hγ_hi : γ < 2 * β)
    (hη0 : 0 < η) (hη_hi : η < 2 * (E : ℝ))
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (b₀ w₀ : Fin E → ℝ) :
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    let c₀ : ℝ := (1 / (E : ℝ)) * ∑ e : Fin E, b₀ e
    let Tmax : ℕ := Nat.floor ((E : ℝ) * vNormSq (fun e => b₀ e - c₀) / (γ * (2 * β - γ)))
    ∃ Tesc : ℕ, Tesc ≤ Tmax ∧
      (∀ t ≥ Tesc,
        (step^[t] (b₀, w₀)).1 = (step^[Tesc] (b₀, w₀)).1 ∧
        (∀ e : Fin E, loadErr (route (step^[t] (b₀, w₀)).1) e = 0) ∧
        (∀ c : Fin E, route (step^[t] (b₀, w₀)).1 c = c) ∧
        clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2 =
          (1 - η / (E : ℝ)) ^ (2 * (t - Tesc)) *
            clusterTaskLoss (route (step^[Tesc] (b₀, w₀)).1) (step^[Tesc] (b₀, w₀)).2) ∧
      Tendsto (fun t => clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2)
        atTop (𝓝 0) ∧
      (∀ e : Fin E, Tendsto (fun t => (step^[t] (b₀, w₀)).2 e) atTop (𝓝 (altTarget e)))

theorem cluster_single_expert_loss_floor {E : ℕ} (hE : 2 ≤ E)
    (eStar : Fin E) (w : Fin E → ℝ) :
    (4 / 9 : ℝ) ≤ clusterTaskLoss (fun _ => eStar) w ∧
    (Even E → (1 / 2 : ℝ) ≤ clusterTaskLoss (fun _ => eStar) w)

theorem cluster_prop_moe_cyclic_collapse {E : ℕ} (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ : (E : ℝ) * β < γ)
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (w₀ : Fin E → ℝ) :
    let b₀ : Fin E → ℝ := fun e => (γ / (E : ℝ)) * ((E : ℝ) - 1 - (e.val : ℝ))
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    (∀ t : ℕ,
      let et : Fin E := ⟨t % E, Nat.mod_lt t (by omega)⟩
      (∀ e : Fin E, (step^[t] (b₀, w₀)).1 e = b₀ ⟨(e.val + E - t % E) % E, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ c : Fin E, route (step^[t] (b₀, w₀)).1 c = et) ∧
      (4 / 9 : ℝ) ≤ clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2 ∧
      (Even E → (1 / 2 : ℝ) ≤ clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2)) ∧
    (step^[E] (b₀, w₀)).1 = b₀

theorem deepseek_sign_e3_two_cycle_counterexample (η : ℝ) (w₀ : Fin 3 → ℝ) :
    let bA : Fin 3 → ℝ := ![0, 3 / 2, 3 / 2]
    let bB : Fin 3 → ℝ := ![3 / 2, 0, 3 / 2]
    let r := clusterCanonRoute (E := 3) 1
    let step : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (3 / 2) (r b) b, clusterExpertStep η (r b) w)
    ∀ k : ℕ,
      (step^[2 * k] (bA, w₀)).1 = bA ∧
      (step^[2 * k + 1] (bA, w₀)).1 = bB ∧
      (1 / 3 : ℝ) ≤ clusterTaskLoss (r (step^[2 * k] (bA, w₀)).1) (step^[2 * k] (bA, w₀)).2 ∧
      (1 / 3 : ℝ) ≤ clusterTaskLoss (r (step^[2 * k + 1] (bA, w₀)).1) (step^[2 * k + 1] (bA, w₀)).2

theorem a60_multi_expert_bias_bal_witness :
    let r3 := clusterCanonRoute (E := 3) 1
    let r4 := clusterCanonRoute (E := 4) 1
    let bA : Fin 3 → ℝ := ![0, 3 / 2, 3 / 2]
    let stepProp3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep (3 / 2) (r3 b) b, clusterExpertStep (3 / 2) (r3 b) w)
    let stepSign3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (3 / 2) (r3 b) b, clusterExpertStep (3 / 2) (r3 b) w)
    let stepCol3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep 4 (r3 b) b, clusterExpertStep 1 (r3 b) w)
    let stepCol4 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
      fun ⟨b, w⟩ => (propBiasStep 5 (r4 b) b, clusterExpertStep 1 (r4 b) w)
    Tendsto (fun t => clusterTaskLoss (r3 (stepProp3^[t] (bA, 0)).1) (stepProp3^[t] (bA, 0)).2)
      atTop (𝓝 0) ∧
    (∀ k : ℕ, (1 / 3 : ℝ) ≤ clusterTaskLoss (r3 (stepSign3^[2 * k] (bA, 0)).1)
      (stepSign3^[2 * k] (bA, 0)).2) ∧
    (∀ t : ℕ, (4 / 9 : ℝ) ≤ clusterTaskLoss
      (r3 (stepCol3^[t] (fun e : Fin 3 => (4 / 3 : ℝ) * (2 - (e.val : ℝ)), 0)).1)
      (stepCol3^[t] (fun e : Fin 3 => (4 / 3 : ℝ) * (2 - (e.val : ℝ)), 0)).2) ∧
    (∀ t : ℕ, (1 / 2 : ℝ) ≤ clusterTaskLoss
      (r4 (stepCol4^[t] (fun e : Fin 4 => (5 / 4 : ℝ) * (3 - (e.val : ℝ)), 0)).1)
      (stepCol4^[t] (fun e : Fin 4 => (5 / 4 : ℝ) * (3 - (e.val : ℝ)), 0)).2) ∧
    (∀ (γ : ℝ) (b : Fin 4 → ℝ),
      ∑ e : Fin 4, signBiasStep γ (fun _ : Fin 4 => (0 : Fin 4)) b e =
        ∑ e : Fin 4, b e + 2 * γ)

```

### `A61` — A61 (`A-5` | General Top-`k` & Sign-Update Upgrade of `A60`): — Sharp `0 < γ < β` Global Convergence of Sign-Update Top-1 MoE, — General Top-`k` (`1 ≤ k < E`) Optimal-Transport Dua
*File*: `TheoryLab/NNSubRiemannian/A61TopKOTAndSignMoEPhaseTransition.lean` (1706 lines | 12 theorems, 10 lemmas, 10 defs)

```lean
theorem cluster_sign_moe_global_conv {E : ℕ} [NeZero E] (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ0 : 0 < γ) (hγ_lt : γ < β)
    (hη0 : 0 < η) (hη_hi : η < 2 * (E : ℝ))
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (b₀ w₀ : Fin E → ℝ) :
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    let Tmax : ℕ := E * E * (Nat.floor ((maxVec b₀ - minVec b₀) / γ) + 1)
    ∃ Tesc : ℕ, Tesc ≤ Tmax ∧
      (∀ t : ℕ, ∀ e : Fin E, minVec b₀ ≤ (step^[t] (b₀, w₀)).1 e ∧
        (step^[t] (b₀, w₀)).1 e ≤ maxVec b₀) ∧
      (∀ t ≥ Tesc,
        (step^[t] (b₀, w₀)).1 = (step^[Tesc] (b₀, w₀)).1 ∧
        (∀ e : Fin E, loadErr (route (step^[t] (b₀, w₀)).1) e = 0) ∧
        (∀ c : Fin E, route (step^[t] (b₀, w₀)).1 c = c) ∧
        clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2 =
          (1 - η / (E : ℝ)) ^ (2 * (t - Tesc)) *
            clusterTaskLoss (route (step^[Tesc] (b₀, w₀)).1) (step^[Tesc] (b₀, w₀)).2) ∧
      Tendsto (fun t => clusterTaskLoss (route (step^[t] (b₀, w₀)).1) (step^[t] (b₀, w₀)).2)
        atTop (𝓝 0) ∧
      (∀ e : Fin E, Tendsto (fun t => (step^[t] (b₀, w₀)).2 e) atTop (𝓝 (altTarget e)))

theorem cluster_sign_moe_two_cycle_all_E {E : ℕ} (hE : 2 ≤ E)
    {β γ η : ℝ} (hβ : 0 < β) (hγ : β < γ)
    (route : (Fin E → ℝ) → Fin E → Fin E)
    (hroute : ∀ b, IsTop1Route (clusterAff β) b (route b))
    (w₀ : Fin E → ℝ) :
    let bA : Fin E → ℝ := fun e => if e.val = 0 then 0 else if e.val = 1 then γ else γ - β / 2
    let bB : Fin E → ℝ := fun e => if e.val = 1 then 0 else if e.val = 0 then γ else γ - β / 2
    let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep γ (route b) b, clusterExpertStep η (route b) w)
    ∀ k : ℕ,
      (step^[2 * k] (bA, w₀)).1 = bA ∧
      (step^[2 * k + 1] (bA, w₀)).1 = bB ∧
      (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k] (bA, w₀)).1) (step^[2 * k] (bA, w₀)).2 ∧
      (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k + 1] (bA, w₀)).1) (step^[2 * k + 1] (bA, w₀)).2

theorem cluster_sign_moe_boundary_tie_two_cycle {E : ℕ} [NeZero E] (hE : 2 ≤ E)
    {β η : ℝ} (hβ : 0 < β) (w₀ : Fin E → ℝ) :
    let bA : Fin E → ℝ := fun e => if e.val = 0 then 0 else if e.val = 1 then β else β / 2
    let bB : Fin E → ℝ := fun e => if e.val = 1 then 0 else if e.val = 0 then β else β / 2
    ∃ route : (Fin E → ℝ) → Fin E → Fin E,
      (∀ b, IsTop1Route (clusterAff β) b (route b)) ∧
      let step : (Fin E → ℝ) × (Fin E → ℝ) → (Fin E → ℝ) × (Fin E → ℝ) :=
        fun ⟨b, w⟩ => (signBiasStep β (route b) b, clusterExpertStep η (route b) w)
      ∀ k : ℕ,
        (step^[2 * k] (bA, w₀)).1 = bA ∧
        (step^[2 * k + 1] (bA, w₀)).1 = bB ∧
        (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k] (bA, w₀)).1) (step^[2 * k] (bA, w₀)).2 ∧
        (1 / (E : ℝ)) ≤ clusterTaskLoss (route (step^[2 * k + 1] (bA, w₀)).1) (step^[2 * k + 1] (bA, w₀)).2

theorem topKLoadErr_normSq_le {N E k : ℕ} (hN : 0 < N) (hE : 0 < E)
    {r : Fin N → Finset (Fin E)} (hcard : ∀ i : Fin N, (r i).card = k) :
    vNormSq (topKLoadErr k r) ≤ (k : ℝ) * (1 - (k : ℝ) / (E : ℝ))

theorem topKPotential_subgradient {N E k : ℕ} (hk : k ≤ E)
    {s : Fin N → Fin E → ℝ} {b b' : Fin E → ℝ} {r : Fin N → Finset (Fin E)}
    (hr : IsTopKRoute k s b r) :
    topKPotential k hk s b + ∑ e : Fin E, topKLoadErr k r e * (b' e - b e) ≤
      topKPotential k hk s b'

theorem topKPotential_prop_subgrad_rate {N E k : ℕ} (hN : 0 < N) (hE : 0 < E) (hk : k ≤ E)
    {γ : ℝ} (hγ : 0 < γ)
    (s : Fin N → Fin E → ℝ) (b : ℕ → Fin E → ℝ) (r : ℕ → Fin N → Finset (Fin E))
    (hr : ∀ t, IsTopKRoute k s (b t) (r t))
    (hstep : ∀ t, b (t + 1) = topKPropBiasStep k γ (r t) (b t))
    (bStar : Fin E → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (topKPotential k hk s (b t) - topKPotential k hk s bStar) ≤
      (vNormSq (fun e => b 0 e - bStar e) +
        (T : ℝ) * γ ^ 2 * ((k : ℝ) * (1 - (k : ℝ) / (E : ℝ)))) / (2 * γ)

theorem topK_complement_duality {N E k : ℕ} (hN : 0 < N) (hE : 0 < E) (hk : k ≤ E)
    (s : Fin N → Fin E → ℝ) (b : Fin E → ℝ) (r : Fin N → Finset (Fin E)) :
    (IsTopKRoute k s b r ↔
      IsTopKRoute (E - k) (fun i e => -s i e) (fun e => -b e) (fun i => (r i)ᶜ)) ∧
    (∀ e : Fin E, topKLoadErr (E - k) (fun i => (r i)ᶜ) e = -topKLoadErr k r e) ∧
    (topKPotential (E - k) (Nat.sub_le E k) (fun i e => -s i e) (fun e => -b e) =
      topKPotential k hk s b - (1 / (N : ℝ)) * ∑ i : Fin N, ∑ e : Fin E, s i e)

theorem cluster_topk_k1_unique_balanced {E : ℕ} {β : ℝ}
    {b : Fin E → ℝ} (hspan : ∀ e₁ e₂ : Fin E, b e₁ - b e₂ < β)
    {r : Fin E → Finset (Fin E)} (hr : IsTopKRoute 1 (clusterAff β) b r) :
    (∀ c : Fin E, r c = {c}) ∧ (∀ e : Fin E, topKLoadErr 1 r e = 0)

theorem cluster_topk_injective_imbalance_exact {E k : ℕ}
    (hk2 : 2 ≤ k) (hkE : k < E) {β : ℝ}
    {b : Fin E → ℝ} (hinj : Function.Injective b)
    (hspan : ∀ e₁ e₂ : Fin E, b e₁ - b e₂ < β)
    {r : Fin E → Finset (Fin E)} (hr : IsTopKRoute k (clusterAff β) b r) :
    vNormSq (topKLoadErr k r) =
      (((k - 1 : ℕ) : ℝ) * ((E - k : ℕ) : ℝ) * ((E - 1 : ℕ) : ℝ)) / (E : ℝ) ^ 2 ∧
    0 < vNormSq (topKLoadErr k r)

theorem cluster_topk_injective_no_fixed_point {E k : ℕ}
    (hk2 : 2 ≤ k) (hkE : k < E) {β γ : ℝ} (hγ : γ ≠ 0)
    {b : Fin E → ℝ} (hinj : Function.Injective b)
    (hspan : ∀ e₁ e₂ : Fin E, b e₁ - b e₂ < β)
    {r : Fin E → Finset (Fin E)} (hr : IsTopKRoute k (clusterAff β) b r) :
    topKPropBiasStep k γ r b ≠ b ∧ topKSignBiasStep k γ r b ≠ b

theorem cluster_topk_equal_bias_cyclic_balanced {E k : ℕ} (hE : 0 < E) (hk1 : 1 ≤ k) (hkE : k ≤ E)
    {β : ℝ} (hβ : 0 ≤ β) (c₀ : ℝ) :
    let r : Fin E → Finset (Fin E) := fun c =>
      (Finset.range k).image fun j : ℕ => ⟨(c.val + j) % E, Nat.mod_lt _ hE⟩
    IsTopKRoute k (clusterAff β) (fun _ => c₀) r ∧
    (∀ e : Fin E, topKLoadErr k r e = 0)

theorem a61_topk_ot_and_sign_phase_transition_witness :
    let r3 := clusterCanonRoute (E := 3) 1
    let r4 := clusterCanonRoute (E := 4) 1
    let bA3 : Fin 3 → ℝ := ![0, 3 / 2, 3 / 2]
    let stepConv3 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (1 / 2) (r3 b) b, clusterExpertStep (3 / 2) (r3 b) w)
    let bA4 : Fin 4 → ℝ := fun e => if e.val = 0 then 0 else if e.val = 1 then 5 / 4 else 3 / 4
    let stepCyc4 : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
      fun ⟨b, w⟩ => (signBiasStep (5 / 4) (r4 b) b, clusterExpertStep 1 (r4 b) w)
    Tendsto (fun t => clusterTaskLoss (r3 (stepConv3^[t] (bA3, 0)).1) (stepConv3^[t] (bA3, 0)).2)
      atTop (𝓝 0) ∧
    (∃ route : (Fin 3 → ℝ) → Fin 3 → Fin 3,
      (∀ b, IsTop1Route (clusterAff 1) b (route b)) ∧
      let stepB : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
        fun ⟨b, w⟩ => (signBiasStep 1 (route b) b, clusterExpertStep 1 (route b) w)
      ∀ k : ℕ, (1 / 3 : ℝ) ≤ clusterTaskLoss
        (route (stepB^[2 * k] (fun e => if e.val = 0 then 0 else if e.val = 1 then 1 else 1 / 2, 0)).1)
        (stepB^[2 * k] (fun e => if e.val = 0 then 0 else if e.val = 1 then 1 else 1 / 2, 0)).2) ∧
    (∀ k : ℕ, (1 / 4 : ℝ) ≤ clusterTaskLoss (r4 (stepCyc4^[2 * k] (bA4, 0)).1)
      (stepCyc4^[2 * k] (bA4, 0)).2) ∧
    (∀ r : Fin 4 → Finset (Fin 4),
      IsTopKRoute 2 (clusterAff 1) ![3 / 10, 2 / 10, 1 / 10, 0] r →
      vNormSq (topKLoadErr 2 r) = 3 / 8) ∧
    (∃ rEq : Fin 4 → Finset (Fin 4),
      IsTopKRoute 2 (clusterAff 1) (fun _ => (0 : ℝ)) rEq ∧
      ∀ e : Fin 4, topKLoadErr 2 rEq e = 0)

```

### `A62` — A62 (`A-5` | Jointly Trained `E² + E`-Parameter Softmax-Gated MoE): — Exact Backprop, `E`-Column Gauge Conservation, All-`E = 2 K` Hyperbolic Conservation — `r² - E sinh²(δ/2) = co
*File*: `TheoryLab/NNSubRiemannian/A62JointSoftmaxGateMoE.lean` (1387 lines | 11 theorems, 6 lemmas, 10 defs)

```lean
theorem hasDerivAt_softMoELoss_w {E : ℕ} (hE : 0 < E)
    (Wg : Matrix (Fin E) (Fin E) ℝ) (w y : Fin E → ℝ) (e₀ : Fin E) :
    HasDerivAt (fun t : ℝ => softMoELoss Wg (Function.update w e₀ (w e₀ + t)) y)
      (softMoEGradW Wg w y e₀) 0

theorem hasDerivAt_softMoELoss_Wg {E : ℕ} (hE : 0 < E)
    (Wg : Matrix (Fin E) (Fin E) ℝ) (w y : Fin E → ℝ) (e₀ c₀ : Fin E) :
    HasDerivAt
      (fun t : ℝ => softMoELoss (Matrix.of fun e c => Wg e c + if e = e₀ ∧ c = c₀ then t else 0) w y)
      (softMoEGradWg Wg w y e₀ c₀) 0

theorem softMoEGradWg_col_sum_zero {E : ℕ} (hE : 0 < E)
    (Wg : Matrix (Fin E) (Fin E) ℝ) (w y : Fin E → ℝ) (c : Fin E) :
    ∑ e : Fin E, softMoEGradWg Wg w y e c = 0

theorem softMoEGDStep_col_sum_const {E : ℕ} (hE : 0 < E) (η : ℝ) (y : Fin E → ℝ)
    (st₀ : Matrix (Fin E) (Fin E) ℝ × (Fin E → ℝ)) (t : ℕ) (c : Fin E) :
    ∑ e : Fin E, ((softMoEGDStep η y)^[t] st₀).1 e c = ∑ e : Fin E, st₀.1 e c

theorem softMoEGDStep_dead_gate_saddle {E : ℕ} (_hE : 0 < E) (η : ℝ) {y : Fin E → ℝ}
    (hy0 : ∑ c : Fin E, y c = 0) :
    ∀ t : ℕ,
      (softMoEGDStep η y)^[t] (0, 0) = (0, 0) ∧
      softMoELoss (0 : Matrix (Fin E) (Fin E) ℝ) 0 y = (1 / (2 * (E : ℝ))) * ∑ c : Fin E, y c ^ 2

theorem symMoE_exact_reduction {K : ℕ} (hK : 0 < K) {s : Fin (2 * K) → ℝ} (hs : IsBalSign s)
    (a b r : ℝ) :
    let δ := a - b
    let m := Real.tanh (δ / 2)
    (∀ c e, softGate (symWg a b s) c e =
      if s e = s c then (1 + m) / (2 * (K : ℝ)) else (1 - m) / (2 * (K : ℝ))) ∧
    (∀ c, softMoEOut (symWg a b s) (symW r s) c = s c * r * m) ∧
    softMoELoss (symWg a b s) (symW r s) s = (1 / 2 : ℝ) * (r * m - 1) ^ 2

theorem symMoE_gd_step_exact {K : ℕ} (hK : 0 < K) {s : Fin (2 * K) → ℝ} (hs : IsBalSign s)
    (η a b r : ℝ) :
    let m := Real.tanh ((a - b) / 2)
    let da := η / (4 * (K : ℝ) ^ 2) * r * (1 - r * m) * (1 - m ^ 2)
    let dr := η / (2 * (K : ℝ)) * (1 - r * m) * m
    softMoEGDStep η s (symWg a b s, symW r s) =
      (symWg (a + da) (b - da) s, symW (r + dr) s)

theorem symMoE_hyperbolic_conservation_Icc {K : ℕ} (hK : 0 < K)
    {r δ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hr : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt r (1 / (2 * (K : ℝ)) * (1 - r t * Real.tanh (δ t / 2)) * Real.tanh (δ t / 2)) t)
    (hδ : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt δ (1 / (2 * (K : ℝ) ^ 2) * r t * (1 - r t * Real.tanh (δ t / 2)) *
        (1 - Real.tanh (δ t / 2) ^ 2)) t) :
    ∀ t ∈ Set.Icc 0 T,
      r t ^ 2 - 2 * (K : ℝ) * Real.sinh (δ t / 2) ^ 2 =
        r 0 ^ 2 - 2 * (K : ℝ) * Real.sinh (δ 0 / 2) ^ 2

theorem symMoE_zero_loss_confidence_scaling {K : ℕ} (hK : 0 < K) {r₀ r δ : ℝ}
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hcons : r ^ 2 - 2 * (K : ℝ) * Real.sinh (δ / 2) ^ 2 = r₀ ^ 2)
    (hzero : r * Real.tanh (δ / 2) = 1) :
    let m := Real.tanh (δ / 2)
    1 / (2 * Real.sqrt (2 * (K : ℝ))) ≤ m ^ 2 ∧
    m ^ 2 ≤ 1 / Real.sqrt (2 * (K : ℝ)) ∧
    Real.sqrt (2 * (K : ℝ)) ≤ r ^ 2 ∧
    r ^ 2 ≤ 2 * Real.sqrt (2 * (K : ℝ))

theorem symMoE_uncond_gd_global_linear_conv {K : ℕ} (hK : 0 < K) {s : Fin (2 * K) → ℝ}
    (hs : IsBalSign s) {η r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hη : 0 < η) (hηle : η ≤ min (r₀ * (K : ℝ) / 32) ((K : ℝ) / 32)) :
    let st := symMoETraj K η r₀ 0
    let ρ := 1 - (1 / 120 : ℝ) * (η / (K : ℝ) ^ 2) * r₀ ^ 2
    0 < (st 1).2 ∧ 0 < Real.tanh ((st 1).2 / 2) ∧ 0 < ρ ∧ ρ < 1 ∧
    (∀ t : ℕ,
      (softMoEGDStep η s)^[t] (symWg 0 0 s, symW r₀ s) =
        (symWg ((st t).2 / 2) (-((st t).2 / 2)) s, symW (st t).1 s) ∧
      r₀ ≤ (st t).1 ∧ 0 ≤ (st t).2 ∧
      (st t).1 * Real.tanh ((st t).2 / 2) < 1 ∧
      Real.tanh ((st t).2 / 2) ≤ 9 / 10) ∧
    (∀ t : ℕ, 1 ≤ t →
      softMoELoss (symWg ((st t).2 / 2) (-((st t).2 / 2)) s) (symW (st t).1 s) s ≤
        ρ ^ (t - 1) * softMoELoss (symWg ((st 1).2 / 2) (-((st 1).2 / 2)) s) (symW (st 1).1 s) s) ∧
    Tendsto (fun t : ℕ =>
      softMoELoss ((softMoEGDStep η s)^[t] (symWg 0 0 s, symW r₀ s)).1
        ((softMoEGDStep η s)^[t] (symWg 0 0 s, symW r₀ s)).2 s) atTop (𝓝 0)

theorem a62_joint_softmax_moe_witness :
    let s1 : Fin (2 * 1) → ℝ := ![1, -1]
    let s2 : Fin (2 * 2) → ℝ := ![1, 1, -1, -1]
    (∀ t : ℕ, (softMoEGDStep (1 / 32) s1)^[t] (0, 0) = (0, 0) ∧
      softMoELoss (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 s1 = 1 / 2) ∧
    (∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
      r ^ 2 - 2 * (1 : ℝ) * Real.sinh (δ / 2) ^ 2 = 1 ∧
      r * Real.tanh (δ / 2) = 1 ∧
      1 / (2 * Real.sqrt 2) ≤ Real.tanh (δ / 2) ^ 2 ∧
      Real.tanh (δ / 2) ^ 2 ≤ 1 / Real.sqrt 2) ∧
    Tendsto (fun t : ℕ =>
      softMoELoss ((softMoEGDStep (1 / 32) s2)^[t] (symWg 0 0 s2, symW 1 s2)).1
        ((softMoEGDStep (1 / 32) s2)^[t] (symWg 0 0 s2, symW 1 s2)).2 s2) atTop (𝓝 0)

```
