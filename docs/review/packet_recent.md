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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `0d4ec31`, committed `2026-12-29 10:28:31 +0000`)
- **Generated**: `2026-12-29 10:33 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 256 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `256` Lean files (`224,976` lines), **`1584`** public `theorem` declarations, **`875`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=35 (Architecture) | `O`=37 (Optimizers) | `D`=34 (Dynamics & Generalization) | `M`=28 (Macro Effective Theory) | Base=91

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O37` — O37 (P0 Flagship #2, Stage 1): Anisotropic Label-Noise Fiber Drift & Holonomy Activation
*File*: `TheoryLab/NNSubRiemannian/O37AnisotropicFiberDrift.lean` (813 lines | 7 theorems, 4 lemmas, 6 defs)

**Definitions**: `basisVec`, `ntkMatrix`, `anisoDrift`, `symmDrift`, `skewDrift`, `gatedWitnessPhi`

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

```

### `A35` — A35 (P0 Flagship #1, Stage 1): Training-Order Variance from Vertical Holonomy
*File*: `TheoryLab/NNSubRiemannian/A35HolonomyOrderVariance.lean` (1299 lines | 7 theorems, 10 lemmas, 5 defs)

**Definitions**: `lossGradField`, `holonomyCoeff`, `permFields`, `tanhWitnessPhi`, `tanhWitnessPoint`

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

```

### `A01` — A01 (Pillar 4.1): Softmax Information Geometry & Attention Coupling
*File*: `TheoryLab/NNSubRiemannian/A01SoftmaxGeometry.lean` (951 lines | 15 theorems, 9 lemmas, 10 defs)

**Definitions**: `onesVec_a01`, `softmaxEucl`, `pMean`, `pCov`, `pCum3`, `softmaxJac`, `logSumExp`, `negEntropy`, `shannonEntropy`, `fisherRaoOp`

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

**Definitions**: `splitModeVec`, `twinPerturb`, `neuronBalance`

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

**Definitions**: `resWeights`, `resRealize`, `resDRealize`, `resHorizStep`, `resNTK2`, `nonlinearResState`, `resImbalance`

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

**Definitions**: `crossEntropy`, `klDiv_a04`, `effSharpness`, `labelSmoothTarget`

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
