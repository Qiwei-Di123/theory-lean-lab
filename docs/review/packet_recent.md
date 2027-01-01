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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `4c3601f`, committed `2027-01-01 12:07:42 +0000`)
- **Generated**: `2027-01-01 12:13 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 339 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `339` Lean files (`359,232` lines), **`2462`** public `theorem` declarations, **`1825`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=52 (Architecture) | `O`=60 (Optimizers) | `D`=53 (Dynamics & Generalization) | `M`=48 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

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

### `O56` — O56 (`O-4` | `O49 × O50`): — Optimal Importance Sampling & Non-Convex `μ`-PL `SVRG` Global Linear Convergence — (Exact Finite-Sum Variance Minimization, Zero Noise Floor & `O(n + n
*File*: `TheoryLab/NNSubRiemannian/O56ImportanceSamplingSVRG.lean` (1136 lines | 13 theorems, 21 lemmas, 16 defs)

**Definitions**: `IsProbVec`, `wExpect`, `wExpectVec`, `unifProb`, `optProb`, `leffSq`, `leff`, `IsGradLip`, `svrgGrad`, `svrgStep`, `svrgInnerExp`, `svrgInnerSumExp`, `svrgMultiEpochSumExp`, `svrgMultiEpochEndExp`, `svrgRestartExp`, `svrgLyapC`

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

### `D51` — D51 (`D-4` | `D47 × D48 × D49`): — Finite-Sample Bartlett–Long–Lugosi–Tsigler (2020) `λ = 0` Benign Overfitting — on Genuine Product Gaussian Laws
*File*: `TheoryLab/NNSubRiemannian/D51FiniteSampleBenignOverfitting.lean` (2079 lines | 11 theorems, 0 lemmas, 0 defs)

```lean
theorem lintegral_exp_weighted_chiSq {q : ℕ} (w : Fin q → ℝ) {t : ℝ}
    (ht : ∀ j : Fin q, t * w j < 1 / 2) :
    ∫⁻ z : Fin q → ℝ, ENNReal.ofReal (Real.exp (t * ∑ j : Fin q, w j * z j ^ 2)) ∂stdGaussMeasure q =
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * t * w j)))

theorem stdGaussMeasure_weighted_chiSq_upper_tail {q : ℕ} (w : Fin q → ℝ) {L x : ℝ}
    (hL : 0 ≤ L) (hw0 : ∀ j, 0 ≤ w j) (hwL : ∀ j, w j ≤ L) (hx : 0 ≤ x) :
    let S := ∑ j : Fin q, w j
    let Q := ∑ j : Fin q, w j ^ 2
    stdGaussMeasure q {z : Fin q → ℝ |
      2 * Real.sqrt (Q * x) + 2 * L * x < (∑ j : Fin q, w j * z j ^ 2) - S} ≤
      ENNReal.ofReal (Real.exp (-x))

theorem stdGaussMeasure_weighted_chiSq_lower_tail {q : ℕ} (w : Fin q → ℝ) {x : ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hx : 0 ≤ x) :
    let S := ∑ j : Fin q, w j
    let Q := ∑ j : Fin q, w j ^ 2
    stdGaussMeasure q {z : Fin q → ℝ |
      (∑ j : Fin q, w j * z j ^ 2) - S < -2 * Real.sqrt (Q * x)} ≤
      ENNReal.ofReal (Real.exp (-x))

theorem psd_quadForm_upper_tail {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_symm : B.IsSymm) (hB_psd : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (B.mulVec v))
    {s : ℝ} (hs : 0 ≤ s) :
    stdGaussMeasure n {ε : Fin n → ℝ |
      (1 + 2 * Real.sqrt s + 2 * s) * Matrix.trace B < dotProduct ε (B.mulVec ε)} ≤
      ENNReal.ofReal (Real.exp (-s))

theorem weighted_wishart_row_gram_conc {n q : ℕ} (hn : 1 ≤ n)
    (s₂ : Fin q → ℝ) {L₂ s : ℝ} (hL₂ : 0 ≤ L₂) (hs0 : ∀ j, 0 ≤ s₂ j) (hsL : ∀ j, s₂ j ≤ L₂)
    (hs : 0 ≤ s) :
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let x := (n : ℝ) * Real.log 9 + s
    let ε := 2 * (2 * Real.sqrt (Q_k * x) + 2 * L₂ * x)
    stdGaussMeasure (n * q) {z : Fin (n * q) → ℝ |
      let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
      ¬ OpNormLe (X₂ * X₂ᵀ - S_k • (1 : Matrix (Fin n) (Fin n) ℝ)) ε} ≤
      ENNReal.ofReal (2 * Real.exp (-s))

theorem weighted_wishart_row_gram_sandwich {n q : ℕ} (hn : 1 ≤ n)
    (s₂ : Fin q → ℝ) {L₂ s : ℝ} (hL₂ : 0 ≤ L₂) (hs0 : ∀ j, 0 ≤ s₂ j) (hsL : ∀ j, s₂ j ≤ L₂)
    (hs : 0 ≤ s) (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s) ≤ ∑ j : Fin q, s₂ j) :
    let S_k := ∑ j : Fin q, s₂ j
    stdGaussMeasure (n * q) {z : Fin (n * q) → ℝ |
      let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
      ¬ (∀ v : Fin n → ℝ,
          (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
          dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)} ≤
      ENNReal.ofReal (2 * Real.exp (-s))

theorem min_norm_interpolator_exists_unique {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {c : ℝ} (hc : 0 < c)
    (hpd : ∀ v : Fin n → ℝ, c * euclNormSq v ≤ dotProduct v ((X * Xᵀ).mulVec v)) :
    let βhat := Xᵀ.mulVec ((X * Xᵀ)⁻¹.mulVec y)
    X.mulVec βhat = y ∧
    ∀ β' : Fin p → ℝ, X.mulVec β' = y →
      euclNormSq βhat ≤ euclNormSq β' ∧ (euclNormSq β' = euclNormSq βhat → β' = βhat)

theorem woodbury_energy_bound {k : ℕ} (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    {G : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hc : 0 < c)
    (hG : ∀ v : Fin k → ℝ, c * euclNormSq v ≤ dotProduct v (G.mulVec v))
    (y w : Fin k → ℝ)
    (heq : let D := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
           (1 + D * G * D).mulVec y = w) :
    ∑ j : Fin k, s₁ j * y j ^ 2 ≤ c⁻¹ ^ 2 * ∑ j : Fin k, (s₁ j)⁻¹ * w j ^ 2

theorem blt_deterministic_excess_risk {n k q : ℕ}
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (Z₁ : Matrix (Fin n) (Fin k) ℝ) (Z₂ : Matrix (Fin n) (Fin q) ℝ)
    (β₁ : Fin k → ℝ) (ε : Fin n → ℝ) {σ s₂t sε : ℝ}
    (hσ : 0 ≤ σ) (hs₂t : 0 ≤ s₂t) (hsε : 0 ≤ sε)
    (hn : 1 ≤ n)
    (hZ₁_lo : ∀ v : Fin k → ℝ, ((n : ℝ) / 2) * euclNormSq v ≤ dotProduct v ((Z₁ᵀ * Z₁).mulVec v))
    (hZ₁_hi : ∀ v : Fin k → ℝ, dotProduct v ((Z₁ᵀ * Z₁).mulVec v) ≤ (3 * (n : ℝ) / 2) * euclNormSq v)
    (hX₂_sw : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
              let S_k := ∑ j : Fin q, s₂ j
              ∀ v : Fin n → ℝ,
                (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
                dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j)
    (hspike_noise : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
                    let A₂ := X₂ * X₂ᵀ
                    euclNormSq (Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) ≤
                      (6 * (n : ℝ) / (∑ j : Fin q, s₂ j) ^ 2) *
                        ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε))
    (htail_tr : ∑ i : Fin n, ∑ j : Fin q, s₂ j ^ 2 * (Z₂ i j) ^ 2 ≤
                  2 * (n : ℝ) * (∑ j : Fin q, s₂ j ^ 2) + 3 * L₂ ^ 2 * s₂t)
    (htail_noise : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
                   let A := X₂ * X₂ᵀ + (Z₁ * Matrix.diagonal (fun j => Real.sqrt (s₁ j))) *
                              (Z₁ * Matrix.diagonal (fun j => Real.sqrt (s₁ j)))ᵀ
                   let B := A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹
                   dotProduct ε (B.mulVec ε) ≤ (1 + 2 * Real.sqrt sε + 2 * sε) * Matrix.trace B) :
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    let X₁ := Z₁ * D₁
    let X₂ := Z₂ * D₂
    let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    let y := X₁.mulVec β₁ + σ • ε
    let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁
    let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
    X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
    (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤
      20 * (S_k ^ 2 / (n : ℝ) ^ 2) * (∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
      σ ^ 2 * (108 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) +
        8 * (1 + 2 * Real.sqrt sε + 2 * sε) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2)

theorem blt_finite_sample_benign_overfitting {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (β₁ : Fin k → ℝ) {σ s₁t s₂t sε : ℝ}
    (hσ : 0 ≤ σ) (hs₁t : 0 ≤ s₁t) (hs₂t : 0 ≤ s₂t) (hsε : 0 ≤ sε)
    (hn_spikes : 256 * ((k : ℝ) * Real.log 9 + s₁t) ≤ (n : ℝ))
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j) :
    let μ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    μ {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
      let Z₁ := matOfVec n k ω.1
      let Z₂ := matOfVec n q ω.2.1
      let ε := ω.2.2
      let X₁ := Z₁ * D₁
      let X₂ := Z₂ * D₂
      let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + σ • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁
      let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤
        20 * (S_k ^ 2 / (n : ℝ) ^ 2) * (∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
        σ ^ 2 * (108 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) +
          8 * (1 + 2 * Real.sqrt sε + 2 * sε) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2)} ≥
      1 - ENNReal.ofReal (2 * Real.exp (-s₁t) + 3 * Real.exp (-s₂t) + 2 * Real.exp (-sε))

theorem d51_benign_overfitting_witness :
    let n : ℕ := 2000
    let k : ℕ := 1
    let q : ℕ := 2000000
    let s₁ : Fin k → ℝ := fun _ => 1
    let s₂ : Fin q → ℝ := fun _ => (1 : ℝ) / 2000000
    let β₁ : Fin k → ℝ := fun _ => 1
    let μ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    (0 : ℝ) < 1 - 7 * Real.exp (-2) ∧
    μ {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
      let Z₁ := matOfVec n k ω.1; let Z₂ := matOfVec n q ω.2.1; let ε := ω.2.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + (1 : ℝ) • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁; let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤ 1} ≥
      ENNReal.ofReal (1 - 7 * Real.exp (-2))

```

### `M44` — M44 (`M-5` | `M40 × C01 × A04 × O03`): — Dynamic Duplicate-Token Conflicting-Target Induction-Head GD: — Finite Bayes Equilibrium `δ* = log(p/r)`, Sharp `η = 8` Period-2 EoS Cycle,
*File*: `TheoryLab/NNSubRiemannian/M44DynamicDuplicateTokenAndEoS.lean` (542 lines | 10 theorems, 2 lemmas, 4 defs)

**Definitions**: `dupLogitCE`, `dupLogitGDStep`, `dupDistractorCE`, `dupDistractorSymStep`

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

### `A51` — A51 (`A-5` | `A42 × A50`): — Jointly Evolving 4-Parameter Coupled Soft-Gate MoE `(r₀, β, w₀, w₁)`, — Global Discrete-GD Convergence (Incl. `β₀ = 0` & `w₀ = w₁ = 0` Escape), — Exact
*File*: `TheoryLab/NNSubRiemannian/A51CoupledSoftGateMoEAndRate.lean` (820 lines | 9 theorems, 15 lemmas, 7 defs)

**Definitions**: `gateT`, `softMoeGradR`, `softMoeGradB`, `softMoeGradW0`, `softMoeGradW1`, `softMoeGDStep`, `softMoeGDIter`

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
