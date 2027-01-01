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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `70bc352`, committed `2027-01-01 02:22:55 +0000`)
- **Generated**: `2027-01-01 02:28 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 323 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `323` Lean files (`343,000` lines), **`2332`** public `theorem` declarations, **`1717`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=48 (Architecture) | `O`=55 (Optimizers) | `D`=50 (Dynamics & Generalization) | `M`=44 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `A48` — A48 (`A-4` | `A38 × D-1 × O-2`): — Unpaired SwiGLU Conditional Feature Selection, Norm-vs-Leakage Separation, — Global Gradient-Flow Convergence & Late-Stage Curvature Growth (EoS)
*File*: `TheoryLab/NNSubRiemannian/A48SwiGLUGatedSelectionAndMultiFeature.lean` (1558 lines | 23 theorems, 24 lemmas, 12 defs)

**Definitions**: `swigluNet`, `swigluEmpLoss`, `bilinLoss`, `sgnR`, `condSelLoss`, `condSelGradC`, `condSelGradS`, `condSelOptU`, `condSelHessCC`, `multiCondSelTarget`, `multiCondSelPred`, `multiCondSelLoss`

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

### `D48` — D48 (`D-4` | `D47 × M37` | Reuses `M56`): — Finite-Sample Gaussian Wishart Operator-Norm Concentration & — End-to-End Sample-Covariance Ridge Excess-Risk Stability
*File*: `TheoryLab/NNSubRiemannian/D48WishartConcentrationAndRidgeStability.lean` (1400 lines | 11 theorems, 5 lemmas, 2 defs)

**Definitions**: `matOfVec`, `sampleCov`

```lean
theorem lintegral_exp_chiSq_stdGaussMeasure (n : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (t * sqNormVec z)) ∂stdGaussMeasure n =
      ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * Real.log (1 - 2 * t)))

theorem stdGaussMeasure_chiSq_upper_tail (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    stdGaussMeasure n {z : Fin n → ℝ |
      2 * Real.sqrt ((n : ℝ) * x) + 2 * x ≤ sqNormVec z - (n : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-x))

theorem stdGaussMeasure_chiSq_lower_tail {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    stdGaussMeasure n {z : Fin n → ℝ |
      sqNormVec z - (n : ℝ) ≤ -2 * Real.sqrt ((n : ℝ) * x)} ≤
      ENNReal.ofReal (Real.exp (-x))

theorem wishart_unit_quad_tail {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {u : Fin p → ℝ} (hu : sqNormVec u = 1) {x : ℝ} (hx : 0 ≤ x) :
    let t : ℝ := 2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ)
    stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
      t < |dotProduct u ((sampleCov n p (matOfVec n p z) - 1).mulVec u)|} ≤
      ENNReal.ofReal (2 * Real.exp (-x))

theorem exists_sphere_quarter_net (p : ℕ) :
    ∃ N : Finset (Fin p → ℝ),
      (∀ u ∈ N, euclNorm u = 1) ∧
      (∀ v : Fin p → ℝ, euclNorm v = 1 → ∃ u ∈ N, euclNorm (v - u) ≤ 1 / 4) ∧
      (N.card : ℝ) ≤ 9 ^ p

theorem opNormLe_of_quarter_net {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) {N : Finset (Fin p → ℝ)}
    (hNu : ∀ u ∈ N, euclNorm u = 1)
    (hcov : ∀ v : Fin p → ℝ, euclNorm v = 1 → ∃ u ∈ N, euclNorm (v - u) ≤ 1 / 4)
    {η : ℝ} (hη : 0 ≤ η) (hnet : ∀ u ∈ N, |dotProduct u (M.mulVec u)| ≤ η) :
    OpNormLe M (2 * η)

theorem wishart_isotropic_opNorm_concentration {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {s : ℝ} (hs : 0 ≤ s) :
    let x : ℝ := (p : ℝ) * Real.log 9 + s
    let ε : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
    stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
      ¬ OpNormLe (sampleCov n p (matOfVec n p z) - 1) ε} ≤
      ENNReal.ofReal (2 * Real.exp (-s))

theorem wishart_anisotropic_opNorm_concentration {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) {s : ℝ} (hs : 0 ≤ s) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (p : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
      stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
        ¬ OpNormLe (sampleCov n p (matOfVec n p z * B) - Sig) (L * ε)} ≤
        ENNReal.ofReal (2 * Real.exp (-s))

theorem wishart_end_to_end_ridge_risk_stability {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lam s : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hlam : 0 < lam) (hs : 0 ≤ s)
    (w : Fin p → ℝ) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (p : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
      ENNReal.ofReal (1 - 2 * Real.exp (-s)) ≤
        stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
          ∃ β βhat : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w ∧
            (sampleCov n p (matOfVec n p z * B) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βhat = w ∧
            euclNorm (βhat - β) ≤ ((L * ε) / lam ^ 2) * euclNorm w ∧
            0 ≤ dotProduct (βhat - β) (Sig.mulVec (βhat - β)) ∧
            dotProduct (βhat - β) (Sig.mulVec (βhat - β)) ≤
              L ^ 3 * (ε / lam ^ 2) ^ 2 * euclNorm w ^ 2}

theorem chiSq_sample_var_exact_p1 {n : ℕ} (hn : 1 ≤ n) :
    ∫ z : Fin n → ℝ, (sqNormVec z / (n : ℝ) - 1) ^ 2 ∂stdGaussMeasure n = 2 / (n : ℝ)

theorem d48_wishart_ridge_witness :
    let x : ℝ := (2 : ℝ) * Real.log 9 + 2
    let ε : ℝ := 2 * (2 * Real.sqrt (x / 1000) + 2 * x / 1000)
    ε < 1 / 2 ∧
    (∫ z : Fin 1000 → ℝ, (sqNormVec z / 1000 - 1) ^ 2 ∂stdGaussMeasure 1000 = 1 / 500) ∧
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsSymm ∧ B * B = Matrix.diagonal ![4, 1] ∧
      ENNReal.ofReal (1 - 2 * Real.exp (-2)) ≤
        stdGaussMeasure (1000 * 2) {z : Fin (1000 * 2) → ℝ |
          ∃ β βhat : Fin 2 → ℝ,
            (Matrix.diagonal ![4, 1] + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec β = ![1, 0] ∧
            (sampleCov 1000 2 (matOfVec 1000 2 z * B) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βhat = ![1, 0] ∧
            euclNorm (βhat - β) ≤ 2}

```

### `M40` — M40 (`M-5` | `M38 × C01`): — Multi-Lag Causal Induction Heads, Factored `(Q₂, K₂, W_O, W_V)` `C01` Balance & — Asymmetric Escape, and Duplicate-Token Conflicting-Target Bayes Floor
*File*: `TheoryLab/NNSubRiemannian/M40MultiLagFactoredInductionHead.lean` (2113 lines | 14 theorems, 19 lemmas, 16 defs)

**Definitions**: `mlAttn1`, `mlSVal`, `mlSValDeriv`, `mlAttn2`, `mlOutZ`, `mlOutQ`, `mlOutQOff`, `mlLossAt`, `mlPopCE`, `mlDelta`, `mlGradW`, `mlGradB`, `mlGradA`, `factIndGD`, `binEntropy`, `dupCE`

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

### `O51` — O51 (`O-1` | `O04 × O07 × E08 × O44 × O45 × O47`): — Finite-Iteration Newton–Schulz Non-Commuting Asymmetric Muon Convergence, — Universal Period-3 / Minimal Period-4 Cycle Impossi
*File*: `TheoryLab/NNSubRiemannian/O51FiniteNSAndAsymPolarCycles.lean` (1959 lines | 21 theorems, 2 lemmas, 1 defs)

**Definitions**: `frobNormNS`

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

### `A47` — A47 (`A-5` | `C01 × A07 × A42`): — Coupled Multi-Channel Matrix Selective-SSM `(α, W_B, W_C)` & Sparse Top-1 MoE `(R, W)`
*File*: `TheoryLab/NNSubRiemannian/A47MultiChannelSelSSMAndTop1MoE.lean` (970 lines | 14 theorems, 0 lemmas, 15 defs)

**Definitions**: `matFrobSq`, `matFrobInner`, `sigDiag`, `distDiag`, `multiSelLoss`, `multiSelGradC`, `multiSelGradB`, `selDistVar`, `jointSelLoss`, `jointSelGradU`, `jointSelGradAlpha`, `jointSelStep`, `top1MoePred`, `top1MoeTaskLoss`, `switchXAug`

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

### `D47` — D47 (`D-4` | `D42 × D39`): — General Anisotropic Signal-Prior Double Descent, Exact Optimal-Ridge Phase Separation, — Non-Asymptotic Effective-Rank Benign Overfitting & PSD Resolve
*File*: `TheoryLab/NNSubRiemannian/D47AnisotropicSignalPriorAndEffRank.lean` (1101 lines | 14 theorems, 8 lemmas, 11 defs)

**Definitions**: `silvS3`, `silvB0`, `silvB3`, `tailSum`, `tailSqSum`, `headInvSignal`, `tailSignal`, `euclNormSq`, `euclNorm`, `IsMatrixPSD`, `OpNormLe`

```lean
theorem hasDerivAt_anisoRisk_v {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    (β : Fin p → ℝ) {γ σ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hF : 0 ≤ D42AnisoDD.silvF s γ v) :
    HasDerivAt (fun w => D42AnisoDD.anisoRisk s β γ σ w)
      ((2 / D42AnisoDD.silvD s γ v) *
        ((γ / (p : ℝ)) * v * (D42AnisoDD.anisoRisk s β γ σ v + σ ^ 2) * silvS3 s v -
          silvB3 s β v)) v

theorem hasDerivAt_anisoRisk_v_weighted_sum {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ}
    (hs : ∀ k, 0 < s k) (β : Fin p → ℝ) {γ σ v : ℝ} (hγ : 0 < γ) (hv : 0 < v)
    (hF : 0 ≤ D42AnisoDD.silvF s γ v) :
    HasDerivAt (fun w => D42AnisoDD.anisoRisk s β γ σ w)
      ((2 / ((p : ℝ) * D42AnisoDD.silvD s γ v)) *
        ∑ k : Fin p, (s k ^ 2 / (1 + s k * v) ^ 3) *
          (γ * v * (D42AnisoDD.anisoRisk s β γ σ v + σ ^ 2) - (p : ℝ) * β k ^ 2)) v

theorem anisoRisk_deriv_v_iso_bridge {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    (β : Fin p → ℝ) {γ σ r lam v : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hv : 0 < v)
    (hFv : D42AnisoDD.silvF s γ v = lam) (hβ : ∀ k, β k ^ 2 = r ^ 2 / (p : ℝ)) :
    HasDerivAt (fun w => D42AnisoDD.anisoRisk s β γ σ w)
      ((2 * γ / ((p : ℝ) * D42AnisoDD.silvD s γ v ^ 2)) *
        (σ ^ 2 - r ^ 2 * lam / γ) * v * silvS3 s v) v

theorem blt_ridge_v_sandwich {p n k : ℕ} (hn : 0 < n) (hnp : n < p) (h2k : 2 * k ≤ n)
    {s : Fin p → ℝ} (hs : ∀ j, 0 < s j) {sTail lam v : ℝ}
    (hsTail_pos : 0 < sTail) (hsTail : ∀ j : Fin p, k ≤ j.val → s j ≤ sTail)
    (hlam : 0 ≤ lam) (hr1 : 2 * (n : ℝ) * sTail ≤ tailSum s k + (n : ℝ) * lam)
    (hv : 0 < v) (hFv : D42AnisoDD.silvF s ((p : ℝ) / (n : ℝ)) v = lam) :
    let effS := tailSum s k + (n : ℝ) * lam
    0 < effS ∧
    (n : ℝ) / (2 * effS) ≤ v ∧
    v ≤ 2 * (n : ℝ) / effS

theorem blt_ridge_effRank_risk_bound {p n k : ℕ} (hn : 0 < n) (hnp : n < p) (h4k : 4 * k ≤ n)
    {s : Fin p → ℝ} (hs : ∀ j, 0 < s j) (β : Fin p → ℝ) {σ sTail lam v : ℝ}
    (hsTail_pos : 0 < sTail) (hsTail : ∀ j : Fin p, k ≤ j.val → s j ≤ sTail)
    (hlam : 0 ≤ lam) (hr1 : 2 * (n : ℝ) * sTail ≤ tailSum s k + (n : ℝ) * lam)
    (hr2 : 16 * (n : ℝ) * tailSqSum s k ≤ (tailSum s k + (n : ℝ) * lam) ^ 2)
    (hv : 0 < v) (hFv : D42AnisoDD.silvF s ((p : ℝ) / (n : ℝ)) v = lam) :
    let γ := (p : ℝ) / (n : ℝ)
    let effS := tailSum s k + (n : ℝ) * lam
    let varRate := (k : ℝ) / (n : ℝ) + 4 * (n : ℝ) * tailSqSum s k / effS ^ 2
    let biasRate := (4 / (n : ℝ) ^ 2) * effS ^ 2 * headInvSignal s β k + tailSignal s β k
    (1 / 2 : ℝ) ≤ D42AnisoDD.silvD s γ v ∧
    D42AnisoDD.anisoVar s γ σ v ≤ 2 * σ ^ 2 * varRate ∧
    D42AnisoDD.anisoBias s β γ v ≤ 2 * biasRate ∧
    D42AnisoDD.anisoRisk s β γ σ v ≤ 2 * biasRate + 2 * σ ^ 2 * varRate

theorem blt_ridgeless_exists_and_risk_bound {p n k : ℕ} (hn : 0 < n) (hnp : n < p) (h4k : 4 * k ≤ n)
    {s : Fin p → ℝ} (hs : ∀ j, 0 < s j) (β : Fin p → ℝ) {σ sTail : ℝ}
    (hsTail_pos : 0 < sTail) (hsTail : ∀ j : Fin p, k ≤ j.val → s j ≤ sTail)
    (hr1 : 2 * (n : ℝ) * sTail ≤ tailSum s k)
    (hr2 : 16 * (n : ℝ) * tailSqSum s k ≤ tailSum s k ^ 2) :
    let γ := (p : ℝ) / (n : ℝ)
    let S := tailSum s k
    let varRate := (k : ℝ) / (n : ℝ) + 4 * (n : ℝ) * tailSqSum s k / S ^ 2
    let biasRate := (4 / (n : ℝ) ^ 2) * S ^ 2 * headInvSignal s β k + tailSignal s β k
    ∃! v₀ : ℝ, 0 < v₀ ∧ D42AnisoDD.silvF s γ v₀ = 0 ∧
      (1 / 2 : ℝ) ≤ D42AnisoDD.silvD s γ v₀ ∧
      D42AnisoDD.anisoVar s γ σ v₀ ≤ 2 * σ ^ 2 * varRate ∧
      D42AnisoDD.anisoBias s β γ v₀ ≤ 2 * biasRate ∧
      D42AnisoDD.anisoRisk s β γ σ v₀ ≤ 2 * biasRate + 2 * σ ^ 2 * varRate

theorem twoEig_ridgeless_exact {a : ℝ} (ha : 0 < a) (σ : ℝ) :
    let s : Fin 2 → ℝ := ![a ^ 2, 1]
    D42AnisoDD.silvF s 2 a⁻¹ = 0 ∧
    D42AnisoDD.silvD s 2 a⁻¹ = 2 * a / (1 + a) ^ 2 ∧
    D42AnisoDD.anisoRisk s ![1, 0] 2 σ a⁻¹ = a / 2 + σ ^ 2 * (a ^ 2 + 1) / (2 * a) ∧
    D42AnisoDD.anisoRisk s ![0, 1] 2 σ a⁻¹ = a / 2 + σ ^ 2 * (a ^ 2 + 1) / (2 * a)

theorem twoEig_aligned_ridgeless_strictly_optimal :
    let s : Fin 2 → ℝ := ![100, 1]
    let β : Fin 2 → ℝ := ![1, 0]
    D42AnisoDD.silvF s 2 (1 / 10) = 0 ∧
    D42AnisoDD.anisoRisk s β 2 (1 / 2) (1 / 10) = 501 / 80 ∧
    ∀ lam v : ℝ, 0 < lam → 0 < v → D42AnisoDD.silvF s 2 v = lam →
      D42AnisoDD.anisoRisk s β 2 (1 / 2) (1 / 10) < D42AnisoDD.anisoRisk s β 2 (1 / 2) v

theorem twoEig_zero_noise_ridge_beats_ridgeless {a : ℝ} (ha : 8 / 3 < a) :
    let s : Fin 2 → ℝ := ![a ^ 2, 1]
    let β : Fin 2 → ℝ := ![0, 1]
    let v : ℝ := (a ^ 2)⁻¹
    let lam : ℝ := a ^ 2 * (a ^ 2 - 1) / (2 * (a ^ 2 + 1))
    0 < lam ∧ 0 < v ∧
    D42AnisoDD.silvF s 2 v = lam ∧
    D42AnisoDD.anisoRisk s β 2 0 v = 4 * a ^ 4 / (3 * (a ^ 2 + 1) ^ 2 - 4) ∧
    D42AnisoDD.anisoRisk s β 2 0 v < 4 / 3 ∧
    4 / 3 < D42AnisoDD.anisoRisk s β 2 0 a⁻¹

theorem ridge_linear_system_exists_unique {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsMatrixPSD A) {lam : ℝ} (hlam : 0 < lam) (w : Fin p → ℝ) :
    ∃! β : Fin p → ℝ,
      (A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w ∧
      euclNorm β ≤ lam⁻¹ * euclNorm w

theorem ridge_estimator_and_risk_stability {p : ℕ}
    {A Ahat : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsMatrixPSD A) (hAhat : IsMatrixPSD Ahat)
    {ε L_A lam : ℝ} (hε : 0 ≤ ε) (hLA : 0 ≤ L_A) (hlam : 0 < lam)
    (hdiff : OpNormLe (A - Ahat) ε) (hboundA : OpNormLe A L_A) (w : Fin p → ℝ) :
    ∃ β βhat : Fin p → ℝ,
      (A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w ∧
      (Ahat + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βhat = w ∧
      euclNorm (βhat - β) ≤ (ε / lam ^ 2) * euclNorm w ∧
      0 ≤ dotProduct (βhat - β) (A.mulVec (βhat - β)) ∧
      dotProduct (βhat - β) (A.mulVec (βhat - β)) ≤
        L_A * (ε / lam ^ 2) ^ 2 * euclNorm w ^ 2

theorem d47_multispike_blt_witness :
    let p : ℕ := 2 + 256
    let γ : ℝ := (p : ℝ) / 16
    let s : Fin p → ℝ := fun j => if j.val = 0 then 4 else if j.val = 1 then 1 else (256 : ℝ)⁻¹
    let β : Fin p → ℝ := fun j => if j.val = 0 then 1 else 0
    ∃ v₀ : ℝ, 0 < v₀ ∧ D42AnisoDD.silvF s γ v₀ = 0 ∧
      D42AnisoDD.anisoRisk s β γ 1 v₀ ≤ 97 / 128 ∧
      (121 / 129 : ℝ) ≤ D39DoubleDescent.ridgelessRisk γ 1 1 ∧
      (97 / 128 : ℝ) < 121 / 129

theorem d47_ridge_rescue_witness :
    let p : ℕ := 1 + 16
    let γ : ℝ := (p : ℝ) / 16
    let s : Fin p → ℝ := fun j => if j.val = 0 then 1 else (16 : ℝ)⁻¹
    tailSum s 1 < 2 * (16 : ℝ) * (16 : ℝ)⁻¹ ∧
    ∃ v : ℝ, 0 < v ∧ D42AnisoDD.silvF s γ v = 1 ∧ D42AnisoDD.anisoVar s γ 1 v ≤ 1 / 6

theorem d47_phase_separation_and_resolvent_witness :
    (∃ v : ℝ, 0 < v ∧ D42AnisoDD.silvF ![100, 1] 2 v = 1 / 2 ∧
      D42AnisoDD.anisoRisk ![100, 1] ![1, 0] 2 (1 / 2) (1 / 10) <
        D42AnisoDD.anisoRisk ![100, 1] ![1, 0] 2 (1 / 2) v) ∧
    (D42AnisoDD.silvF ![16, 1] 2 (1 / 16) = 120 / 17 ∧
      D42AnisoDD.anisoRisk ![16, 1] ![0, 1] 2 0 (1 / 16) = 1024 / 863 ∧
      D42AnisoDD.anisoRisk ![16, 1] ![0, 1] 2 0 (1 / 4) = 2 ∧
      (1024 / 863 : ℝ) < 2) ∧
    (∃ β βhat : Fin 2 → ℝ,
      (Matrix.diagonal ![4, 1] + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec β = ![1, 0] ∧
      (Matrix.diagonal ![41 / 10, 9 / 10] + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βhat = ![1, 0] ∧
      euclNorm (βhat - β) ≤ 1 / 10)

```
