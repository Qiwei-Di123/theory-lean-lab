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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `19fe5d7`, committed `2026-12-27 20:43:53 +0000`)
- **Generated**: `2026-12-27 20:47 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 208 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `208` Lean files (`144,437` lines), **`1344`** public `theorem` declarations, **`453`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=44 (Architecture) | `O`=44 (Optimizers) | `D`=43 (Dynamics & Generalization) | `M`=44 (Macro Effective Theory) | Base=2

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O44` — O44 (`O-9` | Level-2 Deepening toward `✅ SOLID`): Hessian-Lipschitz Coupled Saddle Escape, — Heterogeneous Non-Scalar Matrix Local-SGD Bias & Random-Delay Async-SGD Moment Separati
*File*: `TheoryLab/NNSubRiemannian/O44HessianLipEscapeHeteroLocalSGDAndRandomDelay.lean` (790 lines | 4 theorems, 0 lemmas, 9 defs)

**Definitions**: `supNormVec`, `localStep`, `effOp`, `asyncMeanMat`, `asyncVarStep`, `asyncCovStep`, `asyncDiffStep`, `asyncSteadyVar`, `asyncMSThresh`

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

### `D43` — D43 (`D-7` | Level-2 Deepening toward `✅ SOLID`): Nonlinear Logistic Spurious-Shortcut — Equilibrium & Dynamics, Multi-Class Temperature-Scaling Calibration Optimality, and — Conti
*File*: `TheoryLab/NNSubRiemannian/D43SpuriousDynamicsTempScalingAndRadonNikodym.lean` (1244 lines | 4 theorems, 0 lemmas, 19 defs)

**Definitions**: `logLoss`, `sigTail`, `spurLogLoss`, `droLogLoss`, `bAsym`, `bInit`, `aFlip`, `uStar`, `bStar`, `tempSoftmax`, `tempLSE`, `pMeanK`, `pVarK`, `tempNLL`, `tempNLLGrad`, `tempNLLHess`, `iwDensity`, `chiSqDiv`, ... (+1 more)

```lean
theorem spurious_logistic_shortcut_phase_and_dro {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    0 < bAsym p ∧ bInit p = 2 * bAsym p ∧ bStar p 0 = bInit p ∧
    (∀ a : ℝ, bAsym p < bStar p a) ∧
    StrictAnti (bStar p) ∧
    (∀ a : ℝ, 0 ≤ a → bAsym p < bStar p a ∧ bStar p a ≤ bInit p) ∧
    Tendsto (bStar p) atTop (𝓝 (bAsym p)) ∧
    (∀ a b : ℝ, b ≠ bStar p a → spurLogLoss p a (bStar p a) < spurLogLoss p a b) ∧
    (HasDerivAt (fun x => spurLogLoss p x 0) (-(1 / 2)) 0 ∧
     HasDerivAt (fun y => spurLogLoss p 0 y) (-(p - 1 / 2)) 0 ∧
     (∀ a b : ℝ, (deriv (fun x => spurLogLoss p x b) a) < 0) ∧
     (∀ a b : ℝ, 0 ≤ a → b ≤ bAsym p → deriv (fun y => spurLogLoss p a y) b < 0) ∧
     (∀ a b : ℝ, 0 < a → bInit p ≤ b → 0 < deriv (fun y => spurLogLoss p a y) b)) ∧
    (0 < aFlip p ∧ bStar p (aFlip p) = aFlip p ∧
     (∀ a : ℝ, a < aFlip p → a - bStar p a < 0) ∧
     (∀ a : ℝ, aFlip p < a → 0 < a - bStar p a)) ∧
    (∀ a b : ℝ, droLogLoss a 0 = logLoss a ∧ (b ≠ 0 → droLogLoss a 0 < droLogLoss a b))

theorem temperature_scaling_multiclass_calibration {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (z y : Fin N → Fin K → ℝ) (hy_sum : ∀ i, ∑ k : Fin K, y i k = 1) :
    (∀ β : ℝ, tempNLL β z y =
      (∑ i : Fin N, -∑ k : Fin K, y i k * Real.log (tempSoftmax β (z i) k)) / (N : ℝ)) ∧
    tempNLL 0 z y = Real.log (K : ℝ) ∧
    (∀ (β : ℝ) (c : Fin N → ℝ),
      tempNLL β (fun i k => z i k + c i) y = tempNLL β z y) ∧
    (∀ (β : ℝ), 0 < β → ∀ (i : Fin N) (k₁ k₂ : Fin K),
      tempSoftmax β (z i) k₁ > tempSoftmax β (z i) k₂ ↔ z i k₁ > z i k₂) ∧
    (∀ β : ℝ, HasDerivAt (fun t => tempNLL t z y) (tempNLLGrad β z y) β) ∧
    (∀ β : ℝ, HasDerivAt (fun t => tempNLLGrad t z y) (tempNLLHess β z) β) ∧
    (∀ β : ℝ, 0 ≤ tempNLLHess β z ∧
      (0 < tempNLLHess β z ↔ ∃ i : Fin N, ∃ k₁ k₂ : Fin K, z i k₁ ≠ z i k₂)) ∧
    ((∃ i : Fin N, ∃ k₁ k₂ : Fin K, z i k₁ ≠ z i k₂) →
      StrictMono (fun β => tempNLLGrad β z y) ∧
      (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 →
        ∀ β : ℝ, β ≠ βStar → tempNLL βStar z y < tempNLL β z y) ∧
      (0 < tempNLLGrad 1 z y →
        (∀ β : ℝ, 1 < β → tempNLL 1 z y < tempNLL β z y) ∧
        (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 → βStar < 1)) ∧
      (tempNLLGrad 1 z y < 0 →
        (∀ β : ℝ, β < 1 → tempNLL 1 z y < tempNLL β z y) ∧
        (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 → 1 < βStar))) ∧
    ((∑ i : Fin N, (∑ k : Fin K, z i k) / (K : ℝ)) / (N : ℝ) <
        (∑ i : Fin N, pMeanK (y i) (z i)) / (N : ℝ) →
      (∑ i : Fin N, pMeanK (y i) (z i)) / (N : ℝ) <
        (∑ i : Fin N, Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (z i)) / (N : ℝ) →
      ∃ βStar : ℝ, 0 < βStar ∧ tempNLLGrad βStar z y = 0 ∧
        ∀ β : ℝ, β ≠ βStar → tempNLL βStar z y < tempNLL β z y)

theorem covariate_shift_radon_nikodym_and_ess {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) :
    let w := iwDensity ν μ
    (∀ ℓ : α → ℝ, (Integrable (fun x => w x * ℓ x) μ ↔ Integrable ℓ ν) ∧
      ∫ x, w x * ℓ x ∂μ = ∫ x, ℓ x ∂ν) ∧
    (Integrable w μ ∧ ∫ x, w x ∂μ = 1) ∧
    (Integrable (fun x => w x ^ 2) μ →
      0 ≤ chiSqDiv ν μ ∧
      chiSqDiv ν μ = (∫ x, w x ^ 2 ∂μ) - 1 ∧
      (chiSqDiv ν μ = 0 ↔ ν = μ) ∧
      ∫ x, |w x - 1| ∂μ ≤ Real.sqrt (chiSqDiv ν μ) ∧
      (∀ (ℓ : α → ℝ) (M : ℝ), 0 ≤ M → AEStronglyMeasurable ℓ μ →
        (∀ᵐ x ∂μ, |ℓ x| ≤ M) →
        |∫ x, ℓ x ∂ν - ∫ x, ℓ x ∂μ| ≤ M * Real.sqrt (chiSqDiv ν μ)) ∧
      (∀ (ℓ : α → ℝ) (M : ℝ) (n : ℝ), 0 ≤ M → 0 < n →
        AEStronglyMeasurable ℓ μ → (∀ᵐ x ∂μ, |ℓ x| ≤ M) →
        (∫ x, (w x * ℓ x) ^ 2 ∂μ) / n ≤ M ^ 2 / contESS n (chiSqDiv ν μ))) ∧
    (∀ B : ℝ, (∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal B) →
      1 ≤ B ∧
      (∀ ℓ : α → ℝ, Integrable ℓ μ → (∀ᵐ x ∂μ, 0 ≤ ℓ x) → ∫ x, ℓ x ∂ν ≤ B * ∫ x, ℓ x ∂μ) ∧
      Integrable (fun x => w x ^ 2) μ ∧
      chiSqDiv ν μ ≤ B - 1 ∧
      (∀ n : ℝ, 0 < n → n / B ≤ contESS n (chiSqDiv ν μ) ∧ contESS n (chiSqDiv ν μ) ≤ n)) ∧
    (∀ (C M : ℝ) (ℓ : α → ℝ), 0 < C → 0 ≤ M →
      AEStronglyMeasurable ℓ μ → (∀ᵐ x ∂μ, |ℓ x| ≤ M) →
      let wC := fun x => min (w x) C
      ∫ x, (wC x) ^ 2 ∂μ ≤ C ∧
      |∫ x, wC x * ℓ x ∂μ - ∫ x, ℓ x ∂ν| ≤ M * ∫ x, (w x - wC x) ∂μ)

theorem shift_calibration_d43_witness :
    bStar (3 / 4) 0 = Real.log 3 ∧
    bAsym (3 / 4) = (1 / 2) * Real.log 3 ∧
    aFlip (3 / 4) = (1 / 2) * Real.log 5 ∧
    bStar (3 / 4) ((1 / 2) * Real.log 5) = (1 / 2) * Real.log 5 ∧
    (1 / 2) * Real.log 3 < bStar (3 / 4) 1 ∧
    droLogLoss 1 0 < droLogLoss 1 (bStar (3 / 4) 1) ∧
    (let z : Fin 1 → Fin 3 → ℝ := ![![2, 0, 0]]
     let y : Fin 1 → Fin 3 → ℝ := ![![3 / 4, 1 / 8, 1 / 8]]
     let βStar : ℝ := (1 / 2) * Real.log 6
     0 < βStar ∧ βStar < 1 ∧ 0 < tempNLLGrad 1 z y ∧
     tempNLLGrad βStar z y = 0 ∧ tempNLL βStar z y < tempNLL 1 z y) ∧
    (let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true
     let ν : Measure Bool := μ.withDensity (fun b => if b then ENNReal.ofReal (1 / 2) else ENNReal.ofReal (3 / 2))
     chiSqDiv ν μ = 1 / 4 ∧ contESS 100 (chiSqDiv ν μ) = 80)

```

### `A43` — A43 (`A-9` | Level-2 Deepening): Contractive DEQ Parameter Sensitivity, — Anchored vs. Collapsing Looped Attention & PonderNet Geometric Halting Budget Law
*File*: `TheoryLab/NNSubRiemannian/A43DEQSensitivityAnchoredAttentionAndPonderNet.lean` (849 lines | 4 theorems, 0 lemmas, 10 defs)

**Definitions**: `supNorm`, `vecMax`, `vecMin`, `vecSpan`, `attnMul`, `anchorStep`, `dirEnergy`, `ponderSurvive`, `ponderProb`, `bernKL`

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

### `M43` — M43 (`M-9` | Level-2 Deepening): Condorcet Majority Vote & Branching-Tree Phase Transition, — UCB1 / PUCT MCTS Regret & `d`-D Reverse-Diffusion Score-Error KL / `W₂` Contraction
*File*: `TheoryLab/NNSubRiemannian/M43CondorcetMCTSandReverseDiffusion.lean` (1018 lines | 4 theorems, 0 lemmas, 10 defs)

**Definitions**: `binTerm`, `majErr`, `majWin`, `gwExtinct`, `ucbRad`, `ucbScore`, `puctScore`, `vecSqNorm`, `gaussKLVec`, `diagGaussKL`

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

### `O43` — O43 (`O-6` | Level-2 Deepening): Euler–Maruyama OU Variance Bias, Double-Well Kramers/Metropolis — Detailed-Balance Barrier Bounds & Heavy-Tailed Gradient Clipping Stabilization
*File*: `TheoryLab/NNSubRiemannian/O43EulerMaruyamaKramersHeavyTail.lean` (1575 lines | 4 theorems, 0 lemmas, 26 defs)

**Definitions**: `emMean`, `emVar`, `vInfEM`, `vGibbs`, `emRelBias`, `ouMean`, `ouVar`, `doubleWell`, `gibbsUnnorm`, `boltzmannDist`, `mhOff`, `mhStep`, `cutFlux`, `setMass`, `conductance`, `killedWalk`, `stayProb`, `paretoPdf`, ... (+8 more)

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

### `D42` — D42 (`D-6` | Level-2 Deepening): Exact Infinite-Width ReLU `TV¹` Representer Theorem, Homogeneous ReLU Noether Balance & Positive-Cone Coupled Flow, and Single-Frequency `ℤ_p` Grok
*File*: `TheoryLab/NNSubRiemannian/D42ReLUTV1NoetherAndGrokking.lean` (1165 lines | 4 theorems, 0 lemmas, 14 defs)

**Definitions**: `relu`, `reluDeriv`, `secSlope`, `discreteTV1`, `reluNet`, `zpAngle`, `genUC`, `genVC`, `genWC`, `genUS`, `genVS`, `genWS`, `fourierGen`, `fourierGenNormSq`

```lean
theorem relu_tv1_exact_representer_theorem {N : ℕ} (hN : 2 ≤ N)
    (x y : Fin (N + 1) → ℝ) (hx : ∀ i : Fin N, x i.castSucc < x i.succ) :
    (∀ (m : ℕ) (a w b : Fin m → ℝ) (c d : ℝ),
      (∀ i : Fin (N + 1), reluNet a w b c d (x i) = y i) →
      discreteTV1 x y ≤ ∑ k : Fin m, |a k * w k| ∧
      ∑ k : Fin m, |a k * w k| ≤ (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2) ∧
      (∑ k : Fin m, |a k * w k| = (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2) ↔
        ∀ k : Fin m, |a k| = |w k|)) ∧
    (∃ (a w b : Fin (N - 1) → ℝ) (c d : ℝ),
      (∀ i : Fin (N + 1), reluNet a w b c d (x i) = y i) ∧
      (∀ j : Fin (N - 1), |a j| = |w j|) ∧
      ∑ j : Fin (N - 1), |a j * w j| = discreteTV1 x y ∧
      (1 / 2 : ℝ) * ∑ j : Fin (N - 1), (a j ^ 2 + w j ^ 2) = discreteTV1 x y)

theorem relu_homogeneous_noether_and_positive_cone_flow :
    (∀ z : ℝ, z ≠ 0 → HasDerivAt relu (reluDeriv z) z ∧ z * reluDeriv z = relu z) ∧
    (∀ {m d S : ℕ} (x : Fin S → Fin d → ℝ) (r : ℝ → Fin S → ℝ)
      (a : Fin m → ℝ → ℝ) (W : Fin m → Fin d → ℝ → ℝ) (t₀ t₁ : ℝ),
      t₀ ≤ t₁ →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ (j : Fin m) (s : Fin S), ∑ i : Fin d, W j i t * x s i ≠ 0) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ j : Fin m,
        HasDerivAt (a j) (∑ s : Fin S, r t s * relu (∑ i : Fin d, W j i t * x s i)) t) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ (j : Fin m) (i : Fin d),
        HasDerivAt (W j i) (∑ s : Fin S,
          r t s * a j t * reluDeriv (∑ i' : Fin d, W j i' t * x s i') * x s i) t) →
      (∀ t ∈ Set.Icc t₀ t₁, ∀ j : Fin m,
        HasDerivAt (fun τ => a j τ ^ 2 - ∑ i : Fin d, W j i τ ^ 2) 0 t) ∧
      (∀ j : Fin m, a j t₁ ^ 2 - ∑ i : Fin d, W j i t₁ ^ 2 =
        a j t₀ ^ 2 - ∑ i : Fin d, W j i t₀ ^ 2)) ∧
    (∀ {m d : ℕ} (hd : 0 < d) (c : Fin d → ℝ)
      (a : Fin m → ℝ → ℝ) (W : Fin m → Fin d → ℝ → ℝ) (t : ℝ),
      let f : ℝ → Fin d → ℝ := fun τ i => ∑ j : Fin m, a j τ * W j i τ
      let R : Fin d → ℝ := fun i => c i - f t i
      (∀ j : Fin m,
        HasDerivAt (a j) ((∑ i : Fin d, R i * W j i t) / (2 * (d : ℝ))) t) →
      (∀ (j : Fin m) (i : Fin d),
        HasDerivAt (W j i) ((a j t * R i) / (2 * (d : ℝ))) t) →
      (∀ j : Fin m, HasDerivAt (fun τ => a j τ ^ 2 - ∑ i : Fin d, W j i τ ^ 2) 0 t) ∧
      HasDerivAt (fun τ => (1 / 2 : ℝ) * ∑ i : Fin d, (c i - f τ i) ^ 2)
        (-(∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
          a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ))) t ∧
      (-(∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
          a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ)) ≤ 0) ∧
      (((∃ i : Fin d, R i ≠ 0) ∧ (∃ j : Fin m, a j t ≠ 0)) →
        -(∑ j : Fin m, ((∑ i : Fin d, W j i t * R i) ^ 2 +
          a j t ^ 2 * ∑ i : Fin d, R i ^ 2)) / (2 * (d : ℝ)) < 0))

theorem zp_grokking_fourier_vs_memorizer_norm_crossover (p : ℕ) (hp : 5 ≤ p) :
    (∀ a b c : Fin p,
      fourierGen p a b c =
        Real.cos (2 * Real.pi * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) / (p : ℝ))) ∧
    (0 < 1 - Real.cos (2 * Real.pi / (p : ℝ)) ∧
     ∀ a b c : Fin p,
       (c.val = (a.val + b.val) % p → fourierGen p a b c = 1) ∧
       (c.val ≠ (a.val + b.val) % p →
         fourierGen p a b c ≤ Real.cos (2 * Real.pi / (p : ℝ)) ∧
         1 - Real.cos (2 * Real.pi / (p : ℝ)) ≤
           fourierGen p a b ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩ - fourierGen p a b c)) ∧
    fourierGenNormSq p ≤ 13 * (p : ℝ) ∧
    (∀ (S : Finset (Fin p × Fin p)) (mem : Fin p × Fin p → Fin p → ℝ),
      (∀ z ∉ S, ∀ c : Fin p, mem z c = 0) →
      (∀ z ∈ S, 1 ≤ mem z ⟨(z.1.val + z.2.val) % p, Nat.mod_lt _ (by omega)⟩) →
      (S.card : ℝ) ≤ ∑ z : Fin p × Fin p, ∑ c : Fin p, (mem z c) ^ 2 ∧
      (∀ z ∉ S, ∀ c : Fin p, mem z c = mem z ⟨(z.1.val + z.2.val) % p, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ α : ℝ, 0 < α → α * (p : ℝ) ^ 2 ≤ (S.card : ℝ) → 13 / α < (p : ℝ) →
        fourierGenNormSq p < ∑ z : Fin p × Fin p, ∑ c : Fin p, (mem z c) ^ 2))

theorem relu_tv1_noether_grokking_d42_witness :
    let x : Fin 4 → ℝ := ![0, 1, 2, 3]
    let y : Fin 4 → ℝ := ![0, 1, 0, 3]
    let cP : Fin 2 → ℝ := ![2, 1]
    let aP : Fin 2 → ℝ → ℝ := ![fun τ => 1 + τ / 4, fun _ => 1]
    let WP : Fin 2 → Fin 2 → ℝ → ℝ :=
      ![![fun τ => 1 + τ / 4, fun _ => 0], ![fun τ => τ / 4, fun _ => 1]]
    (discreteTV1 x y = 6 ∧
     (∀ (m : ℕ) (a w b : Fin m → ℝ) (c d : ℝ),
       (∀ i : Fin 4, reluNet a w b c d (x i) = y i) →
       (6 : ℝ) ≤ (1 / 2 : ℝ) * ∑ k : Fin m, (a k ^ 2 + w k ^ 2)) ∧
     (∃ (a w b : Fin 2 → ℝ) (c d : ℝ),
       (∀ i : Fin 4, reluNet a w b c d (x i) = y i) ∧
       (1 / 2 : ℝ) * ∑ j : Fin 2, (a j ^ 2 + w j ^ 2) = 6)) ∧
    ((∀ j : Fin 2, HasDerivAt (fun τ => aP j τ ^ 2 - ∑ i : Fin 2, WP j i τ ^ 2) 0 0) ∧
     HasDerivAt (fun τ => (1 / 2 : ℝ) * ∑ i : Fin 2, (cP i - ∑ j : Fin 2, aP j τ * WP j i τ) ^ 2)
       (-3 / 4 : ℝ) 0) ∧
    (fourierGen 5 ⟨2, by norm_num⟩ ⟨4, by norm_num⟩ ⟨1, by norm_num⟩ = 1 ∧
     fourierGen 5 ⟨2, by norm_num⟩ ⟨4, by norm_num⟩ ⟨3, by norm_num⟩ ≤ Real.cos (2 * Real.pi / 5) ∧
     Real.cos (2 * Real.pi / 5) < 1) ∧
    (∀ (S : Finset (Fin 29 × Fin 29)) (mem : Fin 29 × Fin 29 → Fin 29 → ℝ),
      (∀ z ∉ S, ∀ c : Fin 29, mem z c = 0) →
      (∀ z ∈ S, 1 ≤ mem z ⟨(z.1.val + z.2.val) % 29, Nat.mod_lt _ (by norm_num)⟩) →
      421 ≤ S.card →
      fourierGenNormSq 29 < ∑ z : Fin 29 × Fin 29, ∑ c : Fin 29, (mem z c) ^ 2)

```
