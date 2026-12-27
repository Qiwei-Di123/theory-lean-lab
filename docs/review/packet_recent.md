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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `42a1d86`, committed `2026-12-27 15:17:00 +0000`)
- **Generated**: `2026-12-27 15:22 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 195 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `195` Lean files (`129,189` lines), **`1292`** public `theorem` declarations, **`440`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=40 (Architecture) | `O`=41 (Optimizers) | `D`=40 (Dynamics & Generalization) | `M`=41 (Macro Effective Theory) | Base=2

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `M41` — M41 (`M-7` | Level-2 Deepening toward `SOLID`: Information Theory, Compression & Rate-Distortion): — Blahut–Arimoto Global `O(1/T)` Convergence (Csiszár–Tusnády 1984), — Finite Kra
*File*: `TheoryLab/NNSubRiemannian/M41BlahutArimotoKraftAndLloydMax.lean` (1707 lines | 6 theorems, 0 lemmas, 16 defs)

**Definitions**: `IsSimplex`, `IsPosSimplex`, `klTerm`, `klDiv`, `baZ`, `baQStep`, `baMarg`, `baqStep`, `baSeq`, `baFreeEnergy`, `IsPrefixFree`, `IsUniquelyDecodable`, `shannonH2`, `quantMSE`, `clusterWt`, `clusterCentroid`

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

### `O41` — O41 (`O-8` | Level-2 Deepening toward `SOLID`: RL, Post-Training & Preference Optimization Geometry): — Off-Policy Importance-Sampling `χ²` / ESS Horizon Blowup, PPO Clipped Surrog
*File*: `TheoryLab/NNSubRiemannian/O41OffPolicyISPPOPolicyGradAndRLOO.lean` (691 lines | 4 theorems, 5 lemmas, 9 defs)

**Definitions**: `IsSimplex`, `IsPosSimplex`, `klDiv`, `chi2Div`, `tvDist`, `ess`, `prodDist`, `clipRatio`, `ppoClip`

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

### `D40` — D40 (`D-9` | Level-2 Deepening toward `SOLID`: Multi-Agent & Game-Theoretic Training Dynamics): — Exact Potential Games, Hedge/MWU Hoeffding Regret & Zero-Sum Minimax Convergence, 
*File*: `TheoryLab/NNSubRiemannian/D40PotentialHedgeReplicatorAndOMWU.lean` (1822 lines | 6 theorems, 13 lemmas, 23 defs)

**Definitions**: `IsSimplex`, `IsPosSimplex`, `klDiv`, `l1Dist`, `uniformDist`, `rowPayoff`, `colPayoff`, `bilinearVal`, `mwuZ`, `mwuStep`, `IsExactPotential`, `IsPureNash`, `matchingPenniesU`, `hedgeSeq`, `bernKL`, `symReplicatorRHS`, `gameMWU`, `mirrorProxMWU`, ... (+5 more)

```lean
theorem potential_game_lyapunov_and_pure_nash :
    (∀ {M : ℕ} {S : Fin M → Type}
      (u : (i : Fin M) → (∀ j, S j) → ℝ) (Φ : (∀ j, S j) → ℝ),
      IsExactPotential u Φ →
      (∀ i s s', u i s < u i (Function.update s i s') → Φ s < Φ (Function.update s i s')) ∧
      (∀ i s s' δ, δ ≤ u i (Function.update s i s') - u i s →
        δ ≤ Φ (Function.update s i s') - Φ s)) ∧
    (∀ {M : ℕ} {S : Fin M → Type} [∀ i, Fintype (S i)]
      (Φ : (∀ j, S j) → ℝ) (seq : ℕ → ∀ j, S j) (K : ℕ) (Φmin Φmax δ : ℝ),
      0 < δ → (∀ s, Φmin ≤ Φ s ∧ Φ s ≤ Φmax) →
      (∀ k < K, δ ≤ Φ (seq (k + 1)) - Φ (seq k)) →
      (K : ℝ) ≤ (Φmax - Φmin) / δ ∧ K ≤ Nat.floor ((Φmax - Φmin) / δ)) ∧
    (∀ {M : ℕ} {S : Fin M → Type} [∀ i, Fintype (S i)]
      (Φ : (∀ j, S j) → ℝ) (seq : ℕ → ∀ j, S j) (K : ℕ),
      (∀ k < K, Φ (seq k) < Φ (seq (k + 1))) →
      K < Fintype.card (∀ j, S j)) ∧
    (∀ {M : ℕ} {S : Fin M → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
      (u : (i : Fin M) → (∀ j, S j) → ℝ) (Φ : (∀ j, S j) → ℝ),
      IsExactPotential u Φ → ∃ s, IsPureNash u s) ∧
    ((∀ s, ¬ IsPureNash matchingPenniesU s) ∧
      ¬ ∃ Φ, IsExactPotential matchingPenniesU Φ)

theorem hedge_hoeffding_kl_regret_and_minimax :
    (∀ {n : ℕ} {p u : Fin n → ℝ} (hp : IsPosSimplex p) (hu : IsSimplex u)
      (ℓ : Fin n → ℝ) (η : ℝ),
      η * (∑ i, p i * ℓ i - ∑ i, u i * ℓ i) =
        klDiv u p - klDiv u (mwuStep p ℓ η) + (Real.log (mwuZ p ℓ η) + η * ∑ i, p i * ℓ i)) ∧
    (∀ {n : ℕ} (hn : 0 < n) (ℓ : ℕ → Fin n → ℝ) (η : ℝ) (T : ℕ) {u : Fin n → ℝ},
      0 < η → IsSimplex u → (∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
      hedgeRegret ℓ η T u ≤ Real.log (n : ℝ) / η + η * (T : ℝ) / 8) ∧
    (∀ {n : ℕ} (hn : 2 ≤ n) (T : ℕ) (hT : 1 ≤ T) (ℓ : ℕ → Fin n → ℝ) {u : Fin n → ℝ},
      IsSimplex u → (∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
      let ηStar := Real.sqrt (8 * Real.log (n : ℝ) / (T : ℝ))
      hedgeRegret ℓ ηStar T u ≤ Real.sqrt ((T : ℝ) * Real.log (n : ℝ) / 2)) ∧
    (∀ n : ℕ, Tendsto (fun T : ℕ => Real.sqrt (Real.log (n : ℝ) / (2 * (T : ℝ)))) atTop (nhds 0)) ∧
    (∀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
      (pSeq : ℕ → Fin m → ℝ) (qSeq : ℕ → Fin n → ℝ) (T : ℕ) (εm εn : ℝ),
      1 ≤ T →
      (∀ p, IsSimplex p →
        (∑ t ∈ Finset.range T, bilinearVal A (pSeq t) (qSeq t)) -
        (∑ t ∈ Finset.range T, bilinearVal A p (qSeq t)) ≤ εm) →
      (∀ q, IsSimplex q →
        (∑ t ∈ Finset.range T, bilinearVal A (pSeq t) q) -
        (∑ t ∈ Finset.range T, bilinearVal A (pSeq t) (qSeq t)) ≤ εn) →
      let pBar : Fin m → ℝ := fun i => (∑ t ∈ Finset.range T, pSeq t i) / (T : ℝ)
      let qBar : Fin n → ℝ := fun j => (∑ t ∈ Finset.range T, qSeq t j) / (T : ℝ)
      ∀ p q, IsSimplex p → IsSimplex q →
        bilinearVal A pBar q - bilinearVal A p qBar ≤ (εm + εn) / (T : ℝ))

theorem finite_pinsker {n : ℕ} {a b : Fin n → ℝ} (ha : IsSimplex a) (hb : IsPosSimplex b) :
    (l1Dist a b) ^ 2 / 2 ≤ klDiv a b

theorem replicator_kl_conservation_and_mwu_vs_mirrorprox :
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
      (p : ℝ → Fin m → ℝ) (q : ℝ → Fin n → ℝ) (pStar : Fin m → ℝ) (qStar : Fin n → ℝ) (vStar : ℝ),
      IsSimplex pStar → IsSimplex qStar →
      (∀ i, rowPayoff A qStar i = vStar) → (∀ j, colPayoff A pStar j = vStar) →
      (∀ t, IsPosSimplex (p t) ∧ IsPosSimplex (q t)) →
      (∀ t i, HasDerivAt (fun s => p s i) (p t i * (rowPayoff A (q t) i - bilinearVal A (p t) (q t))) t) →
      (∀ t j, HasDerivAt (fun s => q s j) (q t j * (-colPayoff A (p t) j + bilinearVal A (p t) (q t))) t) →
      (∀ t, HasDerivAt (fun s => klDiv pStar (p s) + klDiv qStar (q s)) 0 t) ∧
      (∀ t, klDiv pStar (p t) + klDiv qStar (q t) = klDiv pStar (p 0) + klDiv qStar (q 0)) ∧
      ((p 0 ≠ pStar ∨ q 0 ≠ qStar) → ∀ t, 0 < klDiv pStar (p t) + klDiv qStar (q t))) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ → Fin n → ℝ) (pStar : Fin n → ℝ),
      (∀ i j, A j i = -A i j) → IsSimplex pStar → (∀ i, rowPayoff A pStar i = 0) →
      (∀ t, IsPosSimplex (p t)) →
      (∀ t i, HasDerivAt (fun s => p s i) (symReplicatorRHS A (p t) i) t) →
      (∀ t, klDiv pStar (p t) = klDiv pStar (p 0)) ∧
      (∀ t, HasDerivAt (fun s => ∑ i, p s i) 0 t)) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p pStar : Fin m → ℝ) (q qStar : Fin n → ℝ)
      (vStar η : ℝ),
      IsPosSimplex p → IsPosSimplex q → IsSimplex pStar → IsSimplex qStar →
      (∀ i, rowPayoff A qStar i = vStar) → (∀ j, colPayoff A pStar j = vStar) →
      let pq' := gameMWU A η p q
      (klDiv pStar pq'.1 + klDiv qStar pq'.2) - (klDiv pStar p + klDiv qStar q) =
        Real.log (∑ i, p i * Real.exp (η * (rowPayoff A q i - bilinearVal A p q))) +
        Real.log (∑ j, q j * Real.exp (η * (bilinearVal A p q - colPayoff A p j))) ∧
      0 ≤ (klDiv pStar pq'.1 + klDiv qStar pq'.2) - (klDiv pStar p + klDiv qStar q) ∧
      (η ≠ 0 → ((∃ i, rowPayoff A q i ≠ bilinearVal A p q) ∨ (∃ j, colPayoff A p j ≠ bilinearVal A p q)) →
        0 < (klDiv pStar pq'.1 + klDiv qStar pq'.2) - (klDiv pStar p + klDiv qStar q))) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p pStar : Fin m → ℝ) (q qStar : Fin n → ℝ)
      (L η : ℝ),
      (∀ i j, |A i j| ≤ L) → 0 ≤ η →
      IsPosSimplex p → IsPosSimplex q → IsSimplex pStar → IsSimplex qStar →
      (∀ p', IsSimplex p' → bilinearVal A p' qStar ≤ bilinearVal A pStar qStar) →
      (∀ q', IsSimplex q' → bilinearVal A pStar qStar ≤ bilinearVal A pStar q') →
      let mid := gameMWU A η p q
      let nxt := mirrorProxMWU A η p q
      klDiv pStar nxt.1 + klDiv qStar nxt.2 ≤
        klDiv pStar p + klDiv qStar q -
        ((1 - η * L) / 2) *
          ((l1Dist mid.1 p) ^ 2 + (l1Dist nxt.1 mid.1) ^ 2 +
           (l1Dist mid.2 q) ^ 2 + (l1Dist nxt.2 mid.2) ^ 2))

theorem omwu_matching_pennies_phase_transition :
    (∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ r : ℂ, omwuCharPoly η r = 0 →
      Complex.normSq r = (1 + Real.sqrt (1 - 4 * η ^ 2)) / 2 ∨
      Complex.normSq r = (1 - Real.sqrt (1 - 4 * η ^ 2)) / 2) ∧
    (∀ r : ℂ, omwuCharPoly (1 / 2) r = 0 ↔ r = ⟨1 / 2, -1 / 2⟩) ∧
    Complex.normSq (⟨1 / 2, -1 / 2⟩ : ℂ) = 1 / 2 ∧
    (let rB : ℂ := ⟨1 / 2, -Real.sqrt 3 / 2⟩;
      omwuCharPoly (1 / Real.sqrt 3) rB = 0 ∧ Complex.normSq rB = 1 ∧ rB ^ 6 = 1) ∧
    (∀ η : ℝ, 0 < η →
      ((∀ r : ℂ, omwuCharPoly η r = 0 → Complex.normSq r < 1) ↔ η < 1 / Real.sqrt 3))

theorem game_dynamics_d40_witness :
    (IsExactPotential coordU coordPot ∧
      IsPureNash coordU (fun _ => 0) ∧ IsPureNash coordU (fun _ => 1) ∧
      ∀ s, ¬ IsPureNash matchingPenniesU s) ∧
    (∀ (ℓ : ℕ → Fin 2 → ℝ) {u : Fin 2 → ℝ}, IsSimplex u →
      (∀ t < 8, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
      hedgeRegret ℓ (Real.sqrt (8 * Real.log 2 / 8)) 8 u ≤ 2 * Real.sqrt (Real.log 2)) ∧
    (∀ (p : ℝ → Fin 3 → ℝ), (∀ t, IsPosSimplex (p t)) →
      (∀ t i, HasDerivAt (fun s => p s i) (symReplicatorRHS rpsMat (p t) i) t) →
      ∀ t, -(1 / 3 : ℝ) * ∑ i, Real.log (p t i) = -(1 / 3 : ℝ) * ∑ i, Real.log (p 0 i) ∧
        p t 0 * p t 1 * p t 2 = p 0 0 * p 0 1 * p 0 2) ∧
    (let p0 : Fin 2 → ℝ := ![3 / 4, 1 / 4];
      let q0 : Fin 2 → ℝ := ![1 / 2, 1 / 2];
      let pStar : Fin 2 → ℝ := ![1 / 2, 1 / 2];
      (∀ η : ℝ, 0 < η →
        let pq' := gameMWU mpMat η p0 q0;
        (klDiv pStar pq'.1 + klDiv pStar pq'.2) - (klDiv pStar p0 + klDiv pStar q0) =
          Real.log ((Real.exp (-η / 2) + Real.exp (η / 2)) / 2) ∧
        0 < (klDiv pStar pq'.1 + klDiv pStar pq'.2) - (klDiv pStar p0 + klDiv pStar q0)) ∧
      (let nxt := mirrorProxMWU mpMat (1 / 2) p0 q0;
        klDiv pStar nxt.1 + klDiv pStar nxt.2 < klDiv pStar p0 + klDiv pStar q0) ∧
      ((∀ r : ℂ, omwuCharPoly (1 / 2) r = 0 ↔ r = ⟨1 / 2, -1 / 2⟩) ∧
        Complex.normSq (⟨1 / 2, -1 / 2⟩ : ℂ) = 1 / 2))

```

### `A40` — A40 (`A-7` | Level-2 Deepening toward `SOLID`: Generative Models & Continuous-Time Flows): — Exact Tweedie Formula, Hyvärinen Score-Matching Equivalence, Probability-Flow ODE Conti
*File*: `TheoryLab/NNSubRiemannian/A40ScoreMatchingTweedieAndPFODE.lean` (615 lines | 4 theorems, 0 lemmas, 14 defs)

**Definitions**: `gauss1d`, `gmmPdf`, `gmmScore`, `gmmPostMean`, `gmmVel`, `dsmIntegrand`, `gmmCondScoreVar`, `gaussKerD`, `gmmKerD`, `gmmScoreD`, `gmmPostMeanD`, `vpAlpha`, `vpSigma`, `snrFlowTime`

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

### `M40` — M40 (`M-6` | Level-2 Deepening toward `SOLID`: Random Matrix Theory & Free Probability Macro-Laws): — Wigner Semicircle / Catalan & Free Additive Convolution, Marchenko–Pastur / Na
*File*: `TheoryLab/NNSubRiemannian/M40FreeProbNarayanaWeylDK.lean` (2856 lines | 11 theorems, 7 lemmas, 18 defs)

**Definitions**: `allDyck`, `cat`, `scMoment`, `scStieltjesVar`, `scStieltjesNeg`, `scR`, `scTrunc`, `badCount`, `narayana`, `allGood`, `goodPairs`, `mpPoly`, `mpMoment`, `mpR`, `mpTrunc`, `OpBound`, `OpNormLe`, `IsOrthEigen`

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

### `D39` — D39 (`D-7` | Level-2 Frontier: Distribution Shift, OOD Generalization, Calibration & Spurious Shortcuts): — Spurious-Shortcut ERM vs. Group-DRO Minimax Optimality, Covariate/Label-
*File*: `TheoryLab/NNSubRiemannian/D39DistributionShiftDROAndCalibration.lean` (762 lines | 5 theorems, 0 lemmas, 7 defs)

**Definitions**: `grpRisk`, `trainRisk`, `spurDet`, `klFin`, `softDROObj`, `binMass`, `binAvg`

```lean
theorem spurious_shortcut_erm_vs_invariant (mc ms vc vs ρ : ℝ)
    (hmc : 0 < mc) (hms : 0 < ms) (hvc : 0 ≤ vc) (hvs : 0 < vs) (hρ : |ρ| < 1) :
    let det : ℝ := spurDet mc ms vc vs ρ
    let wcERM : ℝ := mc * (ms ^ 2 * (1 - ρ ^ 2) + vs) / det
    let wsERM : ℝ := ρ * ms * vc / det
    let wcInv : ℝ := mc / (mc ^ 2 + vc)
    0 < det ∧
    (∀ wc ws : ℝ, trainRisk mc ms vc vs ρ wcERM wsERM ≤ trainRisk mc ms vc vs ρ wc ws ∧
      (trainRisk mc ms vc vs ρ wcERM wsERM = trainRisk mc ms vc vs ρ wc ws ↔
        wc = wcERM ∧ ws = wsERM)) ∧
    (wsERM = 0 ↔ ρ = 0 ∨ vc = 0) ∧
    (0 < ρ → 0 < vc → 0 < wsERM) ∧
    (0 < wcERM ∧ |wsERM / wcERM| = |ρ| * (ms / mc) * vc / (ms ^ 2 * (1 - ρ ^ 2) + vs)) ∧
    (HasDerivAt (fun t : ℝ => trainRisk mc ms vc vs ρ t 0) (-mc) 0 ∧
     HasDerivAt (fun t : ℝ => trainRisk mc ms vc vs ρ 0 t) (-(ρ * ms)) 0 ∧
     (|-(ρ * ms)| > |-mc| ↔ |ρ| * ms > mc)) ∧
    (∀ wc ws : ℝ, grpRisk mc ms vc vs (-1) wc ws - grpRisk mc ms vc vs 1 wc ws =
      2 * ws * ms * (1 - wc * mc)) ∧
    (1 - wcERM * mc = vc * (ms ^ 2 + vs) / det) ∧
    (0 < ρ → 0 < vc → grpRisk mc ms vc vs 1 wcERM wsERM < grpRisk mc ms vc vs (-1) wcERM wsERM) ∧
    (grpRisk mc ms vc vs 1 wcInv 0 = vc / (2 * (mc ^ 2 + vc)) ∧
     grpRisk mc ms vc vs (-1) wcInv 0 = vc / (2 * (mc ^ 2 + vc))) ∧
    (∀ wc ws : ℝ,
      grpRisk mc ms vc vs 1 wcInv 0 ≤
        max (grpRisk mc ms vc vs 1 wc ws) (grpRisk mc ms vc vs (-1) wc ws) ∧
      (grpRisk mc ms vc vs 1 wcInv 0 =
        max (grpRisk mc ms vc vs 1 wc ws) (grpRisk mc ms vc vs (-1) wc ws) ↔
          wc = wcInv ∧ ws = 0)) ∧
    (ρ ≠ 0 → 0 < vc →
      max (grpRisk mc ms vc vs 1 wcInv 0) (grpRisk mc ms vc vs (-1) wcInv 0) <
        max (grpRisk mc ms vc vs 1 wcERM wsERM) (grpRisk mc ms vc vs (-1) wcERM wsERM))

theorem group_dro_simplex_duality_and_worst_group {G : ℕ} (r : Fin (G + 1) → ℝ)
    (τ : ℝ) (hτ : 0 < τ) :
    let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty r
    let Z : ℝ := ∑ g : Fin (G + 1), Real.exp (r g / τ)
    let qτ : Fin (G + 1) → ℝ := fun g => Real.exp (r g / τ) / Z
    (∀ q : Fin (G + 1) → ℝ, (∀ g, 0 ≤ q g) → ∑ g, q g = 1 →
      ∑ g, q g * r g ≤ rMax) ∧
    (∃ q : Fin (G + 1) → ℝ, (∀ g, 0 ≤ q g) ∧ ∑ g, q g = 1 ∧
      ∑ g, q g * r g = rMax) ∧
    (∀ g, 0 < qτ g) ∧
    (∑ g, qτ g = 1) ∧
    (∀ q : Fin (G + 1) → ℝ, (∀ g, 0 ≤ q g) → ∑ g, q g = 1 →
      softDROObj r τ q = τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) - τ * klFin q qτ ∧
      softDROObj r τ q ≤ softDROObj r τ qτ ∧
      (softDROObj r τ q = softDROObj r τ qτ ↔ q = qτ)) ∧
    (rMax - τ * Real.log ((G + 1 : ℕ) : ℝ) ≤ τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) ∧
     τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) ≤ rMax)

theorem covariate_vs_label_shift_invariance_and_bbse
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : X → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 ≤ q x)
    (cond : X → Y → ℝ) (loss : ℝ → Y → ℝ)
    : (∀ f : X → ℝ,
        ∑ x : X, p x * ((q x / p x) * ∑ y : Y, cond x y * loss (f x) y) =
          ∑ x : X, q x * ∑ y : Y, cond x y * loss (f x) y) ∧
      (∀ fStar f : X → ℝ,
        (∀ x a, ∑ y : Y, cond x y * loss (fStar x) y ≤ ∑ y : Y, cond x y * loss a y) →
        (∑ x : X, p x * ∑ y : Y, cond x y * loss (fStar x) y ≤
          ∑ x : X, p x * ∑ y : Y, cond x y * loss (f x) y) ∧
        (∑ x : X, q x * ∑ y : Y, cond x y * loss (fStar x) y ≤
          ∑ x : X, q x * ∑ y : Y, cond x y * loss (f x) y)) ∧
      (∀ lik1 lik0 πp πq : ℝ, 0 < lik1 → 0 < lik0 → 0 < πp → πp < 1 → 0 < πq → πq < 1 →
        let post := fun π : ℝ => π * lik1 / (π * lik1 + (1 - π) * lik0)
        Real.log (post πq / (1 - post πq)) =
          Real.log (post πp / (1 - post πp)) +
          Real.log ((πq * (1 - πp)) / ((1 - πq) * πp))) ∧
      (∀ {k : ℕ} (C Cinv : Matrix (Fin k) (Fin k) ℝ) (πq : Fin k → ℝ),
        Cinv * C = 1 → Cinv.mulVec (C.mulVec πq) = πq)

theorem proper_scoring_calibration_brier_and_logloss
    : (∀ η p : ℝ,
        (η * (p - 1) ^ 2 + (1 - η) * p ^ 2) - (η * (η - 1) ^ 2 + (1 - η) * η ^ 2) =
          (p - η) ^ 2 ∧
        0 ≤ (p - η) ^ 2 ∧ ((p - η) ^ 2 = 0 ↔ p = η)) ∧
      (∀ η p : ℝ, 0 ≤ η → η ≤ 1 → 0 < p → p < 1 →
        let reg := (-η * Real.log p - (1 - η) * Real.log (1 - p)) -
                   (-η * Real.log η - (1 - η) * Real.log (1 - η))
        reg = klFin ![η, 1 - η] ![p, 1 - p] ∧ 0 ≤ reg ∧ (reg = 0 ↔ p = η)) ∧
      (∀ {Ω : Type*} [Fintype Ω] {K : ℕ}
        (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hsw : ∑ ω, w ω = 1)
        (y f : Ω → ℝ) (hy : ∀ ω, y ω = 0 ∨ y ω = 1)
        (bin : Ω → Fin K) (hconst : ∀ ω, f ω = binAvg w bin f (bin ω)),
        let bk := binMass w bin
        let pk := binAvg w bin f
        let yk := binAvg w bin y
        let ybar := ∑ ω, w ω * y ω
        let REL := ∑ k : Fin K, bk k * (pk k - yk k) ^ 2
        let RES := ∑ k : Fin K, bk k * (yk k - ybar) ^ 2
        let UNC := ybar * (1 - ybar)
        let ECE := ∑ k : Fin K, bk k * |pk k - yk k|
        ∑ ω : Ω, w ω * (f ω - y ω) ^ 2 = REL - RES + UNC ∧
        0 ≤ REL ∧ 0 ≤ RES ∧ 0 ≤ UNC ∧
        (REL = 0 ↔ ∀ k : Fin K, 0 < bk k → pk k = yk k) ∧
        ECE ≤ Real.sqrt REL)

theorem shift_dro_calibration_d39_witness :
    (spurDet 1 1 1 (1 / 4) (4 / 5) = 93 / 50 ∧
     grpRisk 1 1 1 (1 / 4) 1 (61 / 186) (40 / 93) = 3673 / 34596 ∧
     grpRisk 1 1 1 (1 / 4) (-1) (61 / 186) (40 / 93) = 7891 / 11532 ∧
     grpRisk 1 1 1 (1 / 4) 1 (1 / 2) 0 = 1 / 4 ∧
     grpRisk 1 1 1 (1 / 4) 1 (1 / 2) 0 <
       max (grpRisk 1 1 1 (1 / 4) 1 (61 / 186) (40 / 93))
           (grpRisk 1 1 1 (1 / 4) (-1) (61 / 186) (40 / 93))) ∧
    (let r : Fin 3 → ℝ := ![1, 3, 2]
     let Z : ℝ := ∑ g : Fin 3, Real.exp (r g / 1)
     3 - Real.log 3 ≤ Real.log (Z / 3) ∧ Real.log (Z / 3) ≤ 3) ∧
    (let C : Matrix (Fin 2) (Fin 2) ℝ := ![![4 / 5, 1 / 5], ![1 / 5, 4 / 5]]
     let Cinv : Matrix (Fin 2) (Fin 2) ℝ := ![![4 / 3, -1 / 3], ![-1 / 3, 4 / 3]]
     Cinv * C = 1 ∧ C.mulVec ![3 / 4, 1 / 4] = ![13 / 20, 7 / 20] ∧
     Cinv.mulVec ![13 / 20, 7 / 20] = ![3 / 4, 1 / 4] ∧
     (((1 / 4 : ℝ) * (1 / 4 - 0) ^ 2 + (3 / 4 : ℝ) * (1 / 4 - 1) ^ 2) -
      ((1 / 4 : ℝ) * (3 / 4 - 0) ^ 2 + (3 / 4 : ℝ) * (3 / 4 - 1) ^ 2)) = 1 / 4) ∧
    (let w : Fin 4 → ℝ := ![1 / 8, 3 / 8, 3 / 8, 1 / 8]
     let y : Fin 4 → ℝ := ![1, 0, 1, 0]
     ∑ ω : Fin 4, w ω * (![1 / 4, 1 / 4, 3 / 4, 3 / 4] ω - y ω) ^ 2 = 3 / 16 ∧
     ∑ ω : Fin 4, w ω * (![0, 0, 1, 1] ω - y ω) ^ 2 = 1 / 4 ∧
     ∑ ω : Fin 4, w ω * (![1 / 2, 1 / 2, 1 / 2, 1 / 2] ω - y ω) ^ 2 = 1 / 4)

```
