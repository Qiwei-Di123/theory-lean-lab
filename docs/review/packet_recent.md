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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `7a213b3`, committed `2027-01-01 22:24:31 +0000`)
- **Generated**: `2027-01-01 22:31 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 358 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `358` Lean files (`381,127` lines), **`2629`** public `theorem` declarations, **`1928`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=56 (Architecture) | `O`=65 (Optimizers) | `D`=58 (Dynamics & Generalization) | `M`=53 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `O61` — O61 (`O-1` | `O44 × O51` upgrade): — Stochastic & Deterministic Momentum Finite-`NS_k` Non-Convex `Muon` Convergence (`O(T^{-1/4})`) — and Sharp `β = 0` Persistent-Bias Non-Converg
*File*: `TheoryLab/NNSubRiemannian/O61MomentumFiniteNSMuon.lean` (1870 lines | 11 theorems, 19 lemmas, 8 defs)

**Definitions**: `prodProb`, `expProd`, `MomNSState`, `momNSStep`, `detMomNSRun`, `stochMomNSRun`, `asymNoiseProb`, `asymNoiseMat`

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

### `D56` — D56 (`D-1` | `D40 × D41 × D50 × D53 × D55`): — Unconditional All-`K` Staircase Global Forward-Time Picard–Lindelöf Well-Posedness, — `FULL_TARGET` Global Convergence from Zero, and
*File*: `TheoryLab/NNSubRiemannian/D56AllKStaircaseGlobalWellPosed.lean` (2182 lines | 7 theorems, 0 lemmas, 3 defs)

**Definitions**: `stairField`, `stairFieldBound`, `stairFieldLip`

```lean
theorem stairField_norm_le_closedBall {K : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {w : Fin K → ℝ} (hw : w ∈ closedBall (0 : Fin K → ℝ) R) :
    ‖stairField K w‖ ≤ stairFieldBound K R

theorem stairField_lipschitzOnWith_closedBall {K : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    LipschitzOnWith ⟨stairFieldLip K R, by unfold stairFieldLip; positivity⟩
      (stairField K) (closedBall (0 : Fin K → ℝ) R)

theorem staircase_k1_global_twosided_exists :
    ∃ w : ℝ → Fin 1 → ℝ,
      (∀ i : Fin 1, w 0 i = 0) ∧
      (∀ t : ℝ, ∀ i : Fin 1, HasDerivAt (fun τ => w τ i) (stairField 1 (w t) i) t)

theorem staircase_all_K_ge2_no_global_twosided_ode_from_zero {K : ℕ} (hK : 2 ≤ K) :
    ¬ ∃ w : ℝ → Fin K → ℝ,
      (∀ i : Fin K, w 0 i = 0) ∧
      (∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairField K (w t) i) t)

theorem staircase_all_K_gf_exists_unique_forward (K : ℕ) :
    ∃ w : ℝ → Fin K → ℝ,
      (∀ i : Fin K, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField K (w t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt w (stairField K (w t)) t) ∧
      (∀ t ≥ 0, ∀ i : Fin K,
        0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))) ∧
      (∀ u : ℝ → Fin K → ℝ, (∀ i : Fin K, u 0 i = 0) →
        (∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => u τ i) (stairField K (u t) i) (Ici 0) t) →
        ∀ t ≥ 0, u t = w t)

theorem staircase_all_K_gf_full_target (K : ℕ) :
    let B : ℝ := Real.sqrt (K : ℝ) * (1 + Real.sqrt (K : ℝ))
    let ε : ℝ := 1 / (2 * B ^ K)
    ∃ w : ℝ → Fin K → ℝ,
      (∀ i : Fin K, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField K (w t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt w (stairField K (w t)) t) ∧
      (∀ u : ℝ → Fin K → ℝ, (∀ i : Fin K, u 0 i = 0) →
        (∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => u τ i) (stairField K (u t) i) (Ici 0) t) →
        ∀ t ≥ 0, u t = w t) ∧
      (∀ t ≥ 0, ∀ i : Fin K,
        0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))) ∧
      (∀ (_ : 0 < K), 0 < ε ∧ 1 ≤ B ∧
        ∀ t ≥ stairLowerTime ε (K - 1), ∀ i : Fin K, ε ≤ w t i ∧ w t i ≤ B) ∧
      (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
        ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
          staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1)) ∧
      (∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, ∀ hK : 0 < K, w s ⟨0, hK⟩ ≤ 1) →
        ∀ s ∈ Icc (0 : ℝ) T,
          (∀ (i : Fin K) (hs : i.val + 1 < K), w s i ^ 2 / 3 ≤ w s ⟨i.val + 1, hs⟩) ∧
          (∀ (i : Fin K) (hK : 0 < K), 3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ i.val) ≤ w s i)) ∧
      (∀ hK : 0 < K, ∀ t ∈ Icc (0 : ℝ) (1 / (K : ℝ)),
        w t ⟨0, hK⟩ ≤ 1 ∧
        ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ ((K : ℝ) * t) ^ (2 ^ i.val) / (2 : ℝ) ^ i.val)

theorem d56_all_k_staircase_full_target_witness :
    (∃ w : ℝ → Fin 1 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 1 (w t) i) t) ∧
    (¬ ∃ w : ℝ → Fin 2 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 2 (w t) i) t) ∧
    (¬ ∃ w : ℝ → Fin 3 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 3 (w t) i) t) ∧
    (¬ ∃ w : ℝ → Fin 4 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 4 (w t) i) t) ∧
    (∃ w : ℝ → Fin 4 → ℝ,
      (∀ i, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField 4 (w t)) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ i : Fin 4, 0 ≤ w t i ∧ w t i ≤ 6) ∧
      (∀ t ≥ stairLowerTime (1 / 2592) 3, ∀ i : Fin 4, (1 / 2592 : ℝ) ≤ w t i ∧ w t i ≤ 6) ∧
      (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
        ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
          staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin 4, Tendsto (fun t => w t i) atTop (𝓝 1)) ∧
      (∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, w s 0 ≤ 1) →
        ∀ s ∈ Icc (0 : ℝ) T, 3 * (w s 0 / 3) ^ 8 ≤ w s 3)) ∧
    (∃ w : ℝ → Fin 5 → ℝ,
      (∀ i, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField 5 (w t)) (Ici 0) t) ∧
      w (1 / 10) 4 ≤ 1 / 1048576)

```

### `M49` — M49 (`M-5` | `M46 × M47 × M48 × C01 × E12 × O-2`): — Exact 2D Unbalanced Factored Induction-Head Dynamics: 45° `(u, v)` Decoupling, — Universal Period-2 Balancing, Hyperbola EoS Lo
*File*: `TheoryLab/NNSubRiemannian/M49FactoredUnbalancedEoSAndBalancing.lean` (1360 lines | 9 theorems, 5 lemmas, 3 defs)

**Definitions**: `factoredUVStep`, `toUV`, `fromUV`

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

### `A56` — A56 (`A-4` | `A48 × A53 × A54 × A55`): — Coupled 2D `SwiGLU` Period-2 Vieta Gate-Drift Reversal, Off-Diagonal Hessian EoS Shift, — and Strictly Attracting Coupled 2D Period-2 EoS L
*File*: `TheoryLab/NNSubRiemannian/A56SwiGLUCoupledEoSCycle.lean` (1618 lines | 9 theorems, 12 lemmas, 4 defs)

**Definitions**: `condSelAlphaDeriv`, `siluDeriv2`, `condSelHessCS`, `condSelHessSS`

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

### `O60` — O60 (`O-3` | `O53` upgrade): — Non-Delayed Bias-Corrected Stochastic `AMSGrad` Global Non-Convex Convergence, — `O(1/√T)` Tuned Rate, and Exact Bias-Corrected RKK 3-Cycle Separatio
*File*: `TheoryLab/NNSubRiemannian/O60BiasCorrectedAMSGrad.lean` (1246 lines | 5 theorems, 4 lemmas, 5 defs)

**Definitions**: `BCAmsState`, `bcAmsStep`, `bcAmsRun`, `bcAdam1D`, `bcAms1D`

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

### `D55` — D55 (`D-1` | `D40 × D41 × D50 × D52 × D53`): — All-`K` Zero-Hypothesis Global Staircase Gradient-Flow Convergence, — Uniform Two-Sided Bounds, `K`-Independent Quadratic Lower Barri
*File*: `TheoryLab/NNSubRiemannian/D55AllKStaircaseGlobalGF.lean` (1035 lines | 6 theorems, 0 lemmas, 1 defs)

**Definitions**: `stairLowerTime`

```lean
theorem staircase_all_K_gf_uniform_upper {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    ∀ t ≥ 0, ∀ i : Fin K,
      0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))

theorem staircase_all_K_gf_uniform_lower {K : ℕ} (hK : 0 < K) {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    let B : ℝ := Real.sqrt (K : ℝ) * (1 + Real.sqrt (K : ℝ))
    let ε : ℝ := 1 / (2 * B ^ K)
    0 < ε ∧ 1 ≤ B ∧
    (∀ i : Fin K, ∀ t ≥ stairLowerTime ε i.val, ε ≤ w t i ∧ w t i ≤ B) ∧
    (∀ t ≥ stairLowerTime ε (K - 1), ∀ i : Fin K, ε ≤ w t i ∧ w t i ≤ B)

theorem staircase_all_K_gf_zero_hyp_global_conv {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    (∀ t ≥ 0, ∀ i : Fin K,
      0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))) ∧
    (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
      (∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
        staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72)))) ∧
    Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
    (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1))

theorem staircase_all_K_gf_quad_lower_barrier {K : ℕ} {w : ℝ → Fin K → ℝ} {T : ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) (hT : 0 ≤ T)
    (hw0_le1 : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ hK : 0 < K, w s ⟨0, hK⟩ ≤ 1) :
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∀ (i : Fin K) (hs : i.val + 1 < K), w s i ^ 2 / 3 ≤ w s ⟨i.val + 1, hs⟩) ∧
      (∀ (i : Fin K) (hK : 0 < K), 3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ i.val) ≤ w s i)

theorem staircase_all_K_gf_double_exp_upper {K : ℕ} (hK : 0 < K) {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / (K : ℝ)),
      w t ⟨0, hK⟩ ≤ 1 ∧
      (∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ ((K : ℝ) * t) ^ (2 ^ i.val) / (2 : ℝ) ^ i.val)

theorem d55_all_k_staircase_witness :
    (∀ {w : ℝ → Fin 4 → ℝ},
      (∀ t : ℝ, ∀ i : Fin 4, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 4, w 0 i = 0) →
      (∀ t ≥ 0, ∀ i : Fin 4, 0 ≤ w t i ∧ w t i ≤ 6) ∧
      (∀ t ≥ stairLowerTime (1 / 2592) 3, ∀ i : Fin 4, (1 / 2592 : ℝ) ≤ w t i ∧ w t i ≤ 6) ∧
      (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
        (∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
          staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72)))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin 4, Tendsto (fun t => w t i) atTop (𝓝 1)) ∧
      (∀ T ≥ 0, (∀ s ∈ Set.Icc (0 : ℝ) T, w s 0 ≤ 1) →
        ∀ s ∈ Set.Icc (0 : ℝ) T, 3 * (w s 0 / 3) ^ 8 ≤ w s 3)) ∧
    (∀ {w : ℝ → Fin 5 → ℝ},
      (∀ t : ℝ, ∀ i : Fin 5, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 5, w 0 i = 0) →
      w (1 / 10) 4 ≤ 1 / 1048576)

```
