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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `8e7cdb8`, committed `2026-12-28 07:54:10 +0000`)
- **Generated**: `2026-12-28 07:58 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 227 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `227` Lean files (`171,197` lines), **`1422`** public `theorem` declarations, **`624`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=48 (Architecture) | `O`=49 (Optimizers) | `D`=48 (Dynamics & Generalization) | `M`=49 (Macro Effective Theory) | Base=2

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `M50` — M50 (`M-15` | NEW Level-2 Frontier: High-Dimensional Sparsity, Compressed Sensing (`NSP iff` / `RIP`), Lasso Fast Rate & Nuclear-Norm SVT)
*File*: `TheoryLab/NNSubRiemannian/M50SparseRecoveryRIPLassoAndNuclearSVT.lean` (1950 lines | 4 theorems, 16 lemmas, 10 defs)

**Definitions**: `l1Norm`, `l2Norm`, `supp`, `softThresh`, `HasRIP`, `lassoObj`, `frobInner`, `symNucNorm`, `symOpNorm`, `svtSym`

```lean
theorem nsp_iff_and_rip_recovery :
    (∀ {m d : ℕ} (A : Fin m → Fin d → ℝ) (s : ℕ),
      (∀ xstar : Fin d → ℝ, (supp xstar).card ≤ s →
        ∀ h : Fin d → ℝ, h ≠ 0 → (∀ i, ∑ j, A i j * h j = 0) →
          l1Norm xstar < l1Norm (xstar + h)) ↔
      (∀ S : Finset (Fin d), S.card ≤ s →
        ∀ h : Fin d → ℝ, h ≠ 0 → (∀ i, ∑ j, A i j * h j = 0) →
          ∑ j ∈ S, |h j| < ∑ j ∈ Sᶜ, |h j|)) ∧
    (∀ {m d : ℕ} (A : Fin m → Fin d → ℝ) (s : ℕ) {ρ : ℝ}, 0 ≤ ρ → ρ < 1 →
      (∀ S : Finset (Fin d), S.card ≤ s →
        ∀ h : Fin d → ℝ, (∀ i, ∑ j, A i j * h j = 0) →
          ∑ j ∈ S, |h j| ≤ ρ * ∑ j ∈ Sᶜ, |h j|) →
      ∀ (x xhat : Fin d → ℝ),
        (∀ i, ∑ j, A i j * xhat j = ∑ j, A i j * x j) →
        l1Norm xhat ≤ l1Norm x →
        ∀ S : Finset (Fin d), S.card ≤ s →
          l1Norm (xhat - x) ≤ (2 * (1 + ρ) / (1 - ρ)) * ∑ j ∈ Sᶜ, |x j|) ∧
    (∀ {m d : ℕ} (A : Fin m → Fin d → ℝ) {s : ℕ} {δ : ℝ}, HasRIP A (2 * s) δ →
      ∀ u v : Fin d → ℝ, (supp u).card ≤ s → (supp v).card ≤ s →
        Disjoint (supp u) (supp v) →
        |∑ i : Fin m, (∑ j : Fin d, A i j * u j) * (∑ j : Fin d, A i j * v j)| ≤
          δ * l2Norm u * l2Norm v) ∧
    (∀ {m d : ℕ} (A : Fin m → Fin d → ℝ) {s : ℕ} {δ : ℝ}, 0 < s →
      HasRIP A (2 * s) δ → δ < Real.sqrt 2 - 1 →
      let ρ := δ * Real.sqrt 2 / (1 - δ)
      0 ≤ ρ ∧ ρ < 1 ∧
      (∀ S : Finset (Fin d), S.card ≤ s →
        ∀ h : Fin d → ℝ, (∀ i, ∑ j, A i j * h j = 0) →
          ∑ j ∈ S, |h j| ≤ ρ * ∑ j ∈ Sᶜ, |h j|) ∧
      (∀ xstar : Fin d → ℝ, (supp xstar).card ≤ s →
        ∀ xhat : Fin d → ℝ, (∀ i, ∑ j, A i j * xhat j = ∑ j, A i j * xstar j) →
          l1Norm xhat ≤ l1Norm xstar → xhat = xstar))

theorem lasso_re_rate_and_irrepresentable :
    (∀ {τ z : ℝ}, 0 ≤ τ →
      (∀ β : ℝ, (1 / 2 : ℝ) * (softThresh τ z - z) ^ 2 + τ * |softThresh τ z| ≤
          (1 / 2 : ℝ) * (β - z) ^ 2 + τ * |β| ∧
        ((1 / 2 : ℝ) * (softThresh τ z - z) ^ 2 + τ * |softThresh τ z| =
          (1 / 2 : ℝ) * (β - z) ^ 2 + τ * |β| → β = softThresh τ z)) ∧
      |softThresh τ z - z| ≤ τ) ∧
    (∀ {m d : ℕ} (X : Fin m → Fin d → ℝ) (y : Fin m → ℝ) {lam : ℝ}, 0 ≤ lam →
      ∀ (β : Fin d → ℝ) (S : Finset (Fin d)),
        let g : Fin d → ℝ := fun j => ∑ i : Fin m, X i j * (∑ k : Fin d, X i k * β k - y i)
        (∀ j, |g j| ≤ lam) →
        (∀ j, β j ≠ 0 → g j = -lam * (if 0 ≤ β j then 1 else -1)) →
        (∀ β' : Fin d → ℝ, lassoObj X y lam β ≤ lassoObj X y lam β') ∧
        ((∀ j ∉ S, |g j| < lam) → (∀ j ∉ S, β j = 0) →
          ∀ β' : Fin d → ℝ, (∀ β'', lassoObj X y lam β' ≤ lassoObj X y lam β'') →
            ∀ j ∉ S, β' j = 0)) ∧
    (∀ {m d : ℕ} (X : Fin m → Fin d → ℝ) (βstar ε : Fin d → ℝ) (r_eps : Fin m → ℝ)
        {lam κ : ℝ}, 0 < lam → 0 < κ →
      let y : Fin m → ℝ := fun i => ∑ j : Fin d, X i j * βstar j + r_eps i
      let S := supp βstar
      (∀ j, |∑ i : Fin m, X i j * r_eps i| ≤ lam / 2) →
      ∀ βhat : Fin d → ℝ, (∀ β', lassoObj X y lam βhat ≤ lassoObj X y lam β') →
        let h : Fin d → ℝ := βhat - βstar
        (∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 + lam * ∑ j ∈ Sᶜ, |h j| ≤
          3 * lam * ∑ j ∈ S, |h j|) ∧
        ((κ * ∑ j ∈ S, (h j) ^ 2 ≤ ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2) →
          ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 ≤ 9 * (S.card : ℝ) * lam ^ 2 / κ ∧
          l1Norm h ≤ 12 * (S.card : ℝ) * lam / κ)) ∧
    (∀ {m d : ℕ} (X : Fin m → Fin d → ℝ) (S : Finset (Fin d))
        (βstar : Fin d → ℝ) (r_eps : Fin m → ℝ) {lam : ℝ}, 0 < lam →
      let y : Fin m → ℝ := fun i => ∑ j : Fin d, X i j * βstar j + r_eps i
      let z : Fin d → ℝ := fun j => if 0 < βstar j then 1 else -1
      (∀ j ∉ S, βstar j = 0) →
      (∀ j ∈ S, βstar j ≠ 0) →
      (∀ u : Fin d → ℝ, (∀ j ∉ S, u j = 0) → (∀ i, ∑ j, X i j * u j = 0) → u = 0) →
      ∀ βtilde : Fin d → ℝ,
        (∀ j ∉ S, βtilde j = 0) →
        (∀ j ∈ S, ∑ i : Fin m, X i j * (∑ k : Fin d, X i k * (βtilde k - βstar k)) =
          ∑ i : Fin m, X i j * r_eps i - lam * z j) →
        (∀ j ∈ S, |βtilde j - βstar j| < |βstar j|) →
        (∀ j ∉ S, |∑ i : Fin m, X i j * (∑ k : Fin d, X i k * (βtilde k - βstar k) - r_eps i)| < lam) →
        ((∀ j ∈ S, (0 < βstar j → 0 < βtilde j) ∧ (βstar j < 0 → βtilde j < 0)) ∧
         (∀ β' : Fin d → ℝ, lassoObj X y lam βtilde ≤ lassoObj X y lam β' ∧
           (lassoObj X y lam β' = lassoObj X y lam βtilde → β' = βtilde)))) ∧
    (∀ {m d : ℕ} (X : Fin m → Fin d → ℝ) (S : Finset (Fin d))
        (βstar βhat : Fin d → ℝ) {lam : ℝ}, 0 < lam →
      let y : Fin m → ℝ := fun i => ∑ j : Fin d, X i j * βstar j
      let z : Fin d → ℝ := fun j => if 0 < βhat j then 1 else -1
      (∀ j ∉ S, βstar j = 0) → (∀ j ∉ S, βhat j = 0) → (∀ j ∈ S, βhat j ≠ 0) →
      (∀ β', lassoObj X y lam βhat ≤ lassoObj X y lam β') →
      ∀ (j : Fin d) (w : Fin d → ℝ), j ∉ S → (∀ k ∉ S, w k = 0) →
        (∀ k ∈ S, ∑ i : Fin m, X i k * (∑ l : Fin d, X i l * w l) =
          ∑ i : Fin m, X i k * X i j) →
        |∑ k ∈ S, w k * z k| ≤ 1)

theorem nuclear_norm_duality_and_svt :
    (∀ {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (hB : B.IsHermitian),
      |frobInner M B| ≤ symNucNorm M hM * symOpNorm B hB) ∧
    (∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian),
      ∃ (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian),
        symOpNorm D hD ≤ 1 ∧ frobInner M D = symNucNorm M hM) ∧
    (∀ {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian),
      let X := svtSym τ M hM
      let hX : X.IsHermitian := sym_orth_diag_isHerm _ _
      symNucNorm X hX = ∑ i : Fin n, |softThresh τ (hM.eigenvalues i)| ∧
      ∀ (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.IsHermitian),
        (1 / 2 : ℝ) * frobInner (X - M) (X - M) + τ * symNucNorm X hX ≤
          (1 / 2 : ℝ) * frobInner (Y - M) (Y - M) + τ * symNucNorm Y hY ∧
        ((1 / 2 : ℝ) * frobInner (X - M) (X - M) + τ * symNucNorm X hX =
          (1 / 2 : ℝ) * frobInner (Y - M) (Y - M) + τ * symNucNorm Y hY → Y = X))

theorem sparse_rip_lasso_svt_m50_witness :
    ((2 / 5 : ℝ) < Real.sqrt 2 - 1 ∧
      (2 / 5 : ℝ) * Real.sqrt 2 / (1 - 2 / 5) < 1) ∧
    (let X : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![0, 0]]
     let S : Finset (Fin 2) := {0}
     let βstar : Fin 2 → ℝ := ![1, 0]
     ∀ (lam : ℝ), 0 < lam → ∀ (βhat : Fin 2 → ℝ),
       βhat 1 = 0 → 0 < βhat 0 →
       ¬(∀ β' : Fin 2 → ℝ,
         lassoObj X (fun i => ∑ j, X i j * βstar j) lam βhat ≤
         lassoObj X (fun i => ∑ j, X i j * βstar j) lam β')) ∧
    (let M : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 3], ![3, 0]]
     let hM : M.IsHermitian

```

### `O50` — O50 (`O-14` | NEW Level-2 Frontier: Conic/LP Duality, Zero-Sum Minimax, Submodular `(1 - 1/e)` & Adversarial `ℓ_p`–`ℓ_q` Duality)
*File*: `TheoryLab/NNSubRiemannian/O50FarkasMinimaxSubmodularAndAdversarial.lean` (1770 lines | 4 theorems, 16 lemmas, 6 defs)

**Definitions**: `inSimplex`, `inCone`, `IsNormMonoSubmod`, `l1Norm`, `l2Norm`, `linfNorm`

```lean
theorem minimax_and_lp_duality :
    (∀ {m n : ℕ}, 0 < m → 0 < n → ∀ (A : Fin m → Fin n → ℝ),
      ∃ (xstar : Fin n → ℝ) (ystar : Fin m → ℝ) (v : ℝ),
        inSimplex xstar ∧ inSimplex ystar ∧
        (∀ i : Fin m, v ≤ ∑ j : Fin n, A i j * xstar j) ∧
        (∀ j : Fin n, ∑ i : Fin m, ystar i * A i j ≤ v) ∧
        (∀ x : Fin n → ℝ, inSimplex x → ∃ i : Fin m, ∑ j : Fin n, A i j * x j ≤ v) ∧
        (∀ y : Fin m → ℝ, inSimplex y → ∃ j : Fin n, v ≤ ∑ i : Fin m, y i * A i j) ∧
        (∀ (x' : Fin n → ℝ) (y' : Fin m → ℝ) (v' : ℝ),
          inSimplex x' → inSimplex y' →
          (∀ i, v' ≤ ∑ j, A i j * x' j) →
          (∀ j, ∑ i, y' i * A i j ≤ v') → v' = v)) ∧
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
        (x : Fin n → ℝ) (y : Fin m → ℝ),
      (∀ j, 0 ≤ x j) → (∀ i, b i ≤ ∑ j, A i j * x j) →
      (∀ i, 0 ≤ y i) → (∀ j, ∑ i, A i j * y i ≤ c j) →
      (∑ j, c j * x j - ∑ i, b i * y i =
        ∑ i, y i * (∑ j, A i j * x j - b i) +
        ∑ j, x j * (c j - ∑ i, A i j * y i)) ∧
      (∑ i, b i * y i ≤ ∑ j, c j * x j) ∧
      (∑ j, c j * x j = ∑ i, b i * y i ↔
        (∀ i, y i * (∑ j, A i j * x j - b i) = 0) ∧
        (∀ j, x j * (c j - ∑ i, A i j * y i) = 0))) ∧
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ),
      let K : (Fin n ⊕ Fin m ⊕ Unit) → (Fin n ⊕ Fin m ⊕ Unit) → ℝ := fun p q =>
        match p, q with
        | Sum.inl j, Sum.inr (Sum.inl i) => -A i j
        | Sum.inl j, Sum.inr (Sum.inr ()) => c j
        | Sum.inr (Sum.inl i), Sum.inl j => A i j
        | Sum.inr (Sum.inl i), Sum.inr (Sum.inr ()) => -b i
        | Sum.inr (Sum.inr ()), Sum.inl j => -c j
        | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl i) => b i
        | _, _ => 0
      (∀ p q, K p q = -K q p) ∧
      (∀ w : Fin n ⊕ Fin m ⊕ Unit → ℝ,
        (∀ p, 0 ≤ w p) → (∀ p, 0 ≤ ∑ q, K p q * w q) →
        (∀ p, 0 < w p + ∑ q, K p q * w q) →
        0 < w (Sum.inr (Sum.inr ())) →
        let t := w (Sum.inr (Sum.inr ()))
        let xstar : Fin n → ℝ := fun j => w (Sum.inl j) / t
        let ystar : Fin m → ℝ := fun i => w (Sum.inr (Sum.inl i)) / t
        (∀ j, 0 ≤ xstar j) ∧ (∀ i, b i ≤ ∑ j, A i j * xstar j) ∧
        (∀ i, 0 ≤ ystar i) ∧ (∀ j, ∑ i, A i j * ystar i ≤ c j) ∧
        (∑ j, c j * xstar j = ∑ i, b i * ystar i) ∧
        (∀ i, 0 < ystar i + (∑ j, A i j * xstar j - b i)) ∧
        (∀ j, 0 < xstar j + (c j - ∑ i, A i j * ystar i)))) ∧
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ),
      (∃ x₀ : Fin n → ℝ, (∀ j, 0 ≤ x₀ j) ∧ ∀ i, b i ≤ ∑ j, A i j * x₀ j) →
      (∃ y₀ : Fin m → ℝ, (∀ i, 0 ≤ y₀ i) ∧ ∀ j, ∑ i, A i j * y₀ i ≤ c j) →
      ∃ (xstar : Fin n → ℝ) (ystar : Fin m → ℝ),
        (∀ j, 0 ≤ xstar j) ∧ (∀ i, b i ≤ ∑ j, A i j * xstar j) ∧
        (∀ i, 0 ≤ ystar i) ∧ (∀ j, ∑ i, A i j * ystar i ≤ c j) ∧
        (∑ j, c j * xstar j = ∑ i, b i * ystar i) ∧
        (∀ i, 0 < ystar i + (∑ j, A i j * xstar j - b i)) ∧
        (∀ j, 0 < xstar j + (c j - ∑ i, A i j * ystar i)))

theorem submodular_greedy_and_curvature_bound {Ω : Type*} [DecidableEq Ω]
    (f : Finset Ω → ℝ) (hf : IsNormMonoSubmod f) {k : ℕ} (hk : 0 < k)
    (Sstar : Finset Ω) (hcard : Sstar.card ≤ k) :
    (∀ (S : ℕ → Finset Ω), S 0 = ∅ → (∀ t, S t ⊆ S (t + 1)) →
      (∀ t < k, ∀ e : Ω, f (insert e (S t)) - f (S t) ≤ f (S (t + 1)) - f (S t)) →
      (1 - (1 - 1 / (k : ℝ)) ^ k) * f Sstar ≤ f (S k) ∧
      (1 - Real.exp (-1)) * f Sstar ≤ f (S k)) ∧
    (∀ {c : ℝ}, 0 < c → c ≤ 1 →
      (∀ (S : Finset Ω) (e : Ω), e ∉ S → (1 - c) * f {e} ≤ f (insert e S) - f S) →
      ∀ (S : ℕ → Finset Ω) (e : ℕ → Ω), S 0 = ∅ →
        (∀ j, S (j + 1) = insert (e j) (S j)) → (∀ j, e j ∉ S j) →
        (∀ t < k, ∀ x : Ω, f (insert x (S t)) - f (S t) ≤ f (S (t + 1)) - f (S t)) →
        Disjoint (S k) Sstar →
        (1 / c) * (1 - (1 - c / (k : ℝ)) ^ k) * f Sstar ≤ f (S k) ∧
        (1 / c) * (1 - Real.exp (-c)) * f Sstar ≤ f (S k)) ∧
    ((∀ (S : Finset Ω) (x : Ω), x ∉ S → f (insert x S) - f S = f {x}) →
      ∀ (S : ℕ → Finset Ω) (e : ℕ → Ω), S 0 = ∅ →
        (∀ j, S (j + 1) = insert (e j) (S j)) → (∀ j, e j ∉ S j) →
        (∀ t < k, ∀ x : Ω, f (insert x (S t)) - f (S t) ≤ f (S (t + 1)) - f (S t)) →
        f Sstar ≤ f (S k))

theorem adversarial_lp_lq_duality :
    (∀ {n : ℕ} (w : Fin n → ℝ) {ε : ℝ}, 0 ≤ ε →
      (∀ δ : Fin n → ℝ, linfNorm δ ≤ ε → ∑ j, w j * δ j ≤ ε * l1Norm w) ∧
      (∃ δ : Fin n → ℝ, linfNorm δ ≤ ε ∧ ∑ j, w j * δ j = ε * l1Norm w)) ∧
    (∀ {n : ℕ} (w : Fin n → ℝ) {ε : ℝ}, 0 ≤ ε →
      (∀ δ : Fin n → ℝ, l2Norm δ ≤ ε → ∑ j, w j * δ j ≤ ε * l2Norm w) ∧
      (∃ δ : Fin n → ℝ, l2Norm δ ≤ ε ∧ ∑ j, w j * δ j = ε * l2Norm w)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (w : Fin n → ℝ) {ε : ℝ}, 0 ≤ ε →
      (∀ δ : Fin n → ℝ, l1Norm δ ≤ ε → ∑ j, w j * δ j ≤ ε * linfNorm w) ∧
      (∃ δ : Fin n → ℝ, l1Norm δ ≤ ε ∧ ∑ j, w j * δ j = ε * linfNorm w)) ∧
    (∀ {n : ℕ} (ℓ : ℝ → ℝ), Antitone ℓ → ∀ (w x : Fin n → ℝ) (b y ε : ℝ),
      (y = 1 ∨ y = -1) → 0 ≤ ε →
      IsGreatest ((fun δ : Fin n → ℝ => ℓ (y * (∑ j, w j * (x j + δ j) + b))) ''
          {δ | linfNorm δ ≤ ε})
        (ℓ (y * (∑ j, w j * x j + b) - ε * l1Norm w)) ∧
      IsGreatest ((fun δ : Fin n → ℝ => ℓ (y * (∑ j, w j * (x j + δ j) + b))) ''
          {δ | l2Norm δ ≤ ε})
        (ℓ (y * (∑ j, w j * x j + b) - ε * l2Norm w)) ∧
      (0 < n →
        IsGreatest ((fun δ : Fin n → ℝ => ℓ (y * (∑ j, w j * (x j + δ j) + b))) ''
            {δ | l1Norm δ ≤ ε})
          (ℓ (y * (∑ j, w j * x j + b) - ε * linfNorm w))))

theorem duality_submodular_adv_o50_witness :
    (let A : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![-1, 1]]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     inSimplex p ∧
     (∀ i : Fin 2, (0 : ℝ) ≤ ∑ j : Fin 2, A i j * p j) ∧
     (∀ j : Fin 2, ∑ i : Fin 2, p i * A i j ≤ 0) ∧
     (∀ (x' y' : Fin 2 → ℝ) (v' : ℝ), inSimplex x' → inSimplex y' →
       (∀ i, v' ≤ ∑ j, A i j * x' j) → (∀ j, ∑ i, y' i * A i j ≤ v') → v' = 0)) ∧
    (let cov : Fin 3 → Finset (Fin 4) := ![{0, 2}, {0, 1}, {2, 3}]
     let f : Finset (Fin 3) → ℝ := fun S => ((S.biUnion cov).card : ℝ) / 4
     IsNormMonoSubmod f ∧
     f ({0, 1} : Finset (Fin 3)) = 3 / 4 ∧
     f ({1, 2} : Finset (Fin 3)) = 1 ∧
     f ({0, 1} : Finset (Fin 3)) = (1 - (1 - 1 / (2 : ℝ)) ^ 2) * f ({1, 2} : Finset (Fin 3))) ∧
    (∀ d : ℕ, 0 < d →
      let w : Fin d → ℝ := fun _ => 1
      l1Norm w = (d : ℝ) ∧ l2Norm w = Real.sqrt (d : ℝ) ∧ linfNorm w = 1 ∧
      l1Norm w = Real.sqrt (d : ℝ) * l2Norm w ∧
      (2 ≤ d → l2Norm w < l1Norm w))

```

### `D49` — D49 — Ergodic Theory (Kac, Koopman, Weyl), Robbins–Monro `O(1/t)` & TD(0) On- vs. Off-Policy Dichotomy (`D-14`)
*File*: `TheoryLab/NNSubRiemannian/D49ErgodicWeylRobbinsMonroAndTD0.lean` (774 lines | 4 theorems, 3 lemmas, 2 defs)

**Definitions**: `firstRet`, `ergodicAvg`

```lean
theorem kac_lemma_and_poincare_recurrence {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (A : Finset Ω) :
    (∀ x ∈ A, 1 ≤ firstRet e A x ∧ firstRet e A x ≤ Fintype.card Ω ∧
      e^[firstRet e A x] x ∈ A) ∧
    (letI

theorem koopman_mean_ergodic_and_weyl_equidistribution :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (U : E →ₗᵢ[ℝ] E) (f : E),
      ∃ p h : E, U p = p ∧ f = p + (h - U h) ∧ inner ℝ p (h - U h) = 0 ∧
        (∀ N : ℕ, 0 < N → ‖ergodicAvg U N f - p‖ ≤ 2 * ‖h‖ / (N : ℝ)) ∧
        Tendsto (fun N => ergodicAvg U N f) atTop (𝓝 p)) ∧
    (∀ (α : ℝ) (k : ℤ), Irrational α → k ≠ 0 →
      Real.sin (Real.pi * (k : ℝ) * α) ≠ 0 ∧
      (∀ N : ℕ, 0 < N →
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) * (α : ℂ))‖ ≤
          1 / ((N : ℝ) * |Real.sin (Real.pi * (k : ℝ) * α)|)) ∧
      Tendsto (fun N : ℕ =>
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) * (α : ℂ))‖) atTop (𝓝 0)) ∧
    (∀ (p : ℤ) (q : ℕ), 0 < q → ∀ N : ℕ, 0 < N →
      ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (n : ℂ) * ((p : ℂ) / (q : ℂ)))‖ = 1)

theorem robbins_monro_and_td0_dichotomy :
    (∀ (e : ℕ → ℝ) (c L σ α t₀ : ℝ),
      0 < c → 0 ≤ σ → 0 < α → 1 ≤ t₀ → 1 < 2 * c * α → 2 * c * α ≤ t₀ →
      L ^ 2 * α ^ 2 ≤ ((2 * c * α - 1) / 2) * t₀ →
      (∀ t, 0 ≤ e t) →
      (∀ t, e (t + 1) ≤ (1 - 2 * c * (α / ((t : ℝ) + t₀)) + L ^ 2 * (α / ((t : ℝ) + t₀)) ^ 2) * e t + (α / ((t : ℝ) + t₀)) ^ 2 * σ ^ 2) →
      let C := max (t₀ * e 0) (4 * α ^ 2 * σ ^ 2 / (2 * c * α - 1))
      ∀ t : ℕ, e t ≤ C / ((t : ℝ) + t₀)) ∧
    (∀ (e η : ℕ → ℝ) (c σ : ℝ),
      0 < c → 0 ≤ σ →
      (∀ t, 0 ≤ e t) →
      (∀ t, 0 ≤ η t ∧ c * η t ≤ 1) →
      Tendsto η atTop (𝓝 0) →
      Tendsto (fun T => ∑ t ∈ Finset.range T, η t) atTop atTop →
      (∀ t, e (t + 1) ≤ (1 - c * η t) * e t + (η t) ^ 2 * σ ^ 2) →
      Tendsto e atTop (𝓝 0)) ∧
    (∀ {n : ℕ} (P : Fin n → Fin n → ℝ) (π v : Fin n → ℝ) (γ : ℝ),
      (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
      (∀ i, 0 ≤ π i) → (∀ j, ∑ i, π i * P i j = π j) →
      0 ≤ γ → γ < 1 →
      (1 - γ) * ∑ i, π i * (v i) ^ 2 ≤ ∑ i, π i * v i * (v i - γ * ∑ j, P i j * v j) ∧
      ∑ i, π i * (γ * ∑ j, P i j * v j) ^ 2 ≤ γ ^ 2 * ∑ i, π i * (v i) ^ 2 ∧
      ∀ {d : ℕ} (Φ : Fin n → Fin d → ℝ) (θ : Fin d → ℝ) (η μ L_TD : ℝ),
        0 ≤ η →
        μ * ∑ a, (θ a) ^ 2 ≤ ∑ i, π i * (∑ a, Φ i a * θ a) ^ 2 →
        let g : Fin d → ℝ := fun a =>
          ∑ i, π i * Φ i a * ((∑ b, Φ i b * θ b) - γ * ∑ j, P i j * (∑ b, Φ j b * θ b))
        ∑ a, (g a) ^ 2 ≤ L_TD ^ 2 * ∑ a, (θ a) ^ 2 →
        ∑ a, (θ a - η * g a) ^ 2 ≤ (1 - 2 * η * μ * (1 - γ) + η ^ 2 * L_TD ^ 2) * ∑ a, (θ a) ^ 2) ∧
    (∀ (γ η θ₀ : ℝ) (θ : ℕ → ℝ),
      1 / 2 < γ → 0 < η → θ₀ ≠ 0 → θ 0 = θ₀ →
      (∀ t, θ (t + 1) = θ t + η * 1 * (γ * (2 * θ t) - 1 * θ t)) →
      (∀ t, θ t = (1 + η * (2 * γ - 1)) ^ t * θ₀) ∧
      Tendsto (fun t => |θ t|) atTop atTop)

theorem ergodic_rm_td0_d49_witness :
    (let e : ZMod 3 ≃ ZMod 3 := Equiv.addRight 1
     let A : Finset (ZMod 3) := {0, 2}
     ∑ x ∈ A, firstRet e A x = 3 ∧
     (∑ x ∈ A, (firstRet e A x : ℝ)) / (A.card : ℝ) = 3 / 2) ∧
    (let U : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
       { toFun

```

### `A49` — A49 — Harmonic Analysis, Circulant/CNN Equivariance, Donoho–Stark Uncertainty, Aliasing & Haar/FNO (`A-14`)
*File*: `TheoryLab/NNSubRiemannian/A49HarmonicCirculantAliasingAndHaar.lean` (1267 lines | 4 theorems, 18 lemmas, 16 defs)

**Definitions**: `eChar`, `dft`, `idft`, `circConv`, `shift1`, `zSuppCard`, `diracComb`, `subSample`, `fnoProj`, `nerfEnc`, `nerfDot`, `haarCoarse`, `haarDetail`, `haarSynth`, `haarPyramidDetailEnergy`, `haarPyramidRoot`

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

### `M48` — M48 (`M-14` | NEW Level-2 Frontier: Martingales, Ville/E-Values & Sharp Concentration)
*File*: `TheoryLab/NNSubRiemannian/M48MartingalesVilleAndConcentration.lean` (1826 lines | 4 theorems, 21 lemmas, 15 defs)

**Definitions**: `fExp`, `fProb`, `fiber`, `condExp`, `Adapted`, `Refines`, `IsMartingale`, `IsSupermartingale`, `IsSubmartingale`, `IsStoppingTime`, `hitTime`, `prodWeight`, `exposureTag`, `margExp`, `kellyLogGrowth`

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

### `O48` — O48 (`O-13` | NEW Level-2 Frontier: Constrained Optimization, KKT, Self-Concordant Barriers & Frank–Wolfe)
*File*: `TheoryLab/NNSubRiemannian/O48KKTSelfConcordanceAndFrankWolfe.lean` (1296 lines | 4 theorems, 7 lemmas, 6 defs)

**Definitions**: `lagrangian`, `IsKKTSaddle`, `exactL1Penalty`, `quadL2Penalty`, `IsSelfConcordant1D`, `scOmega`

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
