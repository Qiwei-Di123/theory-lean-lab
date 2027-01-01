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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `77365c8`, committed `2027-01-01 06:24:42 +0000`)
- **Generated**: `2027-01-01 06:29 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 330 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `330` Lean files (`349,680` lines), **`2391`** public `theorem` declarations, **`1757`** public `lemma` declarations, **`1`** audited real paper(s) (`10` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=49 (Architecture) | `O`=57 (Optimizers) | `D`=52 (Dynamics & Generalization) | `M`=46 (Macro Effective Theory) | Base=95

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `D50` — D50 (`D-1` | `D38 × D40 × D41`): — Universal `K`-Independent Staircase Balance-PL Inequality, — All-`K` Front-Advancement & `O(K)`-Time Global Exponential Gradient-Flow Convergence
*File*: `TheoryLab/NNSubRiemannian/D50AllKStaircaseBalancePLAndEscape.lean` (598 lines | 8 theorems, 3 lemmas, 0 defs)

```lean
theorem staircase_balance_pl_all_K {K : ℕ} (α w : Fin K → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i : Fin K, |w i| ≤ B) :
    ∑ m : Fin K, (α m - prefixProdW w m.val) ^ 2 * prefixProdW w m.val ^ 2 ≤
      4 * B ^ 2 * ∑ i : Fin K, stairNegGrad α w i ^ 2

theorem staircase_K_indep_pl_of_floor {K : ℕ} (α w : Fin K → ℝ) {B c : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c)
    (hw : ∀ i : Fin K, |w i| ≤ B)
    (hp : ∀ m : Fin K, c ≤ |prefixProdW w m.val|) :
    c ^ 2 / (2 * B ^ 2) * staircaseLoss α w ≤ ∑ i : Fin K, stairNegGrad α w i ^ 2 ∨ B = 0

theorem staircase_K_indep_pl_pos {K : ℕ} (α w : Fin K → ℝ) {B c : ℝ}
    (hB : 0 < B) (hc : 0 < c)
    (hw : ∀ i : Fin K, |w i| ≤ B)
    (hp : ∀ m : Fin K, c ≤ |prefixProdW w m.val|) :
    c ^ 2 / (2 * B ^ 2) * staircaseLoss α w ≤ ∑ i : Fin K, stairNegGrad α w i ^ 2

theorem staircase_prefix_front_lower {K : ℕ} {w : Fin K → ℝ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hw : ∀ i : Fin K, 0 ≤ w i)
    (r : Fin K)
    (hprev : ∀ m : Fin K, m.val < r.val → c ≤ prefixProdW w m.val)
    (htail : ∀ m : Fin K, r.val ≤ m.val → prefixProdW w m.val ≤ 1)
    (hr_lt : prefixProdW w r.val < c) :
    c * (1 - c) ≤ stairNegGrad (fun _ => 1) w r ∧
    c ^ 2 * (1 - c) ^ 2 ≤ ∑ i : Fin K, stairNegGrad (fun _ => 1) w i ^ 2

theorem staircase_all_K_global_gf_exp_conv {K : ℕ} (hK : 0 < K) {B : ℝ} (hB : 1 ≤ B)
    {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hbound : ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ B)
    (htail : ∀ t ≥ 0, ∀ r : Fin K, prefixProdW (w t) r.val < 1 / 2 →
      ∀ m : Fin K, r.val ≤ m.val → prefixProdW (w t) m.val ≤ 1) :
    let L : ℝ → ℝ := fun t => staircaseLoss (fun _ => 1) (w t)
    AntitoneOn L (Set.Ici 0) ∧
    (∃ T : ℝ, 0 ≤ T ∧ T ≤ 64 * B ^ 2 * L 0 ∧
      L T ≤ 1 / 8 ∧
      (∀ t ≥ T, L t ≤ (1 / 8 : ℝ) * Real.exp (-((t - T) / (8 * B ^ 2)))) ∧
      Tendsto L atTop (nhds 0) ∧
      (∀ i : Fin K, Tendsto (fun t => w t i) atTop (nhds 1)))

theorem staircase_all_K_gf_balance_ordering {K : ℕ} {w : ℝ → Fin K → ℝ}
    (h0 : w 0 = 0)
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) :
    (∀ t ≥ 0, staircaseLoss (fun _ => 1) (w t) ≤ (K : ℝ) / 2 ∧
      ∀ m : Fin K, |prefixProdW (w t) m.val| ≤ 1 + Real.sqrt K) ∧
    (∀ (T : ℝ) (i : Fin K) (hnext : i.val + 1 < K),
      (∀ τ ∈ Set.Icc 0 T, 0 ≤ prefixProdW (w τ) i.val ∧ prefixProdW (w τ) i.val ≤ 1) →
      ∀ t ∈ Set.Icc 0 T, w t ⟨i.val + 1, hnext⟩ ^ 2 ≤ w t i ^ 2)

theorem staircase_all_K_sublevel_box {K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (w : Fin K → ℝ)
    (hL : staircaseLoss (fun _ => 1) w ≤ δ ^ 2 / 2) (m : Fin K) :
    1 - δ ≤ prefixProdW w m.val ∧ prefixProdW w m.val ≤ 1 + δ

theorem d50_all_k_staircase_witness :
    (∀ (w4 : Fin 4 → ℝ), (∀ i, |w4 i| ≤ 6 / 5) → (∀ m : Fin 4, 1 / 2 ≤ |prefixProdW w4 m.val|) →
      (25 / 288 : ℝ) * staircaseLoss (fun _ => 1) w4 ≤ ∑ i : Fin 4, stairNegGrad (fun _ => 1) w4 i ^ 2) ∧
    (∀ (w8 : Fin 8 → ℝ), (∀ i, |w8 i| ≤ 6 / 5) → (∀ m : Fin 8, 1 / 2 ≤ |prefixProdW w8 m.val|) →
      (25 / 288 : ℝ) * staircaseLoss (fun _ => 1) w8 ≤ ∑ i : Fin 8, stairNegGrad (fun _ => 1) w8 i ^ 2) ∧
    (∀ (w20 : Fin 20 → ℝ), (∀ i, |w20 i| ≤ 6 / 5) → (∀ m : Fin 20, 1 / 2 ≤ |prefixProdW w20 m.val|) →
      (25 / 288 : ℝ) * staircaseLoss (fun _ => 1) w20 ≤ ∑ i : Fin 20, stairNegGrad (fun _ => 1) w20 i ^ 2) ∧
    ((1 / 4 : ℝ) ≤ stairNegGrad (fun _ => 1) (![1, 1, 0, 0] : Fin 4 → ℝ) 2 ∧
     (1 / 16 : ℝ) ≤ ∑ i : Fin 4, stairNegGrad (fun _ => 1) (![1, 1, 0, 0] : Fin 4 → ℝ) i ^ 2) ∧
    (∀ (w4 : Fin 4 → ℝ), staircaseLoss (fun _ => 1) w4 ≤ 1 / 8 →
      ∀ m : Fin 4, 1 / 2 ≤ prefixProdW w4 m.val ∧ prefixProdW w4 m.val ≤ 3 / 2)

```

### `M42` — M42 (`M-4` | `M32 × M04`): — `d`-Dimensional Periodic Sobolev/Matérn Scaling (`(2s - d)/(2α)` Curse of Dimensionality), — Exact Chinchilla Optimal `(N, D)` Compute-Allocation Front
*File*: `TheoryLab/NNSubRiemannian/M42MultiDimSobolevChinchillaAndReLUNTK.lean` (1029 lines | 12 theorems, 2 lemmas, 7 defs)

**Definitions**: `torusLapEig`, `shellRad`, `posCube`, `chinchillaLoss`, `heavisideMat`, `reluMat`, `diffMat`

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

### `O53` — O53 (`O-3` | `O42 × O38`): — `ε = 0` SignGD Non-Commuting Absorbing Ball & Period-2 Cycle, — Reddi–Kale–Kumar (2018) Non-Delayed Adam Failure vs. `AMSGrad` Rescue, — and Global Non
*File*: `TheoryLab/NNSubRiemannian/O53StochasticAMSGradRKKAndSignGD.lean` (1524 lines | 8 theorems, 30 lemmas, 17 defs)

**Definitions**: `vdot`, `sqNorm`, `l1Norm`, `quadLoss`, `matL1`, `sgnR`, `signGDVecStep`, `signGDVecIter`, `H5`, `rkkSeq`, `adam1DNd`, `amsgrad1D`, `expFinNT`, `AMSState`, `amsPrec`, `amsStep`, `amsRun`

```lean
theorem signGD_noncommuting_absorbing_ball {d : ℕ} (hd : 0 < d)
    {H : Matrix (Fin d) (Fin d) ℝ} (hSym : Hᵀ = H)
    {μ L η : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) (hη : 0 < η)
    (hlo : ∀ x, μ * sqNorm x ≤ vdot x (H.mulVec x))
    (hhi : ∀ x, vdot x (H.mulVec x) ≤ L * sqNorm x)
    (x₀ : Fin d → ℝ) :
    let B := matL1 H
    let R := (L / (2 * μ ^ 2)) * η ^ 2 * B ^ 2 + (η ^ 2 / 2) * B
    (∀ x, quadLoss H x ≤ R → quadLoss H (signGDVecStep H η x) ≤ R) ∧
    (∃ T : ℕ, ∀ t ≥ T, quadLoss H (signGDVecIter H η x₀ t) ≤ R)

theorem signGD_noncommuting_period2_cycle {η : ℝ} (hη : 0 < η) :
    let x0 : Fin 2 → ℝ := ![η / 2, -(η / 2)]
    let x1 : Fin 2 → ℝ := ![-(η / 2), η / 2]
    H5ᵀ = H5 ∧
    (∀ k : ℕ, signGDVecIter H5 η x0 (2 * k) = x0 ∧
      signGDVecIter H5 η x0 (2 * k + 1) = x1) ∧
    (∀ t : ℕ, quadLoss H5 (signGDVecIter H5 η x0 t) = η ^ 2 / 4)

theorem rkk_adam_nondelayed_wrong_way_drift {ε η x₀ v₀ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hη : 0 < η) (hv1 : 1 ≤ v₀) (hv2 : v₀ ≤ 2) :
    let tr := adam1DNd rkkSeq (1 / 4) ε η x₀ v₀
    (∀ k : ℕ, 1 ≤ (tr (3 * k)).2 ∧ (tr (3 * k)).2 ≤ 2) ∧
    (∀ k : ℕ, η / 5 ≤ (tr (3 * (k + 1))).1 - (tr (3 * k)).1) ∧
    (∀ k : ℕ, x₀ + (η / 5) * (k : ℝ) ≤ (tr (3 * k)).1) ∧
    Tendsto (fun k : ℕ => (tr (3 * k)).1) atTop atTop

theorem rkk_adam_beta2_zero_all_C {C : ℕ} (hC : 3 ≤ C) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 ≤ ε) (hε_hi : ε < (C : ℝ) * ((C : ℝ) - 2)) :
    let net := ((C : ℝ) - 1) * (η * (1 / (1 + ε))) - η * ((C : ℝ) / ((C : ℝ) + ε))
    0 < net

theorem rkk_amsgrad_rescue {ε η x₀ v₀ : ℝ}
    (hε0 : 0 ≤ ε) (hη : 0 < η) (hv1 : 1 ≤ v₀) (hv2 : v₀ ≤ 2) :
    let tr := amsgrad1D rkkSeq (1 / 4) ε η x₀ v₀ v₀
    (∀ k : ℕ, 1 ≤ (tr (3 * k)).2.1 ∧ (tr (3 * k)).2.1 ≤ 2) ∧
    (∀ k : ℕ, (tr (3 * (k + 1))).1 - (tr (3 * k)).1 ≤ -(η / (3 + ε))) ∧
    (∀ k : ℕ, (tr (3 * k)).1 ≤ x₀ - (η / (3 + ε)) * (k : ℝ)) ∧
    Tendsto (fun k : ℕ => (tr (3 * k)).1) atTop atBot

theorem amsgrad_delayed_stochastic_nonconvex_conv {d n T : ℕ}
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
      expFinNT (fun ω : Fin T → Fin n => sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
      4 * (f x₀ - fMin) / (η * pLo * T) +
      4 * (d : ℝ) * (pHi - pLo) * (3 * α * G ^ 2 + L * α ^ 2 * η * pHi * G ^ 2) / (pLo * T) +
      4 * η * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * η * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2

theorem amsgrad_delayed_deterministic_conv {d T : ℕ} (hT : 0 < T)
    (f : (Fin d → ℝ) → ℝ) (gradF : (Fin d → ℝ) → (Fin d → ℝ))
    {fMin L G β₁ β₂ ε η : ℝ}
    (hL_nn : 0 ≤ L) (hG_nn : 0 ≤ G)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hε : 0 < ε) (hη : 0 < η)
    (hf_lo : ∀ x, fMin ≤ f x)
    (hL_desc : ∀ x y, f y ≤ f x + vdot (gradF x) (y - x) + (L / 2) * sqNorm (y - x))
    (hL_lip : ∀ x y, sqNorm (gradF y - gradF x) ≤ L ^ 2 * sqNorm (y - x))
    (hGb : ∀ x i, |gradF x i| ≤ G)
    (hη_L1 : L * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 8)
    (hη_L2 : L * (β₁ / (1 - β₁)) * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 2)
    (x₀ : Fin d → ℝ) :
    let pLo := 1 / (G + ε)
    let pHi := 1 / ε
    let α := β₁ / (1 - β₁)
    (1 / (T : ℝ)) * ∑ t : Fin T,
      sqNorm (gradF (amsRun (T

theorem o53_stoch_adam_rkk_signgd_witness :
    (∀ t : ℕ, quadLoss H5 (signGDVecIter H5 10 ![5, -5] t) = 25) ∧
    (∀ k : ℕ, (k : ℝ) / 5 ≤ (adam1DNd rkkSeq (1 / 4) (1 / 10) 1 0 1 (3 * k)).1) ∧
    (∀ k : ℕ, (amsgrad1D rkkSeq (1 / 4) (1 / 10) 1 0 1 1 (3 * k)).1 ≤ -(10 / 31 : ℝ) * k) ∧
    (0 < (3 - 1 : ℝ) * (1 * (1 / (1 + 1 / 10))) - 1 * (3 / (3 + 1 / 10))) ∧
    (∀ T : ℕ, 0 < T →
      let f : (Fin 2 → ℝ) → ℝ := fun x => 2 - Real.cos (x 0) - Real.cos (x 1)
      let gradF : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![Real.sin (x 0), Real.sin (x 1)]
      let g : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun j x =>
        ![Real.sin (x 0) + (if j = 0 then (1 / 2 : ℝ) else -1 / 2), Real.sin (x 1)]
      let x0 : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 2]
      f x0 = 2 ∧
      (1 / (T : ℝ)) * ∑ t : Fin T,
        expFinNT (fun ω : Fin T → Fin 2 => sqNorm (gradF (amsRun g (1 / 2) (1 / 2) 1 (1 / 50) x0 ω t.val).x)) ≤
        1082 / T + 1 / 10)

```

### `A49` — A49 (`A-4` | `A48`): — `SwiGLU` Conditional-Selection Sign-Asymmetry Dichotomy, — Phase-0 Escape from `s₀ = 0` (`∀ c₀ > 0, s₀ ≥ 0`), and Wrong-Sign `L > 1/8` Linear-Collapse Trap
*File*: `TheoryLab/NNSubRiemannian/A49SwiGLUSignDichotomyAndPhase0.lean` (729 lines | 7 theorems, 2 lemmas, 6 defs)

**Definitions**: `signedCondSelLoss`, `signedCondSelGradP`, `signedCondSelGradS`, `negCondSelLoss`, `negCondSelGradC`, `negCondSelGradS`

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

### `D49` — D49 (`D-4` | `D47 × D48`): — Random-Design Gaussian Label-Noise Cross-Term Concentration, — End-to-End Noisy Ridge Regression Excess Risk & Exact Minimax `p / n` Variance
*File*: `TheoryLab/NNSubRiemannian/D49RandomDesignRidgeNoise.lean` (1051 lines | 6 theorems, 1 lemmas, 0 defs)

```lean
theorem stdGaussMeasure_chiSq_subset_upper_tail {n p : ℕ} (S : Finset (Fin n))
    (hcard : S.card ≤ p) {s : ℝ} (hs : 0 ≤ s) :
    stdGaussMeasure n {z : Fin n → ℝ |
      (p : ℝ) + 2 * Real.sqrt ((p : ℝ) * s) + 2 * s ≤ ∑ i ∈ S, z i ^ 2} ≤
      ENNReal.ofReal (Real.exp (-s))

theorem fixed_design_noise_tail {n p : ℕ} (hn : 1 ≤ n) (_hp : 1 ≤ p)
    (X : Matrix (Fin n) (Fin p) ℝ) {M s : ℝ} (hM : 0 ≤ M)
    (hOp : OpNormLe (sampleCov n p X) M) (hs : 0 ≤ s) :
    stdGaussMeasure n {ε : Fin n → ℝ |
      Real.sqrt (M * ((p : ℝ) + 2 * Real.sqrt ((p : ℝ) * s) + 2 * s) / (n : ℝ)) <
        euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)} ≤ ENNReal.ofReal (Real.exp (-s))

theorem ridge_random_noise_decomp {n p : ℕ}
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hPSD : IsMatrixPSD Sig)
    (X : Matrix (Fin n) (Fin p) ℝ)
    {L L_Δ lam σ : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hLΔ : 0 ≤ L_Δ)
    (hDiff : OpNormLe (sampleCov n p X - Sig) L_Δ) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (βStar βPop βHat : Fin p → ℝ) (ε : Fin n → ℝ)
    (hPop : (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar)
    (hHat : (sampleCov n p X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
      (n : ℝ)⁻¹ • Xᵀ.mulVec (X.mulVec βStar + σ • ε)) :
    euclNorm (βStar - βPop) ≤ euclNorm βStar ∧
    euclNorm (βHat - βPop) ≤
      lam⁻¹ * (L_Δ * euclNorm (βStar - βPop) + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)) ∧
    0 ≤ dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ∧
    dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ≤
      L * (lam⁻¹ * (L_Δ * euclNorm βStar + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε))) ^ 2

theorem random_design_ridge_full_hp {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lam σ sX sε : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hsX : 0 ≤ sX) (hsε : 0 ≤ sε) (βStar : Fin p → ℝ) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (p : ℝ) * Real.log 9 + sX
      let εX : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
      let ηX : ℝ := L * εX
      let δEps : ℝ := Real.sqrt (L * (1 + εX) * ((p : ℝ) + 2 * Real.sqrt ((p : ℝ) * sε) + 2 * sε) / (n : ℝ))
      let Xof : (Fin (n * p) → ℝ) → Matrix (Fin n) (Fin p) ℝ := fun z => matOfVec n p z * B
      let μ := (stdGaussMeasure (n * p)).prod (stdGaussMeasure n)
      ENNReal.ofReal (1 - 2 * Real.exp (-sX) - Real.exp (-sε)) ≤
        μ {pair : (Fin (n * p) → ℝ) × (Fin n → ℝ) |
          OpNormLe (sampleCov n p (Xof pair.1) - Sig) ηX ∧
          euclNorm ((n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2) ≤ δEps ∧
          (∃! βPop : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar) ∧
          (∃! βHat : Fin p → ℝ,
            (sampleCov n p (Xof pair.1) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
              (n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec βStar + σ • pair.2)) ∧
          (∀ βPop βHat : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar →
            (sampleCov n p (Xof pair.1) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
              (n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec βStar + σ • pair.2) →
            euclNorm (βHat - βPop) ≤ lam⁻¹ * (ηX * euclNorm βStar + σ * δEps) ∧
            0 ≤ dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ∧
            dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ≤
              L * (lam⁻¹ * (ηX * euclNorm βStar + σ * δEps)) ^ 2)}

theorem isotropic_cross_term_variance_exact {n p : ℕ} (hn : 1 ≤ n) (_hp : 1 ≤ p) :
    ∫ pair : (Fin (n * p) → ℝ) × (Fin n → ℝ),
      euclNormSq ((n : ℝ)⁻¹ • (matOfVec n p pair.1)ᵀ.mulVec pair.2)
      ∂((stdGaussMeasure (n * p)).prod (stdGaussMeasure n)) = (p : ℝ) / (n : ℝ)

theorem d49_random_design_ridge_witness :
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    (∫ pair : (Fin (1000 * 2) → ℝ) × (Fin 1000 → ℝ),
      euclNormSq ((1000 : ℝ)⁻¹ • (matOfVec 1000 2 pair.1)ᵀ.mulVec pair.2)
      ∂((stdGaussMeasure (1000 * 2)).prod (stdGaussMeasure 1000)) = 1 / 500) ∧
    (∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm ∧ B * B = Sig ∧
      let Xof : (Fin (1000 * 2) → ℝ) → Matrix (Fin 1000) (Fin 2) ℝ := fun z => matOfVec 1000 2 z * B
      ENNReal.ofReal (1 - 3 * Real.exp (-2)) ≤
        ((stdGaussMeasure (1000 * 2)).prod (stdGaussMeasure 1000)) {pair |
          euclNorm ((1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2) ≤ 1 / 4 ∧
          (∃! βPop : Fin 2 → ℝ,
            (Sig + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βPop = Sig.mulVec ![1, 0]) ∧
          (∃! βHat : Fin 2 → ℝ,
            (sampleCov 1000 2 (Xof pair.1) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βHat =
              (1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec ![1, 0] + (1 : ℝ) • pair.2)) ∧
          (∀ βPop βHat : Fin 2 → ℝ,
            (Sig + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βPop = Sig.mulVec ![1, 0] →
            (sampleCov 1000 2 (Xof pair.1) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βHat =
              (1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec ![1, 0] + (1 : ℝ) • pair.2) →
            euclNorm (βHat - βPop) ≤ 9 / 4)})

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
