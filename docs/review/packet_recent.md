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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `c633ce7`, committed `2026-12-30 02:44:27 +0000`)
- **Generated**: `2026-12-30 02:49 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 260 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `260` Lean files (`244,512` lines), **`1637`** public `theorem` declarations, **`1053`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=35 (Architecture) | `O`=37 (Optimizers) | `D`=35 (Dynamics & Generalization) | `M`=29 (Macro Effective Theory) | Base=93

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `M29` — M29 (`M-5` | `M06 × M08 × Support.RademacherMatrixConc`): — Finite-Sample Meta-GD Discovery of In-Context Linear Regression
*File*: `TheoryLab/NNSubRiemannian/M29ICLMetaGDFiniteSample.lean` (1236 lines | 7 theorems, 2 lemmas, 4 defs)

**Definitions**: `iclPopRisk`, `iclEmpMetaLoss`, `iclEmpMetaGrad`, `iclEmpGDTraj`

```lean
theorem icl_pop_risk_exact {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    let α := ((n : ℝ) + (d : ℝ) - 1) / (n : ℝ)
    iclPopRisk d n P =
      (2 : ℝ)⁻¹ * (α * frobNormSq (P - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1)) ∧
    iclPopRisk d n 0 = (d : ℝ) / 2

theorem hasDerivAt_iclEmpMetaLoss_entry {d n K : ℕ}
    (X : Fin n → Fin d → Bool) (W_data : Fin K → Fin d → Bool)
    (P : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    HasDerivAt
      (fun t : ℝ => iclEmpMetaLoss X W_data (Matrix.updateRow P a (Function.update (P a) b t)))
      (iclEmpMetaGrad X W_data P a b) (P a b)

theorem icl_emp_gd_frob_contraction {d : ℕ}
    (G B P₀ P_star : Matrix (Fin d) (Fin d) ℝ) (hG : G.IsHermitian)
    {μ L η : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hquad : ∀ v : Fin d → ℝ,
      μ * ∑ j : Fin d, v j ^ 2 ≤ dotProduct v (G.mulVec v) ∧
      dotProduct v (G.mulVec v) ≤ L * ∑ j : Fin d, v j ^ 2)
    (hη0 : 0 < η) (hηL : η ≤ 1 / L)
    (hPstar : P_star * G = B) :
    let P : ℕ → Matrix (Fin d) (Fin d) ℝ :=
      Nat.rec P₀ fun _ Pk => Pk - η • (Pk * G - B)
    ∀ t : ℕ, frobNormSq (P t - P_star) ≤ (1 - η * μ) ^ (2 * t) * frobNormSq (P₀ - P_star)

theorem emp_meta_spectral_and_inv_bound {d : ℕ}
    (S Wh : Matrix (Fin d) (Fin d) ℝ)
    (hS_sym : S.IsHermitian) (hW_sym : Wh.IsHermitian)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hS_bd : ∀ u : Fin d → ℝ,
      ∑ j : Fin d, ((S - 1).mulVec u j) ^ 2 ≤ ε ^ 2 * ∑ j : Fin d, u j ^ 2)
    (hW_bd : ∀ u : Fin d → ℝ,
      ∑ j : Fin d, ((Wh - 1).mulVec u j) ^ 2 ≤ ε ^ 2 * ∑ j : Fin d, u j ^ 2) :
    IsUnit S.det ∧
    S⁻¹ * S = 1 ∧
    (S * Wh * S).IsHermitian ∧
    (∀ v : Fin d → ℝ,
      (1 - ε) ^ 3 * ∑ j : Fin d, v j ^ 2 ≤ dotProduct v ((S * Wh * S).mulVec v) ∧
      dotProduct v ((S * Wh * S).mulVec v) ≤ (1 + ε) ^ 3 * ∑ j : Fin d, v j ^ 2) ∧
    S⁻¹ * (S * Wh * S) = Wh * S ∧
    frobNormSq S⁻¹ ≤ (d : ℝ) / (1 - ε) ^ 2 ∧
    frobNormSq (S⁻¹ - 1) ≤ (d : ℝ) * (ε / (1 - ε)) ^ 2

theorem icl_finite_sample_meta_gd_pac {d n K : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hK : 1 ≤ K)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (T : ℕ) :
    let α := ((n : ℝ) + (d : ℝ) - 1) / (n : ℝ)
    let η := ((1 + ε) ^ 3)⁻¹
    let ρ := 1 - η * (1 - ε) ^ 3
    let errB := 2 * ρ ^ (2 * T) * ((d : ℝ) / (1 - ε) ^ 2) +
      4 * (d : ℝ) * ((ε / (1 - ε)) ^ 2 + ((d : ℝ) / (n : ℝ)) ^ 2)
    let Ω := (Fin n → Fin d → Bool) × (Fin K → Fin d → Bool)
    ((Finset.univ.filter (fun p : Ω =>
      let PT := iclEmpGDTraj p.1 p.2 η 0 T
      ¬(frobNormSq (PT - α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ errB ∧
        iclPopRisk d n PT ≤
          (2 : ℝ)⁻¹ * (α * errB + (d : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) + (d : ℝ) - 1))))).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) +
      2 * (9 : ℝ) ^ d * Real.exp (-(K : ℝ) * ε ^ 2 / 16384)

theorem icl_meta_gd_strictly_beats_zero_pac {d n K T : ℕ}
    (hd : 1 ≤ d) (hn : 10 * d ≤ n) (hK : 1 ≤ K) (hT : 6 ≤ T) :
    let η := ((1 + (1 / 8 : ℝ)) ^ 3)⁻¹
    let Ω := (Fin n → Fin d → Bool) × (Fin K → Fin d → Bool)
    ((Finset.univ.filter (fun p : Ω =>
      ¬(iclPopRisk d n (iclEmpGDTraj p.1 p.2 η 0 T) < (d : ℝ) / 4 ∧
        (d : ℝ) / 4 < iclPopRisk d n 0))).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) / 1048576) +
      2 * (9 : ℝ) ^ d * Real.exp (-(K : ℝ) / 1048576)

theorem m29_icl_finite_sample_witness :
    iclPopRisk 2 2 ((2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 / 3 ∧
    iclPopRisk 2 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 / 2 ∧
    iclPopRisk 2 2 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
    let S : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1 / 4], ![1 / 4, 1]]
    let Wh : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -(1 / 8)], ![-(1 / 8), 1]]
    let Pstar : Matrix (Fin 2) (Fin 2) ℝ := ![![16 / 15, -(4 / 15)], ![-(4 / 15), 16 / 15]]
    Pstar * S = 1 ∧
    Pstar * (S * Wh * S) = Wh * S ∧
    (∀ v : Fin 2 → ℝ,
      (27 / 64 : ℝ) * ∑ j : Fin 2, v j ^ 2 ≤ dotProduct v ((S * Wh * S).mulVec v) ∧
      dotProduct v ((S * Wh * S).mulVec v) ≤ (125 / 64 : ℝ) * ∑ j : Fin 2, v j ^ 2)

```

### `D35` — D35 (P1 Flagship #3, Stage 1): Initial Tangent-Space XOR Hardness & Gated-Tanh Signal Alignment
*File*: `TheoryLab/NNSubRiemannian/D35NonlinearXORSeparation.lean` (6775 lines | 19 theorems, 58 lemmas, 31 defs)

**Definitions**: `toL2`, `permInput`, `permInit`, `permL2`, `initTangentFamily`, `initTangentSubspace`, `gatedTanh`, `linPre`, `netEval`, `empLoss`, `empGradW`, `empGradA`, `gdPhase1Step`, `gdPhase2Step`, `phase1Traj`, `phase2Traj`, `d35FullTraj`, `d35InitWeightScale`, ... (+13 more)

```lean
theorem bessel_walsh_pair_projection_bound {d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d → Bool))) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s => s.card = 2),
      ‖V.starProjection (toL2 (walsh S))‖ ^ 2 ≤ (Module.finrank ℝ V : ℝ)

theorem tangent_subspace_xor_expect_bound {d m : ℕ} {σ : ℝ → ℝ}
    {μ : MeasureTheory.Measure ((Fin m → ℝ) × (Fin m → Fin d → ℝ))}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hexch : ∀ π : Equiv.Perm (Fin d), MeasureTheory.MeasurePreserving (permInit π) μ μ)
    (hmeas : ∀ S : Finset (Fin d), S.card = 2 →
      MeasureTheory.AEStronglyMeasurable
        (fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2) μ)
    {p q : Fin d} (hpq : p ≠ q) :
    ∫ ω, ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh {p, q}))‖ ^ 2 ∂μ ≤
      ((1 + m * (d + 1) : ℕ) : ℝ) / ((d.choose 2 : ℕ) : ℝ)

theorem tangent_class_xor_risk_markov_bound {d m : ℕ} {σ : ℝ → ℝ}
    {μ : MeasureTheory.Measure ((Fin m → ℝ) × (Fin m → Fin d → ℝ))}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hexch : ∀ π : Equiv.Perm (Fin d), MeasureTheory.MeasurePreserving (permInit π) μ μ)
    (hmeas : ∀ S : Finset (Fin d), S.card = 2 →
      MeasureTheory.AEStronglyMeasurable
        (fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2) μ)
    {p q : Fin d} (hpq : p ≠ q) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∃ g : (Fin d → Bool) → ℝ,
        toL2 g ∈ initTangentSubspace σ ω ∧
        bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - t} ≤
      (((1 + m * (d + 1) : ℕ) : ℝ) / ((d.choose 2 : ℕ) : ℝ)) / t

theorem tangent_class_xor_risk_asymptotic {d : ℕ} (hd : 1216 ^ 4 ≤ d) {σ : ℝ → ℝ}
    {μ : MeasureTheory.Measure ((Fin ⌈8 * Real.log (d : ℝ)⌉₊ → ℝ) ×
      (Fin ⌈8 * Real.log (d : ℝ)⌉₊ → Fin d → ℝ))}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hexch : ∀ π : Equiv.Perm (Fin d), MeasureTheory.MeasurePreserving (permInit π) μ μ)
    (hmeas : ∀ S : Finset (Fin d), S.card = 2 →
      MeasureTheory.AEStronglyMeasurable
        (fun ω => ‖(initTangentSubspace σ ω).starProjection (toL2 (walsh S))‖ ^ 2) μ)
    {p q : Fin d} (hpq : p ≠ q) :
    μ.real {ω | ∃ g : (Fin d → Bool) → ℝ,
        toL2 g ∈ initTangentSubspace σ ω ∧
        bExp (fun x => (g x - walsh {p, q} x) ^ 2) < 1 - (Real.log (d : ℝ))⁻¹} ≤
      (d : ℝ) ^ (-(1 / 4 : ℝ))

theorem gatedTanh_quad_approx_bound (z : ℝ) :
    0 ≤ z ^ 2 - gatedTanh z ∧ z ^ 2 - gatedTanh z ≤ z ^ 4 / 3

theorem gatedTanh_deriv_lin_approx_bound (z : ℝ) :
    |deriv gatedTanh z - 2 * z| ≤ (4 / 3 : ℝ) * |z| ^ 3

theorem xor_readout_alignment_bound {d : ℕ} (w : Fin d → ℝ) {p q : Fin d} (hpq : p ≠ q) :
    |bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q}) - 2 * w p * w q| ≤
      3 * (∑ k : Fin d, w k ^ 2) ^ 2

theorem xor_weight_alignment_bound {d : ℕ} (w : Fin d → ℝ) (q : Fin d) :
    |bInner (fun x => deriv gatedTanh (linPre w x)) (fun x => sgnB (x q)) - 2 * w q| ≤
      4 * (Real.sqrt (∑ k : Fin d, w k ^ 2)) ^ 3

theorem xor_two_coord_alignment_pos {d : ℕ} {w : Fin d → ℝ} {p q : Fin d}
    (hpq : p ≠ q) (hsupp : ∀ k : Fin d, k ≠ p → k ≠ q → w k = 0)
    (hpos : 0 < w p * w q) :
    bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q}) =
      (gatedTanh (w p + w q) - gatedTanh (w p - w q)) / 2 ∧
    0 < bInner (fun x => gatedTanh (linPre w x)) (walsh {p, q})

theorem d35_stage1_witness :
    ((1 + 1 * (10 + 1) : ℕ) : ℝ) / ((Nat.choose 10 2 : ℕ) : ℝ) = 4 / 15 ∧
    gatedTanh 0 = 0 ∧
    deriv gatedTanh 0 = 0 ∧
    deriv (deriv gatedTanh) 0 = 2 ∧
    gatedTanh (Real.log 2) = (2 * Real.log 2) / (1 + Real.exp (-2 * Real.log 2)) - Real.log 2 ∧
    let w : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
    bInner (fun x => gatedTanh (linPre w x)) (walsh {(0 : Fin 4), 1}) = gatedTanh 1 / 2 ∧
    0 < bInner (fun x => gatedTanh (linPre w x)) (walsh {(0 : Fin 4), 1})

theorem deriv_gatedTanh_taylor2 (z δ : ℝ) :
    |deriv gatedTanh (z + δ) - deriv gatedTanh z - deriv (deriv gatedTanh) z * δ| ≤ 5 * δ ^ 2

theorem hasDerivAt_empLoss_A {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) (r : Fin m) :
    HasDerivAt (fun t : ℝ => empLoss S p q (Function.update a r t) W)
      (empGradA S p q a W r) (a r)

theorem hasDerivAt_empLoss_W {d m n : ℕ} (S : Fin n → Fin d → Bool) (p q : Fin d)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) (r : Fin m) (j : Fin d) :
    HasDerivAt (fun t : ℝ => empLoss S p q a (Function.update W r (Function.update (W r) j t)))
      (empGradW S p q a W r j) (W r j)

theorem targetMat_symm_perturbation_spectrum {d : ℕ} {p q : Fin d} (hpq : p ≠ q)
    {M : Matrix (Fin d) (Fin d) ℝ} (hSymm : M.IsHermitian)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 4)
    (hpert : ∀ u : Fin d → ℝ, vecNormSq ((M - targetMat p q).mulVec u) ≤ ε ^ 2 * vecNormSq u) :
    ∃ (kpos kneg : Fin d) (spos sneg : ℝ),
      kpos ≠ kneg ∧ (spos = 1 ∨ spos = -1) ∧ (sneg = 1 ∨ sneg = -1) ∧
      |hSymm.eigenvalues kpos - 1| ≤ ε ∧
      |hSymm.eigenvalues kneg + 1| ≤ ε ∧
      vecNorm (fun j => spos * hSymm.eigenvectorBasis kpos j - sigVec p q 1 j) ≤ 3 * ε ∧
      vecNorm (fun j => sneg * hSymm.eigenvectorBasis kneg j - sigVec p q (-1) j) ≤ 3 * ε ∧
      (∀ k : Fin d, k ≠ kpos → k ≠ kneg → |hSymm.eigenvalues k| ≤ ε)

theorem init_good_neuron_counts_tail {d m : ℕ} (hd : 2 ≤ d)
    (hm : 8 * Real.log (d : ℝ) ≤ (m : ℝ)) {p q : Fin d} (hpq : p ≠ q) :
    let mPos := fun z : (Fin m → Bool) × (Fin m → Fin d → Bool) =>
      (Finset.univ.filter (fun r : Fin m => z.1 r = false)).card
    let nGoodP := fun z : (Fin m → Bool) × (Fin m → Fin d → Bool) =>
      (Finset.univ.filter (fun r : Fin m => z.1 r = false ∧ z.2 r p = z.2 r q)).card
    let nGoodM := fun z : (Fin m → Bool) × (Fin m → Fin d → Bool) =>
      (Finset.univ.filter (fun r : Fin m => z.1 r = true ∧ z.2 r p ≠ z.2 r q)).card
    (d35InitCodeMeas d m).real
      {z | (mPos z : ℝ) < (m : ℝ) / 4 ∨ (3 * (m : ℝ)) / 4 < (mPos z : ℝ) ∨
           (nGoodP z : ℝ) < (m : ℝ) / 16 ∨ (nGoodM z : ℝ) < (m : ℝ) / 16} ≤
      6 * (d : ℝ) ^ (-(3 / 4 : ℝ))

theorem d35_phase1_full_gd_tracking {d m n : ℕ}
    (hd_large : Real.exp 20000 ≤ (d : ℝ)) (hm : 1 ≤ m)
    (hn : (d : ℝ) * (Real.log (d : ℝ)) ^ 2 ≤ (n : ℝ))
    {p q : Fin d} (hpq : p ≠ q)
    (S : Fin n → Fin d → Bool)
    (z : (Fin m → Bool) × (Fin m → Fin d → Bool))
    (ε : ℝ) (hε_eq : ε = 256 / Real.log (d : ℝ))
    (hSig : ∀ u : Fin d → ℝ,
      vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u) ≤
        ε ^ 2 * vecNormSq u)
    {kpos kneg : Fin d} {spos sneg : ℝ}
    (hkne : kpos ≠ kneg) (hspos : spos = 1 ∨ spos = -1) (hsneg : sneg = 1 ∨ sneg = -1)
    (hM_herm : (TheoryLab.Support.empQuadMat (walsh {p, q}) S).IsHermitian)
    (hlam_p : |hM_herm.eigenvalues kpos - 1| ≤ ε)
    (hlam_m : |hM_herm.eigenvalues kneg + 1| ≤ ε)
    (hlam_bulk : ∀ k : Fin d, k ≠ kpos → k ≠ kneg → |hM_herm.eigenvalues k| ≤ ε)
    (hvp_ip : ∀ l : Fin n,
      |dotProduct (fun j => spos * hM_herm.eigenvectorBasis kpos j) (xVec (S l))| ≤ 2)
    (hvm_ip : ∀ l : Fin n,
      |dotProduct (fun j => sneg * hM_herm.eigenvectorBasis kneg j) (xVec (S l))| ≤ 2)
    (hinit_p : ∀ r : Fin m,
      |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => spos * hM_herm.eigenvectorBasis kpos j)| ≤ 2 * d35InitWeightScale d)
    (hinit_m : ∀ r : Fin m,
      |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => sneg * hM_herm.eigenvectorBasis kneg j)| ≤ 2 * d35InitWeightScale d)
    (hinit_good_p : ∀ r : Fin m, z.1 r = false → z.2 r p = z.2 r q →
      d35InitWeightScale d ≤ |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => spos * hM_herm.eigenvectorBasis kpos j)|)
    (hinit_good_m : ∀ r : Fin m, z.1 r = true → z.2 r p ≠ z.2 r q →
      d35InitWeightScale d ≤ |dotProduct (fun j => d35InitWeightScale d * sgnB (z.2 r j))
        (fun j => sneg * hM_herm.eigenvectorBasis kneg j)|) :
    let T₁ := ⌈10 * Real.log (d : ℝ)⌉₊
    let a₀ := (d35InitEmbed d m z).1
    let W₀ := (d35InitEmbed d m z).2
    let W₁ := phase1Traj S p q a₀ W₀ T₁
    let vp : Fin d → ℝ := fun j => spos * hM_herm.eigenvectorBasis kpos j
    let vm : Fin d → ℝ := fun j => sneg * hM_herm.eigenvectorBasis kneg j
    (∀ r : Fin m,
      let vs := if z.1 r = false then vp else vm
      let α := dotProduct (W₁ r) vs
      |α| ≤ 3 * Real.exp 1800 / Real.sqrt (d : ℝ) ∧
      vecNorm (fun j => W₁ r j - α * vs j) ≤
        8000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ))) ∧
    (∀ r : Fin m,
      (z.1 r = false ∧ z.2 r p = z.2 r q) ∨ (z.1 r = true ∧ z.2 r p ≠ z.2 r q) →
      let vs := if z.1 r = false then vp else vm
      (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤ |dotProduct (W₁ r) vs|)

theorem d35_phase2_readout_risk {d m n T₂ : ℕ}
    (hd_large : Real.exp (Real.exp (Real.exp 10000)) ≤ (d : ℝ))
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hT₂_lo : 2 * Real.log (d : ℝ) - 1 ≤ (T₂ : ℝ))
    (hT₂_hi : (T₂ : ℝ) ≤ 2 * Real.log (d : ℝ) + 1)
    {p q : Fin d} (hpq : p ≠ q)
    (S : Fin n → Fin d → Bool)
    (a₀ : Fin m → ℝ) (ha₀ : ∀ r, |a₀ r| = ((d : ℝ) ^ 2)⁻¹)
    (signR : Fin m → Bool)
    (W₁ : Fin m → Fin d → ℝ)
    (vp vm : Fin d → ℝ)
    (ε : ℝ) (hε_eq : ε = 256 / Real.log (d : ℝ))
    (hvp_dist : vecNorm (fun j => vp j - sigVec p q 1 j) ≤ 3 * ε)
    (hvm_dist : vecNorm (fun j => vm j - sigVec p q (-1) j) ≤ 3 * ε)
    (hvp_ip : ∀ l : Fin n, |dotProduct (fun j => vp j - sigVec p q 1 j) (xVec (S l))| ≤ 1)
    (hvm_ip : ∀ l : Fin n, |dotProduct (fun j => vm j - sigVec p q (-1) j) (xVec (S l))| ≤ 1)
    (hSig : ∀ u : Fin d → ℝ,
      vecNormSq ((TheoryLab.Support.empQuadMat (fun _ => 1) S - 1).mulVec u) ≤
        ε ^ 2 * vecNormSq u)
    (hy_bal : |(n : ℝ)⁻¹ * ∑ l : Fin n, walsh {p, q} (S l)| ≤ ε)
    (hW_upper : ∀ r : Fin m,
      let vs := if signR r = false then vp else vm
      |dotProduct (W₁ r) vs| ≤ 3 * Real.exp 1800 / Real.sqrt (d : ℝ) ∧
      vecNorm (fun j => W₁ r j - dotProduct (W₁ r) vs * vs j) ≤
        8000 * Real.exp 5400 / ((d : ℝ) * Real.sqrt (d : ℝ)))
    (hgood_p : (m : ℝ) / 16 ≤ ((Finset.univ.filter (fun r : Fin m =>
      signR r = false ∧ (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤
        |dotProduct (W₁ r) vp|)).card : ℝ))
    (hgood_m : (m : ℝ) / 16 ≤ ((Finset.univ.filter (fun r : Fin m =>
      signR r = true ∧ (1 / 2 : ℝ) * Real.exp (-1800) / Real.sqrt (d : ℝ) ≤
        |dotProduct (W₁ r) vm|)).card : ℝ)) :
    bExp (fun x => (netEval (phase2Traj S p q W₁ a₀ T₂) W₁ x - walsh {p, q} x) ^ 2) ≤
      (Real.log (d : ℝ))⁻¹

theorem d35_stage2_xor_separation :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ (p q : Fin d), p ≠ q →
      let m := ⌈8 * Real.log (d : ℝ)⌉₊
      let n := ⌈(d : ℝ) * (Real.log (d : ℝ)) ^ 2⌉₊
      let T := ⌈12 * Real.log (d : ℝ)⌉₊
      let T₁ := ⌈10 * Real.log (d : ℝ)⌉₊
      let T₂ := T - T₁
      let Ω_S := Fin n → Fin d → Bool
      let Ω_z := (Fin m → Bool) × (Fin m → Fin d → Bool)
      let bad : Set (Ω_S × Ω_z) := {sz |
        ¬(let θ₀ := d35InitEmbed d m sz.2
          let θT := d35FullTraj sz.1 p q T₁ T₂ θ₀.1 θ₀.2
          bExp (fun x => (netEval θT.1 θT.2 x - walsh {p, q} x) ^ 2) ≤ (Real.log (d : ℝ))⁻¹ ∧
          ∀ g : (Fin d → Bool) → ℝ,
            toL2 g ∈ initTangentSubspace gatedTanh θ₀ →
            1 - (Real.log (d : ℝ))⁻¹ ≤ bExp (fun x => (g x - walsh {p, q} x) ^ 2))}
      (((Finset.univ.filter (fun sz : Ω_S × Ω_z => sz ∈ bad)).card : ℝ) /
        (Fintype.card (Ω_S × Ω_z) : ℝ)) ≤ (d : ℝ) ^ (-(1 / 4 : ℝ))

theorem d35_stage2_witness :
    TheoryLab.Support.expQuadMat (d

```

### `O37` — O37 (P0 Flagship #2, Stage 1): Anisotropic Label-Noise Fiber Drift & Holonomy Activation
*File*: `TheoryLab/NNSubRiemannian/O37AnisotropicFiberDrift.lean` (9041 lines | 16 theorems, 106 lemmas, 32 defs)

**Definitions**: `basisVec`, `ntkMatrix`, `anisoDrift`, `symmDrift`, `skewDrift`, `gatedWitnessPhi`, `shadowParam`, `matVec`, `vecOuter`, `frobNormSq`, `frobNorm`, `lyapInv`, `FiberTrackSpec`, `ShockSpec`, `gradAdj`, `momStep`, `momTraj`, `matOfGradAdj`, ... (+14 more)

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

theorem shadowParam_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ m g : E) (η β : ℝ) (hβ : β ≠ 1) :
    let m' := β • m + (1 - β) • g
    let θ' := θ - η • m'
    shadowParam θ' m' η β = shadowParam θ m η β - η • g

theorem lyapInv_solves {N : ℕ} {K Y : Matrix (Fin N) (Fin N) ℝ} (hK : O39.IsSPDMat K) :
    K * lyapInv K Y + lyapInv K Y * K = Y

theorem lyapInv_frobNorm_le {N : ℕ} {K Y : Matrix (Fin N) (Fin N) ℝ} {κ : ℝ}
    (hK : O39.IsSPDMat K) (hκ_pos : 0 < κ)
    (hκ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K *ᵥ v)) :
    frobNorm (lyapInv K Y) ≤ (2 * κ)⁻¹ * frobNorm Y

theorem lyapInv_sub_frobNorm_le {N : ℕ} {K₁ K₂ Y : Matrix (Fin N) (Fin N) ℝ} {κ : ℝ}
    (hK₁ : O39.IsSPDMat K₁) (hK₂ : O39.IsSPDMat K₂) (hκ_pos : 0 < κ)
    (hκ₁ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K₁ *ᵥ v))
    (hκ₂ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K₂ *ᵥ v)) :
    frobNorm (lyapInv K₁ Y - lyapInv K₂ Y) ≤
      (2 * κ ^ 2)⁻¹ * frobNorm (K₁ - K₂) * frobNorm Y

theorem norm_matVec_one_sub_eta_K_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} {κ L η : ℝ}
    (hK : O39.IsSPDMat K) (hκ_pos : 0 < κ) (hη0 : 0 ≤ η) (hηL : η * L ≤ 1)
    (hκ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K *ᵥ v))
    (hL : ∀ v : Fin N → ℝ, dotProduct v (K *ᵥ v) ≤ L * dotProduct v v)
    (v : EuclideanSpace ℝ (Fin N)) :
    ‖matVec (1 - η • K) v‖ ≤ (1 - η * κ) * ‖v‖

theorem vertProj_formula_of_spd
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {p : E}
    (hΦ : DifferentiableAt ℝ Φ p) (hK : O39.IsSPDMat (ntkMatrix Φ p)) (v : E) :
    vertProj Φ p v = v - horizField Φ (matVec (ntkMatrix Φ p)⁻¹ (fderiv ℝ Φ p v)) p

theorem fderiv_proj_eq_vertProj_and_fderiv2_horiz_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {projP : E → E} {y : EuclideanSpace ℝ (Fin N)} {z : E}
    (hΦ : ContDiffAt ℝ 2 Φ z) (hsurj : Function.Surjective (fderiv ℝ Φ z))
    (hprojP : ContDiffAt ℝ 2 projP z) (hprojPz : projP z = z)
    (hfiber : ∀ᶠ θ in nhds z, Φ (projP θ) = y)
    (horth : ∀ᶠ θ in nhds z, ∀ v ∈ vertSpace Φ (projP θ), inner ℝ (projP θ - θ) v = 0) :
    (∀ u : E, fderiv ℝ projP z u = vertProj Φ z u) ∧
    (∀ u w : E, u ∈ (vertSpace Φ z)ᗮ → w ∈ (vertSpace Φ z)ᗮ →
      fderiv ℝ (fderiv ℝ projP) z w u = 0)

theorem momentum_sgd_fiber_tracking {P N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : MeasureTheory.Measure Ω₀}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ}
    {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ CB Cξ β : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    (sh : ShockSpec ν SigmaM CB Cξ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ CT : ℝ, 0 < CT ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      (MeasureTheory.Measure.pi fun _ : Fin ⌊T / η ^ 2⌋₊ => ν)
        {ω | ∃ k : ℕ, ∃ hk : k ≤ ⌊T / η ^ 2⌋₊,
          ‖(momTraj Φ y sh.B sh.ξ η β (z 0) 0 k (TheoryLab.Support.pref k hk ω)).1 -
            z ((k : ℝ) * η ^ 2)‖ > CT * Real.sqrt (η * Real.log η⁻¹)} ≤
        ENNReal.ofReal η

theorem rope_holonomy_tracking_witness :
    let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    (∀ z : ℝ, ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]) = ![![4, 0], ![0, 1]]) ∧
    (∀ (z : ℝ) (i j : Fin 2),
      vertCouplingPlus ropePhi (WithLp.toLp 2 ![0, 0, z]) (basisVec i) (basisVec j) = 0) ∧
    (∀ z : ℝ,
      vertCouplingMinus ropePhi (WithLp.toLp 2 ![0, 0, z]) (basisVec 0) (basisVec 1) = (-2 : ℝ) • e2) ∧
    (∀ z : ℝ,
      anisoDrift ropePhi (WithLp.toLp 2 ![0, 0, z])
        (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]))
        (lyapInv (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z])) ropeSigma) = (24 / 5 : ℝ) • e2) ∧
    (∀ z : ℝ,
      anisoDrift ropePhi (WithLp.toLp 2 ![0, 0, z])
        (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]))
        (lyapInv (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z])) ropeIsoSigma) = 0) ∧
    (∃ CT : ℝ, 0 < CT ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      (MeasureTheory.Measure.pi fun _ : Fin ⌊(1 : ℝ) / η ^ 2⌋₊ => ropeNu)
        {ω | ∃ k : ℕ, ∃ hk : k ≤ ⌊(1 : ℝ) / η ^ 2⌋₊,
          ‖(momTraj ropePhi 0 (fun _ => 1) ropeXi η (1 / 2) (ropeZ 0) 0 k
              (TheoryLab.Support.pref k hk ω)).1 -
            ropeZ ((k : ℝ) * η ^ 2)‖ > CT * Real.sqrt (η * Real.log η⁻¹)} ≤
        ENNReal.ofReal η)

```

### `A35` — A35 (P0 Flagship #1, Stage 1): Training-Order Variance from Vertical Holonomy
*File*: `TheoryLab/NNSubRiemannian/A35HolonomyOrderVariance.lean` (2736 lines | 10 theorems, 11 lemmas, 6 defs)

**Definitions**: `lossGradField`, `holonomyCoeff`, `permFields`, `tanhWitnessPhi`, `tanhWitnessPoint`, `stage2Const`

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
