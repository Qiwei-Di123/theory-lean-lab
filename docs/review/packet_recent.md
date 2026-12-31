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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `9a9b105`, committed `2026-12-31 00:47:49 +0000`)
- **Generated**: `2026-12-31 00:52 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 301 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `301` Lean files (`301,841` lines), **`2124`** public `theorem` declarations, **`1392`** public `lemma` declarations, **`1`** audited real paper(s) (`8` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=44 (Architecture) | `O`=49 (Optimizers) | `D`=45 (Dynamics & Generalization) | `M`=39 (Macro Effective Theory) | Base=93

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `M38` — M38 (`M-5` | `M29 × M34 × A44`): — Two-Layer Causal Induction Heads: Sharp 1-Layer Impossibility, Exact `S_d` Full-Matrix — Symmetry Reduction, 3-Stage Circuit Emergence & Uncondit
*File*: `TheoryLab/NNSubRiemannian/M38TwoLayerInductionHead.lean` (1902 lines | 15 theorems, 34 lemmas, 32 defs)

**Definitions**: `oneHot`, `vecDot`, `vecNormSq`, `matVec`, `matFrobInner`, `oneLayerAttn`, `projCenter`, `attn1Prob`, `sVal`, `sValDeriv`, `attn2Prob`, `outZ`, `outQ`, `outQOff`, `indLossAt`, `indPopCE`, `layer1Out`, `fullAttn2Prob`, ... (+14 more)

```lean
theorem oneLayerAttn_perm_inv {m d : ℕ} (Q K Wv Wo : Matrix (Fin d) (Fin d) ℝ)
    (q : Fin d) (y : Fin m ↪ Fin d) (σ : Equiv.Perm (Fin m)) :
    oneLayerAttn Q K Wv Wo q (σ.toEmbedding.trans y) = oneLayerAttn Q K Wv Wo q y

theorem oneLayer_permEquiv_mse_lower {m d : ℕ} (hm : 0 < m)
    (y : Fin m ↪ Fin d) (f : Fin d → ℝ) :
    ((m : ℝ) - 1) / (m : ℝ) ≤
      (1 / (m : ℝ)) * ∑ t : Fin m, vecNormSq (fun i => f i - oneHot (y t) i)

theorem oneLayer_permEquiv_ce_lower {m d : ℕ} (hm : 0 < m)
    (y : Fin m ↪ Fin d) (p : Fin d → ℝ)
    (hp_pos : ∀ c : Fin d, 0 < p c) (hp_sum : ∑ c : Fin d, p c = 1) :
    Real.log (m : ℝ) ≤ (1 / (m : ℝ)) * ∑ t : Fin m, (-Real.log (p (y t)))

theorem oneLayer_permEquiv_top1_upper {m d : ℕ} (hm : 0 < m)
    (y : Fin m ↪ Fin d) (pred : Fin d) :
    (1 / (m : ℝ)) * (∑ t : Fin m, if pred = y t then (1 : ℝ) else 0) ≤ 1 / (m : ℝ)

theorem matrix_eq_smul_projCenter_of_perm_inv_rowSum_zero {d : ℕ} (hd : 2 ≤ d)
    (G : Matrix (Fin d) (Fin d) ℝ)
    (hperm : ∀ (π : Equiv.Perm (Fin d)) (i j : Fin d), G (π i) (π j) = G i j)
    (hrow : ∀ i : Fin d, ∑ j : Fin d, G i j = 0) :
    G = (matFrobInner G (projCenter d) / ((d : ℝ) - 1)) • projCenter d

theorem fullIndPopCE_eq_reduced {m d : ℕ} (hm : 0 < m) (hmd : m < d) (α β w : ℝ) :
    fullIndPopCE m d α (β • projCenter d) (w • projCenter d) = indPopCE m d α β w

theorem fullGradW_eq_smul_projCenter {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (α β w : ℝ) :
    fullGradW m d α (β • projCenter d) (w • projCenter d) =
      (gradW m d α β w / ((d : ℝ) - 1)) • projCenter d

theorem fullGradB_eq_smul_projCenter {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (α β w : ℝ) :
    fullGradB m d α (β • projCenter d) (w • projCenter d) =
      (gradBeta m d α β w / ((d : ℝ) - 1)) • projCenter d

theorem hasDerivAt_fullIndPopCE_alpha_sym {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (α β w : ℝ) :
    HasDerivAt (fun α' => fullIndPopCE m d α' (β • projCenter d) (w • projCenter d))
      (gradAlpha m d α β w) α

theorem fullIndGD_stays_on_sym_manifold {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (η : ℕ → ℝ) (t : ℕ) :
    let s := indGD m d η t
    fullIndGD m d η t = (s.1, s.2.1 • projCenter d, s.2.2 • projCenter d)

theorem indDelta_lower_and_pos {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (w : ℝ) (u : Fin m) :
    attn2Prob α β u u * ((d : ℝ) - (m : ℝ)) * outQOff m d α β w u ≤ indDelta m d α β w u ∧
    0 < indDelta m d α β w u

theorem indPopCE_grad_signs {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {α β w : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    gradW m d α β w < 0 ∧
    gradBeta m d α β w ≤ 0 ∧ (0 < w → gradBeta m d α β w < 0) ∧
    gradAlpha m d α β w ≤ 0 ∧ (0 < β → 0 < w → gradAlpha m d α β w < 0)

theorem indGD_three_stage_emergence {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {η : ℕ → ℝ} (hη : ∀ t, 0 < η t) :
    let s1 := indGD m d η 1
    let s2 := indGD m d η 2
    let s3 := indGD m d η 3
    s1.1 = 0 ∧ s1.2.1 = 0 ∧ s1.2.2 = η 0 * (1 / (m : ℝ) - 1 / (d : ℝ)) ∧ 0 < s1.2.2 ∧
    s2.1 = 0 ∧ 0 < s2.2.1 ∧ s1.2.2 < s2.2.2 ∧
    0 < s3.1 ∧ s2.2.1 < s3.2.1 ∧ s2.2.2 < s3.2.2

theorem twoLayer_induction_global_convergence {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {η : ℕ → ℝ} (hη : ∀ t, 0 < η t)
    (hsum_div : Filter.Tendsto (fun t => ∑ s ∈ Finset.range t, η s) Filter.atTop Filter.atTop) :
    let traj := fullIndGD m d η
    let red := indGD m d η
    (∀ t : ℕ, traj t = ((red t).1, (red t).2.1 • projCenter d, (red t).2.2 • projCenter d)) ∧
    Filter.Tendsto (fun t => (red t).2.2) Filter.atTop Filter.atTop ∧
    (∀ t : ℕ, 2 ≤ t → ∀ (x : Fin (m + 1) ↪ Fin d) (u : Fin m) (i : Fin d), i ≠ x u.succ →
      fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u i <
      fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u (x u.succ)) ∧
    Filter.Tendsto (fun t => fullIndPopCE m d (traj t).1 (traj t).2.1 (traj t).2.2)
      Filter.atTop (nhds 0)

theorem m38_induction_head_witness :
    (∀ (y : Fin 2 ↪ Fin 3) (f : Fin 3 → ℝ) (p : Fin 3 → ℝ) (pred : Fin 3),
      (∀ c, 0 < p c) → ∑ c, p c = 1 →
      (1 / 2 : ℝ) ≤ (1 / 2) * ∑ t : Fin 2, vecNormSq (fun i => f i - oneHot (y t) i) ∧
      Real.log 2 ≤ (1 / 2) * ∑ t : Fin 2, (-Real.log (p (y t))) ∧
      (1 / 2 : ℝ) * (∑ t : Fin 2, if pred = y t then (1 : ℝ) else 0) ≤ 1 / 2) ∧
    (let traj := fullIndGD 2 3 (fun _ => 1)
     let red := indGD 2 3 (fun _ => 1)
     (red 1).2.2 = 1 / 6 ∧
     0 < (red 3).1 ∧ 0 < (red 3).2.1 ∧ 0 < (red 3).2.2 ∧
     (∀ t : ℕ, 2 ≤ t → ∀ (x : Fin 3 ↪ Fin 3) (u : Fin 2) (i : Fin 3), i ≠ x u.succ →
       fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u i <
       fullOutLogits (traj t).1 (traj t).2.1 (traj t).2.2 x u (x u.succ)) ∧
     Filter.Tendsto (fun t => fullIndPopCE 2 3 (traj t).1 (traj t).2.1 (traj t).2.2)
       Filter.atTop (nhds 0)) ∧
    (∀ (y : Fin 3 ↪ Fin 4) (f : Fin 4 → ℝ) (p : Fin 4 → ℝ) (pred : Fin 4),
      (∀ c, 0 < p c) → ∑ c, p c = 1 →
      (2 / 3 : ℝ) ≤ (1 / 3) * ∑ t : Fin 3, vecNormSq (fun i => f i - oneHot (y t) i) ∧
      Real.log 3 ≤ (1 / 3) * ∑ t : Fin 3, (-Real.log (p (y t))) ∧
      (1 / 3 : ℝ) * (∑ t : Fin 3, if pred = y t then (1 : ℝ) else 0) ≤ 1 / 3) ∧
    (let traj := fullIndGD 3 4 (fun _ => 1)
     Filter.Tendsto (fun t => fullIndPopCE 3 4 (traj t).1 (traj t).2.1 (traj t).2.2)
       Filter.atTop (nhds 0))

```

### `A44` — A44 (`A-3` | `A39 × A41 × A43`): — Exact Backpropagation PL, Multi-Step Joint `(B_t, W_t)` Pre-Norm Self-Attention GD — & Non-Uniform Learned-`B` Post-Norm Contraction
*File*: `TheoryLab/NNSubRiemannian/A44PreNormAttnExactGradGD.lean` (4713 lines | 13 theorems, 45 lemmas, 14 defs)

**Definitions**: `attnAvgDeriv`, `attnAdjG`, `layerGradW`, `layerGradB`, `layerPullback`, `deltaFromTop`, `deltaAt`, `exactGradW`, `exactGradB`, `colMaxProb`, `paramDistSq`, `paramDist`, `smoothConst0`, `jointGDState`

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

### `D43` — D43 (`D43-R` | `O15 × O41 × O45 × O39` | Motivated by `P01`): — Sharp Two-Sided Operator-Norm Amplification Under Non-Commuting Moving Shaped Weight Decay
*File*: `TheoryLab/NNSubRiemannian/D43MovingShapedWDAmplification.lean` (668 lines | 3 theorems, 0 lemmas, 2 defs)

**Definitions**: `SPDContraction`, `backVec`

```lean
theorem loewner_inv_of_loewner {n : ℕ} (X Y : SPDContraction n) {γ : ℝ} (hγ : 0 ≤ γ)
    (hloew : ∀ u : Fin n → ℝ, dotProduct u (X.A.mulVec u) ≤ γ * dotProduct u (Y.A.mulVec u)) :
    ∀ v : Fin n → ℝ, dotProduct v (Y.Ainv.mulVec v) ≤ γ * dotProduct v (X.Ainv.mulVec v)

theorem moving_shaped_wd_upper_bound {m n T : ℕ} (hT : 1 ≤ T)
    (M : ℕ → SPDContraction n)
    (F O : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (γ : ℕ → ℝ) {Γ : ℝ} (hΓ : 1 ≤ Γ)
    (hγ_ge : ∀ t, 1 ≤ γ t)
    (hγ_prod : ∏ t ∈ Finset.range (T - 1), γ t ≤ Γ)
    (hvar : ∀ t < T - 1, ∀ u : Fin n → ℝ,
      dotProduct u ((M (t + 1)).A.mulVec u) ≤ γ t * dotProduct u ((M t).A.mulVec u))
    (hO : ∀ t, SpecLe (O t) 1)
    (hF0 : F 0 = 0)
    (hFstep : ∀ t, F (t + 1) = F t * (1 - (M t).A) - O t * (M t).As) :
    SpecLe (F T * (M (T - 1)).As) (Real.sqrt (2 * Γ * Real.log (1 + (T : ℝ) / Γ)))

theorem moving_shaped_wd_lower_bound {Γ : ℝ} (hΓ : 1 ≤ Γ) (L : ℕ) (hL : 1 ≤ L) :
    let G := Nat.ceil Γ
    let T := G * (2 ^ L - 1) + 1
    let a : Fin L → ℝ := fun j => (2 : ℝ) ^ (-(j.val + 1 : ℤ))
    let c_mode : Fin L → ℝ := fun j =>
      ∑ k ∈ Finset.Ico (G * (2 ^ j.val - 1) + 1) (G * (2 ^ (j.val + 1) - 1) + 1),
        (a j / Real.sqrt Γ) * (1 - a j) * (1 - a j / Γ) ^ (k - 1)
    (∀ j : Fin L, (Real.exp (-4) / 4) * Real.sqrt Γ ≤ c_mode j) ∧
    (Real.exp (-4) / (4 * Real.sqrt 3)) ^ 2 * (Γ * Real.log (1 + (T : ℝ) / Γ)) ≤
      ∑ j : Fin L, c_mode j ^ 2

```

### `M37` — M37 (`M37-R` | `M01 × O05 × O07 × O45` | Motivated by `P01`): — Rectangularity-Dependent Optimal Asymmetric Preconditioning, — Wide-Matrix Projector Derivative & Batch-Size No-Go T
*File*: `TheoryLab/NNSubRiemannian/M37WidePolarRiskAndBatchNoGo.lean` (594 lines | 7 theorems, 0 lemmas, 3 defs)

**Definitions**: `HasMatDerivAt`, `batchSignalFactor`, `oneStepRisk`

```lean
theorem rowspace_projector_hasDerivAt {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Ginv : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (Ginv' : Matrix (Fin m) (Fin m) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) {a₀ : ℝ}
    (hL : Lᵀ = L)
    (hA : HasMatDerivAt A (-(A a₀ * L)) a₀)
    (hGinv : HasMatDerivAt Ginv Ginv' a₀)
    (hinv_left : ∀ a, Ginv a * (A a * (A a)ᵀ) = 1)
    (hinv_right0 : (A a₀ * (A a₀)ᵀ) * Ginv a₀ = 1) :
    let Proj : ℝ → Matrix (Fin n) (Fin n) ℝ := fun a => (A a)ᵀ * Ginv a * A a
    HasMatDerivAt Proj (-(Proj a₀ * L * (1 - Proj a₀) + (1 - Proj a₀) * L * Proj a₀)) a₀

theorem wide_projector_curvature_cost_hasDerivAt {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (Proj : ℝ → Matrix (Fin n) (Fin n) ℝ) {b a₀ : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hP_symm : (Proj a₀)ᵀ = Proj a₀) (hP_idem : Proj a₀ * Proj a₀ = Proj a₀)
    (hP_deriv : HasMatDerivAt Proj
      (-(Proj a₀ * orthDiag Q (fun i => Real.log (c i)) * (1 - Proj a₀) +
        (1 - Proj a₀) * orthDiag Q (fun i => Real.log (c i)) * Proj a₀)) a₀) :
    let M := orthDiag Q (fun i => c i ^ (1 - 2 * b))
    let g' := -∑ i : Fin n, ∑ j : Fin n,
      (c i ^ (1 - 2 * b) - c j ^ (1 - 2 * b)) *
      (Real.log (c i) - Real.log (c j)) *
      (Qᵀ * Proj a₀ * Q) i j ^ 2
    HasDerivAt (fun a => Matrix.trace (M * Proj a)) g' a₀ ∧
    (b < 1 / 2 → g' ≤ 0) ∧
    (b < 1 / 2 → (∃ i j : Fin n, c i ≠ c j ∧ (Qᵀ * Proj a₀ * Q) i j ≠ 0) → g' < 0)

theorem tall_square_risk_minimizer_eq_b {mn B τ h b g₀ : ℝ} {f g : ℝ → ℝ}
    (hB : 0 < B) (hh : 0 < h)
    (hg : ∀ a, g a = g₀)
    (hf_max : ∀ a, a ≠ b → f a < f b) :
    ∀ a, a ≠ b → oneStepRisk mn B τ h f g b < oneStepRisk mn B τ h f g a

theorem wide_risk_minimizer_strictly_gt_b {mn B τ h b g' : ℝ} {f g : ℝ → ℝ}
    (hh : 0 < h) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hf_max : ∀ a ∈ Set.Icc (0 : ℝ) 1, f a ≤ f b)
    (hf_deriv : HasDerivAt f 0 b)
    (hg_anti : ∀ a ∈ Set.Icc (0 : ℝ) b, g b ≤ g a)
    (hg_deriv : HasDerivAt g g' b) (hg'_neg : g' < 0) :
    HasDerivAt (oneStepRisk mn B τ h f g) ((h ^ 2 / 2) * g') b ∧
    (h ^ 2 / 2) * g' < 0 ∧
    (∀ a ∈ Set.Icc (0 : ℝ) b, ∃ a' ∈ Set.Ioc b 1,
      oneStepRisk mn B τ h f g a' < oneStepRisk mn B τ h f g a) ∧
    (∀ aStar ∈ Set.Icc (0 : ℝ) 1,
      (∀ a ∈ Set.Icc (0 : ℝ) 1, oneStepRisk mn B τ h f g aStar ≤ oneStepRisk mn B τ h f g a) →
      b < aStar)

theorem fixed_step_batch_comparative_statics {mn B₁ B₂ τ h : ℝ} {f g : ℝ → ℝ}
    {S : Set ℝ} {a₁ a₂ : ℝ}
    (hB1 : 0 < B₁) (hB12 : B₁ < B₂) (hτ : 0 < τ) (hh : 0 < h)
    (ha1 : a₁ ∈ S) (ha2 : a₂ ∈ S)
    (hmin1 : ∀ a ∈ S, oneStepRisk mn B₁ τ h f g a₁ ≤ oneStepRisk mn B₁ τ h f g a)
    (hmin2 : ∀ a ∈ S, oneStepRisk mn B₂ τ h f g a₂ ≤ oneStepRisk mn B₂ τ h f g a) :
    f a₁ ≤ f a₂ ∧
    g a₁ ≤ g a₂ ∧
    (StrictAntiOn f S → a₂ ≤ a₁)

theorem lr_optimized_batch_size_nogo {mn B₁ B₂ τ : ℝ} {f g : ℝ → ℝ}
    (hB1 : 0 < B₁) (hB2 : 0 < B₂) :
    (∀ B : ℝ, 0 < B → ∀ a : ℝ, 0 < f a → 0 < g a →
      let hStar := batchSignalFactor B τ * f a / g a
      0 < hStar ∧
      oneStepRisk mn B τ hStar f g a =
        mn / 2 - (1 / (2 * (1 + τ ^ 2 / B))) * (f a ^ 2 / g a) ∧
      ∀ h : ℝ, oneStepRisk mn B τ hStar f g a ≤ oneStepRisk mn B τ h f g a) ∧
    (∀ (S : Set ℝ) (aStar : ℝ), (∀ a ∈ S, 0 < f a ∧ 0 < g a) → aStar ∈ S →
      ((∀ a ∈ S,
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f a / g a) f g a) ↔
       (∀ a ∈ S, f a ^ 2 / g a ≤ f aStar ^ 2 / g aStar)) ∧
      ((∀ a ∈ S,
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f a / g a) f g a) ↔
       (∀ a ∈ S,
          oneStepRisk mn B₂ τ (batchSignalFactor B₂ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₂ τ (batchSignalFactor B₂ τ * f a / g a) f g a)))

theorem m37_wide_polar_risk_witness :
    let c : Fin 2 → ℝ := ![4, 1]
    let Proj₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • !![4, 2; 2, 1]
    Proj₀ᵀ = Proj₀ ∧
    Proj₀ * Proj₀ = Proj₀ ∧
    (-∑ i : Fin 2, ∑ j : Fin 2,
      (c i ^ (1 - 2 * (0 : ℝ)) - c j ^ (1 - 2 * (0 : ℝ))) *
      (Real.log (c i) - Real.log (c j)) * Proj₀ i j ^ 2) = -(24 / 25 : ℝ) * Real.log 4 ∧
    -(24 / 25 : ℝ) * Real.log 4 < 0

```

### `O46` — O46 (`O46-R` | `O41 × O44 × O45 × E07` | Motivated by `P01`): — Wide Asymmetric Polar Descent: Convex Even Lyapunov Potential, Asymptotic Sign Reversal, — Top-`m` Two-Cycle Global 
*File*: `TheoryLab/NNSubRiemannian/O46WideAsymmetricPolarTwoCycle.lean` (1337 lines | 4 theorems, 0 lemmas, 0 defs)

```lean
theorem wide_polar_lyapunov_descent_and_sign_reversal {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam k : Fin n → ℝ)
    (Z P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {η s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s)
    (hpol : ∀ t, IsRectPolar (Z t * orthDiag Q (fun i => Real.sqrt (k i))) (P t) (S t))
    (hstep : ∀ t, Z (t + 1) =
      Z t * (1 - orthDiag Q lam) - (η * s) • (P t * orthDiag Q (fun i => Real.sqrt (k i)))) :
    let Λs := orthDiag Q (fun i => Real.sqrt (lam i))
    let V : ℕ → ℝ := fun t =>
      frobInner (Z t) (Z t) - (1 / 2) * frobInner (Z t * Λs) (Z t * Λs) -
      (η * s) * Matrix.trace (S t)
    (∀ t : ℕ, V (t + 1) - V t ≤
      -(1 / 2) * frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs)) ∧
    (∀ t : ℕ, -((η * s) ^ 2 / 2) * ∑ i : Fin n, (k i / (2 - lam i)) ≤ V t) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        frobInner ((Z t + Z (t + 1)) * Λs) ((Z t + Z (t + 1)) * Λs) ≤
        2 * (V 0 + ((η * s) ^ 2 / 2) * ∑ i : Fin n, (k i / (2 - lam i)))) ∧
    Filter.Tendsto (fun t : ℕ => frobInner (Z t + Z (t + 1)) (Z t + Z (t + 1)))
      Filter.atTop (nhds 0)

theorem wide_polar_two_cycle_classification_and_top_m_minimum {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (lam k : Fin n → ℝ)
    {η s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s) :
    let Λ := orthDiag Q lam
    let Λs := orthDiag Q (fun i => Real.sqrt (lam i))
    let Ks := orthDiag Q (fun i => Real.sqrt (k i))
    let B := orthDiag Q (fun i => 2 - lam i)
    let Binv := orthDiag Q (fun i => (2 - lam i)⁻¹)
    (∀ (Z P : Matrix (Fin m) (Fin n) ℝ),
      Z * (1 - Λ) - (η * s) • (P * Ks) = -Z ↔ Z * B = (η * s) • (P * Ks)) ∧
    (∀ (S : Finset (Fin n)) (P_S : Matrix (Fin m) (Fin n) ℝ),
      SpecLe P_S 1 →
      P_Sᵀ * P_S = orthDiag Q (fun i => if i ∈ S then (1 : ℝ) else 0) →
      let Z_S := (η * s) • (P_S * Ks * Binv)
      let S_mat := (η * s) • orthDiag Q (fun i => if i ∈ S then k i / (2 - lam i) else 0)
      IsRectPolar (Z_S * Ks) P_S S_mat ∧
      Z_S * (1 - Λ) - (η * s) • (P_S * Ks) = -Z_S ∧
      frobInner Z_S Z_S - (1 / 2) * frobInner (Z_S * Λs) (Z_S * Λs) - (η * s) * Matrix.trace S_mat =
        -((η * s) ^ 2 / 2) * ∑ i ∈ S, (k i / (2 - lam i)))

theorem wide_polar_1xn_saddle_and_local_contraction {n : ℕ} (hn : 0 < n)
    (lam k : Fin n → ℝ)
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1) (hk : ∀ i, 0 < k i)
    (htop : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → k i / (2 - lam i) < k ⟨0, hn⟩ / (2 - lam ⟨0, hn⟩)) :
    let b : Fin n → ℝ := fun i => 2 - lam i
    let μ : Fin n → ℝ := fun i => k i / b i
    (∀ j : Fin n, j ≠ ⟨0, hn⟩ → 1 < 1 + b ⟨0, hn⟩ * (μ ⟨0, hn⟩ / μ j - 1)) ∧
    (∀ i : Fin n, i ≠ ⟨0, hn⟩ → |1 + b i * (μ i / μ ⟨0, hn⟩ - 1)| < 1)

theorem wide_polar_1xn_global_top_mode_convergence {n : ℕ} (hn : 0 < n)
    (lam k : Fin n → ℝ) (Y : ℕ → (Fin n → ℝ)) {η s : ℝ}
    (hlam0 : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i < 1)
    (hk : ∀ i, 0 < k i) (hη : 0 < η) (hs : 0 < s)
    (htop : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → k i / (2 - lam i) < k ⟨0, hn⟩ / (2 - lam ⟨0, hn⟩))
    (hY0_ne : ∀ t : ℕ, Y t ⟨0, hn⟩ ≠ 0)
    (hstep : ∀ t i, Y (t + 1) i =
      (1 - lam i) * Y t i - (η * s) * (k i * Y t i / vecNorm2 (fun j => k j * Y t j))) :
    let b : Fin n → ℝ := fun i => 2 - lam i
    let μ : Fin n → ℝ := fun i => k i / b i
    let α : ℕ → ℝ := fun t => (η * s) / vecNorm2 (fun j => k j * Y t j)
    Filter.Tendsto α Filter.atTop (nhds (1 / μ ⟨0, hn⟩)) ∧
    (∀ i : Fin n, i ≠ ⟨0, hn⟩ → Filter.Tendsto (fun t => Y t i) Filter.atTop (nhds 0)) ∧
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Filter.Tendsto (fun t => (-1 : ℝ) ^ t * Y t ⟨0, hn⟩) Filter.atTop
        (nhds (σ * (η * s / b ⟨0, hn⟩))))

```

### `O47` — O47 (`O-1` | `O02 × O05 × O15 × O41 × O44 × O45`): — Non-Aligned `(a, b)` Asymmetric Polar Dynamics, Hidden Lyapunov No-Limit-Cycle Theorem, — Pareto Frontier `(1/2, b)` vs. `(b, b
*File*: `TheoryLab/NNSubRiemannian/O47AsymmetricPolarParetoAndCycles.lean` (1309 lines | 11 theorems, 0 lemmas, 2 defs)

**Definitions**: `trueLoss`, `asymLyap`

```lean
theorem asymPolar_metric_coord_reduction {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {a b η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hpol : IsRectPolar (R * orthDiag Q (fun i => c i ^ (1 - a))) P S) :
    let Rtilde := R * orthDiag Q (fun i => c i ^ b)
    let R' := R - η • (P * orthDiag Q (fun i => c i ^ (-b)))
    R' * orthDiag Q (fun i => c i ^ b) = Rtilde - η • P ∧
    IsRectPolar (Rtilde * orthDiag Q (fun i => c i ^ (1 - (a + b)))) P S

theorem asymPolar_sum_invariance {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R₁ R₂ P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {a₁ b₁ a₂ b₂ η : ℝ} (_hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hsum : a₁ + b₁ = a₂ + b₂)
    (hinit : R₂ 0 = R₁ 0 * orthDiag Q (fun i => c i ^ (b₁ - b₂)))
    (hpol₁ : ∀ t, IsRectPolar (R₁ t * orthDiag Q (fun i => c i ^ (1 - a₁))) (P t) (S t))
    (hstep₁ : ∀ t, R₁ (t + 1) = R₁ t - η • (P t * orthDiag Q (fun i => c i ^ (-b₁))))
    (hstep₂ : ∀ t, R₂ (t + 1) = R₂ t - η • (P t * orthDiag Q (fun i => c i ^ (-b₂)))) :
    ∀ t : ℕ,
      R₂ t = R₁ t * orthDiag Q (fun i => c i ^ (b₁ - b₂)) ∧
      R₁ t * orthDiag Q (fun i => c i ^ b₁) = R₂ t * orthDiag Q (fun i => c i ^ b₂) ∧
      IsRectPolar (R₂ t * orthDiag Q (fun i => c i ^ (1 - a₂))) (P t) (S t)

theorem asymPolar_equilibration_line_isotropic_muon {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {a b η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hline : a + b = 1)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t, R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let Rtilde := fun t => R t * orthDiag Q (fun i => c i ^ b)
    (∀ t, Rtilde (t + 1) = Rtilde t - η • P t ∧ IsRectPolar (Rtilde t) (P t) (S t))

theorem asymPolar_lyapunov_one_step {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {a b η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hpol : IsRectPolar (R * orthDiag Q (fun i => c i ^ (1 - a))) P S) :
    asymLyap Q c a b (R - η • (P * orthDiag Q (fun i => c i ^ (-b)))) -
      asymLyap Q c a b R =
    -η * Matrix.trace S +
      (η ^ 2 / 2) * frobInner P (P * orthDiag Q (fun i => c i ^ (1 - (a + b))))

theorem asymPolar_lyapunov_and_loss_hasDerivAt {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {a b t : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hderiv : ∀ i j, HasDerivAt (fun s => R s i j) ((-(P * orthDiag Q (fun k => c k ^ (-b)))) i j) t)
    (hpol : IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) P S) :
    HasDerivAt (fun s => asymLyap Q c a b (R s)) (-(Matrix.trace S)) t ∧
    HasDerivAt (fun s => trueLoss Q c (R s))
      (-(frobInner (R t * orthDiag Q c) (P * orthDiag Q (fun i => c i ^ (-b))))) t ∧
    (R t ≠ 0 → -(Matrix.trace S) < 0 ∧
      -(frobInner (R t * orthDiag Q c) (P * orthDiag Q (fun i => c i ^ (-b)))) < 0)

theorem asymPolar_continuous_no_limit_cycle {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : ℝ → Matrix (Fin m) (Fin n) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {a b t₀ T : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i) (hT : 0 < T)
    (hderiv : ∀ t i j, HasDerivAt (fun s => R s i j) ((-(P t * orthDiag Q (fun k => c k ^ (-b)))) i j) t)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hper : R (t₀ + T) = R t₀) :
    ∀ t ∈ Set.Icc t₀ (t₀ + T), R t = 0

theorem asymPolar_nonaligned_global_exp_conv {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi)
    (R P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t,
      let κ := c_hi / c_lo
      let rMin : ℝ := (min m n : ℝ)
      let α : ℝ := 1 / (rMin * κ ^ |1 - (a + b)|)
      let q : ℝ := Real.sqrt (1 - α / 4)
      let w_min : ℝ := min (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let w_max : ℝ := max (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let η := (Real.sqrt (2 * w_min * asymLyap Q c a b (R 0)) / (2 * w_max * rMin)) * q ^ t
      R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let κ := c_hi / c_lo
    let rMin : ℝ := (min m n : ℝ)
    let α : ℝ := 1 / (rMin * κ ^ |1 - (a + b)|)
    ∀ t : ℕ,
      asymLyap Q c a b (R t) ≤ (1 - α / 4) ^ t * asymLyap Q c a b (R 0) ∧
      trueLoss Q c (R t) ≤ κ ^ |a - b| * (1 - α / 4) ^ t * trueLoss Q c (R 0)

theorem asymPolar_fixed_step_absorbing_ball {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi) (hη : 0 < η)
    (R P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t, R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let p := 1 - (a + b)
    let rMin : ℝ := (min m n : ℝ)
    let w_min : ℝ := min (c_lo ^ p) (c_hi ^ p)
    let w_max : ℝ := max (c_lo ^ p) (c_hi ^ p)
    let B' : ℝ := (η ^ 2 * rMin / 2) * (rMin * w_max ^ 2 / w_min + w_max)
    let δ : ℝ := (η ^ 2 / 2) * rMin * w_max
    (∀ t, asymLyap Q c a b (R t) > B' → asymLyap Q c a b (R (t + 1)) ≤ asymLyap Q c a b (R t) - δ) ∧
    (∀ t, asymLyap Q c a b (R t) ≤ B' → asymLyap Q c a b (R (t + 1)) ≤ B') ∧
    (∃ T ≤ Nat.ceil (asymLyap Q c a b (R 0) / δ), ∀ t ≥ T, asymLyap Q c a b (R t) ≤ B')

theorem asymPolar_exact_period2_cycle {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (u : Fin m → ℝ) (i₀ : Fin n) {a b η : ℝ}
    (_hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i) (hη : 0 < η)
    (hu : dotProduct u u = 1) :
    let q : Fin n → ℝ := fun j => Q j i₀
    let E : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun r s => u r * q s
    let R : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => ((-1 : ℝ) ^ t * (η / 2) * c i₀ ^ (-b)) • E
    let P : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => ((-1 : ℝ) ^ t) • E
    let S : ℕ → Matrix (Fin n) (Fin n) ℝ := fun _ => ((η / 2) * c i₀ ^ (1 - (a + b))) • Matrix.of fun r s => q r * q s
    (∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t)) ∧
    (∀ t, R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) ∧
    (∀ t, R (t + 2) = R t ∧ R 1 ≠ R 0) ∧
    (∀ t, asymLyap Q c a b (R t) = (η ^ 2 / 8) * c i₀ ^ (1 - (a + b)) ∧
          trueLoss Q c (R t) = (η ^ 2 / 8) * c i₀ ^ (1 - 2 * b))

theorem asymPolar_pareto_frontier_and_cap {κ b η lam rMin : ℝ}
    (hκ : 1 < κ) (_hb0 : 0 ≤ b) (hb1 : b < 1 / 2)
    (hη : 0 < η) (hlam : 0 < lam) (hrMin : 1 ≤ rMin) :
    let α₁ := 1 / (4 * rMin * κ ^ (1 / 2 - b))
    let α₂ := 1 / (4 * rMin * κ ^ (1 - 2 * b))
    (η * lam * κ ^ (2 * b) < 2 ↔ b < Real.log (2 / (η * lam)) / (2 * Real.log κ)) ∧
    (η * lam * κ ^ (2 * b) ≤ 1 ↔ b ≤ Real.log (1 / (η * lam)) / (2 * Real.log κ)) ∧
    (κ ^ (1 / 2 - b) < κ ^ (1 - 2 * b) ∧ κ ^ (1 - 2 * b) = (κ ^ (1 / 2 - b)) ^ 2) ∧
    (κ ^ (4 * b - 1) = κ ^ (2 * b) / κ ^ (1 - 2 * b) ∧ κ ^ (4 * b - 1) < κ ^ (2 * b)) ∧
    (1 < κ ^ (1 / 2 - b)) ∧
    (∀ t : ℕ, (1 / 2 - b) * Real.log κ / (α₁ - α₂) < (t : ℝ) →
      κ ^ (1 / 2 - b) * (1 - α₁) ^ t < (1 - α₂) ^ t) ∧
    (2 ≤ κ ^ (1 / 2 - b) → ∀ t : ℕ,
      8 * rMin * κ ^ (1 / 2 - b) * (1 / 2 - b) * Real.log κ < (t : ℝ) →
      κ ^ (1 / 2 - b) * (1 - α₁) ^ t < (1 - α₂) ^ t)

theorem o47_asymmetric_pareto_and_cycle_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let c : Fin 2 → ℝ := ![16, 1]
    let x : Matrix (Fin 1) (Fin 2) ℝ := ![![3 / 4, 4]]
    let P : Matrix (Fin 1) (Fin 2) ℝ := ![![3 / 5, 4 / 5]]
    let x_asym : Matrix (Fin 1) (Fin 2) ℝ := x - (4 : ℝ) • (P * orthDiag Q (fun i => c i ^ (-(0 : ℝ))))
    let x_sym : Matrix (Fin 1) (Fin 2) ℝ := x - (4 : ℝ) • (P * orthDiag Q (fun i => c i ^ (-(1 / 2 : ℝ))))
    (asymLyap Q c (1 / 2) 0 x_asym - asymLyap Q c (1 / 2) 0 x = -84 / 25 ∧
      trueLoss Q c x_asym - trueLoss Q c x = 48 / 5 ∧
      trueLoss Q c x_sym - trueLoss Q c x = -12) ∧
    (let c2 : Fin 2 → ℝ := ![4, 1]
      let R0 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
      R0 * orthDiag Q c2 ≠ orthDiag Q c2 * R0 ∧
      ∀ (P0 : Matrix (Fin 2) (Fin 2) ℝ) (S0 : Matrix (Fin 2) (Fin 2) ℝ),
        IsRectPolar (R0 * orthDiag Q (fun i => c2 i ^ (1 - (1 : ℝ)))) P0 S0 →
        IsRectPolar R0 P0 S0) ∧
    ((1 / 4 : ℝ) * 1 * (16 : ℝ) ^ (2 * (1 / 8 : ℝ)) = 1 / 2 ∧
      (16 : ℝ) ^ (1 / 2 - (1 / 8 : ℝ)) < (16 : ℝ) ^ (1 - 2 * (1 / 8 : ℝ)) ∧
      (16 : ℝ) ^ (1 - 2 * (1 / 8 : ℝ)) = 8 ∧
      (16 : ℝ) ^ (2 * (1 / 8 : ℝ)) / (16 : ℝ) ^ (4 * (1 / 8 : ℝ) - 1) = 8)

```
