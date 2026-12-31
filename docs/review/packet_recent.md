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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `94b46c9`, committed `2026-12-31 08:11:44 +0000`)
- **Generated**: `2026-12-31 08:18 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 306 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `306` Lean files (`311,925` lines), **`2176`** public `theorem` declarations, **`1505`** public `lemma` declarations, **`1`** audited real paper(s) (`8` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=45 (Architecture) | `O`=50 (Optimizers) | `D`=47 (Dynamics & Generalization) | `M`=39 (Macro Effective Theory) | Base=94

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `A45` — A45 (`A-ATTN-TRUE-PL` | `A43 × A39 × C04 × O07 × O45`): — Aggregate Token-Frame Conditioning & Finite-Step Asymmetric Polar Training — With True End-to-End Backpropagated Gradients
*File*: `TheoryLab/NNSubRiemannian/A45AttnTruePLAsymPolar.lean` (2281 lines | 6 theorems, 32 lemmas, 11 defs)

**Definitions**: `tokInner`, `attnFeat`, `featM`, `featK`, `deltaFromTopR`, `deltaAtR`, `AggFrameCond`, `kantRho`, `progQ`, `radiusStar`, `AsymPolarStepSpec`

```lean
theorem attnFeat_frob_lip {T d : ℕ} {ε : ℝ} (hT : 0 < T) (hd : 0 < d) (hε : 0 < ε)
    (B : Matrix (Fin d) (Fin d) ℝ) (X X' : Fin T → Euc d) :
    Real.sqrt (tokNormSq (fun i => attnFeat ε B X i - attnFeat ε B X' i)) ≤
      featK d T ε (frobNorm B) * Real.sqrt (tokNormSq (fun i => X i - X' i))

theorem hasDerivAt_preNormAttn_inner_W_line {T d L : ℕ} {ε : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (B W ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (X₀ r : Fin T → Euc d) (s : ℝ) :
    let Ws : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => W ℓ + s • ΔW ℓ
    HasDerivAt
      (fun τ => tokInner r (preNormAttnState ε (1 / (L : ℝ)) B (fun ℓ => W ℓ + τ • ΔW ℓ) X₀ L))
      (∑ ℓ : Fin L,
        frobInner (layerGradW (L

theorem preNorm_attn_aggFrame_true_pl {T d L : ℕ} {ε M_B r l u σ : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B)
    (hframe : AggFrameCond ε B X₀ σ)
    (hW : ∀ ℓ, SpecLe (W ℓ) (radiusStar d T ε M_B r l u σ)) :
    (σ ^ 2 / (2 * (L : ℝ))) * preNormAttnLoss ε B W X₀ YStar ≤
      ∑ ℓ : Fin L, frobNorm (exactGradW ε B W X₀ YStar ℓ) ^ 2

theorem asymPolar_one_step_progress {T d L : ℕ} {ε M_B r l u σ h : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u) (hh0 : 0 < h)
    (B W W' : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B)
    (hframe : AggFrameCond ε B X₀ σ)
    (hW : ∀ ℓ, SpecLe (W ℓ) (radiusStar d T ε M_B r l u σ))
    (hW' : ∀ ℓ, SpecLe (W' ℓ) (radiusStar d T ε M_B r l u σ))
    (hstep : AsymPolarStepSpec ε B X₀ YStar r l u h W W')
    (he_gt : 4 * h * featM d T ^ 2 / progQ d T r l u σ <
      Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i))) :
    Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W' X₀ L i - YStar i)) ≤
      Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i)) -
        h * progQ d T r l u σ / 2

theorem preNorm_attn_aggFrame_asymPolar_hitting {T d L : ℕ} {ε M_B r l u σ h : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u) (hh0 : 0 < h)
    (B : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (W : ℕ → Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B)
    (hframe : AggFrameCond ε B X₀ σ)
    (hW0 : ∀ ℓ, W 0 ℓ = 0)
    (hstep : ∀ t, Nonempty (AsymPolarStepSpec ε B X₀ YStar r l u h (W t) (W (t + 1))))
    (he0_pos : 0 < Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)))
    (he0_le : Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) ≤
      progQ d T r l u σ * radiusStar d T ε M_B r l u σ / 4)
    (hh_lt : h < progQ d T r l u σ * Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) /
      (4 * featM d T ^ 2)) :
    let e : ℕ → ℝ := fun t =>
      Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B (W t) X₀ L i - YStar i))
    let τ_bound := ⌈2 * e 0 / (h * progQ d T r l u σ)⌉₊
    ∃ τ ≤ τ_bound,
      e τ ≤ 4 * h * featM d T ^ 2 / progQ d T r l u σ ∧
      (∀ t < τ, 4 * h * featM d T ^ 2 / progQ d T r l u σ < e t ∧
        e (t + 1) ≤ e t - h * progQ d T r l u σ / 2) ∧
      (∀ t ≤ τ, ∀ ℓ, SpecLe (W t ℓ) (radiusStar d T ε M_B r l u σ))

theorem a45_t_gt_d_complementary_attn_witness :
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun ℓ => if ℓ = 0 then 0 else 1
    let X₀ : Fin 2 → Euc 1 := fun i =>
      (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => if i = 0 then 1 else 2)
    (1 < 2) ∧
    (∀ ℓ : Fin 2, ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ∑ i : Fin 2, v i • attnFeat 1 (B ℓ) X₀ i = 0) ∧
    ∃ σ > 0, AggFrameCond 1 B X₀ σ ∧
      ∃ (YStar : Fin 2 → Euc 1) (h : ℝ) (W : ℕ → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
        0 < h ∧
        W 0 = 0 ∧
        (∀ t, Nonempty (AsymPolarStepSpec 1 B X₀ YStar 1 (1 / 2) (1 / 2) h (W t) (W (t + 1)))) ∧
        (∀ t, (∀ ℓ, SpecLe (W t ℓ) (radiusStar 1 2 1 1 1 (1 / 2) (1 / 2) σ)) →
          (σ ^ 2 / 4) * preNormAttnLoss 1 B (W t) X₀ YStar ≤
            ∑ ℓ : Fin 2, frobNorm (exactGradW 1 B (W t) X₀ YStar ℓ) ^ 2) ∧
        ∃ τ ≤ ⌈2 * Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) /
            (h * progQ 1 2 1 (1 / 2) (1 / 2) σ)⌉₊,
          Real.sqrt (tokNormSq (fun i => preNormAttnState 1 (1 / 2) B (W τ) X₀ 2 i - YStar i)) ≤
            4 * h * featM 1 2 ^ 2 / progQ 1 2 1 (1 / 2) (1 / 2) σ ∧
          (∀ t ≤ τ, ∀ ℓ, SpecLe (W t ℓ) (radiusStar 1 2 1 1 1 (1 / 2) (1 / 2) σ))

```

### `D46` — D-ORDER-OBS (`D46`, Flagship Cross-Pillar Unification P0+): — Unprojected Epoch-Order Holonomy & Measurable Held-Out Prediction Gap
*File*: `TheoryLab/NNSubRiemannian/D46EpochOrderHolonomyObs.lean` (3319 lines | 3 theorems, 38 lemmas, 24 defs)

**Definitions**: `tube`, `compField`, `TubularFiberSpec`, `epochIter`, `eulerEpoch`, `epochTraj`, `orderDriftTerm`, `orderDrift`, `rotVec`, `rotVecJ`, `pair5`, `rotW1`, `rotW2`, `rotPhi`, `rotPsi`, `rotPiCLM`, `rotE1`, `rotE2`, ... (+6 more)

```lean
theorem unprojected_epoch_sgd_holonomy_tracking {p q N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {Pmap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {r M₁ M₂ M₃ P₁ P₂ κ : ℝ}
    (hspec : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    (hN : 1 ≤ N)
    {a : Fin N → EuclideanSpace ℝ (Fin q)} (hsum0 : ∑ i : Fin N, a i = 0)
    {ν : Equiv.Perm (Fin N) → ℝ} (hν0 : ∀ π, 0 ≤ ν π) (hν1 : ∑ π, ν π = 1)
    {z₀ : EuclideanSpace ℝ (Fin p)} (hz₀ : Φ z₀ = 0)
    {T : ℝ} (hT : 0 < T)
    {z : ℝ → EuclideanSpace ℝ (Fin p)} (hz_init : z 0 = z₀)
    (hz_ode : ∀ s ∈ Set.Icc (0 : ℝ) T, Φ (z s) = 0 ∧ HasDerivAt z (orderDrift Φ a ν (z s)) s) :
    ∃ (C_T η₀ : ℝ), 0 < C_T ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let K := Nat.floor (T / η ^ 2)
        (∀ (ω : Fin K → Equiv.Perm (Fin N)) (k : ℕ), epochTraj Φ a η z₀ ω k ∈ tube Φ r) ∧
        ∑ ω : Fin K → Equiv.Perm (Fin N),
          prodWeight ν ω *
            ((Finset.range (K + 1)).sup' (by simp) fun k =>
              ‖epochTraj Φ a η z₀ ω k - z ((k : ℝ) * η ^ 2)‖ ^ 2) ≤ C_T * η ^ 2

theorem unprojected_epoch_sgd_observable_tracking {p q m N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {Pmap : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {r M₁ M₂ M₃ P₁ P₂ κ : ℝ}
    (hspec : TubularFiberSpec Φ Pmap r M₁ M₂ M₃ P₁ P₂ κ)
    (hN : 1 ≤ N)
    {a : Fin N → EuclideanSpace ℝ (Fin q)} (hsum0 : ∑ i : Fin N, a i = 0)
    {ν : Equiv.Perm (Fin N) → ℝ} (hν0 : ∀ π, 0 ≤ ν π) (hν1 : ∑ π, ν π = 1)
    {z₀ : EuclideanSpace ℝ (Fin p)} (hz₀ : Φ z₀ = 0)
    {T : ℝ} (hT : 0 < T)
    {z : ℝ → EuclideanSpace ℝ (Fin p)} (hz_init : z 0 = z₀)
    (hz_ode : ∀ s ∈ Set.Icc (0 : ℝ) T, Φ (z s) = 0 ∧ HasDerivAt z (orderDrift Φ a ν (z s)) s)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)} {L_Ψ : ℝ} (hLΨ : 0 ≤ L_Ψ)
    (hΨ_lip : ∀ x ∈ tube Φ r, ∀ y ∈ tube Φ r, ‖Ψ x - Ψ y‖ ≤ L_Ψ * ‖x - y‖) :
    ∃ (C_T η₀ : ℝ), 0 < C_T ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let K := Nat.floor (T / η ^ 2)
        ∑ ω : Fin K → Equiv.Perm (Fin N),
          prodWeight ν ω *
            ((Finset.range (K + 1)).sup' (by simp) fun k =>
              ‖Ψ (epochTraj Φ a η z₀ ω k) - Ψ (z ((k : ℝ) * η ^ 2))‖ ^ 2) ≤
            C_T * L_Ψ ^ 2 * η ^ 2

theorem rotation_epoch_order_obs_witness :
    let ν_fwd : Equiv.Perm (Fin 3) → ℝ := fun π => if π = 1 then 1 else 0
    let ν_rev : Equiv.Perm (Fin 3) → ℝ := fun π => if π = Equiv.swap 0 2 then 1 else 0
    (∀ z, rotPhi z = 0 → vertCouplingPlus rotPhi z rotE1 rotE2 = 0 ∧
        vertCouplingMinus rotPhi z rotE1 rotE2 = -rotEPhi) ∧
    (∀ s : ℝ, rotPhi (rotSlow 1 s) = 0 ∧ rotPhi (rotSlow (-1) s) = 0 ∧
        rotTestLoss (rotSlow 1 s) = 1 - Real.sin s ∧ rotTestLoss (rotSlow (-1) s) = 1 + Real.sin s) ∧
    (rotTestLoss (rotSlow 1 (Real.pi / 2)) = 0 ∧ rotTestLoss (rotSlow (-1) (Real.pi / 2)) = 2) ∧
    (∃ (C η₀ : ℝ), 0 < C ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let K := Nat.floor ((Real.pi / 2) / η ^ 2)
        ((Finset.range (K + 1)).sup' (by simp) fun k =>
            ‖epochTraj rotPhi rotTargets η rotInit (fun _ : Fin K => (1 : Equiv.Perm (Fin 3))) k -
              rotSlow 1 ((k : ℝ) * η ^ 2)‖ ^ 2) ≤ C * η ^ 2 ∧
        ((Finset.range (K + 1)).sup' (by simp) fun k =>
            ‖epochTraj rotPhi rotTargets η rotInit (fun _ : Fin K => Equiv.swap (0 : Fin 3) 2) k -
              rotSlow (-1) ((k : ℝ) * η ^ 2)‖ ^ 2) ≤ C * η ^ 2)

```

### `D45` — D45 Stage 1 (`D-5` | `D43`): — Finite-Step `λ > 0` Delayed-Plateau Memorization & Phase-3 Decay Tail — on the Coupled `(N + 2)`-Parameter Softmax-Attention vs. Lookup-Memorizer Sys
*File*: `TheoryLab/NNSubRiemannian/D45AttnGrokDelayedPlateauStage1.lean` (506 lines | 4 theorems, 3 lemmas, 2 defs)

**Definitions**: `redTrainLoss`, `InPhase1Inv`

```lean
theorem attnGrokRed_inv_all {N T : ℕ} (hN : 4 ≤ N) (hTN : 4 * N ≤ T)
    {η lam : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam) (hlamN : lam * (N : ℝ) ≤ 1 / 16) :
    ∀ t : ℕ, InPhase1Inv T ((attnGrokRedStep N T η lam)^[t] (0, 0, 0))
  | 0 => ⟨le_rfl, by norm_num, le_rfl, by norm_num, le_rfl, by norm_num, by norm_num⟩
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact attnGrokRed_inv_step hN hTN hη0 hη1 hlam0 hlamN
      (attnGrokRed_inv_all hN hTN hη0 hη1 hlam0 hlamN t)
/-- **Universal Bernoulli Delayed-Generalization Plateau Lower Bound**:
From ANY step `t₁` with `m_{t₁} ≥ 3/4` and `e_s ≥ 0` on `[t₁, t₁ + k)` (works for ANY `T ≥ 2`!),
for ALL `k` with `k η λ ≤ 1/4`, `m_{t₁ + k} ≥ 9/16` and `testLoss(t₁ + k) ≥ 81/512 > 1/8`. -/

theorem attnGrokRed_phase1_and_delayed_plateau {N T : ℕ} (hN : 4 ≤ N) (hTN : 4 * N ≤ T)
    {η lam : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam) (hlamN : lam * (N : ℝ) ≤ 1 / 16) :
    ∃ t₁ : ℕ, (t₁ : ℝ) ≤ 6 * (N : ℝ) / η + 1 ∧
      let s₁ := (attnGrokRedStep N T η lam)^[t₁] (0, 0, 0)
      (3 / 4 : ℝ) ≤ s₁.2.2 ∧
      s₁.2.1 * attnProb T s₁.1 ≤ 1 / 16 ∧
      redTrainLoss T s₁ ≤ 1 / 32 ∧
      (∀ k : ℕ, (k : ℝ) * η * lam ≤ 1 / 4 →
        let sk := (attnGrokRedStep N T η lam)^[t₁ + k] (0, 0, 0)
        let full := (attnGrokFullStep N T η lam)^[t₁ + k] (0, 0, fun _ => 0)
        full = (sk.1, sk.2.1, fun _ => sk.2.2) ∧
        (9 / 16 : ℝ) ≤ sk.2.2 ∧
        (1 / 8 : ℝ) < attnGrokTestLoss T full.1 full.2.1)

theorem attnGrokRed_phase3_exp_m_decay {N T : ℕ} (hN : 0 < N)
    {η lam : ℝ} (hη0 : 0 < η) (hlam0 : 0 < lam) (hηlam : η * lam ≤ 2)
    {s₀ : ℝ × ℝ × ℝ} (k : ℕ)
    (he_small : ∀ j < k,
      let s := (attnGrokRedStep N T η lam)^[j] s₀
      1 - s.2.1 * attnProb T s.1 - s.2.2 ≤ ((N : ℝ) * lam / 2) * s.2.2) :
    let sk := (attnGrokRedStep N T η lam)^[k] s₀
    sk.2.2 ≤ (1 - η * lam / 2) ^ k * s₀.2.2

theorem d45_delayed_plateau_stage1_witness :
    ∃ t₁ : ℕ, t₁ ≤ 97 ∧
      redTrainLoss 16 ((attnGrokRedStep 4 16 (1 / 4) (1 / 1000))^[t₁] (0, 0, 0)) ≤ 1 / 32 ∧
      ∀ k : ℕ, k ≤ 1000 →
        let full := (attnGrokFullStep 4 16 (1 / 4) (1 / 1000))^[t₁ + k] (0, 0, fun _ => 0)
        (1 / 8 : ℝ) < attnGrokTestLoss 16 full.1 full.2.1

```

### `O49` — O49 (`O-4` | `O05 × D04 × O37`): — Non-Quadratic Critical Batch Size Under Trajectory-Dependent Sampling — (With/Without Replacement, Expected Smoothness, `PL` Phase Transitions & 
*File*: `TheoryLab/NNSubRiemannian/O49NonQuadraticCriticalBatch.lean` (1900 lines | 21 theorems, 26 lemmas, 21 defs)

**Definitions**: `empMean`, `empVar`, `batchAvgWR`, `batchAvgWO`, `unifExpectWR`, `unifExpectWRVec`, `unifExpectWO`, `unifExpectWOVec`, `sampleCoeffWR`, `sampleCoeffWO`, `IsLSmooth`, `IsMuPL`, `mbStepWR`, `mbStepWO`, `trajExpectWR`, `trajExpectWO`, `evalFactorWO`, `nonconvexPLObj`, ... (+3 more)

```lean
theorem finset_mb_mean_and_var_with_repl {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (g : Fin n → E) :
    unifExpectWRVec (batchAvgWR (B

theorem finset_mb_mean_and_var_without_repl {n B : ℕ}
    (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (g : Fin n → E) :
    unifExpectWOVec (B

theorem wo_onestep_optimal_step_and_improvement {n B : ℕ}
    (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n) {L : ℝ} (hL : 0 < L)
    (g : Fin n → E) (hμ : 0 < ‖empMean g‖ ^ 2) :
    let gSq := ‖empMean g‖ ^ 2
    let σSq := empVar g
    let α := ((n : ℝ) - (B : ℝ)) / ((n : ℝ) - 1)
    let ηWO := (1 / L) * ((B : ℝ) / ((B : ℝ) + α * σSq / gSq))
    let ΔWO := (gSq / (2 * L)) * ((B : ℝ) / ((B : ℝ) + α * σSq / gSq))
    let ΔWR := (gSq / (2 * L)) * ((B : ℝ) / ((B : ℝ) + σSq / gSq))
    (∀ η : ℝ, batchDescent L gSq (α * σSq) η (B : ℝ) ≤ ΔWO ∧
      (batchDescent L gSq (α * σSq) η (B : ℝ) = ΔWO ↔ η = ηWO)) ∧
    ΔWR ≤ ΔWO ∧
    (2 ≤ B → 0 < σSq → ΔWR < ΔWO) ∧
    (B = n → ηWO = 1 / L ∧ ΔWO = gSq / (2 * L))

theorem individual_smooth_implies_expected_smoothness {n : ℕ} (hn : 0 < n)
    {Lmax FStar : ℝ} {Li : Fin n → ℝ} {fStarI : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hLi_nn : ∀ i : Fin n, 0 ≤ Li i) (hLi_le : ∀ i : Fin n, Li i ≤ Lmax)
    (hs : ∀ i : Fin n, IsLSmooth (Li i) (f i) (g i))
    (hlb : ∀ i : Fin n, ∀ y : E, fStarI i ≤ f i y) (x : E) :
    let F_x := (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
    let avgStar := (n : ℝ)⁻¹ * ∑ i : Fin n, fStarI i
    empVar (fun i => g i x) ≤
      2 * Lmax * (F_x - FStar) + 2 * Lmax * (FStar - avgStar) - ‖empMean (fun i => g i x)‖ ^ 2

theorem trajectory_nsr_two_sided_sandwich {n : ℕ} {L μ fStar ρ ρLo σSq σLoSq : ℝ}
    {F : E → ℝ} {gradF : E → E} {g : Fin n → E → E}
    (hs : IsLSmooth L F gradF) (hpl : IsMuPL μ fStar F gradF) (hL : 0 < L) (hμ : 0 < μ)
    (hvar_up : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖gradF x‖ ^ 2 + σSq)
    (hvar_lo : ∀ x : E, (ρLo - 1) * ‖gradF x‖ ^ 2 + σLoSq ≤ empVar (fun i => g i x))
    (hσ_nn : 0 ≤ σSq) (hσLo_nn : 0 ≤ σLoSq) (x : E) (hx : fStar < F x) :
    (ρLo - 1) + σLoSq / (2 * L * (F x - fStar)) ≤ empVar (fun i => g i x) / ‖gradF x‖ ^ 2 ∧
    empVar (fun i => g i x) / ‖gradF x‖ ^ 2 ≤ (ρ - 1) + σSq / (2 * μ * (F x - fStar))

theorem trajExpectWR_unroll_exact {n B : ℕ} (hn : 0 < n) (step : E → (Fin B → Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ x, unifExpectWR (fun idx => Δ (step x idx)) ≤ q * Δ x + d) :
    ∀ t x, trajExpectWR step Δ t x ≤ q ^ t * Δ x + d * ((1 - q ^ t) / (1 - q))
  | 0, x => by simp [trajExpectWR]
  | t + 1, x => by
    have h1q : (1 - q) ≠ 0

theorem trajExpectWR_unroll {n B : ℕ} (hn : 0 < n) (step : E → (Fin B → Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hd : 0 ≤ d)
    (hstep : ∀ x, unifExpectWR (fun idx => Δ (step x idx)) ≤ q * Δ x + d) (t : ℕ) (x : E) :
    trajExpectWR step Δ t x ≤ q ^ t * Δ x + d / (1 - q)

theorem trajExpectWO_unroll_exact {n B : ℕ} (hBn : B ≤ n) (step : E → Finset (Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ x, unifExpectWO (B

theorem trajExpectWO_unroll {n B : ℕ} (hBn : B ≤ n) (step : E → Finset (Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hd : 0 ≤ d)
    (hstep : ∀ x, unifExpectWO (B

theorem nonquad_onestep_descent_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x))) (η : ℝ) (x : E) :
    let gradF_x := empMean (fun i => g i x)
    unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR g η x idx)) ≤
      F x - η * (1 - L * η / 2) * ‖gradF_x‖ ^ 2 +
        (L * sampleCoeffWR B * η ^ 2 / 2) * empVar (fun i => g i x)

theorem nonquad_onestep_descent_wo {n B : ℕ} (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {L : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x))) (η : ℝ) (x : E) :
    let gradF_x := empMean (fun i => g i x)
    unifExpectWO (B

theorem nonquad_interp_global_linear_conv_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L μ fStar ρ : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 1 ≤ ρ)
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ fStar F (fun x => empMean (fun i => g i x)))
    (hsgc : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖empMean (fun i => g i x)‖ ^ 2)
    (t : ℕ) (x₀ : E) :
    let ηStar := 1 / (L * (1 + sampleCoeffWR B * (ρ - 1)))
    let qStar := 1 - μ * ηStar
    0 ≤ qStar ∧ qStar < 1 ∧
    trajExpectWR (B := B) (mbStepWR (B := B) g ηStar) (fun x => F x - fStar) t x₀ ≤ qStar ^ t * (F x₀ - fStar)

theorem nonquad_interp_global_linear_conv_wo {n B : ℕ}
    (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {L μ fStar ρ : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 1 ≤ ρ)
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ fStar F (fun x => empMean (fun i => g i x)))
    (hsgc : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖empMean (fun i => g i x)‖ ^ 2)
    (t : ℕ) (x₀ : E) :
    let ηStar := 1 / (L * (1 + sampleCoeffWO n B * (ρ - 1)))
    let qStar := 1 - μ * ηStar
    0 ≤ qStar ∧ qStar < 1 ∧
    trajExpectWO (B

theorem nonquad_wo_eval_dichotomy {n : ℕ} (h2 : 2 ≤ n) (ρ : ℝ) :
    (∀ B : ℕ, 1 ≤ B → B ≤ n →
      evalFactorWO n B ρ = (B : ℝ) + (((n : ℝ) - (B : ℝ)) / ((n : ℝ) - 1)) * (ρ - 1)) ∧
    (∀ B₁ B₂ : ℕ, 1 ≤ B₁ → 1 ≤ B₂ →
      evalFactorWO n B₁ ρ - evalFactorWO n B₂ ρ =
        ((B₁ : ℝ) - (B₂ : ℝ)) * (((n : ℝ) - ρ) / ((n : ℝ) - 1))) ∧
    (ρ < (n : ℝ) → ∀ B : ℕ, 2 ≤ B → B ≤ n → evalFactorWO n 1 ρ < evalFactorWO n B ρ) ∧
    (ρ = (n : ℝ) → ∀ B : ℕ, 1 ≤ B → B ≤ n → evalFactorWO n B ρ = (n : ℝ)) ∧
    ((n : ℝ) < ρ → ∀ B : ℕ, 1 ≤ B → B < n → evalFactorWO n n ρ < evalFactorWO n B ρ)

theorem nonquad_noninterp_target_phase_transition_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L μ fStar ρ σSq ε : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 1 ≤ ρ) (hσ : 0 < σSq) (hε : 0 < ε)
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ fStar F (fun x => empMean (fun i => g i x)))
    (hvar : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖empMean (fun i => g i x)‖ ^ 2 + σSq) :
    let Bcrit := σSq / (μ * ε) - (ρ - 1)
    let ηCurv := 1 / (L * (1 + sampleCoeffWR B * (ρ - 1)))
    let ηNoise := μ * ε * (B : ℝ) / (L * σSq)
    let ηAdm := min ηCurv ηNoise
    (ηCurv ≤ ηNoise ↔ Bcrit ≤ (B : ℝ)) ∧
    (σSq / ρ ≤ μ * ε → Bcrit ≤ 1 ∧ ηAdm = ηCurv) ∧
    (μ * ε < σSq / ρ → 1 < Bcrit) ∧
    ((B : ℝ) ≤ Bcrit → ηAdm = ηNoise ∧
      (B : ℝ) / (μ * ηAdm) = L * σSq / (μ ^ 2 * ε)) ∧
    (Bcrit ≤ (B : ℝ) → ηAdm = ηCurv ∧
      (B : ℝ) / (μ * ηAdm) = (L / μ) * ((B : ℝ) + (ρ - 1))) ∧
    (∀ (t : ℕ) (x₀ : E), 0 < F x₀ - fStar →
      Real.log (2 * (F x₀ - fStar) / ε) / (μ * ηAdm) ≤ (t : ℝ) →
      trajExpectWR (B := B) (mbStepWR (B := B) g ηAdm) (fun x => F x - fStar) t x₀ ≤ ε)

theorem nonquad_expected_smoothness_pl_conv_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L Lmax μ FStar : ℝ} {Li : Fin n → ℝ} {fStarI : Fin n → ℝ}
    {F : E → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (_hLmax : 0 < Lmax) (hμ : 0 < μ) (hμL : μ ≤ L) (hμLmax : μ ≤ Lmax)
    (hLi_nn : ∀ i, 0 ≤ Li i) (hLi_le : ∀ i, Li i ≤ Lmax)
    (hsI : ∀ i, IsLSmooth (Li i) (f i) (g i))
    (hlbI : ∀ i y, fStarI i ≤ f i y)
    (hF_def : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
    (hsF : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ FStar F (fun x => empMean (fun i => g i x)))
    (hσ_nn : 0 ≤ 2 * Lmax * (FStar - (n : ℝ)⁻¹ * ∑ i : Fin n, fStarI i))
    (t : ℕ) (x₀ : E) :
    let σInt := 2 * Lmax * (FStar - (n : ℝ)⁻¹ * ∑ i : Fin n, fStarI i)
    let c := sampleCoeffWR B
    let ηStar := (1 / L) * (1 / (1 + c * (Lmax / μ - 1)))
    let qStar := 1 - μ * ηStar
    0 ≤ qStar ∧ qStar < 1 ∧
    trajExpectWR (B

theorem nonconvexPLObj_strictly_nonconvex :
    deriv (deriv nonconvexPLObj) (Real.pi / 2) = -1 ∧
    deriv (deriv nonconvexPLObj) (Real.pi / 2) < 0

theorem nonconvexPLObj_smooth_and_pl :
    IsLSmooth 3 nonconvexPLObj nonconvexPLGrad ∧
    IsMuPL (1 / 27 : ℝ) 0 nonconvexPLObj nonconvexPLGrad

theorem nonconvex_pl_nsr_interp_vs_noisy :
    let gInterp : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then (1 / 2 : ℝ) * nonconvexPLGrad x else (3 / 2 : ℝ) * nonconvexPLGrad x
    let gNoisy : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then nonconvexPLGrad x - 1 else nonconvexPLGrad x + 1
    (∀ x : ℝ, empMean (fun i => gInterp i x) = nonconvexPLGrad x) ∧
    (∀ x : ℝ, empVar (fun i => gInterp i x) = (1 / 4 : ℝ) * (nonconvexPLGrad x) ^ 2) ∧
    (∀ (t : ℕ) (x₀ : ℝ),
      trajExpectWR (B

theorem interp2D_dynamic_nsr_jump_and_proxy_failure :
    let xFast : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let xSlow : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x => empMean (fun i => interp2DG i x)
    IsLSmooth 4 interp2DF gradF ∧
    IsMuPL 1 0 interp2DF gradF ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), empVar (fun i => interp2DG i x) ≤ 4 * ‖gradF x‖ ^ 2) ∧
    empVar (fun i => interp2DG i xFast) / ‖gradF xFast‖ ^ 2 = 1 / 4 ∧
    empVar (fun i => interp2DG i xSlow) / ‖gradF xSlow‖ ^ 2 = 4 ∧
    evalFactorWO 2 1 (5 / 4) < evalFactorWO 2 2 (5 / 4) ∧
    evalFactorWO 2 2 5 < evalFactorWO 2 1 5 ∧
    unifExpectWR (B

theorem o49_nonquad_critical_batch_witness :
    sampleCoeffWO 4 2 = 1 / 3 ∧
    sampleCoeffWO 4 2 < sampleCoeffWR 2 ∧
    ((1 : ℝ) / (1 * (1 / 100)) - (2 - 1) = 99) ∧
    ((1 : ℝ) / (1 * (1 / 10000)) - (2 - 1) = 9999) ∧
    (100 * ((1 : ℝ) / (1 * (1 / 100)) - (2 - 1)) < (1 : ℝ) / (1 * (1 / 10000)) - (2 - 1)) ∧
    deriv (deriv nonconvexPLObj) (Real.pi / 2) < 0

```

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
