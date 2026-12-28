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
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `auto-explore` @ `bfd8c4f`, committed `2026-12-28 21:32:23 +0000`)
- **Generated**: `2026-12-28 21:36 UTC`
- **Lean 4 Integrity Scan**: `PASSED: 245 Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom``
- **Scale**: `245` Lean files (`203,351` lines), **`1528`** public `theorem` declarations, **`836`** public `lemma` declarations
- **Pillar Breakdown**: `C`=6 (Core Base) | `E`=25 (Linear Matrix Geometry, CLOSED) | `A`=53 (Architecture) | `O`=53 (Optimizers) | `D`=53 (Dynamics & Generalization) | `M`=53 (Macro Effective Theory) | Base=2

---
## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)

### `D55` — D55 (`D-19` | NEW Level-2 Frontier: Birkhoff–Hilbert Projective Contraction & Perron–Frobenius, Turing (1952) Diffusion-Driven Instability, Subshift Topological Entropy & Artin–Maz
*File*: `TheoryLab/NNSubRiemannian/D55BirkhoffTuringSymbolicAndSBC.lean` (1900 lines | 5 theorems, 0 lemmas, 8 defs)

**Definitions**: `hilbertMax`, `hilbertMin`, `hilbertDist`, `birkhoffPsi`, `birkhoffDiam`, `turingMat`, `wordCount`, `goldenMat`

```lean
theorem birkhoff_hilbert_and_perron_frobenius {n : ℕ} (hn : 0 < n) :
    (∀ (x y z : Fin n → ℝ), (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, 0 < z i) →
      0 ≤ hilbertDist hn x y ∧
      (hilbertDist hn x y = 0 ↔ ∃ c : ℝ, 0 < c ∧ x = c • y) ∧
      hilbertDist hn x y = hilbertDist hn y x ∧
      hilbertDist hn x z ≤ hilbertDist hn x y + hilbertDist hn y z ∧
      ∀ a b : ℝ, 0 < a → 0 < b →
        hilbertDist hn (a • x) (b • y) = hilbertDist hn x y) ∧
    (∀ (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0 < A i j) →
      let κ := Real.tanh (birkhoffDiam hn A / 4)
      0 ≤ κ ∧ κ < 1 ∧
      (∀ (x y : Fin n → ℝ), (∀ i, 0 < x i) → (∀ i, 0 < y i) →
        hilbertDist hn (A.mulVec x) (A.mulVec y) ≤ κ * hilbertDist hn x y) ∧
      ∃ (lam : ℝ) (v : Fin n → ℝ),
        0 < lam ∧ (∀ i, 0 < v i) ∧ ∑ i, v i = 1 ∧ A.mulVec v = lam • v ∧
        (∀ (mu : ℝ) (w : Fin n → ℝ), (∀ i, 0 < w i) → A.mulVec w = mu • w →
          mu = lam ∧ ∃ c : ℝ, 0 < c ∧ w = c • v) ∧
        (∀ (x : Fin n → ℝ), (∀ i, 0 < x i) →
          (∀ t : ℕ, hilbertDist hn ((A.mulVec)^[t] x) v ≤ κ ^ t * hilbertDist hn x v) ∧
          hilbertMin hn (A.mulVec x) x ≤ lam ∧ lam ≤ hilbertMax hn (A.mulVec x) x))

theorem turing_instability_1952 (a b c d D1 D2 : ℝ) (hD1 : 0 < D1) (hD2 : 0 < D2)
    (htr : a + d < 0) (hdet : 0 < a * d - b * c) :
    let trA := a + d
    let detA := a * d - b * c
    let β := D2 * a + D1 * d
    let qStar := β / (2 * D1 * D2)
    (∀ q : ℝ, (turingMat a b c d D1 D2 q).trace = trA - q * (D1 + D2) ∧
      (turingMat a b c d D1 D2 q).det = D1 * D2 * q ^ 2 - β * q + detA) ∧
    ((∃ q : ℝ, 0 < q ∧ (turingMat a b c d D1 D2 q).det < 0) ↔
      0 < β ∧ 4 * D1 * D2 * detA < β ^ 2) ∧
    ((∃ q : ℝ, 0 < q ∧ (turingMat a b c d D1 D2 q).det < 0) ↔
      2 * Real.sqrt (D1 * D2 * detA) < β) ∧
    (0 < β ∧ 4 * D1 * D2 * detA < β ^ 2 →
      0 < qStar ∧
      (turingMat a b c d D1 D2 qStar).det = detA - β ^ 2 / (4 * D1 * D2) ∧
      (turingMat a b c d D1 D2 qStar).det < 0 ∧
      (∀ q : ℝ, (turingMat a b c d D1 D2 qStar).det ≤ (turingMat a b c d D1 D2 q).det) ∧
      a * d < 0 ∧ b * c < 0 ∧ D1 ≠ D2 ∧ (0 < a → D1 < D2) ∧
      (let rad := Real.sqrt (β ^ 2 - 4 * D1 * D2 * detA)
       let qm := (β - rad) / (2 * D1 * D2)
       let qp := (β + rad) / (2 * D1 * D2)
       0 < qm ∧ qm < qp ∧
       ∀ q : ℝ, (turingMat a b c d D1 D2 q).det < 0 ↔ qm < q ∧ q < qp)) ∧
    (∀ q : ℝ, 0 ≤ q → (turingMat a b c d D1 D2 q).det < 0 →
      let M := turingMat a b c d D1 D2 q
      let lam := (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
      0 < lam ∧ M.trace < 0 ∧
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M.mulVec v = lam • v ∧
        ∀ (t : ℝ) (i : Fin 2),
          HasDerivAt (fun s => Real.exp (lam * s) * v i)
            (M.mulVec (fun j => Real.exp (lam * t) * v j) i) t) ∧
    (D1 = D2 → ∀ q : ℝ, 0 ≤ q →
      (turingMat a b c d D1 D2 q).trace < 0 ∧ 0 < (turingMat a b c d D1 D2 q).det)

theorem symbolic_dynamics_and_zeta :
    (∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℕ),
      (∀ m n : ℕ, wordCount M (m + n) ≤ wordCount M m * wordCount M n) ∧
      ((∀ n : ℕ, 1 ≤ wordCount M n) →
        Tendsto (fun n : ℕ => Real.log (wordCount M n : ℝ) / (n : ℝ)) atTop
          (𝓝 (sInf {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = Real.log (wordCount M m : ℝ) / (m : ℝ)})))) ∧
    (∀ (k : ℕ) (hk : 0 < k) (M : Matrix (Fin k) (Fin k) ℕ) (lam : ℝ) (v : Fin k → ℝ),
      0 < lam → (∀ i, 0 < v i) →
      (M.map (Nat.cast : ℕ → ℝ)).mulVec v = lam • v →
      Tendsto (fun n : ℕ => Real.log (wordCount M n : ℝ) / (n : ℝ)) atTop (𝓝 (Real.log lam))) ∧
    (let φ := (1 + Real.sqrt 5) / 2
     let ψ := (1 - Real.sqrt 5) / 2
     (∀ n : ℕ, wordCount goldenMat n = Nat.fib (n + 3)) ∧
     (∀ n : ℕ, ((goldenMat ^ n).trace : ℝ) = φ ^ n + ψ ^ n) ∧
     Tendsto (fun n : ℕ => Real.log (wordCount goldenMat n : ℝ) / (n : ℝ)) atTop (𝓝 (Real.log φ)) ∧
     Real.log φ < Real.log 2) ∧
    (∀ (k : ℕ) (M P : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ) (z : ℝ),
      IsUnit P → M = P * Matrix.diagonal lam * P⁻¹ →
      (∀ i : Fin k, |lam i * z| < 1) →
      HasSum (fun n : ℕ => (M ^ (n + 1)).trace * z ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        (-∑ i : Fin k, Real.log (1 - lam i * z)) ∧
      Real.exp (∑' n : ℕ, (M ^ (n + 1)).trace * z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
        ((1 - z • M).det)⁻¹) ∧
    (let φ := (1 + Real.sqrt 5) / 2
     ∀ z : ℝ, |z| < φ⁻¹ →
      Real.exp (∑' n : ℕ, ((goldenMat ^ (n + 1)).trace : ℝ) * z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
        (1 - z - z ^ 2)⁻¹)

theorem sbc_nesterov_ode_and_heavy_ball :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
       (r t0 : ℝ) (f : E → ℝ) (g : E → E) (x v : ℝ → E) (xStar : E),
      3 ≤ r → 0 < t0 →
      (∀ y : E, f y + inner ℝ (g y) (xStar - y) ≤ f xStar) →
      (∀ y : E, f xStar ≤ f y) →
      (∀ t : ℝ, t0 ≤ t → HasDerivAt x (v t) t) →
      (∀ t : ℝ, t0 ≤ t → HasDerivAt v (-(r / t) • v t - g (x t)) t) →
      (∀ t : ℝ, t0 ≤ t → HasDerivAt (fun s => f (x s)) (inner ℝ (g (x t)) (v t)) t) →
      let α := r - 1
      let u := fun t : ℝ => x t - xStar + (t / α) • v t
      let Efun := fun t : ℝ => t ^ 2 * (f (x t) - f xStar) + (α ^ 2 / 2) * ‖u t‖ ^ 2
      (∀ t : ℝ, t0 ≤ t →
        ∃ d : ℝ, HasDerivAt Efun d t ∧ d ≤ -(r - 3) * t * (f (x t) - f xStar) ∧ d ≤ 0) ∧
      (∀ t : ℝ, t0 ≤ t → f (x t) - f xStar ≤ Efun t0 / t ^ 2)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
       (γ : ℝ) (f : E → ℝ) (g : E → E) (x v : ℝ → E),
      0 ≤ γ →
      (∀ t : ℝ, HasDerivAt v (-γ • v t - g (x t)) t) →
      (∀ t : ℝ, HasDerivAt (fun s => f (x s)) (inner ℝ (g (x t)) (v t)) t) →
      ∀ t : ℝ, HasDerivAt (fun s => f (x s) + (1 / 2 : ℝ) * ‖v s‖ ^ 2) (-γ * ‖v t‖ ^ 2) t ∧
        -γ * ‖v t‖ ^ 2 ≤ 0) ∧
    (∀ (μ γ c1 c2 : ℝ), 0 < μ → 0 < γ →
      (let xCrit := fun t : ℝ => (c1 + c2 * t) * Real.exp (-Real.sqrt μ * t)
       γ = 2 * Real.sqrt μ → ∀ t : ℝ,
         deriv (deriv xCrit) t + γ * deriv xCrit t + μ * xCrit t = 0) ∧
      (γ < 2 * Real.sqrt μ →
       let ω := Real.sqrt (4 * μ - γ ^ 2) / 2
       let xUnd := fun t : ℝ => Real.exp (-(γ / 2) * t) * (c1 * Real.cos (ω * t) + c2 * Real.sin (ω * t))
       0 < ω ∧ γ / 2 < Real.sqrt μ ∧
       ∀ t : ℝ, deriv (deriv xUnd) t + γ * deriv xUnd t + μ * xUnd t = 0) ∧
      (2 * Real.sqrt μ < γ →
       let rp := (-γ + Real.sqrt (γ ^ 2 - 4 * μ)) / 2
       let rm := (-γ - Real.sqrt (γ ^ 2 - 4 * μ)) / 2
       let xOvr := fun t : ℝ => c1 * Real.exp (rp * t) + c2 * Real.exp (rm * t)
       rm < -Real.sqrt μ ∧ -Real.sqrt μ < rp ∧ rp < 0 ∧
       ∀ t : ℝ, deriv (deriv xOvr) t + γ * deriv xOvr t + μ * xOvr t = 0))

theorem birkhoff_turing_symbolic_sbc_d55_witness :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
     birkhoffPsi (by norm_num) A = 4 ∧
     Real.tanh (birkhoffDiam (by norm_num) A / 4) = 1 / 3 ∧
     A.mulVec ![1 / 2, 1 / 2] = (3 : ℝ) • ![1 / 2, 1 / 2]) ∧
    ((turingMat 1 (-2) 2 (-2) 1 16 (7 / 16)).det = -17 / 16 ∧
     (turingMat 1 (-2) 2 (-2) 1 16 0).trace = -1 ∧
     (turingMat 1 (-2) 2 (-2) 1 16 0).det = 2) ∧
    (wordCount goldenMat 3 = 8 ∧
     (goldenMat ^ 4).trace = 7 ∧
     Real.exp (∑' n : ℕ, ((goldenMat ^ (n + 1)).trace : ℝ) * (1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) = 4) ∧
    ((1 / 2 : ℝ) < Real.sqrt 1 ∧ -Real.sqrt 1 < (-4 + Real.sqrt (4 ^ 2 - 4 * 1)) / 2)

```

### `A55` — A55 (`A-19` | NEW Level-2 Frontier: Cellular Sheaf Laplacians & Anti-Oversmoothing, 1-Lipschitz Orthogonal Layers (`Cayley` / `Householder QR` / `GroupSort`), Tensor Decomposition 
*File*: `TheoryLab/NNSubRiemannian/A55SheafCayleyQRTensorAndFrames.lean` (1579 lines | 4 theorems, 0 lemmas, 11 defs)

**Definitions**: `stalkSlice`, `sheafCoboundary`, `sheafLaplacian`, `cayley`, `householder`, `maxMin`, `tFrobSq`, `modeApply`, `tuckerProjAux`, `wTensor`, `strassenMul`

```lean
theorem cellular_sheaf_laplacian_and_twisted_cycle :
    (∀ (n m d : ℕ) (src tgt : Fin m → Fin n) (Fsrc Ftgt : Fin m → Matrix (Fin d) (Fin d) ℝ),
      let L := sheafLaplacian src tgt Fsrc Ftgt
      L.IsSymm ∧
      (∀ x : Fin n × Fin d → ℝ,
        x ⬝ᵥ L.mulVec x =
          ∑ e : Fin m, ∑ a : Fin d,
            ((Ftgt e).mulVec (stalkSlice x (tgt e)) a -
              (Fsrc e).mulVec (stalkSlice x (src e)) a) ^ 2) ∧
      (∀ x : Fin n × Fin d → ℝ, 0 ≤ x ⬝ᵥ L.mulVec x) ∧
      (∀ x : Fin n × Fin d → ℝ,
        L.mulVec x = 0 ↔
          ∀ e : Fin m, (Fsrc e).mulVec (stalkSlice x (src e)) =
            (Ftgt e).mulVec (stalkSlice x (tgt e)))) ∧
    (∀ {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (hL : L.IsHermitian)
       (η μ lamMax : ℝ) (x₀ h : Fin N → ℝ),
      0 < η → 0 < μ → μ ≤ lamMax → η * lamMax < 2 →
      (∀ i : Fin N, hL.eigenvalues i = 0 ∨
        (μ ≤ hL.eigenvalues i ∧ hL.eigenvalues i ≤ lamMax)) →
      L.mulVec h = 0 →
      (∀ v : Fin N → ℝ, L.mulVec v = 0 → v ⬝ᵥ (x₀ - h) = 0) →
      let ρ := max |1 - η * μ| |1 - η * lamMax|
      let step := fun x : Fin N → ℝ => (1 - η • L).mulVec x
      ρ < 1 ∧
      ∀ t : ℕ,
        step^[t] x₀ - h = step^[t] (x₀ - h) ∧
        (step^[t] x₀ - h) ⬝ᵥ (step^[t] x₀ - h) ≤ ρ ^ (2 * t) * ((x₀ - h) ⬝ᵥ (x₀ - h))) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℝ),
      let src : Fin n → Fin n := id
      let tgt : Fin n → Fin n := fun e => ⟨(e.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      let Fsrc : Fin n → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
      let Ftgt : Fin n → Matrix (Fin 2) (Fin 2) ℝ :=
        fun e => if e.val + 1 = n then M else 1
      let L := sheafLaplacian src tgt Fsrc Ftgt
      (∀ x : Fin n × Fin 2 → ℝ,
        L.mulVec x = 0 ↔
          (∀ v : Fin n, stalkSlice x v = stalkSlice x ⟨0, by omega⟩) ∧
          M.mulVec (stalkSlice x ⟨0, by omega⟩) = stalkSlice x ⟨0, by omega⟩) ∧
      ((∀ v : Fin 2 → ℝ, M.mulVec v = v → v = 0) →
        ∀ x : Fin n × Fin 2 → ℝ, L.mulVec x = 0 → x = 0) ∧
      (M = 1 → ∀ c : Fin 2 → ℝ,
        L.mulVec (fun p => c p.2) = 0))

theorem cayley_householder_qr_and_groupsort :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Aᵀ = -A →
      let Q := cayley A
      IsUnit (1 + A) ∧
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      1 + Q = (2 : ℝ) • (1 + A)⁻¹ ∧
      IsUnit (1 + Q) ∧
      cayley Q = A ∧
      ∀ (H : Matrix (Fin n) (Fin n) ℝ),
        ∀ i j : Fin n,
          HasDerivAt (fun t : ℝ => cayley (A + t • H) i j)
            (((-2 : ℝ) • ((1 + A)⁻¹ * H * (1 + A)⁻¹)) i j) 0) ∧
    (∀ (m : ℕ) (v : Fin m → ℝ), v ≠ 0 →
      (householder v).IsSymm ∧ householder v * householder v = 1 ∧
      (householder v)ᵀ * householder v = 1 ∧ (householder v).mulVec v = -v ∧
      ∀ w : Fin m → ℝ, v ⬝ᵥ w = 0 → (householder v).mulVec w = w) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin m) (Fin n) ℝ),
        Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = Q * R ∧
        ∀ (i : Fin m) (j : Fin n), j.val < i.val → R i j = 0) ∧
    (∀ a b c d : ℝ,
      (maxMin (a, b)).1 ^ 2 + (maxMin (a, b)).2 ^ 2 = a ^ 2 + b ^ 2 ∧
      ((maxMin (a, b)).1 - (maxMin (c, d)).1) ^ 2 +
        ((maxMin (a, b)).2 - (maxMin (c, d)).2) ^ 2 ≤ (a - c) ^ 2 + (b - d) ^ 2 ∧
      max |(maxMin (a, b)).1 - (maxMin (c, d)).1| |(maxMin (a, b)).2 - (maxMin (c, d)).2| ≤
        max |a - c| |b - d| ∧
      (maxMin (a, -a)).1 = |a|)

theorem tensor_hosvd_border_rank_and_strassen :
    (∀ (d : ℕ) (n : Fin d → ℕ) (Ps : ∀ k : Fin d, Matrix (Fin (n k)) (Fin (n k)) ℝ)
       (T : (∀ j : Fin d, Fin (n j)) → ℝ) (ε : ℝ),
      (∀ k, (Ps k)ᵀ = Ps k ∧ Ps k * Ps k = Ps k) →
      (∀ k, tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) ≤ ε ^ 2) →
      tFrobSq (fun idx => T idx - tuckerProjAux Ps d T idx) ≤
        ∑ k : Fin d, tFrobSq (fun idx => T idx - modeApply k (Ps k) T idx) ∧
      (0 ≤ ε →
        Real.sqrt (tFrobSq (fun idx => T idx - tuckerProjAux Ps d T idx)) ≤
          Real.sqrt (d : ℝ) * ε)) ∧
    ((∀ i j k : Fin 2,
      Tendsto (fun ε : ℝ => ε⁻¹ *
        ((if i = 0 then 1 else ε) * (if j = 0 then 1 else ε) * (if k = 0 then 1 else ε) -
         (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0) * (if k = 0 then 1 else 0)))
        (𝓝[>] (0 : ℝ)) (𝓝 (wTensor i j k))) ∧
     ¬ ∃ u1 v1 w1 u2 v2 w2 : Fin 2 → ℝ,
        ∀ i j k : Fin 2, wTensor i j k = u1 i * v1 j * w1 k + u2 i * v2 j * w2 k) ∧
    (∀ {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R),
      strassenMul A B = A * B) ∧
    (∀ k : ℕ, 1 ≤ k → 7 ^ k < 8 ^ k)

theorem parseval_frames_naimark_and_a55_witness :
    (∀ (m d : ℕ) (f : Fin m → Fin d → ℝ) (A B : ℝ),
      0 < A → A ≤ B →
      (∀ x : Fin d → ℝ, A * (x ⬝ᵥ x) ≤ ∑ k : Fin m, (f k ⬝ᵥ x) ^ 2 ∧
        ∑ k : Fin m, (f k ⬝ᵥ x) ^ 2 ≤ B * (x ⬝ᵥ x)) →
      let F : Matrix (Fin m) (Fin d) ℝ := fun k i => f k i
      let S : Matrix (Fin d) (Fin d) ℝ := Fᵀ * F
      let fdual : Fin m → Fin d → ℝ := fun k => S⁻¹.mulVec (f k)
      S.IsSymm ∧ IsUnit S ∧
      (∀ x : Fin d → ℝ, ∑ k : Fin m, (fdual k ⬝ᵥ x) • f k = x) ∧
      (∀ x : Fin d → ℝ, ∑ k : Fin m, (f k ⬝ᵥ x) • fdual k = x) ∧
      (∀ x : Fin d → ℝ, B⁻¹ * (x ⬝ᵥ x) ≤ ∑ k : Fin m, (fdual k ⬝ᵥ x) ^ 2 ∧
        ∑ k : Fin m, (fdual k ⬝ᵥ x) ^ 2 ≤ A⁻¹ * (x ⬝ᵥ x)) ∧
      (∀ (x : Fin d → ℝ) (c : Fin m → ℝ), ∑ k : Fin m, c k • f k = x →
        ∑ k : Fin m, (c k) ^ 2 =
          ∑ k : Fin m, (fdual k ⬝ᵥ x) ^ 2 + ∑ k : Fin m, (c k - fdual k ⬝ᵥ x) ^ 2)) ∧
    (∀ (m d : ℕ) (F : Matrix (Fin m) (Fin d) ℝ), Fᵀ * F = 1 →
      d ≤ m ∧
      ∃ G : Matrix (Fin m) (Fin (m - d)) ℝ,
        Gᵀ * G = 1 ∧ Fᵀ * G = 0 ∧ F * Fᵀ + G * Gᵀ = 1) ∧
    (let src3 : Fin 3 → Fin 3 := id
     let tgt3 : Fin 3 → Fin 3 := fun e => ⟨(e.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩
     let L_tw := sheafLaplacian src3 tgt3 (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
       (fun e => if e.val + 1 = 3 then (-1 : Matrix (Fin 2) (Fin 2) ℝ) else 1)
     let L_un := sheafLaplacian src3 tgt3 (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
       (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
     (∀ x, L_tw.mulVec x = 0 → x = 0) ∧
     L_un.mulVec (fun p => (![1, 2] : Fin 2 → ℝ) p.2) = 0 ∧
     cayley ![![(0 : ℝ), -1], ![1, 0]] = ![![0, 1], ![-1, 0]] ∧
     ((maxMin (-1, 1)).1 ^ 2 + (maxMin (-1, 1)).2 ^ 2 = 2 ∧
       (max (0 : ℝ) (-1)) ^ 2 + (max (0 : ℝ) 1) ^ 2 = 1) ∧
     (let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![3, 4]]
      let B : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![1, 5]]
      strassenMul A B = ![![4, 10], ![10, 20]] ∧ A * B ≠ B * A) ∧
     (let F : Matrix (Fin 3) (Fin 2) ℝ :=
        ![![Real.sqrt (2 / 3), 0],
          ![-Real.sqrt (2 / 3) / 2, Real.sqrt 2 / 2],
          ![-Real.sqrt (2 / 3) / 2, -Real.sqrt 2 / 2]]
      let G : Matrix (Fin 3) (Fin 1) ℝ :=
        ![![Real.sqrt (1 / 3)], ![Real.sqrt (1 / 3)], ![Real.sqrt (1 / 3)]]
      Fᵀ * F = 1 ∧ Gᵀ * G = 1 ∧ Fᵀ * G = 0 ∧ F * Fᵀ + G * Gᵀ = 1))

```

### `M54` — M54 (`M-19` | NEW Level-2 Frontier: Covering–Packing & Volumetric `ℝ^d` Bounds, Multi-Scale Dudley Chaining, Ford–Fulkerson Max-Flow Min-Cut & Dilworth/Mirsky, Berlekamp–Welch RS D
*File*: `TheoryLab/NNSubRiemannian/M54CoveringDudleyFlowRSAndShamir.lean` (2162 lines | 4 theorems, 0 lemmas, 19 defs)

**Definitions**: `IsEpsCover`, `IsInternalEpsCover`, `IsEpsPacking`, `covNum`, `intCovNum`, `packNum`, `gumbelCdf`, `gumbelPdf`, `frechetCdf`, `weibullCdf`, `IsSkewFlow`, `flowVal`, `IsCut`, `cutCap`, `shamirPoly`, `lagrangeZeroCoeff`, `gaussEntropy`, `gaussFisher`, ... (+1 more)

```lean
theorem covering_packing_dudley_and_gumbel_max :
    (∀ {X : Type*} [PseudoMetricSpace X] (S : Set X) (ε : ℝ),
      TotallyBounded S → 0 < ε →
      packNum S (2 * ε) ≤ covNum S ε ∧ covNum S ε ≤ intCovNum S ε ∧
        intCovNum S ε ≤ packNum S ε) ∧
    (∀ (d : ℕ) (ε : ℝ), 0 < ε →
      (1 / ε) ^ d ≤ (covNum (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ε : ℝ) ∧
      (intCovNum (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ε : ℝ) ≤
        (1 + 2 / ε) ^ d) ∧
    (∀ {Ω α : Type*} [Fintype Ω] (p : Ω → ℝ) (S : Finset α) (hS : S.Nonempty)
       (X : α → Ω → ℝ) (σ : ℝ),
      (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 → 0 ≤ σ →
      (∀ a ∈ S, ∀ lam : ℝ, 0 < lam →
        ∑ ω, p ω * Real.exp (lam * X a ω) ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2)) →
      ∑ ω, p ω * S.sup' hS (fun a => X a ω) ≤ σ * Real.sqrt (2 * Real.log (S.card : ℝ))) ∧
    (∀ {Ω α : Type*} [Fintype Ω] [PseudoMetricSpace α] (K : ℕ) (p : Ω → ℝ)
       (S : Finset α) (hS : S.Nonempty) (T : Fin (K + 1) → Finset α) (hT_ne : ∀ k, (T k).Nonempty)
       (x₀ : α) (ε : Fin (K + 1) → ℝ) (X : α → Ω → ℝ) (σ : ℝ),
      (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 → 0 ≤ σ → (∀ k, 0 ≤ ε k) →
      T 0 = {x₀} → T (Fin.last K) = S →
      (∀ k, IsInternalEpsCover (S : Set α) (T k) (ε k)) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ lam : ℝ, 0 < lam →
        ∑ ω, p ω * Real.exp (lam * (X x ω - X y ω)) ≤
          Real.exp (lam ^ 2 * (σ * dist x y) ^ 2 / 2)) →
      ∑ ω, p ω * S.sup' hS (fun x => X x ω) ≤
        (∑ ω, p ω * X x₀ ω) +
          ∑ k : Fin K, σ * ε k.castSucc * Real.sqrt (2 * Real.log ((T k.succ).card : ℝ))) ∧
    (∀ (n : ℕ), 0 < n →
      (∀ x : ℝ, gumbelCdf (x + Real.log (n : ℝ)) ^ n = gumbelCdf x) ∧
      (∀ α x : ℝ, 0 < α → 0 < x → frechetCdf α ((n : ℝ) ^ α⁻¹ * x) ^ n = frechetCdf α x) ∧
      (∀ α x : ℝ, 0 < α → x < 0 → weibullCdf α ((n : ℝ) ^ (-α⁻¹) * x) ^ n = weibullCdf α x)) ∧
    (∀ (d : ℕ) (z : Fin d → ℝ) (i : Fin d),
      (∫ x : ℝ, gumbelPdf x = 1) ∧
      Integrable (fun x : ℝ =>
        gumbelPdf x * ∏ j ∈ Finset.univ.erase i, gumbelCdf (x + z i - z j)) ∧
      (∫ x : ℝ, gumbelPdf x * ∏ j ∈ Finset.univ.erase i, gumbelCdf (x + z i - z j)) =
        Real.exp (z i) / ∑ j : Fin d, Real.exp (z j) ∧
      (∀ y : ℝ, ∏ j : Fin d, gumbelCdf (y - z j) =
        gumbelCdf (y - Real.log (∑ j : Fin d, Real.exp (z j)))))

theorem max_flow_min_cut_and_dilworth_mirsky :
    (∀ (n : ℕ) (cap : Fin n → Fin n → ℝ) (s t : Fin n) (f : Fin n → Fin n → ℝ)
       (S : Finset (Fin n)),
      IsSkewFlow cap s t f → IsCut s t S → flowVal s f ≤ cutCap cap S) ∧
    (∀ (n : ℕ) (cap : Fin n → Fin n → ℕ) (s t : Fin n), s ≠ t →
      ∃ (f : Fin n → Fin n → ℤ) (fPos : Fin n → Fin n → ℕ) (S : Finset (Fin n)),
        IsSkewFlow (fun u v => (cap u v : ℤ)) s t f ∧
        IsCut s t S ∧
        flowVal s f = cutCap (fun u v => (cap u v : ℤ)) S ∧
        (∀ u v, fPos u v ≤ cap u v) ∧
        (∀ v, v ≠ s → v ≠ t → ∑ u, (fPos u v : ℤ) = ∑ w, (fPos v w : ℤ)) ∧
        (∑ w, (fPos s w : ℤ) - ∑ u, (fPos u s : ℤ) = flowVal s f) ∧
        (∀ g : Fin n → Fin n → ℝ, IsSkewFlow (fun u v => (cap u v : ℝ)) s t g →
          flowVal s g ≤ ((flowVal s f : ℤ) : ℝ))) ∧
    (∀ {α : Type*} [Fintype α] [PartialOrder α] [DecidableEq α]
       [DecidableRel (· ≤ · : α → α → Prop)],
      ∃ (H : ℕ) (As : Fin H → Finset α) (C : Finset α),
        (∀ i, IsAntichain (· ≤ ·) (As i : Set α)) ∧
        (∀ x : α, ∃ i, x ∈ As i) ∧
        IsChain (· ≤ ·) (C : Set α) ∧ C.card = H) ∧
    (∀ {α : Type*} [Fintype α] [PartialOrder α] [DecidableEq α]
       [DecidableRel (· ≤ · : α → α → Prop)],
      ∃ (w : ℕ) (A : Finset α) (Cs : Fin w → Finset α),
        IsAntichain (· ≤ ·) (A : Set α) ∧ A.card = w ∧
        (∀ i, (Cs i).Nonempty ∧ IsChain (· ≤ ·) (Cs i : Set α)) ∧
        (∀ i j, i ≠ j → Disjoint (Cs i) (Cs j)) ∧
        (∀ x : α, ∃ i, x ∈ Cs i) ∧
        (∀ (B : Finset α), IsAntichain (· ≤ ·) (B : Set α) → B.card ≤ w) ∧
        (∀ (k : ℕ) (Ds : Fin k → Finset α),
          (∀ i, IsChain (· ≤ ·) (Ds i : Set α)) → (∀ x : α, ∃ i, x ∈ Ds i) → w ≤ k))

theorem berlekamp_welch_and_shamir_secret_sharing :
    (∀ {K : Type*} [Field K] [DecidableEq K] (n k t : ℕ)
       (α : Fin n → K) (P : K[X]) (r : Fin n → K),
      Function.Injective α → 1 ≤ k → k + 2 * t ≤ n →
      (P = 0 ∨ P.natDegree < k) →
      (Finset.univ.filter fun i : Fin n => r i ≠ P.eval (α i)).card ≤ t →
      (∃ (Q E : K[X]), E.Monic ∧ E.natDegree ≤ t ∧
        (Q = 0 ∨ Q.natDegree < k + t) ∧
        (∀ i : Fin n, Q.eval (α i) = r i * E.eval (α i)) ∧ Q = E * P) ∧
      (∀ (Q' E' : K[X]), E' ≠ 0 → E'.natDegree ≤ t →
        (Q' = 0 ∨ Q'.natDegree < k + t) →
        (∀ i : Fin n, Q'.eval (α i) = r i * E'.eval (α i)) →
        Q' = E' * P ∧ Q' / E' = P) ∧
      (∀ P₂ : K[X], (P₂ = 0 ∨ P₂.natDegree < k) →
        (Finset.univ.filter fun i : Fin n => r i ≠ P₂.eval (α i)).card ≤ t →
        P₂ = P) ∧
      (∀ c : Fin k → K, ∀ i : Fin n,
        (∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).eval (α i) =
          ∑ j : Fin k, c j * (α i) ^ (j : ℕ))) ∧
    (∀ {K : Type*} [Field K] [Fintype K] [DecidableEq K] (n t : ℕ)
       (α : Fin n → K),
      Function.Injective α → (∀ i : Fin n, α i ≠ 0) → 1 ≤ t → t ≤ n →
      (∀ (s : K) (r : Fin (t - 1) → K) (S : Finset (Fin n)), S.card = t →
        ∑ i ∈ S, (shamirPoly s r).eval (α i) * lagrangeZeroCoeff α S i = s) ∧
      (∀ (s : K) (T : Finset (Fin n)), T.card = t - 1 →
        Function.Bijective (fun (r : Fin (t - 1) → K) (i : T) =>
          (shamirPoly s r).eval (α i))) ∧
      (∀ (s : K) (T : Finset (Fin n)) (y : T → K), T.card ≤ t - 1 →
        (Finset.univ.filter fun r : Fin (t - 1) → K =>
          ∀ i : T, (shamirPoly s r).eval (α i) = y i).card =
          Fintype.card K ^ (t - 1 - T.card)))

theorem gaussian_epi_debruijn_stam_and_m54_witness :
    (∀ v₁ v₂ a b : ℝ, 0 < v₁ → 0 < v₂ →
      Real.exp (2 * gaussEntropy (v₁ + v₂)) =
        Real.exp (2 * gaussEntropy v₁) + Real.exp (2 * gaussEntropy v₂) ∧
      (0 < a ^ 2 * v₁ + b ^ 2 * v₂ →
        Real.exp (2 * gaussEntropy (a ^ 2 * v₁ + b ^ 2 * v₂)) =
          a ^ 2 * Real.exp (2 * gaussEntropy v₁) + b ^ 2 * Real.exp (2 * gaussEntropy v₂))) ∧
    (∀ v x : ℝ, 0 < v →
      (∀ t : ℝ, 0 < v + t →
        HasDerivAt (fun s => gaussEntropy (v + s)) ((1 / 2) * gaussFisher (v + t)) t) ∧
      HasDerivAt (fun s => gaussPdf s x) ((1 / 2) * ((x ^ 2 / v ^ 2 - 1 / v) * gaussPdf v x)) v ∧
      HasDerivAt (fun y => deriv (gaussPdf v) y)
        ((x ^ 2 / v ^ 2 - 1 / v) * gaussPdf v x) x ∧
      (∫ y : ℝ, gaussPdf v y = 1) ∧
      (∫ y : ℝ, (-y / v) ^ 2 * gaussPdf v y = gaussFisher v)) ∧
    (∀ v₁ v₂ : ℝ, 0 < v₁ → 0 < v₂ →
      1 / gaussFisher (v₁ + v₂) = 1 / gaussFisher v₁ + 1 / gaussFisher v₂) ∧
    (∀ I₁ I₂ a b : ℝ, 0 < I₁ → 0 < I₂ → a + b = 1 →
      I₁ * I₂ / (I₁ + I₂) ≤ a ^ 2 * I₁ + b ^ 2 * I₂) ∧
    (4 ≤ (covNum (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2) : ℝ) ∧
     (intCovNum (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2) : ℝ) ≤ 25 ∧
     (let cap4 : Fin 4 → Fin 4 → ℕ :=
        ![![0, 2, 1, 0], ![0, 0, 1, 1], ![0, 0, 0, 2], ![0, 0, 0, 0]]
      ∃ (f : Fin 4 → Fin 4 → ℤ) (S : Finset (Fin 4)),
        IsSkewFlow (fun u v => (cap4 u v : ℤ)) 0 3 f ∧ IsCut 0 3 S ∧
        flowVal 0 f = 3 ∧ cutCap (fun u v => (cap4 u v : ℤ)) S = 3) ∧
     (let α5 : Fin 5 → ZMod 7 := ![0, 1, 2, 3, 4]
      let P : (ZMod 7)[X] := Polynomial.C 3 + Polynomial.C 2 * Polynomial.X
      let r5 : Fin 5 → ZMod 7 := ![3, 5, 6, 2, 4]
      ∀ Q' E' : (ZMod 7)[X], E' ≠ 0 → E'.natDegree ≤ 1 →
        (Q' = 0 ∨ Q'.natDegree < 3) →
        (∀ i : Fin 5, Q'.eval (α5 i) = r5 i * E'.eval (α5 i)) → Q' / E' = P) ∧
     (let α3 : Fin 3 → ZMod 5 := ![1, 2, 3]
      let shares := fun i : Fin 3 => (shamirPoly (t := 2) (4 : ZMod 5) ![2]).eval (α3 i)
      ∑ i ∈ ({0, 2} : Finset (Fin 3)), shares i * lagrangeZeroCoeff α3 {0, 2} i = (4 : ZMod 5) ∧
      ∀ s : ZMod 5, ∀ y : ({1} : Finset (Fin 3)) → ZMod 5,
        (Finset.univ.filter fun r : Fin 1 → ZMod 5 =>
          ∀ i : ({1} : Finset (Fin 3)), (shamirPoly (t

```

### `O54` — O54 (`O-18` | NEW Level-2 Frontier: Conjugate Gradient & `A45` Chebyshev Rate, Randomized Kaczmarz & Alternating Projections, Huber / Median / Geometric-Median Breakdown & Blackwel
*File*: `TheoryLab/NNSubRiemannian/O54KaczmarzCGHuberAndBlackwell.lean` (2460 lines | 5 theorems, 0 lemmas, 10 defs)

**Definitions**: `aInner`, `aNormSq`, `CGState`, `cgStep`, `cgIter`, `kaczStep`, `rkExpect`, `huber`, `huberGrad`, `IsSampleMedian`

```lean
theorem conjugate_gradient_krylov_and_chebyshev {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hAsym : A.IsSymm)
    (hApd : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < aNormSq A v)
    (b x₀ xstar : Fin n → ℝ) (hxstar : A.mulVec xstar = b) :
    let hAh : A.IsHermitian

theorem randomized_kaczmarz_and_alt_proj :
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (xstar x₀ : Fin n → ℝ) (lam_min : ℝ),
      0 < m →
      (∀ i : Fin m, 0 < dotProduct (A i) (A i)) →
      (∀ i : Fin m, dotProduct (A i) xstar = b i) →
      let rowSpace := Submodule.span ℝ (Set.range A);
      let frobSq := ∑ i : Fin m, dotProduct (A i) (A i);
      let p : Fin m → ℝ := fun i => dotProduct (A i) (A i) / frobSq;
      x₀ - xstar ∈ rowSpace →
      0 ≤ lam_min →
      (∀ v ∈ rowSpace, lam_min * dotProduct v v ≤ ∑ i : Fin m, (dotProduct (A i) v) ^ 2) →
      (∀ i : Fin m, ∀ x : Fin n → ℝ,
        dotProduct (kaczStep A b i x - xstar) (kaczStep A b i x - xstar) =
          dotProduct (x - xstar) (x - xstar) -
            (dotProduct (A i) (x - xstar)) ^ 2 / dotProduct (A i) (A i)) ∧
      0 ≤ 1 - lam_min / frobSq ∧
      (∀ T : ℕ, rkExpect A b p xstar T x₀ ≤
        (1 - lam_min / frobSq) ^ T * dotProduct (x₀ - xstar) (x₀ - xstar))) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (M N : Submodule ℝ E) (PM PN PI : E →ₗ[ℝ] E) (cF : ℝ),
      (∀ x, PM x ∈ M ∧ ∀ y ∈ M, ⟪x - PM x, y⟫ = 0) →
      (∀ x, PN x ∈ N ∧ ∀ y ∈ N, ⟪x - PN x, y⟫ = 0) →
      (∀ x, PI x ∈ M ⊓ N ∧ ∀ y ∈ M ⊓ N, ⟪x - PI x, y⟫ = 0) →
      0 ≤ cF → cF ≤ 1 →
      (∀ u ∈ M, ∀ v ∈ N, PI u = 0 → PI v = 0 → |⟪u, v⟫| ≤ cF * ‖u‖ * ‖v‖) →
      (∀ x : E, ∀ t : ℕ, 1 ≤ t →
        ‖(PN ∘ PM)^[t] x - PI x‖ ≤ cF ^ (2 * t - 1) * ‖x - PI x‖) ∧
      (∀ u ∈ M, ∀ t : ℕ,
        ‖(PM ∘ PN)^[t] u - PI u‖ ≤ cF ^ (2 * t) * ‖u - PI u‖))

theorem huber_median_and_geometric_median_breakdown :
    (∀ {δ : ℝ}, 0 < δ →
      (∀ t : ℝ, HasDerivAt (huber δ) (huberGrad δ t) t) ∧
      ConvexOn ℝ Set.univ (huber δ) ∧
      (∀ s t : ℝ, |huber δ s - huber δ t| ≤ δ * |s - t|) ∧
      (∀ s t : ℝ, |huberGrad δ s - huberGrad δ t| ≤ |s - t|) ∧
      (∀ t : ℝ, |huberGrad δ t| ≤ δ) ∧
      (∀ t : ℝ, 0 ≤ huber δ t ∧ (huber δ t = 0 ↔ t = 0))) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (x : Fin n → ℝ) (i₀ : Fin n) (M : ℝ),
      ∃ x' : Fin n → ℝ, (∀ i, i ≠ i₀ → x' i = x i) ∧
        M < |(∑ i : Fin n, x' i) / (n : ℝ)|) ∧
    (∀ {n : ℕ}, 0 < n →
      (∀ x : Fin n → ℝ, ∃ m, IsSampleMedian x m) ∧
      (∀ (x x' : Fin n → ℝ) (G : Finset (Fin n)) (R : ℝ),
        0 ≤ R → (∀ i ∈ G, |x i| ≤ R) → (∀ i ∈ G, x' i = x i) →
        n - G.card < (n + 1) / 2 →
        ∀ m, IsSampleMedian x' m → |m| ≤ R) ∧
      (∀ (x : Fin n → ℝ) (M : ℝ), ∃ (x' : Fin n → ℝ) (G : Finset (Fin n)),
        n - G.card = (n + 1) / 2 ∧ (∀ i ∈ G, x' i = x i) ∧
        ∃ m, IsSampleMedian x' m ∧ M < m)) ∧
    (∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      {n : ℕ} (x : Fin n → E) (G : Finset (Fin n)) (c m : E) (R : ℝ),
      0 ≤ R → n < 2 * G.card →
      (∀ i ∈ G, ‖x i - c‖ ≤ R) →
      (∑ i : Fin n, ‖m - x i‖ ≤ ∑ i : Fin n, ‖c - x i‖) →
      ‖m - c‖ ≤ (2 * (G.card : ℝ) / (2 * (G.card : ℝ) - (n : ℝ))) * R)

theorem blackwell_approachability_and_regret_matching :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (S : Set E) (proj : E → E) (v : ℕ → E) (D : ℝ),
      (∀ z, proj z ∈ S ∧ ∀ s ∈ S, ⟪z - proj z, s - proj z⟫ ≤ 0) →
      0 ≤ D →
      (∀ t : ℕ, ∀ s ∈ S, ‖v t - s‖ ≤ D) →
      (∀ t : ℕ, 1 ≤ t →
        let m_t := (t : ℝ)⁻¹ • ∑ r ∈ Finset.range t, v r
        ∃ s_t ∈ S, ⟪m_t - proj m_t, v t⟫ ≤ ⟪m_t - proj m_t, s_t⟫) →
      ∀ T : ℕ, 1 ≤ T →
        let m_T := (T : ℝ)⁻¹ • ∑ r ∈ Finset.range T, v r
        ‖m_T - proj m_T‖ ≤ D / Real.sqrt (T : ℝ)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (S : Set E) (proj : E → E) (v : ℕ → E) (D : ℝ),
      (0 : E) ∈ S →
      (∀ s ∈ S, ∀ c : ℝ, 0 ≤ c → c • s ∈ S) →
      (∀ z, proj z ∈ S ∧ ∀ s ∈ S, ⟪z - proj z, s - proj z⟫ ≤ 0) →
      0 ≤ D →
      (∀ t : ℕ, ‖v t‖ ≤ D) →
      (∀ t : ℕ,
        let S_t := ∑ r ∈ Finset.range t, v r
        ∃ s_t ∈ S, ⟪S_t - proj S_t, v t⟫ ≤ ⟪S_t - proj S_t, s_t⟫) →
      ∀ T : ℕ, 1 ≤ T →
        let m_T := (T : ℝ)⁻¹ • ∑ r ∈ Finset.range T, v r
        ‖m_T - proj m_T‖ ≤ D / Real.sqrt (T : ℝ)) ∧
    (∀ {d : ℕ} (hd : 0 < d) (ℓ : ℕ → Fin d → ℝ) (p : ℕ → Fin d → ℝ) (L : ℝ),
      0 ≤ L →
      (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ L) →
      (∀ t, (∀ i, 0 ≤ p t i) ∧ (∑ i : Fin d, p t i = 1) ∧
        (let R : Fin d → ℝ := fun i =>
          max 0 (∑ r ∈ Finset.range t, ((∑ j : Fin d, p r j * ℓ r j) - ℓ r i))
         0 < ∑ i : Fin d, R i → ∀ i, p t i = R i / ∑ j : Fin d, R j)) →
      ∀ T : ℕ, 1 ≤ T → ∀ iStar : Fin d,
        ((∑ r ∈ Finset.range T, ∑ j : Fin d, p r j * ℓ r j) -
          ∑ r ∈ Finset.range T, ℓ r iStar) / (T : ℝ) ≤
            L * Real.sqrt ((d : ℝ) / (T : ℝ)))

theorem kaczmarz_cg_huber_blackwell_o54_witness :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
     let b : Fin 2 → ℝ := ![1, 4]
     let xstar : Fin 2 → ℝ := ![1, 1]
     (cgIter A b 0 2).x = xstar ∧
     2 * ((Real.sqrt (4 / 1) - 1) / (Real.sqrt (4 / 1) + 1)) ^ 1 = (2 : ℝ) / 3 ∧
     Real.sqrt (aNormSq A ((cgIter A b 0 1).x - xstar)) <
       (2 / 3) * Real.sqrt (aNormSq A (0 - xstar))) ∧
    (let A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
     (∀ T : ℕ, rkExpect A ![1, 1] (fun _ => 1 / 2) ![1, 1] T 0 ≤ (1 / 2 : ℝ) ^ T * 2) ∧
     (∀ t : ℕ, 1 ≤ t →
       let M : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
         Submodule.span ℝ {(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]}
       let N : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
         Submodule.span ℝ {(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, Real.sqrt 3 / 2]}
       let e1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
       let eN : EuclideanSpace ℝ (Fin 2) :=
         (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, Real.sqrt 3 / 2]
       let PM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
         { toFun

```

### `D54` — D54 (`D-18` | NEW Level-2 Frontier: Fluctuation Theorems & TUR, 1D/2D Ising & Wilson–Fisher RG, Fekete/Renewal/Kingman Coalescent & BKT / Lotka–Volterra Competition)
*File*: `TheoryLab/NNSubRiemannian/D54FluctuationRGCoalescentAndBKT.lean` (1834 lines | 4 theorems, 1 lemmas, 16 defs)

**Definitions**: `pathEP`, `protocolPathProb`, `protocolWork`, `boltzZ`, `schnakenbergEP`, `isingT`, `isingLamP`, `isingLamM`, `isingXi`, `isingRG`, `kwDual`, `kingmanTMRCA`, `kingmanVar`, `kingmanTotalBranch`, `geomRenewalCount`, `lvCompJac`

```lean
theorem ising_rg_kramers_wannier_and_wilson_fisher :
    (∀ K h : ℝ,
      isingLamP K h + isingLamM K h = (isingT K h).trace ∧
      isingLamP K h * isingLamM K h = (isingT K h).det ∧
      (isingT K h).det = 2 * Real.sinh (2 * K) ∧
      ∀ N : ℕ, ((isingT K h) ^ N).trace = isingLamP K h ^ N + isingLamM K h ^ N) ∧
    (∀ K : ℝ, 0 < K →
      isingLamP K 0 = 2 * Real.cosh K ∧
      isingLamM K 0 = 2 * Real.sinh K ∧
      isingLamM K 0 / isingLamP K 0 = Real.tanh K ∧
      0 < isingXi K ∧
      isingXi K ≤ (1 / 2 : ℝ) * Real.exp (2 * K) ∧
      (Real.exp (-2 * K) ≤ 1 / 2 → (1 / 4 : ℝ) * Real.exp (2 * K) ≤ isingXi K) ∧
      (∀ r : ℕ, Real.exp (-(r : ℝ) / isingXi K) = Real.tanh K ^ r)) ∧
    Tendsto isingXi atTop atTop ∧
    (∀ K : ℝ,
      isingT K 0 * isingT K 0 = (2 * Real.sqrt (Real.cosh (2 * K))) • isingT (isingRG K) 0 ∧
      Real.tanh (isingRG K) = Real.tanh K ^ 2 ∧
      (∀ t : ℕ, Real.tanh (isingRG^[t] K) = Real.tanh K ^ (2 ^ t)) ∧
      (0 ≤ K → Tendsto (fun t : ℕ => isingRG^[t] K) atTop (nhds 0))) ∧
    (∀ K : ℝ, 0 < K →
      0 < kwDual K ∧
      Real.sinh (2 * K) * Real.sinh (2 * kwDual K) = 1 ∧
      kwDual (kwDual K) = K ∧
      (kwDual K = K ↔ K = (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2))) ∧
    (∀ ε b u0 : ℝ, 0 < b → 0 < u0 →
      (ε < 0 →
        let u : ℝ → ℝ := fun t => u0 * Real.exp (ε * t) / (1 + (b * u0 / (-ε)) * (1 - Real.exp (ε * t)))
        (∀ t ≥ 0, 0 < u t ∧ u t ≤ u0 * Real.exp (ε * t) ∧ HasDerivAt u (ε * u t - b * u t ^ 2) t) ∧
        Tendsto u atTop (nhds 0)) ∧
      (ε = 0 →
        let u : ℝ → ℝ := fun t => u0 / (1 + b * u0 * t)
        (∀ t ≥ 0, 0 < u t ∧ HasDerivAt u (-b * u t ^ 2) t) ∧
        Tendsto u atTop (nhds 0)) ∧
      (0 < ε →
        let u : ℝ → ℝ := fun t => (ε / b) / (1 + (ε / (b * u0) - 1) * Real.exp (-ε * t))
        (∀ t ≥ 0, 0 < u t ∧ HasDerivAt u (ε * u t - b * u t ^ 2) t) ∧
        Tendsto u atTop (nhds (ε / b)) ∧
        HasDerivAt (fun v => ε * v - b * v ^ 2) (-ε) (ε / b)))

theorem fekete_renewal_and_kingman_coalescent.{u} {S : Type u} [Fintype S] :
    (∀ (a : ℕ → ℝ) (L : ℝ),
      (∀ m n, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n) →
      (∀ n, 1 ≤ n → L ≤ a n / (n : ℝ)) →
      Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop
        (nhds (sInf {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = a m / (m : ℝ)}))) ∧
    (∀ (p len : S → ℝ),
      (∀ s, 0 ≤ p s) → ∑ s, p s = 1 → (∀ s, 0 < len s) →
      let μ := ∑ s, p s * len s
      let V := ∑ s, p s * (len s - μ) ^ 2
      let pBias := fun s => p s * len s / μ
      0 < μ ∧
      (∀ s, 0 ≤ pBias s) ∧ ∑ s, pBias s = 1 ∧
      ∑ s, pBias s * len s = μ + V / μ ∧
      μ ≤ ∑ s, pBias s * len s ∧
      ((∑ s, pBias s * len s = μ) ↔ ∀ s, 0 < p s → len s = μ) ∧
      ∑ s, pBias s * (len s / 2) = μ / 2 + V / (2 * μ)) ∧
    (∀ (p : ℝ) (t : ℕ), geomRenewalCount p t = (t : ℝ) * p) ∧
    (∀ n : ℕ, 1 ≤ n → kingmanTMRCA n = 2 * (1 - 1 / (n : ℝ))) ∧
    Tendsto kingmanTMRCA atTop (nhds 2) ∧
    (∀ n : ℕ, kingmanVar n ≤ 4 / 3) ∧
    (∀ n : ℕ, 1 ≤ n →
      kingmanTotalBranch n = 2 * ∑ j ∈ Finset.range (n - 1), (1 : ℝ) / ((j : ℝ) + 1))

theorem bkt_rg_and_lotka_volterra_competition :
    (∀ (A : ℝ) (x y : ℝ → ℝ),
      (∀ ℓ, HasDerivAt x (-A * y ℓ ^ 2) ℓ) → (∀ ℓ, HasDerivAt y (-x ℓ * y ℓ) ℓ) →
      ∀ ℓ, x ℓ ^ 2 - A * y ℓ ^ 2 = x 0 ^ 2 - A * y 0 ^ 2) ∧
    (∀ A a c : ℝ, 0 < A → 0 < a → 0 < c →
      let x : ℝ → ℝ := fun ℓ => a * Real.cosh (a * ℓ + c) / Real.sinh (a * ℓ + c)
      let y : ℝ → ℝ := fun ℓ => (a / Real.sqrt A) / Real.sinh (a * ℓ + c)
      (∀ ℓ ≥ 0,
        0 < y ℓ ∧ x ℓ ^ 2 - A * y ℓ ^ 2 = a ^ 2 ∧
        HasDerivAt x (-A * y ℓ ^ 2) ℓ ∧ HasDerivAt y (-x ℓ * y ℓ) ℓ) ∧
      Tendsto x atTop (nhds a) ∧ Tendsto y atTop (nhds 0)) ∧
    (∀ A x0 : ℝ, 0 < A → 0 < x0 →
      let x : ℝ → ℝ := fun ℓ => x0 / (1 + x0 * ℓ)
      let y : ℝ → ℝ := fun ℓ => (x0 / Real.sqrt A) / (1 + x0 * ℓ)
      (∀ ℓ ≥ 0,
        x ℓ ^ 2 - A * y ℓ ^ 2 = 0 ∧
        HasDerivAt x (-A * y ℓ ^ 2) ℓ ∧ HasDerivAt y (-x ℓ * y ℓ) ℓ) ∧
      Tendsto x atTop (nhds 0) ∧ Tendsto y atTop (nhds 0)) ∧
    (∀ A b θ0 : ℝ, 0 < A → 0 < b → 0 < θ0 → θ0 < Real.pi →
      let x : ℝ → ℝ := fun ℓ => b * Real.cos (b * ℓ + θ0) / Real.sin (b * ℓ + θ0)
      let y : ℝ → ℝ := fun ℓ => (b / Real.sqrt A) / Real.sin (b * ℓ + θ0)
      let ℓStar := (Real.pi - θ0) / b
      (∀ ℓ, 0 ≤ ℓ → ℓ < ℓStar →
        0 < y ℓ ∧ x ℓ ^ 2 - A * y ℓ ^ 2 = -b ^ 2 ∧
        HasDerivAt x (-A * y ℓ ^ 2) ℓ ∧ HasDerivAt y (-x ℓ * y ℓ) ℓ) ∧
      Tendsto y (nhdsWithin ℓStar (Set.Iio ℓStar)) atTop) ∧
    (∀ r1 r2 α β : ℝ, 0 < r1 → 0 < r2 → 0 < α → 0 < β →
      (lvCompJac r1 r2 α β 0 0).trace = r1 + r2 ∧
      (lvCompJac r1 r2 α β 0 0).det = r1 * r2 ∧
      (lvCompJac r1 r2 α β 1 0).det = r1 * r2 * (β - 1) ∧
      (lvCompJac r1 r2 α β 0 1).det = r1 * r2 * (α - 1) ∧
      (α < 1 → β < 1 →
        let xStar := (1 - α) / (1 - α * β)
        let yStar := (1 - β) / (1 - α * β)
        0 < xStar ∧ 0 < yStar ∧
        (lvCompJac r1 r2 α β xStar yStar).trace < 0 ∧
        0 < (lvCompJac r1 r2 α β xStar yStar).det ∧
        ∀ (x y : ℝ → ℝ) (t : ℝ), 0 < x t → 0 < y t →
          HasDerivAt x (r1 * x t * (1 - x t - α * y t)) t →
          HasDerivAt y (r2 * y t * (1 - y t - β * x t)) t →
          let V := fun s =>
            (β / r1) * (x s - xStar - xStar * Real.log (x s / xStar)) +
            (α / r2) * (y s - yStar - yStar * Real.log (y s / yStar))
          0 ≤ V t ∧ (V t = 0 ↔ x t = xStar ∧ y t = yStar) ∧
          HasDerivAt V
            (-(β * (x t - xStar) ^ 2 + 2 * α * β * (x t - xStar) * (y t - yStar) +
              α * (y t - yStar) ^ 2)) t ∧
          (β * (x t - xStar) ^ 2 + 2 * α * β * (x t - xStar) * (y t - yStar) +
            α * (y t - yStar) ^ 2) ≥
            (1 - Real.sqrt (α * β)) * (β * (x t - xStar) ^ 2 + α * (y t - yStar) ^ 2)) ∧
      (1 < α → 1 < β →
        let xStar := (1 - α) / (1 - α * β)
        let yStar := (1 - β) / (1 - α * β)
        0 < xStar ∧ 0 < yStar ∧
        (lvCompJac r1 r2 α β xStar yStar).det < 0 ∧
        (lvCompJac r1 r2 α β 1 0).trace < 0 ∧ 0 < (lvCompJac r1 r2 α β 1 0).det ∧
        (lvCompJac r1 r2 α β 0 1).trace < 0 ∧ 0 < (lvCompJac r1 r2 α β 0 1).det) ∧
      (α < 1 → 1 < β →
        (lvCompJac r1 r2 α β 1 0).trace < 0 ∧ 0 < (lvCompJac r1 r2 α β 1 0).det ∧
        (lvCompJac r1 r2 α β 0 1).det < 0 ∧
        ∃ γ κ : ℝ, 0 < γ ∧ 0 < κ ∧
          ∀ (x y : ℝ → ℝ) (t : ℝ), 0 < x t → 0 < y t →
            HasDerivAt x (r1 * x t * (1 - x t - α * y t)) t →
            HasDerivAt y (r2 * y t * (1 - y t - β * x t)) t →
            HasDerivAt (fun s => Real.log (y s) - γ * Real.log (x s))
              ((r2 * (1 - y t - β * x t)) - γ * (r1 * (1 - x t - α * y t))) t ∧
            (r2 * (1 - y t - β * x t)) - γ * (r1 * (1 - x t - α * y t)) ≤ -κ))

theorem ness_rg_coalescent_bkt_d54_witness :
    (let J := ((2 : ℝ) - 1) / 3
     let D := ((2 : ℝ) + 1) / (2 * 9)
     let σdot := ((2 : ℝ) - 1) * Real.log (2 / 1)
     σdot * (2 * D) / J ^ 2 = 3 * Real.log 2 ∧ 2 < 3 * Real.log 2) ∧
    (∀ K : ℝ, ((isingT K 0) ^ 2).trace = 4 * Real.cosh (2 * K)) ∧
    (kwDual ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) = (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) ∧
    (let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let len : Fin 2 → ℝ := ![1, 3]
     ∑ s : Fin 2, p s * len s = 2 ∧
     ∑ s : Fin 2, (p s * len s / 2) * len s = 5 / 2) ∧
    (kingmanTMRCA 4 = 3 / 2 ∧ kingmanVar 4 ≤ 4 / 3 ∧ kingmanTotalBranch 4 = 11 / 3) ∧
    ((lvCompJac 1 1 (1 / 2) (1 / 2) (2 / 3) (2 / 3)).det = 1 / 3 ∧
     (lvCompJac 1 1 2 2 (1 / 3) (1 / 3)).det = -1 / 3)

```

### `A54` — A54 (`A-18` | NEW Level-2 Frontier: Simplicial Hodge Decomposition & Euler–Poincaré, Finite-Group Representation Theory for `G`-CNNs, Forman/Ollivier–Ricci Graph Curvature & Bonnet
*File*: `TheoryLab/NNSubRiemannian/A54HodgeSchurCurvatureAndKalman.lean` (1889 lines | 5 theorems, 6 lemmas, 17 defs)

**Definitions**: `hodgeDown`, `hodgeUp`, `hodgeLap1`, `IsComplexIrrep`, `IsUnitaryRep`, `reynoldsIntertwiner`, `reynoldsLin`, `gdeg`, `triCount`, `formanRicciTri`, `knAdj`, `dumbbellAdj`, `IsCoupling`, `jumpLen`, `ssmState`, `ctrlGramian`, `obsGramian`

```lean
theorem hodge_decomp_and_euler_poincare :
    (∀ {n₀ n₁ n₂ : ℕ} (B₁ : Matrix (Fin n₀) (Fin n₁) ℝ) (B₂ : Matrix (Fin n₁) (Fin n₂) ℝ),
      B₁ * B₂ = 0 →
      (hodgeLap1 B₁ B₂).IsSymm ∧
      (∀ x, 0 ≤ dotProduct x ((hodgeLap1 B₁ B₂).mulVec x)) ∧
      hodgeDown B₁ * hodgeUp B₂ = 0 ∧
      hodgeUp B₂ * hodgeDown B₁ = 0 ∧
      (∀ x, (hodgeLap1 B₁ B₂).mulVec x = 0 ↔ B₁.mulVec x = 0 ∧ B₂ᵀ.mulVec x = 0) ∧
      (∀ x : Fin n₁ → ℝ,
        ∃ (u v h : Fin n₁ → ℝ),
          u ∈ LinearMap.range B₁ᵀ.mulVecLin ∧
          v ∈ LinearMap.range B₂.mulVecLin ∧
          (hodgeLap1 B₁ B₂).mulVec h = 0 ∧
          x = u + v + h ∧
          dotProduct u v = 0 ∧ dotProduct u h = 0 ∧ dotProduct v h = 0 ∧
          dotProduct x x = dotProduct u u + dotProduct v v + dotProduct h h ∧
          ∀ u' v' h', u' ∈ LinearMap.range B₁ᵀ.mulVecLin → v' ∈ LinearMap.range B₂.mulVecLin →
            (hodgeLap1 B₁ B₂).mulVec h' = 0 → x = u' + v' + h' → u' = u ∧ v' = v ∧ h' = h) ∧
      ((n₀ : ℤ) - (n₁ : ℤ) + (n₂ : ℤ) =
        (Module.finrank ℝ (LinearMap.ker (B₁ * B₁ᵀ).mulVecLin) : ℤ) -
        (Module.finrank ℝ (LinearMap.ker (hodgeLap1 B₁ B₂).mulVecLin) : ℤ) +
        (Module.finrank ℝ (LinearMap.ker (B₂ᵀ * B₂).mulVecLin) : ℤ))) ∧
    (∀ {L : ℕ} (dims : ℕ → ℕ) (r β : ℕ → ℕ),
      r 0 = 0 → r (L + 1) = 0 →
      (∀ k ≤ L, dims k = r k + r (k + 1) + β k) →
      ∑ k ∈ Finset.range (L + 1), (-1 : ℤ) ^ k * (dims k : ℤ) =
      ∑ k ∈ Finset.range (L + 1), (-1 : ℤ) ^ k * (β k : ℤ))

theorem group_equivariant_maschke_schur_and_dim.{u} {G : Type u} [Group G] [Fintype G] :
    (∀ {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℝ),
      let MG : Matrix (Fin d) (Fin d) ℝ :=
        ((1 : ℝ) / (Fintype.card G : ℝ)) • ∑ g : G, (ρ g)ᵀ * ρ g
      MG.IsSymm ∧
      (∀ v : Fin d → ℝ, v ≠ 0 → 0 < dotProduct v (MG.mulVec v)) ∧
      (∀ g : G, (ρ g)ᵀ * MG * ρ g = MG) ∧
      (∀ W : Submodule ℝ (Fin d → ℝ), (∀ g : G, ∀ w ∈ W, (ρ g).mulVec w ∈ W) →
        ∃ W' : Submodule ℝ (Fin d → ℝ),
          (∀ g : G, ∀ v ∈ W', (ρ g).mulVec v ∈ W') ∧ IsCompl W W')) ∧
    (∀ {d₁ d₂ : ℕ}
      (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ),
      IsComplexIrrep ρ → IsComplexIrrep σ →
      ∀ T : Matrix (Fin d₂) (Fin d₁) ℂ, (∀ g : G, T * ρ g = σ g * T) →
      T = 0 ∨ (Function.Bijective T.mulVecLin ∧ d₁ = d₂)) ∧
    (∀ {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ),
      IsComplexIrrep ρ →
      ∀ T : Matrix (Fin d) (Fin d) ℂ, (∀ g : G, T * ρ g = ρ g * T) →
      ∃ c : ℂ, T = c • 1) ∧
    (∀ {d₁ d₂ : ℕ}
      (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ),
      IsComplexIrrep ρ → IsComplexIrrep σ → IsUnitaryRep ρ → IsUnitaryRep σ →
      (¬∃ S : Matrix (Fin d₂) (Fin d₁) ℂ, Function.Bijective S.mulVecLin ∧ ∀ g, S * ρ g = σ g * S) →
      (∀ a i : Fin d₂, ∀ b j : Fin d₁, ∑ g : G, σ g a i * star (ρ g b j) = 0) ∧
      ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, (σ g).trace * star (ρ g).trace = 0) ∧
    (∀ {d : ℕ}
      (ρ : G →* Matrix (Fin d) (Fin d) ℂ),
      IsComplexIrrep ρ → IsUnitaryRep ρ →
      (∀ a i b j : Fin d,
        ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, ρ g a i * star (ρ g b j) =
          if a = b ∧ i = j then (1 : ℂ) / (d : ℂ) else 0) ∧
      ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, (ρ g).trace * star (ρ g).trace = 1) ∧
    (∀ {d₁ d₂ : ℕ}
      (ρ : G →* Matrix (Fin d₁) (Fin d₁) ℂ) (σ : G →* Matrix (Fin d₂) (Fin d₂) ℂ),
      IsUnitaryRep ρ → IsUnitaryRep σ →
      (Module.finrank ℂ (LinearMap.range (reynoldsLin ρ σ)) : ℂ) =
        ((1 : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, (σ g).trace * star (ρ g).trace ∧
      ∀ T : Matrix (Fin d₂) (Fin d₁) ℂ,
        T ∈ LinearMap.range (reynoldsLin ρ σ) ↔ (∀ g : G, T * ρ g = σ g * T))

theorem forman_ollivier_ricci_and_bonnet_myers.{u} {V : Type u} [Fintype V] :
    (∀ {n : ℕ}, 2 ≤ n → ∀ u v : Fin n, u ≠ v → formanRicciTri (knAdj n) u v = (n : ℤ)) ∧
    (∀ {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n),
      triCount adj u v = 0 → 2 ≤ gdeg adj u → 2 ≤ gdeg adj v → formanRicciTri adj u v ≤ 0) ∧
    (∀ {d : ℕ} (hd : 3 ≤ d),
      formanRicciTri (dumbbellAdj d) ⟨0, by omega⟩ ⟨d, by omega⟩ = 4 - 2 * (d : ℤ) ∧
      formanRicciTri (dumbbellAdj d) ⟨0, by omega⟩ ⟨1, by omega⟩ = (d : ℤ) - 1) ∧
    (∀ (d : V → V → ℝ) (μ ν : V → ℝ) (π : V → V → ℝ) (f : V → ℝ),
      IsCoupling μ ν π → (∀ x y, |f x - f y| ≤ d x y) →
      ∑ x, (μ x - ν x) * f x ≤ ∑ x, ∑ y, π x y * d x y) ∧
    (∀ (d : V → V → ℝ) (μ : V → V → ℝ)
      (κ₀ Jmax : ℝ) (L : ℕ) (v : Fin (L + 1) → V),
      0 < κ₀ →
      (∀ x, d x x = 0) → (∀ x y, d x y = d y x) → (∀ x y z, d x z ≤ d x y + d y z) →
      (∀ x y, 0 ≤ μ x y) → (∀ x, ∑ y, μ x y = 1) →
      (∀ x, jumpLen d μ x ≤ Jmax) →
      d (v 0) (v (Fin.last L)) = (L : ℝ) →
      (∀ i : Fin L, ∃ π, IsCoupling (μ (v i.castSucc)) (μ (v i.succ)) π ∧
        ∑ a, ∑ b, π a b * d a b ≤ 1 - κ₀) →
      d (v 0) (v (Fin.last L)) ≤ 2 * Jmax / κ₀) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ u v : Fin n, u ≠ v →
      let dK : Fin n → Fin n → ℝ := fun a b => if a = b then 0 else 1
      let μK : Fin n → Fin n → ℝ := fun a b => if a = b then 0 else 1 / ((n : ℝ) - 1)
      (∃ π, IsCoupling (μK u) (μK v) π ∧ ∑ a, ∑ b, π a b * dK a b = 1 / ((n : ℝ) - 1)) ∧
      (∀ π, IsCoupling (μK u) (μK v) π → 1 / ((n : ℝ) - 1) ≤ ∑ a, ∑ b, π a b * dK a b) ∧
      1 - (1 / ((n : ℝ) - 1)) = ((n : ℝ) - 2) / ((n : ℝ) - 1)) ∧
    (∀ {d : ℕ}, 2 ≤ d →
      let dT : Fin (2 * d) → Fin (2 * d) → ℝ := fun a b =>
        if a = b then 0
        else if a.val < d ∧ b.val < d then
          if a.val = 0 ∨ b.val = 0 then 1 else 2
        else if d ≤ a.val ∧ d ≤ b.val then
          if a.val = d ∨ b.val = d then 1 else 2
        else
          (if a.val < d then (if a.val = 0 then 0 else 1) else (if a.val = d then 0 else 1)) +
          1 +
          (if b.val < d then (if b.val = 0 then 0 else 1) else (if b.val = d then 0 else 1))
      let μu : Fin (2 * d) → ℝ := fun x =>
        if x.val = d ∨ (0 < x.val ∧ x.val < d) then 1 / (d : ℝ) else 0
      let μv : Fin (2 * d) → ℝ := fun x =>
        if x.val = 0 ∨ (d < x.val ∧ x.val < 2 * d) then 1 / (d : ℝ) else 0
      (∃ π, IsCoupling μu μv π ∧ ∑ a, ∑ b, π a b * dT a b = 3 - 4 / (d : ℝ)) ∧
      (∀ π, IsCoupling μu μv π → 3 - 4 / (d : ℝ) ≤ ∑ a, ∑ b, π a b * dT a b) ∧
      1 - (3 - 4 / (d : ℝ)) = 4 / (d : ℝ) - 2)

theorem kalman_controllability_and_cayley_hamilton {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T ≥ n, ∀ x : Fin n → ℝ,
      (∃ u : ℕ → Fin m → ℝ, ssmState A B u T = x) ↔
      (∃ u : ℕ → Fin m → ℝ, ssmState A B u n = x)) ∧
    (∀ T : ℕ,
      (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((ctrlGramian A B T).mulVec v)) ↔
      (∀ x : Fin n → ℝ, ∃ u : ℕ → Fin m → ℝ, ssmState A B u T = x)) ∧
    (∀ T : ℕ,
      let Wc := ctrlGramian A B T
      (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (Wc.mulVec v)) →
      ∀ xf : Fin n → ℝ,
      let uStar : ℕ → Fin m → ℝ := fun k =>
        if k < T then (A ^ (T - 1 - k) * B)ᵀ.mulVec (Wc⁻¹.mulVec xf) else 0
      ssmState A B uStar T = xf ∧
      (∑ k : Fin T, dotProduct (uStar k.val) (uStar k.val)) = dotProduct xf (Wc⁻¹.mulVec xf) ∧
      ∀ u : ℕ → Fin m → ℝ, ssmState A B u T = xf →
        ∑ k : Fin T, dotProduct (u k.val) (u k.val) =
          dotProduct xf (Wc⁻¹.mulVec xf) +
          ∑ k : Fin T, dotProduct (u k.val - uStar k.val) (u k.val - uStar k.val) ∧
        (∑ k : Fin T, dotProduct (u k.val) (u k.val) = dotProduct xf (Wc⁻¹.mulVec xf) ↔
          ∀ k : Fin T, u k.val = uStar k.val)) ∧
    (∀ T : ℕ,
      obsGramian A C T = ctrlGramian Aᵀ Cᵀ T ∧
      ((∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((obsGramian A C T).mulVec v)) ↔
       (∀ x₀ : Fin n → ℝ, (∀ k : Fin T, C.mulVec ((A ^ k.val).mulVec x₀) = 0) → x₀ = 0)))

theorem hodge_schur_curvature_kalman_a54_witness :
    (let B₁ : Matrix (Fin 3) (Fin 3) ℝ := ![![-1, 0, 1], ![1, -1, 0], ![0, 1, -1]]
     let B₂_hollow : Matrix (Fin 3) (Fin 0) ℝ := fun _ => Fin.elim0
     let B₂_filled : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![1], ![1]]
     B₁ * B₂_filled = 0 ∧
     (hodgeLap1 B₁ B₂_hollow).mulVec ![1, 1, 1] = 0 ∧
     (hodgeLap1 B₁ B₂_filled).mulVec ![1, 1, 1] ≠ 0 ∧
     Module.finrank ℝ (LinearMap.ker (hodgeLap1 B₁ B₂_hollow).mulVecLin) = 1 ∧
     Module.finrank ℝ (LinearMap.ker (hodgeLap1 B₁ B₂_filled).mulVecLin) = 0) ∧
    (let ρTriv : Multiplicative (ZMod 2) →* Matrix (Fin 1) (Fin 1) ℂ :=
       { toFun

```
