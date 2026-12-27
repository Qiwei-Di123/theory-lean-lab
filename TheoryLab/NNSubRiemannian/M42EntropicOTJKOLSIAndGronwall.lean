import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M38MeanFieldEntropicAndMcKeanVlasov
import TheoryLab.NNSubRiemannian.D40PotentialHedgeReplicatorAndOMWU

/-!
# M42 (`M-8` | Level-2 Deepening toward `✅ SOLID`: Mean-Field / Wasserstein Gradient Flow):
# Entropic Optimal Transport & Sinkhorn Duality, 1D Gaussian `W₂` Displacement Convexity & JKO,
# Log-Sobolev Exponential Decay & Interacting-Particle McKean–Vlasov Grönwall

Deepens `M38` (`M-8`) across three core pillars of Wasserstein gradient flows and entropic OT:

1. **`entropic_ot_sinkhorn_duality_and_limits`**:
   - Finite `(m, n)` entropic optimal transport with positive marginals `(μ, ν)`, arbitrary cost `C`,
     and regularization `ε > 0`.
   - Exact unconstrained Fenchel–Kantorovich duality gap
     `L_ε(P) - D_ε(f, g) = ε · KL_gen(P ‖ K_{f,g}) ≥ 0` (equality iff `P = K_{f,g}`), and exact
     normalized log-sum-exp duality gap `L_ε(P) - D_ε^{norm}(f, g) = ε · KL(P ‖ K̃_{f,g}) ≥ 0`.
   - Zero duality gap & unique global minimizer at any Sinkhorn fixed point.
   - Alternating Sinkhorn–Knopp row/column half-steps restore exact marginals and unit mass,
     strictly ascend both `D_ε` and `D_ε^{norm}` (exact generalized-KL / `M38.klDiv` increments),
     and drop `KL_gen(P ‖ K)` for every feasible coupling `P`.
   - Exact `ε → ∞` convergence to the independent product coupling `μ ⊗ ν`: both for the explicit
     Gibbs kernel `K̃_ε → μ ⊗ ν` AND for ANY family of optimal couplings `P*_ε` via
     `KL(P*_ε ‖ μ ⊗ ν) ≤ 2 M_C / ε` and `D40.finite_pinsker` (`‖P*_ε - μ ⊗ ν‖₁ ≤ 2 √(M_C / ε)`).

2. **`gaussian_w2_displacement_convexity_and_jko`**:
   - Exact 1D Gaussian `W₂²((m₀, σ₀), (m₁, σ₁)) = (m₁ - m₀)² + (σ₁ - σ₀)²` lower bound over all
     standardized couplings with equality iff `Z₀ = Z₁` a.e. (monotone Brenier affine map).
   - Exact McCann `λ`-strong displacement convexity of `F(m, σ) = (λ/2)(m² + σ²) - τ log σ` along
     the `W₂` geodesic (including strictness and exact 2nd derivative `λ W₂² + τ (σ₁ - σ₀)² / σ_t²`).
   - Closed-form 1-step JKO proximal map (`m' = m/(1+ηλ)`, positive quadratic root `σ'`), exact
     strong-convexity optimality & uniqueness, free-energy descent, unique equilibrium `(0, √(τ/λ))`,
     no-overshoot identity, single-step & `k`-iterate `W₂` contraction `(1 + ηλ)^{-k}`.

3. **`lsi_kl_decay_and_mckean_vlasov_gronwall`**:
   - Exact 1D Gaussian `τ KL = F - F*`, Gaussian LSI (`α = 1/σ*²`, equality iff `σ = σ*`),
     Talagrand `T₂` (`½ W₂² ≤ σ*² KL`, equality iff `σ = σ*`).
   - Abstract LSI exponential KL decay `KL(t) ≤ e^{-2αt} KL(0)`.
   - Exact 1D OU Fokker–Planck Gaussian flow KL dissipation `-τ I(t)`, `e^{-2λt}` KL & `W₂` decay.
   - Exact 2-point symmetric Log-Sobolev inequality (via `-log(1 - s²) ≥ 0`) & exponential KL decay.
   - General real inner-product-space finite-particle McKean–Vlasov Grönwall stability bound
     (one-sided drift `κ_b`, Lipschitz interaction `(L₁, L₂)`, defect `δ`), including exact `δ = 0`
     bound and uniform-in-time confining contraction when `κ_b + L₁ + L₂ < 0`.

4. **`ot_jko_lsi_m42_witness`**:
   - Concrete `2×2` Sinkhorn scaling step & strict dual ascent / KL drop witness,
     1D Gaussian JKO step toward `σ* = 1`, OU & 2-point LSI exponential decay witnesses,
     and 2-particle confining McKean–Vlasov contraction witness.
-/

namespace TheoryLab.NNSubRiemannian.M42


/-! ### 1. Entropic Optimal Transport, Sinkhorn–Knopp Duality & `ε → ∞` Limit -/

/-- Strictly positive probability vector on `Fin k`. -/
def IsPosProb {k : ℕ} (μ : Fin k → ℝ) : Prop :=
  (∀ i, 0 < μ i) ∧ ∑ i : Fin k, μ i = 1

/-- Discrete coupling polytope `Π(μ, ν)` of nonnegative matrices with marginals `μ` and `ν`. -/
def IsCoupling {m n : ℕ} (μ : Fin m → ℝ) (ν : Fin n → ℝ) (P : Fin m → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j : Fin n, P i j = μ i) ∧ (∀ j, ∑ i : Fin m, P i j = ν j)

/-- Independent product coupling `μ ⊗ ν`. -/
def prodCoupling {m n : ℕ} (μ : Fin m → ℝ) (ν : Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun i j => μ i * ν j

/-- Flatten a matrix `P : Fin m → Fin n → ℝ` into `Fin (m * n) → ℝ` for `D40.finite_pinsker`. -/
def flattenMat {m n : ℕ} (P : Fin m → Fin n → ℝ) : Fin (m * n) → ℝ :=
  fun k => P (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Generalized KL divergence (entropy Bregman divergence) in 1D: `∑ (p log(p/q) - p + q)`. -/
noncomputable def klGen1D {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ i : α, (p i * Real.log (p i / q i) - p i + q i)

/-- Generalized KL divergence in 2D: `∑_{i,j} (P_{ij} log(P_{ij}/Q_{ij}) - P_{ij} + Q_{ij})`. -/
noncomputable def klGen2D {m n : ℕ} (P Q : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (P i j * Real.log (P i j / Q i j) - P i j + Q i j)

/-- Entropic OT primal objective `L_ε(P) = ⟨P, C⟩ + ε ∑ P_{ij} log P_{ij}` (`0 log 0 = 0`). -/
noncomputable def otPrimal {m n : ℕ} (C : Fin m → Fin n → ℝ) (ε : ℝ)
    (P : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, P i j * C i j +
    ε * ∑ i : Fin m, ∑ j : Fin n, P i j * Real.log (P i j)

/-- Unnormalized Gibbs scaling kernel `K_{f,g}(i, j) = exp((f_i + g_j - C_{ij}) / ε)`. -/
noncomputable def gibbsKernel {m n : ℕ} (C : Fin m → Fin n → ℝ) (ε : ℝ)
    (f : Fin m → ℝ) (g : Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun i j => Real.exp ((f i + g j - C i j) / ε)

/-- Normalized Gibbs kernel `K̃_{f,g} = K_{f,g} / ∑ K_{f,g}`. -/
noncomputable def gibbsNorm {m n : ℕ} (C : Fin m → Fin n → ℝ) (ε : ℝ)
    (f : Fin m → ℝ) (g : Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun i j => gibbsKernel C ε f g i j / ∑ a : Fin m, ∑ b : Fin n, gibbsKernel C ε f g a b

/-- Unconstrained Fenchel–Kantorovich entropic-OT dual objective. -/
noncomputable def otDual {m n : ℕ} (μ : Fin m → ℝ) (ν : Fin n → ℝ)
    (C : Fin m → Fin n → ℝ) (ε : ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, f i * μ i + ∑ j : Fin n, g j * ν j -
    ε * ((∑ i : Fin m, ∑ j : Fin n, gibbsKernel C ε f g i j) - 1)

/-- Normalized (log-sum-exp) entropic-OT dual objective. -/
noncomputable def otDualNorm {m n : ℕ} (μ : Fin m → ℝ) (ν : Fin n → ℝ)
    (C : Fin m → Fin n → ℝ) (ε : ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, f i * μ i + ∑ j : Fin n, g j * ν j -
    ε * Real.log (∑ i : Fin m, ∑ j : Fin n, gibbsKernel C ε f g i j)

/-- Sinkhorn row-marginal dual update `f'(i) = ε log(μ_i / ∑_j exp((g_j - C_{ij}) / ε))`. -/
noncomputable def sinkhornRow {m n : ℕ} (μ : Fin m → ℝ) (C : Fin m → Fin n → ℝ)
    (ε : ℝ) (g : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ε * Real.log (μ i / ∑ j : Fin n, Real.exp ((g j - C i j) / ε))

/-- Sinkhorn column-marginal dual update `g'(j) = ε log(ν_j / ∑_i exp((f_i - C_{ij}) / ε))`. -/
noncomputable def sinkhornCol {m n : ℕ} (ν : Fin n → ℝ) (C : Fin m → Fin n → ℝ)
    (ε : ℝ) (f : Fin m → ℝ) : Fin n → ℝ :=
  fun j => ε * Real.log (ν j / ∑ i : Fin m, Real.exp ((f i - C i j) / ε))

private lemma klGenTerm_nonneg_and_eq_zero {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ p * Real.log (p / q) - p + q ∧ (p * Real.log (p / q) - p + q = 0 ↔ p = q) := by
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨by simp [hq.le], by constructor <;> intro h <;> linarith⟩
  · have hpos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hrew : p * Real.log (p / q) - p + q = p * (q / p - 1 - Real.log (q / p)) := by
      rw [Real.log_div hpos.ne' hq.ne', Real.log_div hq.ne' hpos.ne']
      field_simp [hpos.ne']; ring
    rw [hrew]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq hpos)
    refine ⟨mul_nonneg hpos.le (by linarith), ⟨fun h => ?_, fun h => ?_⟩⟩
    · have hzero : q / p - 1 - Real.log (q / p) = 0 := by
        rcases mul_eq_zero.mp h with h1 | h2
        · linarith
        · exact h2
      have hratio : q / p = 1 := by
        by_contra hne
        have hstrict := Real.log_lt_sub_one_of_pos (div_pos hq hpos) hne
        linarith
      exact ((div_eq_one_iff_eq hpos.ne').mp hratio).symm
    · subst h; simp [hq.ne']

private lemma klGen1D_nonneg_and_eq_zero {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) :
    0 ≤ klGen1D p q ∧ (klGen1D p q = 0 ↔ p = q) := by
  have hterm : ∀ i, 0 ≤ p i * Real.log (p i / q i) - p i + q i :=
    fun i => (klGenTerm_nonneg_and_eq_zero (hp i) (hq i)).1
  refine ⟨Finset.sum_nonneg fun i _ => hterm i, ⟨fun h => funext fun i => ?_, fun h => ?_⟩⟩
  · have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm j)).mp h i (Finset.mem_univ i)
    exact (klGenTerm_nonneg_and_eq_zero (hp i) (hq i)).2.mp hzero
  · subst h; simp [klGen1D, fun i => (hq i).ne']

private lemma klGen2D_nonneg_and_eq_zero {m n : ℕ} {P Q : Fin m → Fin n → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 < Q i j) :
    0 ≤ klGen2D P Q ∧ (klGen2D P Q = 0 ↔ P = Q) := by
  have hterm : ∀ i j, 0 ≤ P i j * Real.log (P i j / Q i j) - P i j + Q i j :=
    fun i j => (klGenTerm_nonneg_and_eq_zero (hP i j) (hQ i j)).1
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j,
    ⟨fun h => funext fun i => funext fun j => ?_, fun h => ?_⟩⟩
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg fun b _ => hterm a b)).mp h i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm i b)).mp hi j (Finset.mem_univ j)
    exact (klGenTerm_nonneg_and_eq_zero (hP i j) (hQ i j)).2.mp hij
  · subst h; simp [klGen2D, fun i j => (hQ i j).ne']

private lemma sum_coupling {m n : ℕ} {μ : Fin m → ℝ} {ν : Fin n → ℝ} {P : Fin m → Fin n → ℝ}
    (hμ : IsPosProb μ) (hP : IsCoupling μ ν P) :
    ∑ i : Fin m, ∑ j : Fin n, P i j = 1 := by
  simp_rw [hP.2.1]; exact hμ.2

private lemma prodCoupling_isCoupling {m n : ℕ} {μ : Fin m → ℝ} {ν : Fin n → ℝ}
    (hμ : IsPosProb μ) (hν : IsPosProb ν) :
    IsCoupling μ ν (prodCoupling μ ν) := by
  refine ⟨fun i j => mul_nonneg (hμ.1 i).le (hν.1 j).le, fun i => ?_, fun j => ?_⟩
  · simp [prodCoupling, ← Finset.mul_sum, hν.2]
  · simp [prodCoupling, ← Finset.sum_mul, hμ.2]

private lemma sum_prod_eq_sum_flatten {m n : ℕ} (f : Fin m → Fin n → ℝ) :
    ∑ k : Fin (m * n), flattenMat f k = ∑ i : Fin m, ∑ j : Fin n, f i j := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp [flattenMat, Fintype.sum_prod_type]

private lemma otPrimal_sub_otDual {m n : ℕ} {μ : Fin m → ℝ} {ν : Fin n → ℝ}
    {P : Fin m → Fin n → ℝ} (hμ : IsPosProb μ) (hP : IsCoupling μ ν P)
    (C : Fin m → Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) (f : Fin m → ℝ) (g : Fin n → ℝ) :
    otPrimal C ε P - otDual μ ν C ε f g = ε * klGen2D P (gibbsKernel C ε f g) := by
  have hPsum := sum_coupling hμ hP
  have hlog : ∀ i j,
      ε * (P i j * Real.log (P i j / gibbsKernel C ε f g i j)) =
      ε * (P i j * Real.log (P i j)) - P i j * (f i + g j - C i j) := by
    intro i j
    by_cases hp : P i j = 0
    · simp [hp]
    · unfold gibbsKernel
      rw [Real.log_div hp (Real.exp_pos _).ne', Real.log_exp]
      field_simp [hε.ne']
  have hsum_fg :
      ∑ i : Fin m, ∑ j : Fin n, P i j * (f i + g j) =
      ∑ i : Fin m, f i * μ i + ∑ j : Fin n, g j * ν j := by
    have hsplit : ∀ i j, P i j * (f i + g j) = P i j * f i + P i j * g j := fun i j => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · simp_rw [← Finset.sum_mul, hP.2.1, mul_comm]
    · rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hP.2.2, mul_comm]
  have hkl :
      ε * klGen2D P (gibbsKernel C ε f g) =
      (∑ i : Fin m, ∑ j : Fin n, ε * (P i j * Real.log (P i j / gibbsKernel C ε f g i j))) -
        ε * (∑ i : Fin m, ∑ j : Fin n, P i j) +
        ε * (∑ i : Fin m, ∑ j : Fin n, gibbsKernel C ε f g i j) := by
    unfold klGen2D
    simp_rw [Finset.mul_sum, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hkl]
  simp_rw [hlog, Finset.sum_sub_distrib]
  have hfgC :
      ∑ i : Fin m, ∑ j : Fin n, P i j * (f i + g j - C i j) =
      (∑ i : Fin m, f i * μ i + ∑ j : Fin n, g j * ν j) -
        ∑ i : Fin m, ∑ j : Fin n, P i j * C i j := by
    have h1 : ∀ i j, P i j * (f i + g j - C i j) = P i j * (f i + g j) - P i j * C i j :=
      fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, hsum_fg]
  rw [hfgC, hPsum]
  unfold otPrimal otDual
  rw [show ε * ∑ i : Fin m, ∑ j : Fin n, P i j * Real.log (P i j) =
    ∑ i : Fin m, ∑ j : Fin n, ε * (P i j * Real.log (P i j)) by simp_rw [Finset.mul_sum]]
  ring

private lemma otPrimal_sub_otDualNorm {m n : ℕ} {μ : Fin m → ℝ} {ν : Fin n → ℝ}
    {P : Fin m → Fin n → ℝ} (hμ : IsPosProb μ) (hP : IsCoupling μ ν P)
    (C : Fin m → Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) (f : Fin m → ℝ) (g : Fin n → ℝ)
    (hZ : 0 < ∑ i : Fin m, ∑ j : Fin n, gibbsKernel C ε f g i j) :
    otPrimal C ε P - otDualNorm μ ν C ε f g =
      ε * M38.klDiv (Function.uncurry P) (Function.uncurry (gibbsNorm C ε f g)) := by
  let Z := ∑ i : Fin m, ∑ j : Fin n, gibbsKernel C ε f g i j
  have hPsum := sum_coupling hμ hP
  have h1 := otPrimal_sub_otDual hμ hP C hε f g
  have hrel :
      klGen2D P (gibbsKernel C ε f g) =
        M38.klDiv (Function.uncurry P) (Function.uncurry (gibbsNorm C ε f g)) -
          Real.log Z - 1 + Z := by
    have hterm : ∀ i j,
        P i j * Real.log (P i j / gibbsKernel C ε f g i j) =
        P i j * Real.log (P i j / gibbsNorm C ε f g i j) - P i j * Real.log Z := by
      intro i j
      by_cases hp : P i j = 0
      · simp [hp]
      · have hK : 0 < gibbsKernel C ε f g i j := Real.exp_pos _
        have hKn : 0 < gibbsNorm C ε f g i j := div_pos hK hZ
        rw [Real.log_div hp hK.ne', Real.log_div hp hKn.ne', gibbsNorm,
          Real.log_div hK.ne' hZ.ne']
        ring
    have hkl :
        M38.klDiv (Function.uncurry P) (Function.uncurry (gibbsNorm C ε f g)) =
        ∑ i : Fin m, ∑ j : Fin n, P i j * Real.log (P i j / gibbsNorm C ε f g i j) := by
      simp [M38.klDiv, Fintype.sum_prod_type]
    unfold klGen2D
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hterm, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hPsum, hkl]
    simp only [one_mul]; ring
  have hdual : otDualNorm μ ν C ε f g = otDual μ ν C ε f g + ε * (Z - 1 - Real.log Z) := by
    unfold otDualNorm otDual; ring
  rw [hdual]
  linarith [hrel ▸ h1]

private lemma gibbsKernel_sinkhornRow {m n : ℕ} (hn : 0 < n)
    (μ : Fin m → ℝ) (hμ : ∀ i, 0 < μ i) (C : Fin m → Fin n → ℝ)
    (ε : ℝ) (hε : 0 < ε) (g : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    gibbsKernel C ε (sinkhornRow μ C ε g) g i j =
      μ i * Real.exp ((g j - C i j) / ε) /
        ∑ b : Fin n, Real.exp ((g b - C i b) / ε) := by
  have hS : 0 < ∑ b : Fin n, Real.exp ((g b - C i b) / ε) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  unfold gibbsKernel sinkhornRow
  have hexp :
      (ε * Real.log (μ i / ∑ b : Fin n, Real.exp ((g b - C i b) / ε)) + g j - C i j) / ε =
      Real.log (μ i / ∑ b : Fin n, Real.exp ((g b - C i b) / ε)) + (g j - C i j) / ε := by
    field_simp [hε.ne']; ring
  rw [hexp, Real.exp_add, Real.exp_log (div_pos (hμ i) hS)]
  ring

private lemma sinkhornRow_eq_add_log {m n : ℕ} (hn : 0 < n)
    (μ : Fin m → ℝ) (hμ : ∀ i, 0 < μ i) (C : Fin m → Fin n → ℝ)
    (ε : ℝ) (hε : 0 < ε) (f : Fin m → ℝ) (g : Fin n → ℝ) (i : Fin m) :
    sinkhornRow μ C ε g i =
      f i + ε * Real.log (μ i / ∑ j : Fin n, gibbsKernel C ε f g i j) := by
  have hS : 0 < ∑ b : Fin n, Real.exp ((g b - C i b) / ε) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hfac :
      ∑ j : Fin n, gibbsKernel C ε f g i j =
      Real.exp (f i / ε) * ∑ b : Fin n, Real.exp ((g b - C i b) / ε) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold gibbsKernel
    rw [← Real.exp_add]
    congr 1; field_simp [hε.ne']; ring
  rw [hfac, show μ i / (Real.exp (f i / ε) * ∑ b : Fin n, Real.exp ((g b - C i b) / ε)) =
    (μ i / ∑ b : Fin n, Real.exp ((g b - C i b) / ε)) / Real.exp (f i / ε) by
      field_simp [(Real.exp_pos _).ne', hS.ne']]
  rw [Real.log_div (div_pos (hμ i) hS).ne' (Real.exp_pos _).ne', Real.log_exp]
  unfold sinkhornRow
  field_simp [hε.ne']; ring

private lemma gibbsKernel_sinkhornCol {m n : ℕ} (hm : 0 < m)
    (ν : Fin n → ℝ) (hν : ∀ j, 0 < ν j) (C : Fin m → Fin n → ℝ)
    (ε : ℝ) (hε : 0 < ε) (f : Fin m → ℝ) (i : Fin m) (j : Fin n) :
    gibbsKernel C ε f (sinkhornCol ν C ε f) i j =
      ν j * Real.exp ((f i - C i j) / ε) /
        ∑ a : Fin m, Real.exp ((f a - C a j) / ε) := by
  have hS : 0 < ∑ a : Fin m, Real.exp ((f a - C a j) / ε) :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  unfold gibbsKernel sinkhornCol
  have hexp :
      (f i + ε * Real.log (ν j / ∑ a : Fin m, Real.exp ((f a - C a j) / ε)) - C i j) / ε =
      Real.log (ν j / ∑ a : Fin m, Real.exp ((f a - C a j) / ε)) + (f i - C i j) / ε := by
    field_simp [hε.ne']; ring
  rw [hexp, Real.exp_add, Real.exp_log (div_pos (hν j) hS)]
  ring

private lemma sinkhornCol_eq_add_log {m n : ℕ} (hm : 0 < m)
    (ν : Fin n → ℝ) (hν : ∀ j, 0 < ν j) (C : Fin m → Fin n → ℝ)
    (ε : ℝ) (hε : 0 < ε) (f : Fin m → ℝ) (g : Fin n → ℝ) (j : Fin n) :
    sinkhornCol ν C ε f j =
      g j + ε * Real.log (ν j / ∑ i : Fin m, gibbsKernel C ε f g i j) := by
  have hS : 0 < ∑ a : Fin m, Real.exp ((f a - C a j) / ε) :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hfac :
      ∑ i : Fin m, gibbsKernel C ε f g i j =
      Real.exp (g j / ε) * ∑ a : Fin m, Real.exp ((f a - C a j) / ε) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold gibbsKernel
    rw [← Real.exp_add]
    congr 1; field_simp [hε.ne']; ring
  rw [hfac, show ν j / (Real.exp (g j / ε) * ∑ a : Fin m, Real.exp ((f a - C a j) / ε)) =
    (ν j / ∑ a : Fin m, Real.exp ((f a - C a j) / ε)) / Real.exp (g j / ε) by
      field_simp [(Real.exp_pos _).ne', hS.ne']]
  rw [Real.log_div (div_pos (hν j) hS).ne' (Real.exp_pos _).ne', Real.log_exp]
  unfold sinkhornCol
  field_simp [hε.ne']; ring

/-- **Theorem 1 (`M42` / `M-8`)**: Entropic Optimal Transport Fenchel–Kantorovich strong duality,
normalized log-sum-exp duality, Sinkhorn–Knopp row/column monotone ascent & KL drop, and
`ε → ∞` convergence to the independent product coupling `μ ⊗ ν` (both explicit kernel and ANY
optimal coupling family via `D40.finite_pinsker`). -/
theorem entropic_ot_sinkhorn_duality_and_limits {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {μ : Fin m → ℝ} {ν : Fin n → ℝ} (hμ : IsPosProb μ) (hν : IsPosProb ν)
    (C : Fin m → Fin n → ℝ) :
    -- (1) Unconstrained Fenchel–Kantorovich duality gap
    (∀ {ε : ℝ} (_ : 0 < ε) (P : Fin m → Fin n → ℝ) (_ : IsCoupling μ ν P)
        (f : Fin m → ℝ) (g : Fin n → ℝ),
      otPrimal C ε P - otDual μ ν C ε f g = ε * klGen2D P (gibbsKernel C ε f g) ∧
      0 ≤ klGen2D P (gibbsKernel C ε f g) ∧
      (otPrimal C ε P = otDual μ ν C ε f g ↔ P = gibbsKernel C ε f g)) ∧
    -- (2) Normalized log-sum-exp duality gap (`M38.klDiv`)
    (∀ {ε : ℝ} (_ : 0 < ε) (P : Fin m → Fin n → ℝ) (_ : IsCoupling μ ν P)
        (f : Fin m → ℝ) (g : Fin n → ℝ),
      otPrimal C ε P - otDualNorm μ ν C ε f g =
        ε * M38.klDiv (Function.uncurry P) (Function.uncurry (gibbsNorm C ε f g)) ∧
      otDualNorm μ ν C ε f g ≤ otPrimal C ε P ∧
      (otPrimal C ε P = otDualNorm μ ν C ε f g ↔ P = gibbsNorm C ε f g)) ∧
    -- (3) Zero duality gap & unique global minimizer at any Sinkhorn fixed point
    (∀ {ε : ℝ} (_ : 0 < ε) (fStar : Fin m → ℝ) (gStar : Fin n → ℝ)
        (_ : IsCoupling μ ν (gibbsKernel C ε fStar gStar)),
      otDual μ ν C ε fStar gStar = otPrimal C ε (gibbsKernel C ε fStar gStar) ∧
      otDualNorm μ ν C ε fStar gStar = otPrimal C ε (gibbsKernel C ε fStar gStar) ∧
      ∀ P : Fin m → Fin n → ℝ, IsCoupling μ ν P →
        otPrimal C ε P - otPrimal C ε (gibbsKernel C ε fStar gStar) =
          ε * M38.klDiv (Function.uncurry P) (Function.uncurry (gibbsKernel C ε fStar gStar)) ∧
        otPrimal C ε (gibbsKernel C ε fStar gStar) ≤ otPrimal C ε P ∧
        (otPrimal C ε P = otPrimal C ε (gibbsKernel C ε fStar gStar) ↔
          P = gibbsKernel C ε fStar gStar)) ∧
    -- (4) Sinkhorn row half-step: exact marginal, unit mass, monotone dual & KL drop
    (∀ {ε : ℝ} (_ : 0 < ε) (f : Fin m → ℝ) (g : Fin n → ℝ),
      let f' := sinkhornRow μ C ε g
      let K := gibbsKernel C ε f g
      let K' := gibbsKernel C ε f' g
      let r : Fin m → ℝ := fun i => ∑ j : Fin n, K i j
      let Z := ∑ i : Fin m, r i
      (∀ i, ∑ j : Fin n, K' i j = μ i) ∧
      (∑ i : Fin m, ∑ j : Fin n, K' i j = 1) ∧
      otDual μ ν C ε f' g - otDual μ ν C ε f g = ε * klGen1D μ r ∧
      0 ≤ klGen1D μ r ∧
      (otDual μ ν C ε f' g = otDual μ ν C ε f g ↔ ∀ i, r i = μ i) ∧
      otDualNorm μ ν C ε f' g - otDualNorm μ ν C ε f g =
        ε * M38.klDiv μ (fun i => r i / Z) ∧
      0 ≤ M38.klDiv μ (fun i => r i / Z) ∧
      (∀ P : Fin m → Fin n → ℝ, IsCoupling μ ν P →
        klGen2D P K - M38.klDiv (Function.uncurry P) (Function.uncurry K') = klGen1D μ r ∧
        M38.klDiv (Function.uncurry P) (Function.uncurry K') ≤ klGen2D P K)) ∧
    -- (5) Sinkhorn column half-step: exact marginal, unit mass, monotone dual & KL drop
    (∀ {ε : ℝ} (_ : 0 < ε) (f : Fin m → ℝ) (g : Fin n → ℝ),
      let g' := sinkhornCol ν C ε f
      let K := gibbsKernel C ε f g
      let K' := gibbsKernel C ε f g'
      let c : Fin n → ℝ := fun j => ∑ i : Fin m, K i j
      let Z := ∑ j : Fin n, c j
      (∀ j, ∑ i : Fin m, K' i j = ν j) ∧
      (∑ i : Fin m, ∑ j : Fin n, K' i j = 1) ∧
      otDual μ ν C ε f g' - otDual μ ν C ε f g = ε * klGen1D ν c ∧
      0 ≤ klGen1D ν c ∧
      (otDual μ ν C ε f g' = otDual μ ν C ε f g ↔ ∀ j, c j = ν j) ∧
      otDualNorm μ ν C ε f g' - otDualNorm μ ν C ε f g =
        ε * M38.klDiv ν (fun j => c j / Z) ∧
      0 ≤ M38.klDiv ν (fun j => c j / Z) ∧
      (∀ P : Fin m → Fin n → ℝ, IsCoupling μ ν P →
        klGen2D P K - M38.klDiv (Function.uncurry P) (Function.uncurry K') = klGen1D ν c ∧
        M38.klDiv (Function.uncurry P) (Function.uncurry K') ≤ klGen2D P K)) ∧
    -- (6) `ε → ∞` limit: explicit kernel AND any optimal coupling family converge to `μ ⊗ ν`
    ((∀ i j, Filter.Tendsto
        (fun ε : ℝ => gibbsNorm C ε (fun a => ε * Real.log (μ a))
          (fun b => ε * Real.log (ν b)) i j)
        Filter.atTop (nhds (prodCoupling μ ν i j))) ∧
      (∀ (MC : ℝ) (_ : ∀ i j, |C i j| ≤ MC) (P : ℝ → Fin m → Fin n → ℝ)
          (_ : ∀ ε : ℝ, 0 < ε → IsCoupling μ ν (P ε))
          (_ : ∀ ε : ℝ, 0 < ε → otPrimal C ε (P ε) ≤ otPrimal C ε (prodCoupling μ ν)),
        (∀ ε : ℝ, 0 < ε →
          M38.klDiv (Function.uncurry (P ε)) (Function.uncurry (prodCoupling μ ν)) ≤
            2 * MC / ε) ∧
        (∀ ε : ℝ, 0 < ε →
          ∑ i : Fin m, ∑ j : Fin n, |P ε i j - prodCoupling μ ν i j| ≤
            2 * Real.sqrt (MC / ε)) ∧
        (∀ i j, Filter.Tendsto (fun ε : ℝ => P ε i j)
          Filter.atTop (nhds (prodCoupling μ ν i j))))) := by
  have hZpos : ∀ (ε : ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ),
      0 < ∑ i : Fin m, ∑ j : Fin n, gibbsKernel C ε f g i j :=
    fun ε f g => Finset.sum_pos
      (fun i _ => Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) Unconstrained Fenchel–Kantorovich duality
  · intro ε hε P hP f g
    have hgap := otPrimal_sub_otDual hμ hP C hε f g
    have hkl := klGen2D_nonneg_and_eq_zero hP.1 (Q := gibbsKernel C ε f g) (fun _ _ => Real.exp_pos _)
    refine ⟨hgap, hkl.1, ?_⟩
    rw [← sub_eq_zero, hgap, mul_eq_zero]
    simp [hε.ne', hkl.2]
  -- (2) Normalized log-sum-exp duality
  · intro ε hε P hP f g
    have hZ := hZpos ε f g
    have hgap := otPrimal_sub_otDualNorm hμ hP C hε f g hZ
    have hPprob : M38.IsProb (Function.uncurry P) :=
      ⟨fun p => hP.1 p.1 p.2, by simpa [Fintype.sum_prod_type] using sum_coupling hμ hP⟩
    have hKn_pos : ∀ p : Fin m × Fin n, 0 < Function.uncurry (gibbsNorm C ε f g) p :=
      fun p => div_pos (Real.exp_pos _) hZ
    have hKn_sum : ∑ p : Fin m × Fin n, Function.uncurry (gibbsNorm C ε f g) p = 1 := by
      simp [Fintype.sum_prod_type, gibbsNorm, ← Finset.sum_div, div_self hZ.ne']
    have hkl := M38.klDiv_nonneg_and_eq_zero_iff hPprob hKn_pos hKn_sum
    refine ⟨hgap, by linarith [mul_nonneg hε.le hkl.1], ?_⟩
    rw [← sub_eq_zero, hgap, mul_eq_zero]
    simp only [hε.ne', false_or, hkl.2]
    exact ⟨fun h => funext fun i => funext fun j => congrFun h (i, j),
      fun h => funext fun p => by simp [Function.uncurry, h]⟩
  -- (3) Sinkhorn fixed point optimality & uniqueness
  · intro ε hε fStar gStar hFix
    have hsumK : ∑ i : Fin m, ∑ j : Fin n, gibbsKernel C ε fStar gStar i j = 1 :=
      sum_coupling hμ hFix
    have hgap0 := otPrimal_sub_otDual hμ hFix C hε fStar gStar
    have hkl0 := (klGen2D_nonneg_and_eq_zero
      (P := gibbsKernel C ε fStar gStar) (Q := gibbsKernel C ε fStar gStar)
      hFix.1 (fun _ _ => Real.exp_pos _)).2.mpr rfl
    have hD_eq : otDual μ ν C ε fStar gStar = otPrimal C ε (gibbsKernel C ε fStar gStar) := by
      rw [hkl0, mul_zero] at hgap0; linarith
    have hDn_eq : otDualNorm μ ν C ε fStar gStar = otPrimal C ε (gibbsKernel C ε fStar gStar) := by
      have h1 : otDualNorm μ ν C ε fStar gStar = otDual μ ν C ε fStar gStar := by
        unfold otDualNorm otDual; rw [hsumK, Real.log_one]; ring
      rw [h1, hD_eq]
    refine ⟨hD_eq, hDn_eq, fun P hP => ?_⟩
    have hgap := otPrimal_sub_otDual hμ hP C hε fStar gStar
    rw [hD_eq] at hgap
    have hkl_eq :
        klGen2D P (gibbsKernel C ε fStar gStar) =
        M38.klDiv (Function.uncurry P) (Function.uncurry (gibbsKernel C ε fStar gStar)) := by
      unfold klGen2D M38.klDiv
      simp_rw [Fintype.sum_prod_type, Function.uncurry, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, sum_coupling hμ hP, hsumK]
      ring
    rw [hkl_eq] at hgap
    have hPprob : M38.IsProb (Function.uncurry P) :=
      ⟨fun p => hP.1 p.1 p.2, by simpa [Fintype.sum_prod_type] using sum_coupling hμ hP⟩
    have hKpos : ∀ p : Fin m × Fin n, 0 < Function.uncurry (gibbsKernel C ε fStar gStar) p :=
      fun _ => Real.exp_pos _
    have hKsum : ∑ p : Fin m × Fin n, Function.uncurry (gibbsKernel C ε fStar gStar) p = 1 := by
      simpa [Fintype.sum_prod_type] using hsumK
    have hkl := M38.klDiv_nonneg_and_eq_zero_iff hPprob hKpos hKsum
    refine ⟨hgap, by linarith [mul_nonneg hε.le hkl.1], ?_⟩
    rw [← sub_eq_zero, hgap, mul_eq_zero]
    simp only [hε.ne', false_or, hkl.2]
    exact ⟨fun h => funext fun i => funext fun j => congrFun h (i, j),
      fun h => funext fun p => by simp [Function.uncurry, h]⟩
  -- (4) Sinkhorn row half-step
  · intro ε hε f g
    dsimp only
    let f' := sinkhornRow μ C ε g
    let K := gibbsKernel C ε f g
    let K' := gibbsKernel C ε f' g
    let r : Fin m → ℝ := fun i => ∑ j : Fin n, K i j
    let Z := ∑ i : Fin m, r i
    have hr_pos : ∀ i, 0 < r i := fun i =>
      Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hZ_pos : 0 < Z :=
      Finset.sum_pos (fun i _ => hr_pos i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hrow : ∀ i, ∑ j : Fin n, K' i j = μ i := by
      intro i
      have hS : 0 < ∑ b : Fin n, Real.exp ((g b - C i b) / ε) :=
        Finset.sum_pos (fun b _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      simp_rw [K', f', gibbsKernel_sinkhornRow hn μ hμ.1 C ε hε g i]
      rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hS.ne']
    have htot : ∑ i : Fin m, ∑ j : Fin n, K' i j = 1 := by
      simp_rw [hrow]; exact hμ.2
    have hdf : ∀ i, f' i = f i + ε * Real.log (μ i / r i) :=
      fun i => sinkhornRow_eq_add_log hn μ hμ.1 C ε hε f g i
    have hDAsc : otDual μ ν C ε f' g - otDual μ ν C ε f g = ε * klGen1D μ r := by
      unfold otDual
      rw [show (∑ i : Fin m, ∑ j : Fin n, gibbsKernel C ε f' g i j) = 1 from htot]
      change (∑ i, f' i * μ i + ∑ j, g j * ν j - ε * (1 - 1)) -
        (∑ i, f i * μ i + ∑ j, g j * ν j - ε * (Z - 1)) = ε * klGen1D μ r
      have hf_diff : ∑ i : Fin m, f' i * μ i - ∑ i : Fin m, f i * μ i =
          ε * ∑ i : Fin m, μ i * Real.log (μ i / r i) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdf i]; ring
      have hkl_exp : klGen1D μ r = (∑ i : Fin m, μ i * Real.log (μ i / r i)) - 1 + Z := by
        unfold klGen1D
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hμ.2]
      rw [hkl_exp]; linarith [hf_diff]
    have hkl1 := klGen1D_nonneg_and_eq_zero (fun i => (hμ.1 i).le) hr_pos
    have hDNormAsc :
        otDualNorm μ ν C ε f' g - otDualNorm μ ν C ε f g =
          ε * M38.klDiv μ (fun i => r i / Z) := by
      unfold otDualNorm
      rw [show (∑ i : Fin m, ∑ j : Fin n, gibbsKernel C ε f' g i j) = 1 from htot, Real.log_one]
      change (∑ i, f' i * μ i + ∑ j, g j * ν j - ε * 0) -
        (∑ i, f i * μ i + ∑ j, g j * ν j - ε * Real.log Z) =
          ε * M38.klDiv μ (fun i => r i / Z)
      simp_rw [hdf, add_mul, Finset.sum_add_distrib]
      unfold M38.klDiv
      have hlog : ∀ i,
          μ i * Real.log (μ i / (r i / Z)) = μ i * Real.log (μ i / r i) + μ i * Real.log Z := by
        intro i
        rw [show μ i / (r i / Z) = (μ i / r i) * Z by field_simp [(hr_pos i).ne', hZ_pos.ne'],
          Real.log_mul (div_pos (hμ.1 i) (hr_pos i)).ne' hZ_pos.ne']
        ring
      simp_rw [hlog, Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2, one_mul, mul_add,
        Finset.mul_sum]
      have hswap : ∀ i, ε * Real.log (μ i / r i) * μ i = ε * (μ i * Real.log (μ i / r i)) :=
        fun i => by ring
      simp_rw [hswap]; ring
    have hklN := (M38.klDiv_nonneg_and_eq_zero_iff ⟨fun i => (hμ.1 i).le, hμ.2⟩
      (fun i => div_pos (hr_pos i) hZ_pos)
      (by simp [← Finset.sum_div, show ∑ i : Fin m, r i = Z from rfl, div_self hZ_pos.ne'])).1
    refine ⟨hrow, htot, hDAsc, hkl1.1, ?_, hDNormAsc, hklN, fun P hP => ?_⟩
    · rw [← sub_eq_zero, hDAsc, mul_eq_zero]
      simp only [hε.ne', false_or, hkl1.2]
      exact ⟨fun h i => (congrFun h i).symm, fun h => funext fun i => (h i).symm⟩
    · have hgap := otPrimal_sub_otDual hμ hP C hε f g
      have hgap' := otPrimal_sub_otDual hμ hP C hε f' g
      have hkl_eq :
          klGen2D P K' = M38.klDiv (Function.uncurry P) (Function.uncurry K') := by
        unfold klGen2D M38.klDiv
        simp_rw [Fintype.sum_prod_type, Function.uncurry, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, sum_coupling hμ hP, htot]
        ring
      have hdiff :
          ε * (klGen2D P K - M38.klDiv (Function.uncurry P) (Function.uncurry K')) =
          ε * klGen1D μ r := by
        rw [← hkl_eq]; linarith [hgap, hgap', hDAsc]
      have hdrop := mul_left_cancel₀ hε.ne' hdiff
      exact ⟨hdrop, by linarith [hkl1.1]⟩
  -- (5) Sinkhorn column half-step
  · intro ε hε f g
    dsimp only
    let g' := sinkhornCol ν C ε f
    let K := gibbsKernel C ε f g
    let K' := gibbsKernel C ε f g'
    let c : Fin n → ℝ := fun j => ∑ i : Fin m, K i j
    let Z := ∑ j : Fin n, c j
    have hc_pos : ∀ j, 0 < c j := fun j =>
      Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hZ_pos : 0 < Z :=
      Finset.sum_pos (fun j _ => hc_pos j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hcol : ∀ j, ∑ i : Fin m, K' i j = ν j := by
      intro j
      have hS : 0 < ∑ a : Fin m, Real.exp ((f a - C a j) / ε) :=
        Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      simp_rw [K', g', gibbsKernel_sinkhornCol hm ν hν.1 C ε hε f _ j]
      rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hS.ne']
    have htot : ∑ i : Fin m, ∑ j : Fin n, K' i j = 1 := by
      rw [Finset.sum_comm]; simp_rw [hcol]; exact hν.2
    have hZeq : ∑ i : Fin m, ∑ j : Fin n, K i j = Z := by
      rw [Finset.sum_comm]
    have hdg : ∀ j, g' j = g j + ε * Real.log (ν j / c j) :=
      fun j => sinkhornCol_eq_add_log hm ν hν.1 C ε hε f g j
    have hDAsc : otDual μ ν C ε f g' - otDual μ ν C ε f g = ε * klGen1D ν c := by
      unfold otDual
      rw [show (∑ i : Fin m, ∑ j : Fin n, gibbsKernel C ε f g' i j) = 1 from htot,
        show (∑ i : Fin m, ∑ j : Fin n, gibbsKernel C ε f g i j) = Z from hZeq]
      have hg_diff : ∑ j : Fin n, g' j * ν j - ∑ j : Fin n, g j * ν j =
          ε * ∑ j : Fin n, ν j * Real.log (ν j / c j) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hdg j]; ring
      have hkl_exp : klGen1D ν c = (∑ j : Fin n, ν j * Real.log (ν j / c j)) - 1 + Z := by
        unfold klGen1D
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hν.2]
      rw [hkl_exp]; linarith [hg_diff]
    have hkl1 := klGen1D_nonneg_and_eq_zero (fun j => (hν.1 j).le) hc_pos
    have hDNormAsc :
        otDualNorm μ ν C ε f g' - otDualNorm μ ν C ε f g =
          ε * M38.klDiv ν (fun j => c j / Z) := by
      unfold otDualNorm
      rw [show (∑ i : Fin m, ∑ j : Fin n, gibbsKernel C ε f g' i j) = 1 from htot, Real.log_one,
        show (∑ i : Fin m, ∑ j : Fin n, gibbsKernel C ε f g i j) = Z from hZeq]
      simp_rw [hdg, add_mul, Finset.sum_add_distrib]
      unfold M38.klDiv
      have hlog : ∀ j,
          ν j * Real.log (ν j / (c j / Z)) = ν j * Real.log (ν j / c j) + ν j * Real.log Z := by
        intro j
        rw [show ν j / (c j / Z) = (ν j / c j) * Z by field_simp [(hc_pos j).ne', hZ_pos.ne'],
          Real.log_mul (div_pos (hν.1 j) (hc_pos j)).ne' hZ_pos.ne']
        ring
      simp_rw [hlog, Finset.sum_add_distrib, ← Finset.sum_mul, hν.2, one_mul, mul_add,
        Finset.mul_sum]
      have hswap : ∀ j, ε * Real.log (ν j / c j) * ν j = ε * (ν j * Real.log (ν j / c j)) :=
        fun j => by ring
      simp_rw [hswap]; ring
    have hklN := (M38.klDiv_nonneg_and_eq_zero_iff ⟨fun j => (hν.1 j).le, hν.2⟩
      (fun j => div_pos (hc_pos j) hZ_pos)
      (by simp [← Finset.sum_div, show ∑ j : Fin n, c j = Z from rfl, div_self hZ_pos.ne'])).1
    refine ⟨hcol, htot, hDAsc, hkl1.1, ?_, hDNormAsc, hklN, fun P hP => ?_⟩
    · rw [← sub_eq_zero, hDAsc, mul_eq_zero]
      simp only [hε.ne', false_or, hkl1.2]
      exact ⟨fun h j => (congrFun h j).symm, fun h => funext fun j => (h j).symm⟩
    · have hgap := otPrimal_sub_otDual hμ hP C hε f g
      have hgap' := otPrimal_sub_otDual hμ hP C hε f g'
      have hkl_eq :
          klGen2D P K' = M38.klDiv (Function.uncurry P) (Function.uncurry K') := by
        unfold klGen2D M38.klDiv
        simp_rw [Fintype.sum_prod_type, Function.uncurry, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, sum_coupling hμ hP, htot]
        ring
      have hdiff :
          ε * (klGen2D P K - M38.klDiv (Function.uncurry P) (Function.uncurry K')) =
          ε * klGen1D ν c := by
        rw [← hkl_eq]; linarith [hgap, hgap', hDAsc]
      have hdrop := mul_left_cancel₀ hε.ne' hdiff
      exact ⟨hdrop, by linarith [hkl1.1]⟩
  -- (6a) Explicit Gibbs kernel converges to `μ ⊗ ν` as `ε → ∞`
  · intro i j
    have hK_eq : ∀ᶠ ε : ℝ in Filter.atTop, ∀ a b,
        gibbsKernel C ε (fun x => ε * Real.log (μ x)) (fun y => ε * Real.log (ν y)) a b =
          μ a * ν b * Real.exp (-C a b / ε) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε a b
      unfold gibbsKernel
      rw [show (ε * Real.log (μ a) + ε * Real.log (ν b) - C a b) / ε =
        Real.log (μ a) + Real.log (ν b) + (-C a b / ε) by field_simp [hε.ne']; ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_log (hμ.1 a), Real.exp_log (hν.1 b)]
    have hterm : ∀ a b, Filter.Tendsto
        (fun ε : ℝ => μ a * ν b * Real.exp (-C a b / ε))
        Filter.atTop (nhds (μ a * ν b)) := by
      intro a b
      have hdiv : Filter.Tendsto (fun ε : ℝ => -C a b / ε) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have hexp := (Real.continuous_exp.tendsto 0).comp hdiv
      simpa using tendsto_const_nhds.mul hexp
    have hnum : Filter.Tendsto
        (fun ε : ℝ => gibbsKernel C ε (fun x => ε * Real.log (μ x))
          (fun y => ε * Real.log (ν y)) i j)
        Filter.atTop (nhds (μ i * ν j)) :=
      (hterm i j).congr' (hK_eq.mono fun ε h => (h i j).symm)
    have hden_sum : Filter.Tendsto
        (fun ε : ℝ => ∑ a : Fin m, ∑ b : Fin n, μ a * ν b * Real.exp (-C a b / ε))
        Filter.atTop (nhds (∑ a : Fin m, ∑ b : Fin n, μ a * ν b)) :=
      tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun b _ => hterm a b
    have hprod_sum : ∑ a : Fin m, ∑ b : Fin n, μ a * ν b = 1 :=
      sum_coupling hμ (prodCoupling_isCoupling hμ hν)
    rw [hprod_sum] at hden_sum
    have hden : Filter.Tendsto
        (fun ε : ℝ => ∑ a : Fin m, ∑ b : Fin n,
          gibbsKernel C ε (fun x => ε * Real.log (μ x)) (fun y => ε * Real.log (ν y)) a b)
        Filter.atTop (nhds 1) :=
      hden_sum.congr' (hK_eq.mono fun ε h =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (h a b).symm)
    simpa [gibbsNorm, prodCoupling] using hnum.div hden one_ne_zero
  -- (6b) Any optimal coupling family `P ε` converges to `μ ⊗ ν` via `D40.finite_pinsker`
  · intro MC hMC P hP hopt
    have hMC_nn : 0 ≤ MC := le_trans (abs_nonneg _) (hMC ⟨0, hm⟩ ⟨0, hn⟩)
    have hkl_bd : ∀ ε : ℝ, 0 < ε →
        M38.klDiv (Function.uncurry (P ε)) (Function.uncurry (prodCoupling μ ν)) ≤
          2 * MC / ε := by
      intro ε hε
      have hPc := hP ε hε
      have hlog_marg :
          ∑ i : Fin m, ∑ j : Fin n, P ε i j * Real.log (prodCoupling μ ν i j) =
          ∑ i : Fin m, ∑ j : Fin n, prodCoupling μ ν i j * Real.log (prodCoupling μ ν i j) := by
        have hsplit : ∀ (Q : Fin m → Fin n → ℝ), IsCoupling μ ν Q →
            ∑ i : Fin m, ∑ j : Fin n, Q i j * Real.log (prodCoupling μ ν i j) =
            ∑ i : Fin m, μ i * Real.log (μ i) + ∑ j : Fin n, ν j * Real.log (ν j) := by
          intro Q hQ
          have h1 : ∀ i j, Q i j * Real.log (prodCoupling μ ν i j) =
              Q i j * Real.log (μ i) + Q i j * Real.log (ν j) := by
            intro i j
            rw [prodCoupling, Real.log_mul (hμ.1 i).ne' (hν.1 j).ne']; ring
          simp_rw [h1, Finset.sum_add_distrib]
          congr 1
          · simp_rw [← Finset.sum_mul, hQ.2.1]
          · rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hQ.2.2]
        rw [hsplit (P ε) hPc, hsplit (prodCoupling μ ν) (prodCoupling_isCoupling hμ hν)]
      have hkl_diff :
          ε * M38.klDiv (Function.uncurry (P ε)) (Function.uncurry (prodCoupling μ ν)) =
          (otPrimal C ε (P ε) - otPrimal C ε (prodCoupling μ ν)) +
            ∑ i : Fin m, ∑ j : Fin n, (prodCoupling μ ν i j - P ε i j) * C i j := by
        have hkl_eq :
            M38.klDiv (Function.uncurry (P ε)) (Function.uncurry (prodCoupling μ ν)) =
            ∑ i : Fin m, ∑ j : Fin n, P ε i j * Real.log (P ε i j) -
              ∑ i : Fin m, ∑ j : Fin n, prodCoupling μ ν i j * Real.log (prodCoupling μ ν i j) := by
          rw [← hlog_marg]
          unfold M38.klDiv
          simp_rw [Fintype.sum_prod_type, Function.uncurry, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hp : P ε i j = 0
          · simp [hp]
          · change P ε i j * Real.log (P ε i j / (μ i * ν j)) =
              P ε i j * Real.log (P ε i j) - P ε i j * Real.log (μ i * ν j)
            rw [Real.log_div hp (mul_pos (hμ.1 i) (hν.1 j)).ne']; ring
        rw [hkl_eq]
        unfold otPrimal
        have hc_sub :
            ∑ i : Fin m, ∑ j : Fin n, (prodCoupling μ ν i j - P ε i j) * C i j =
            ∑ i : Fin m, ∑ j : Fin n, prodCoupling μ ν i j * C i j -
              ∑ i : Fin m, ∑ j : Fin n, P ε i j * C i j := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [hc_sub]; ring
      have hc_bd :
          ∑ i : Fin m, ∑ j : Fin n, (prodCoupling μ ν i j - P ε i j) * C i j ≤ 2 * MC := by
        calc ∑ i : Fin m, ∑ j : Fin n, (prodCoupling μ ν i j - P ε i j) * C i j
            ≤ ∑ i : Fin m, ∑ j : Fin n, (prodCoupling μ ν i j + P ε i j) * MC :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                have h1 : (prodCoupling μ ν i j - P ε i j) * C i j ≤
                    |prodCoupling μ ν i j - P ε i j| * |C i j| := by
                  rw [← abs_mul]; exact le_abs_self _
                have ha : 0 ≤ prodCoupling μ ν i j := mul_nonneg (hμ.1 i).le (hν.1 j).le
                have hb : 0 ≤ P ε i j := hPc.1 i j
                have h2 : |prodCoupling μ ν i j - P ε i j| ≤
                    prodCoupling μ ν i j + P ε i j :=
                  abs_le.mpr ⟨by linarith, by linarith⟩
                exact le_trans h1 (mul_le_mul h2 (hMC i j) (abs_nonneg _) (by linarith))
          _ = (∑ i : Fin m, ∑ j : Fin n, prodCoupling μ ν i j +
                ∑ i : Fin m, ∑ j : Fin n, P ε i j) * MC := by
              simp_rw [← Finset.sum_mul, Finset.sum_add_distrib]
          _ = 2 * MC := by
              rw [sum_coupling hμ (prodCoupling_isCoupling hμ hν), sum_coupling hμ hPc]; ring
      have hmul :
          ε * M38.klDiv (Function.uncurry (P ε)) (Function.uncurry (prodCoupling μ ν)) ≤
            2 * MC := by
        linarith [hkl_diff, hopt ε hε, hc_bd]
      exact (le_div_iff₀' hε).mpr hmul
    have hl1_bd : ∀ ε : ℝ, 0 < ε →
        ∑ i : Fin m, ∑ j : Fin n, |P ε i j - prodCoupling μ ν i j| ≤
          2 * Real.sqrt (MC / ε) := by
      intro ε hε
      have hPc := hP ε hε
      have ha : D40.IsSimplex (flattenMat (P ε)) :=
        ⟨fun k => hPc.1 _ _, by rw [sum_prod_eq_sum_flatten]; exact sum_coupling hμ hPc⟩
      have hb : D40.IsPosSimplex (flattenMat (prodCoupling μ ν)) :=
        ⟨fun k => mul_pos (hμ.1 _) (hν.1 _),
          by rw [sum_prod_eq_sum_flatten]; exact sum_coupling hμ (prodCoupling_isCoupling hμ hν)⟩
      have hpink := D40.finite_pinsker ha hb
      have hl1_eq :
          D40.l1Dist (flattenMat (P ε)) (flattenMat (prodCoupling μ ν)) =
          ∑ i : Fin m, ∑ j : Fin n, |P ε i j - prodCoupling μ ν i j| := by
        unfold D40.l1Dist
        rw [← Equiv.sum_comp finProdFinEquiv]
        simp only [flattenMat, Equiv.symm_apply_apply, Fintype.sum_prod_type]
      have hkl_eq :
          D40.klDiv (flattenMat (P ε)) (flattenMat (prodCoupling μ ν)) =
          M38.klDiv (Function.uncurry (P ε)) (Function.uncurry (prodCoupling μ ν)) := by
        unfold D40.klDiv M38.klDiv
        rw [← Equiv.sum_comp finProdFinEquiv]
        simp only [flattenMat, Equiv.symm_apply_apply, Fintype.sum_prod_type, Function.uncurry]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : P ε i j = 0 <;> simp [h]
      rw [hl1_eq, hkl_eq] at hpink
      have hsq :
          (∑ i : Fin m, ∑ j : Fin n, |P ε i j - prodCoupling μ ν i j|) ^ 2 ≤
            (2 * Real.sqrt (MC / ε)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hMC_nn hε.le),
          show (2 : ℝ) ^ 2 * (MC / ε) = 2 * (2 * MC / ε) by ring]
        linarith [hpink, hkl_bd ε hε]
      nlinarith [Real.sqrt_nonneg (MC / ε),
        Finset.sum_nonneg (s := Finset.univ) fun i _ =>
          Finset.sum_nonneg (s := Finset.univ) fun j _ => abs_nonneg (P ε i j - prodCoupling μ ν i j)]
    refine ⟨hkl_bd, hl1_bd, fun i j => ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Filter.Tendsto (fun ε : ℝ => 2 * Real.sqrt (MC / ε)) Filter.atTop (nhds 0) := by
      have hdiv : Filter.Tendsto (fun ε : ℝ => MC / ε) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have hsq := (Real.continuous_sqrt.tendsto 0).comp hdiv
      simpa using tendsto_const_nhds.mul hsq
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε
    have hle_sum :
        |P ε i j - prodCoupling μ ν i j| ≤
          ∑ a : Fin m, ∑ b : Fin n, |P ε a b - prodCoupling μ ν a b| := by
      calc |P ε i j - prodCoupling μ ν i j|
          ≤ ∑ b : Fin n, |P ε i b - prodCoupling μ ν i b| :=
            Finset.single_le_sum (f := fun b => |P ε i b - prodCoupling μ ν i b|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ a : Fin m, ∑ b : Fin n, |P ε a b - prodCoupling μ ν a b| :=
            Finset.single_le_sum (f := fun a => ∑ b : Fin n, |P ε a b - prodCoupling μ ν a b|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs, abs_abs] using le_trans hle_sum (hl1_bd ε hε)

/-! ### 2. 1D Gaussian `W₂` Displacement Convexity & Exact JKO Proximal Step -/

/-- Squared Bures–Wasserstein-2 distance between 1D Gaussians `N(m₀, σ₀²)` and `N(m₁, σ₁²)`. -/
def gaussW2Sq (m₀ σ₀ m₁ σ₁ : ℝ) : ℝ :=
  (m₁ - m₀) ^ 2 + (σ₁ - σ₀) ^ 2

/-- 1D Gaussian OU / Fokker–Planck free energy `F(m, σ) = (λ/2)(m² + σ²) - τ log σ`. -/
noncomputable def gaussFreeEnergy (lam τ m σ : ℝ) : ℝ :=
  (lam / 2) * (m ^ 2 + σ ^ 2) - τ * Real.log σ

/-- Exact 1-step JKO mean update `m' = m / (1 + η λ)`. -/
noncomputable def jkoMean (lam η m : ℝ) : ℝ :=
  m / (1 + η * lam)

/-- Exact 1-step JKO std update: unique positive root of `(1 + η λ) σ'² - σ σ' - η τ = 0`. -/
noncomputable def jkoStd (lam τ η σ : ℝ) : ℝ :=
  (σ + Real.sqrt (σ ^ 2 + 4 * η * τ * (1 + η * lam))) / (2 * (1 + η * lam))

/-- Paired 1-step JKO map `(m, σ) ↦ (jkoMean m, jkoStd σ)`. -/
noncomputable def jkoStep (lam τ η : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (jkoMean lam η p.1, jkoStd lam τ η p.2)

/-- JKO proximal objective `W₂²((m, σ), (m', σ')) / (2η) + F(m', σ')`. -/
noncomputable def jkoObj (lam τ η m σ m' σ' : ℝ) : ℝ :=
  gaussW2Sq m σ m' σ' / (2 * η) + gaussFreeEnergy lam τ m' σ'

private lemma jkoStd_pos_and_quad {lam τ η σ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    (hη : 0 < η) (hσ : 0 < σ) :
    0 < jkoStd lam τ η σ ∧
      (1 + η * lam) * (jkoStd lam τ η σ) ^ 2 - σ * jkoStd lam τ η σ - η * τ = 0 := by
  have hc : 0 < 1 + η * lam := by positivity
  have hdisc : 0 ≤ σ ^ 2 + 4 * η * τ * (1 + η * lam) := by positivity
  have hpos : 0 < jkoStd lam τ η σ := by
    unfold jkoStd
    exact div_pos (by linarith [Real.sqrt_nonneg (σ ^ 2 + 4 * η * τ * (1 + η * lam))]) (by positivity)
  have hsq : (Real.sqrt (σ ^ 2 + 4 * η * τ * (1 + η * lam))) ^ 2 =
      σ ^ 2 + 4 * η * τ * (1 + η * lam) := Real.sq_sqrt hdisc
  refine ⟨hpos, ?_⟩
  unfold jkoStd
  set d := Real.sqrt (σ ^ 2 + 4 * η * τ * (1 + η * lam))
  have hrew : (1 + η * lam) * ((σ + d) / (2 * (1 + η * lam))) ^ 2 -
      σ * ((σ + d) / (2 * (1 + η * lam))) - η * τ =
      (d ^ 2 - (σ ^ 2 + 4 * η * τ * (1 + η * lam))) / (4 * (1 + η * lam)) := by
    field_simp [hc.ne']; ring
  rw [hrew, hsq]; ring

private lemma jkoStd_contraction_identity {lam τ η σ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    (hη : 0 < η) (hσ : 0 < σ) :
    let σs := Real.sqrt (τ / lam)
    let σ' := jkoStd lam τ η σ
    (1 + η * lam + η * lam * σs / σ') * (σ' - σs) = σ - σs := by
  dsimp only
  set σs := Real.sqrt (τ / lam)
  set σ' := jkoStd lam τ η σ
  have ⟨hσ'_pos, hq⟩ := jkoStd_pos_and_quad hlam hτ hη hσ
  have hσs_sq : σs ^ 2 = τ / lam := Real.sq_sqrt (div_nonneg hτ.le hlam.le)
  have hτ_eq : τ = lam * σs ^ 2 := by field_simp [hlam.ne'] at hσs_sq; linarith
  have hσ'_ne : σ' ≠ 0 := hσ'_pos.ne'
  have hq' : (1 + η * lam) * σ' ^ 2 - σ * σ' - η * (lam * σs ^ 2) = 0 := by
    rw [← hτ_eq]; exact hq
  field_simp [hσ'_ne]
  linear_combination hq'

/-- **Theorem 2 (`M42` / `M-8`)**: Exact 1D Gaussian `W₂²` lower bound & Brenier attainment,
McCann `λ`-strong displacement convexity (with strictness and exact 2nd derivative), closed-form
1-step JKO optimality/uniqueness, free-energy descent, unique OU equilibrium, no-overshoot
identity, and `k`-iterate `W₂` contraction `(1 + η λ)^{-k}`. -/
private lemma m42_t2_p1 :
    ∀ {k : ℕ} (p z₀ z₁ : Fin k → ℝ) (_ : M38.IsProb p)
        (_ : ∑ i, p i * z₀ i = 0) (_ : ∑ i, p i * z₁ i = 0)
        (_ : ∑ i, p i * (z₀ i) ^ 2 = 1) (_ : ∑ i, p i * (z₁ i) ^ 2 = 1)
        (m₀ σ₀ m₁ σ₁ : ℝ) (_ : 0 < σ₀) (_ : 0 < σ₁),
      gaussW2Sq m₀ σ₀ m₁ σ₁ ≤
        ∑ i, p i * ((m₀ + σ₀ * z₀ i) - (m₁ + σ₁ * z₁ i)) ^ 2 ∧
      (∑ i, p i * ((m₀ + σ₀ * z₀ i) - (m₁ + σ₁ * z₁ i)) ^ 2 = gaussW2Sq m₀ σ₀ m₁ σ₁ ↔
        ∑ i, p i * (z₀ i - z₁ i) ^ 2 = 0) := by
  intro k p z₀ z₁ hp hm0 hm1 hv0 hv1 m₀ σ₀ m₁ σ₁ hσ₀ hσ₁
  have hident :
      ∑ i, p i * ((m₀ + σ₀ * z₀ i) - (m₁ + σ₁ * z₁ i)) ^ 2 =
      gaussW2Sq m₀ σ₀ m₁ σ₁ + σ₀ * σ₁ * ∑ i, p i * (z₀ i - z₁ i) ^ 2 := by
    have hexp : ∀ i,
        p i * ((m₀ + σ₀ * z₀ i) - (m₁ + σ₁ * z₁ i)) ^ 2 =
        (m₀ - m₁) ^ 2 * p i + (2 * (m₀ - m₁) * σ₀) * (p i * z₀ i) -
          (2 * (m₀ - m₁) * σ₁) * (p i * z₁ i) +
          (σ₀ ^ 2 - σ₀ * σ₁) * (p i * (z₀ i) ^ 2) +
          (σ₁ ^ 2 - σ₀ * σ₁) * (p i * (z₁ i) ^ 2) +
          σ₀ * σ₁ * (p i * (z₀ i - z₁ i) ^ 2) := fun i => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hp.2, hm0, hm1, hv0, hv1]
    unfold gaussW2Sq; ring
  have hnn : 0 ≤ ∑ i, p i * (z₀ i - z₁ i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)
  rw [hident]
  refine ⟨by nlinarith [mul_pos hσ₀ hσ₁, hnn], ?_⟩
  constructor <;> intro h
  · nlinarith [mul_pos hσ₀ hσ₁, h]
  · rw [h]; ring

private lemma m42_t2_p2 :
    ∀ {lam τ m₀ σ₀ m₁ σ₁ t : ℝ} (_ : 0 < lam) (_ : 0 < τ)
        (_ : 0 < σ₀) (_ : 0 < σ₁) (_ : 0 < t) (_ : t < 1),
      let mt := fun u => (1 - u) * m₀ + u * m₁
      let σt := fun u => (1 - u) * σ₀ + u * σ₁
      let g := fun u => gaussFreeEnergy lam τ (mt u) (σt u)
      let g' := fun u => lam * (mt u * (m₁ - m₀) + σt u * (σ₁ - σ₀)) - τ * (σ₁ - σ₀) / σt u
      0 < σt t ∧
      g t ≤ (1 - t) * g 0 + t * g 1 - (lam / 2) * t * (1 - t) * gaussW2Sq m₀ σ₀ m₁ σ₁ ∧
      ((m₀, σ₀) ≠ (m₁, σ₁) →
        g t < (1 - t) * g 0 + t * g 1 - (lam / 2) * t * (1 - t) * gaussW2Sq m₀ σ₀ m₁ σ₁ ∨
          (σ₀ = σ₁ ∧ m₀ ≠ m₁)) ∧
      HasDerivAt g (g' t) t ∧
      HasDerivAt g' (lam * gaussW2Sq m₀ σ₀ m₁ σ₁ + τ * (σ₁ - σ₀) ^ 2 / (σt t) ^ 2) t := by
  intro lam τ m₀ σ₀ m₁ σ₁ t hlam hτ hσ₀ hσ₁ ht0 ht1
  dsimp only
  set mt := fun u => (1 - u) * m₀ + u * m₁
  set σt := fun u => (1 - u) * σ₀ + u * σ₁
  have hσt_pos : 0 < σt t := by
    have h1 : 0 < (1 - t) * σ₀ := mul_pos (by linarith) hσ₀
    have h2 : 0 < t * σ₁ := mul_pos ht0 hσ₁
    linarith
  have hquad_id :
      (1 - t) * (m₀ ^ 2 + σ₀ ^ 2) + t * (m₁ ^ 2 + σ₁ ^ 2) -
        (mt t ^ 2 + σt t ^ 2) = t * (1 - t) * gaussW2Sq m₀ σ₀ m₁ σ₁ := by
    simp only [mt, σt, gaussW2Sq]; ring
  have hlog_ge :
      (1 - t) * Real.log σ₀ + t * Real.log σ₁ ≤ Real.log (σt t) := by
    have h0 := Real.log_le_sub_one_of_pos (div_pos hσ₀ hσt_pos)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hσ₁ hσt_pos)
    rw [Real.log_div hσ₀.ne' hσt_pos.ne'] at h0
    rw [Real.log_div hσ₁.ne' hσt_pos.ne'] at h1
    have hsum : (1 - t) * (σ₀ / σt t - 1) + t * (σ₁ / σt t - 1) = 0 := by
      have hne : σt t ≠ 0 := hσt_pos.ne'
      calc (1 - t) * (σ₀ / σt t - 1) + t * (σ₁ / σt t - 1)
          = ((1 - t) * σ₀ + t * σ₁) / σt t - ((1 - t) + t) := by ring
        _ = σt t / σt t - 1 := by congr 1; ring
        _ = 0 := by rw [div_self hne]; ring
    nlinarith
  have hdisp :
      gaussFreeEnergy lam τ (mt t) (σt t) ≤
      (1 - t) * gaussFreeEnergy lam τ m₀ σ₀ + t * gaussFreeEnergy lam τ m₁ σ₁ -
        (lam / 2) * t * (1 - t) * gaussW2Sq m₀ σ₀ m₁ σ₁ := by
    unfold gaussFreeEnergy
    nlinarith [hquad_id, hlog_ge]
  have hstrict :
      (m₀, σ₀) ≠ (m₁, σ₁) →
      gaussFreeEnergy lam τ (mt t) (σt t) <
        (1 - t) * gaussFreeEnergy lam τ m₀ σ₀ + t * gaussFreeEnergy lam τ m₁ σ₁ -
          (lam / 2) * t * (1 - t) * gaussW2Sq m₀ σ₀ m₁ σ₁ ∨
        (σ₀ = σ₁ ∧ m₀ ≠ m₁) := by
    intro hne
    by_cases hσeq : σ₀ = σ₁
    · right
      refine ⟨hσeq, fun hm => hne (Prod.ext hm hσeq)⟩
    · left
      have h0_ne : σ₀ / σt t ≠ 1 := by
        intro h
        have := (div_eq_one_iff_eq hσt_pos.ne').mp h
        have : σ₀ = σ₁ := by
          have : (1 - t) * σ₀ + t * σ₁ = σ₀ := this.symm
          nlinarith
        exact hσeq this
      have h0 := Real.log_lt_sub_one_of_pos (div_pos hσ₀ hσt_pos) h0_ne
      have h1 := Real.log_le_sub_one_of_pos (div_pos hσ₁ hσt_pos)
      rw [Real.log_div hσ₀.ne' hσt_pos.ne'] at h0
      rw [Real.log_div hσ₁.ne' hσt_pos.ne'] at h1
      have hsum : (1 - t) * (σ₀ / σt t - 1) + t * (σ₁ / σt t - 1) = 0 := by
        have hne : σt t ≠ 0 := hσt_pos.ne'
        calc (1 - t) * (σ₀ / σt t - 1) + t * (σ₁ / σt t - 1)
            = ((1 - t) * σ₀ + t * σ₁) / σt t - ((1 - t) + t) := by ring
          _ = σt t / σt t - 1 := by congr 1; ring
          _ = 0 := by rw [div_self hne]; ring
      have hlog_lt : (1 - t) * Real.log σ₀ + t * Real.log σ₁ < Real.log (σt t) := by
        nlinarith
      unfold gaussFreeEnergy
      nlinarith [hquad_id, hlog_lt]
  have hmt_deriv : HasDerivAt mt (m₁ - m₀) t := by
    have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const m₀).add
      ((hasDerivAt_id t).mul_const m₁)
    convert h using 1; ring
  have hσt_deriv : HasDerivAt σt (σ₁ - σ₀) t := by
    have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const σ₀).add
      ((hasDerivAt_id t).mul_const σ₁)
    convert h using 1; ring
  have hg_deriv : HasDerivAt (fun u => gaussFreeEnergy lam τ (mt u) (σt u))
      (lam * (mt t * (m₁ - m₀) + σt t * (σ₁ - σ₀)) - τ * (σ₁ - σ₀) / σt t) t := by
    unfold gaussFreeEnergy
    have h1 := (((hmt_deriv.pow 2).add (hσt_deriv.pow 2)).const_mul (lam / 2)).sub
      ((hσt_deriv.log hσt_pos.ne').const_mul τ)
    convert h1 using 1; field_simp [hσt_pos.ne']; ring
  have hg'_deriv : HasDerivAt
      (fun u => lam * (mt u * (m₁ - m₀) + σt u * (σ₁ - σ₀)) - τ * (σ₁ - σ₀) / σt u)
      (lam * gaussW2Sq m₀ σ₀ m₁ σ₁ + τ * (σ₁ - σ₀) ^ 2 / (σt t) ^ 2) t := by
    have hlin := ((hmt_deriv.mul_const (m₁ - m₀)).add (hσt_deriv.mul_const (σ₁ - σ₀))).const_mul lam
    have hinv := (hasDerivAt_const t (τ * (σ₁ - σ₀))).div hσt_deriv hσt_pos.ne'
    convert hlin.sub hinv using 1
    unfold gaussW2Sq; field_simp [hσt_pos.ne']; ring
  refine ⟨hσt_pos, by simpa [mt, σt] using hdisp, by simpa [mt, σt] using hstrict,
    hg_deriv, hg'_deriv⟩

private lemma m42_t2_p3 :
    ∀ {lam τ η m σ : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < η) (_ : 0 < σ),
      let m' := jkoMean lam η m
      let σ' := jkoStd lam τ η σ
      0 < σ' ∧
      (1 + η * lam) * σ' ^ 2 - σ * σ' - η * τ = 0 ∧
      (∀ m'' σ'' : ℝ, 0 < σ'' →
        ((1 + η * lam) / (2 * η)) * gaussW2Sq m' σ' m'' σ'' ≤
          jkoObj lam τ η m σ m'' σ'' - jkoObj lam τ η m σ m' σ' ∧
        (jkoObj lam τ η m σ m'' σ'' = jkoObj lam τ η m σ m' σ' ↔ m'' = m' ∧ σ'' = σ')) ∧
      gaussFreeEnergy lam τ m' σ' + (1 / (2 * η) + lam / 2) * gaussW2Sq m σ m' σ' ≤
        gaussFreeEnergy lam τ m σ := by
  intro lam τ η m σ hlam hτ hη hσ
  dsimp only
  set m' := jkoMean lam η m
  set σ' := jkoStd lam τ η σ
  have hc : 0 < 1 + η * lam := by positivity
  have ⟨hσ'_pos, hquad⟩ := jkoStd_pos_and_quad hlam hτ hη hσ
  have hm'_eq : (1 + η * lam) * m' = m := by
    simp only [m', jkoMean]; field_simp [hc.ne']
  have hopt : ∀ m'' σ'' : ℝ, 0 < σ'' →
      ((1 + η * lam) / (2 * η)) * gaussW2Sq m' σ' m'' σ'' ≤
        jkoObj lam τ η m σ m'' σ'' - jkoObj lam τ η m σ m' σ' ∧
      (jkoObj lam τ η m σ m'' σ'' = jkoObj lam τ η m σ m' σ' ↔ m'' = m' ∧ σ'' = σ') := by
    intro m'' σ'' hσ''
    have hlog := Real.log_le_sub_one_of_pos (div_pos hσ'' hσ'_pos)
    rw [Real.log_div hσ''.ne' hσ'_pos.ne'] at hlog
    have hdiff :
        jkoObj lam τ η m σ m'' σ'' - jkoObj lam τ η m σ m' σ' -
          ((1 + η * lam) / (2 * η)) * gaussW2Sq m' σ' m'' σ'' =
        τ * (σ'' / σ' - 1 - (Real.log σ'' - Real.log σ')) := by
      have hstep_alg : ∀ a b : ℝ, 0 < b → (1 + η * lam) * a = m →
          (1 + η * lam) * b ^ 2 - σ * b - η * τ = 0 →
          jkoObj lam τ η m σ m'' σ'' - jkoObj lam τ η m σ a b -
            ((1 + η * lam) / (2 * η)) * gaussW2Sq a b m'' σ'' =
          τ * (σ'' / b - 1 - (Real.log σ'' - Real.log b)) := by
        intro a b hb ha hqb
        unfold jkoObj gaussW2Sq gaussFreeEnergy
        field_simp [hη.ne', hb.ne']
        linear_combination 2 * b * (m'' - a) * ha + 2 * (σ'' - b) * hqb
      exact hstep_alg m' σ' hσ'_pos hm'_eq hquad
    have hlog_nn : 0 ≤ σ'' / σ' - 1 - (Real.log σ'' - Real.log σ') := by linarith
    have hle : ((1 + η * lam) / (2 * η)) * gaussW2Sq m' σ' m'' σ'' ≤
        jkoObj lam τ η m σ m'' σ'' - jkoObj lam τ η m σ m' σ' := by
      linarith [hdiff, mul_nonneg hτ.le hlog_nn]
    refine ⟨hle, ⟨fun heq => ?_, fun ⟨hm, hσe⟩ => by rw [hm, hσe]⟩⟩
    have hcoeff : 0 < (1 + η * lam) / (2 * η) := by positivity
    have hw_nn : 0 ≤ gaussW2Sq m' σ' m'' σ'' := by unfold gaussW2Sq; positivity
    have hw0 : gaussW2Sq m' σ' m'' σ'' = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith [hle, heq]) hcoeff) hw_nn
    unfold gaussW2Sq at hw0
    have hm_sq : (m'' - m') ^ 2 = 0 := by linarith [sq_nonneg (m'' - m'), sq_nonneg (σ'' - σ')]
    have hσ_sq : (σ'' - σ') ^ 2 = 0 := by linarith [sq_nonneg (m'' - m'), sq_nonneg (σ'' - σ')]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hm_sq), sub_eq_zero.mp (sq_eq_zero_iff.mp hσ_sq)⟩
  have hdesc : gaussFreeEnergy lam τ m' σ' + (1 / (2 * η) + lam / 2) * gaussW2Sq m σ m' σ' ≤
      gaussFreeEnergy lam τ m σ := by
    have h := (hopt m σ hσ).1
    unfold jkoObj at h
    have hw0 : gaussW2Sq m σ m σ = 0 := by unfold gaussW2Sq; ring
    have hwsym : gaussW2Sq m' σ' m σ = gaussW2Sq m σ m' σ' := by unfold gaussW2Sq; ring
    rw [hw0, hwsym] at h
    simp only [zero_div, zero_add] at h
    have hcoef : 1 / (2 * η) + lam / 2 = (1 + η * lam) / (2 * η) := by
      field_simp [hη.ne']
    have hnn_w : 0 ≤ gaussW2Sq m σ m' σ' / (2 * η) :=
      div_nonneg (by unfold gaussW2Sq; positivity) (by positivity)
    rw [hcoef]; linarith
  exact ⟨hσ'_pos, hquad, hopt, hdesc⟩

private lemma m42_t2_p4 :
    ∀ {lam τ η : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < η),
      let σs := Real.sqrt (τ / lam)
      (0 < σs) ∧
      (∀ m σ : ℝ, 0 < σ →
        (jkoStep lam τ η (m, σ) = (m, σ) ↔ m = 0 ∧ σ = σs)) ∧
      (∀ m σ : ℝ, 0 < σ →
        (lam / 2) * gaussW2Sq 0 σs m σ ≤
          gaussFreeEnergy lam τ m σ - gaussFreeEnergy lam τ 0 σs) ∧
      (∀ m σ : ℝ, 0 < σ →
        let p' := jkoStep lam τ η (m, σ)
        (1 + η * lam + η * lam * σs / p'.2) * (p'.2 - σs) = σ - σs ∧
        gaussW2Sq p'.1 p'.2 0 σs ≤ gaussW2Sq m σ 0 σs / (1 + η * lam) ^ 2 ∧
        (σ ≠ σs → gaussW2Sq p'.1 p'.2 0 σs < gaussW2Sq m σ 0 σs / (1 + η * lam) ^ 2)) ∧
      (∀ (k : ℕ) (m σ : ℝ), 0 < σ →
        let pk := (jkoStep lam τ η)^[k] (m, σ)
        0 < pk.2 ∧
        gaussW2Sq pk.1 pk.2 0 σs ≤ gaussW2Sq m σ 0 σs / (1 + η * lam) ^ (2 * k)) := by
  intro lam τ η hlam hτ hη
  dsimp only
  generalize hσs_def : Real.sqrt (τ / lam) = σs
  have hσs_pos : 0 < σs := hσs_def ▸ Real.sqrt_pos.mpr (div_pos hτ hlam)
  have hσs_sq : σs ^ 2 = τ / lam := hσs_def ▸ Real.sq_sqrt (div_nonneg hτ.le hlam.le)
  have hτ_eq : τ = lam * σs ^ 2 := by field_simp [hlam.ne'] at hσs_sq; linarith
  have hc : 0 < 1 + η * lam := by positivity
  have hfix : ∀ m σ : ℝ, 0 < σ → (jkoStep lam τ η (m, σ) = (m, σ) ↔ m = 0 ∧ σ = σs) := by
    intro m σ hσ
    constructor
    · intro h
      have hm_eq : jkoMean lam η m = m := congrArg Prod.fst h
      have hσ_eq : jkoStd lam τ η σ = σ := congrArg Prod.snd h
      have hm0 : m = 0 := by
        unfold jkoMean at hm_eq
        have h1 : m * (1 + η * lam) = m := ((div_eq_iff hc.ne').mp hm_eq).symm
        have h2 : m * (η * lam) = 0 := by linarith
        exact (mul_eq_zero.mp h2).resolve_right (mul_pos hη hlam).ne'
      have hid := jkoStd_contraction_identity hlam hτ hη hσ
      dsimp only at hid; rw [hσs_def, hσ_eq] at hid
      have hpos_coef : 0 < η * lam + η * lam * σs / σ := by positivity
      have h2 : (η * lam + η * lam * σs / σ) * (σ - σs) = 0 := by linarith
      have hσ0 : σ = σs := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hpos_coef.ne')
      exact ⟨hm0, hσ0⟩
    · rintro ⟨rfl, hσe⟩; rw [hσe]
      have hσ'_pos := (jkoStd_pos_and_quad hlam hτ hη hσs_pos).1
      have hid := jkoStd_contraction_identity hlam hτ hη hσs_pos
      dsimp only at hid; rw [hσs_def] at hid
      have hpos_coef : 0 < 1 + η * lam + η * lam * σs / jkoStd lam τ η σs := by positivity
      have hσ_eq : jkoStd lam τ η σs = σs :=
        sub_eq_zero.mp ((mul_eq_zero.mp (by linarith [hid])).resolve_left hpos_coef.ne')
      exact Prod.ext (by simp [jkoStep, jkoMean]) (by simpa [jkoStep] using hσ_eq)
  have hglob : ∀ m σ : ℝ, 0 < σ →
      (lam / 2) * gaussW2Sq 0 σs m σ ≤
        gaussFreeEnergy lam τ m σ - gaussFreeEnergy lam τ 0 σs := by
    intro m σ hσ
    have hlog := Real.log_le_sub_one_of_pos (div_pos hσ hσs_pos)
    rw [Real.log_div hσ.ne' hσs_pos.ne'] at hlog
    have hdiff :
        gaussFreeEnergy lam τ m σ - gaussFreeEnergy lam τ 0 σs -
          (lam / 2) * gaussW2Sq 0 σs m σ =
        τ * (σ / σs - 1 - (Real.log σ - Real.log σs)) := by
      unfold gaussFreeEnergy gaussW2Sq
      field_simp [hσs_pos.ne']
      nlinarith [hτ_eq]
    linarith [hdiff, mul_nonneg hτ.le (show 0 ≤ σ / σs - 1 - (Real.log σ - Real.log σs) by linarith)]
  have hstep : ∀ m σ : ℝ, 0 < σ →
      let p' := jkoStep lam τ η (m, σ)
      (1 + η * lam + η * lam * σs / p'.2) * (p'.2 - σs) = σ - σs ∧
      gaussW2Sq p'.1 p'.2 0 σs ≤ gaussW2Sq m σ 0 σs / (1 + η * lam) ^ 2 ∧
      (σ ≠ σs → gaussW2Sq p'.1 p'.2 0 σs < gaussW2Sq m σ 0 σs / (1 + η * lam) ^ 2) := by
    intro m σ hσ
    dsimp only [jkoStep]
    have hσ'_pos := (jkoStd_pos_and_quad hlam hτ hη hσ).1
    have hid := jkoStd_contraction_identity hlam hτ hη hσ
    dsimp only at hid; rw [hσs_def] at hid
    have hextra : 0 < η * lam * σs / jkoStd lam τ η σ := by positivity
    have hσ_sq_le : (jkoStd lam τ η σ - σs) ^ 2 ≤ (σ - σs) ^ 2 / (1 + η * lam) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hc)]
      have hfac : 1 + η * lam ≤ 1 + η * lam + η * lam * σs / jkoStd lam τ η σ := by linarith
      calc (jkoStd lam τ η σ - σs) ^ 2 * (1 + η * lam) ^ 2
          ≤ (jkoStd lam τ η σ - σs) ^ 2 * (1 + η * lam + η * lam * σs / jkoStd lam τ η σ) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hfac 2) (sq_nonneg _)
        _ = ((1 + η * lam + η * lam * σs / jkoStd lam τ η σ) * (jkoStd lam τ η σ - σs)) ^ 2 := by ring
        _ = (σ - σs) ^ 2 := by rw [hid]
    have hm_sq : (0 - jkoMean lam η m) ^ 2 = (0 - m) ^ 2 / (1 + η * lam) ^ 2 := by
      unfold jkoMean; field_simp [hc.ne']; ring
    have hflip : ∀ a b : ℝ, (b - a) ^ 2 = (a - b) ^ 2 := fun a b => by ring
    refine ⟨hid, ?_, fun hne => ?_⟩
    · unfold gaussW2Sq; rw [hflip _ σs, hflip σ σs, add_div]; linarith [hm_sq, hσ_sq_le]
    · have hd_ne : jkoStd lam τ η σ - σs ≠ 0 := by
        intro h; rw [h, mul_zero] at hid; exact hne (sub_eq_zero.mp hid.symm)
      have hfac_lt : (1 + η * lam) ^ 2 < (1 + η * lam + η * lam * σs / jkoStd lam τ η σ) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) hc.le two_ne_zero
      have hσ_sq_lt : (jkoStd lam τ η σ - σs) ^ 2 < (σ - σs) ^ 2 / (1 + η * lam) ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hc)]
        calc (jkoStd lam τ η σ - σs) ^ 2 * (1 + η * lam) ^ 2
            < (jkoStd lam τ η σ - σs) ^ 2 *
                (1 + η * lam + η * lam * σs / jkoStd lam τ η σ) ^ 2 :=
              mul_lt_mul_of_pos_left hfac_lt (sq_pos_of_ne_zero hd_ne)
          _ = ((1 + η * lam + η * lam * σs / jkoStd lam τ η σ) * (jkoStd lam τ η σ - σs)) ^ 2 := by ring
          _ = (σ - σs) ^ 2 := by rw [hid]
      unfold gaussW2Sq; rw [hflip _ σs, hflip σ σs, add_div]; linarith [hm_sq, hσ_sq_lt]
  have hiter : ∀ (k : ℕ) (m σ : ℝ), 0 < σ →
      let pk := (jkoStep lam τ η)^[k] (m, σ)
      0 < pk.2 ∧ gaussW2Sq pk.1 pk.2 0 σs ≤ gaussW2Sq m σ 0 σs / (1 + η * lam) ^ (2 * k) := by
    intro k m σ hσ
    induction k with
    | zero => simp [hσ]
    | succ k ih =>
      dsimp only
      rw [Function.iterate_succ_apply']
      have hpos_k : 0 < ((jkoStep lam τ η)^[k] (m, σ)).2 := ih.1
      have hpos_nxt : 0 < (jkoStep lam τ η ((jkoStep lam τ η)^[k] (m, σ))).2 :=
        (jkoStd_pos_and_quad hlam hτ hη hpos_k).1
      have hst := (hstep ((jkoStep lam τ η)^[k] (m, σ)).1 ((jkoStep lam τ η)^[k] (m, σ)).2 hpos_k).2.1
      refine ⟨hpos_nxt, ?_⟩
      calc gaussW2Sq (jkoStep lam τ η ((jkoStep lam τ η)^[k] (m, σ))).1
              (jkoStep lam τ η ((jkoStep lam τ η)^[k] (m, σ))).2 0 σs
          ≤ gaussW2Sq ((jkoStep lam τ η)^[k] (m, σ)).1
              ((jkoStep lam τ η)^[k] (m, σ)).2 0 σs / (1 + η * lam) ^ 2 := hst
        _ ≤ (gaussW2Sq m σ 0 σs / (1 + η * lam) ^ (2 * k)) / (1 + η * lam) ^ 2 :=
            div_le_div_of_nonneg_right ih.2 (sq_nonneg _)
        _ = gaussW2Sq m σ 0 σs / (1 + η * lam) ^ (2 * (k + 1)) := by
            rw [div_div, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by ring]
  exact ⟨hσs_pos, hfix, hglob, hstep, hiter⟩


theorem gaussian_w2_displacement_convexity_and_jko :
    -- (1) Exact 1D Gaussian `W₂²` coupling lower bound & Brenier equality iff
    (∀ {k : ℕ} (p z₀ z₁ : Fin k → ℝ) (_ : M38.IsProb p)
        (_ : ∑ i, p i * z₀ i = 0) (_ : ∑ i, p i * z₁ i = 0)
        (_ : ∑ i, p i * (z₀ i) ^ 2 = 1) (_ : ∑ i, p i * (z₁ i) ^ 2 = 1)
        (m₀ σ₀ m₁ σ₁ : ℝ) (_ : 0 < σ₀) (_ : 0 < σ₁),
      gaussW2Sq m₀ σ₀ m₁ σ₁ ≤
        ∑ i, p i * ((m₀ + σ₀ * z₀ i) - (m₁ + σ₁ * z₁ i)) ^ 2 ∧
      (∑ i, p i * ((m₀ + σ₀ * z₀ i) - (m₁ + σ₁ * z₁ i)) ^ 2 = gaussW2Sq m₀ σ₀ m₁ σ₁ ↔
        ∑ i, p i * (z₀ i - z₁ i) ^ 2 = 0)) ∧
    -- (2) McCann `λ`-strong displacement convexity & exact geodesic 2nd derivative
    (∀ {lam τ m₀ σ₀ m₁ σ₁ t : ℝ} (_ : 0 < lam) (_ : 0 < τ)
        (_ : 0 < σ₀) (_ : 0 < σ₁) (_ : 0 < t) (_ : t < 1),
      let mt := fun u => (1 - u) * m₀ + u * m₁
      let σt := fun u => (1 - u) * σ₀ + u * σ₁
      let g := fun u => gaussFreeEnergy lam τ (mt u) (σt u)
      let g' := fun u => lam * (mt u * (m₁ - m₀) + σt u * (σ₁ - σ₀)) - τ * (σ₁ - σ₀) / σt u
      0 < σt t ∧
      g t ≤ (1 - t) * g 0 + t * g 1 - (lam / 2) * t * (1 - t) * gaussW2Sq m₀ σ₀ m₁ σ₁ ∧
      ((m₀, σ₀) ≠ (m₁, σ₁) →
        g t < (1 - t) * g 0 + t * g 1 - (lam / 2) * t * (1 - t) * gaussW2Sq m₀ σ₀ m₁ σ₁ ∨
          (σ₀ = σ₁ ∧ m₀ ≠ m₁)) ∧
      HasDerivAt g (g' t) t ∧
      HasDerivAt g' (lam * gaussW2Sq m₀ σ₀ m₁ σ₁ + τ * (σ₁ - σ₀) ^ 2 / (σt t) ^ 2) t) ∧
    -- (3) Exact 1-step JKO optimality, uniqueness & free-energy descent
    (∀ {lam τ η m σ : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < η) (_ : 0 < σ),
      let m' := jkoMean lam η m
      let σ' := jkoStd lam τ η σ
      0 < σ' ∧
      (1 + η * lam) * σ' ^ 2 - σ * σ' - η * τ = 0 ∧
      (∀ m'' σ'' : ℝ, 0 < σ'' →
        ((1 + η * lam) / (2 * η)) * gaussW2Sq m' σ' m'' σ'' ≤
          jkoObj lam τ η m σ m'' σ'' - jkoObj lam τ η m σ m' σ' ∧
        (jkoObj lam τ η m σ m'' σ'' = jkoObj lam τ η m σ m' σ' ↔ m'' = m' ∧ σ'' = σ')) ∧
      gaussFreeEnergy lam τ m' σ' + (1 / (2 * η) + lam / 2) * gaussW2Sq m σ m' σ' ≤
        gaussFreeEnergy lam τ m σ) ∧
    -- (4) Unique equilibrium `(0, √(τ/λ))`, no-overshoot identity & `k`-step `W₂` contraction
    (∀ {lam τ η : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < η),
      let σs := Real.sqrt (τ / lam)
      (0 < σs) ∧
      (∀ m σ : ℝ, 0 < σ →
        (jkoStep lam τ η (m, σ) = (m, σ) ↔ m = 0 ∧ σ = σs)) ∧
      (∀ m σ : ℝ, 0 < σ →
        (lam / 2) * gaussW2Sq 0 σs m σ ≤
          gaussFreeEnergy lam τ m σ - gaussFreeEnergy lam τ 0 σs) ∧
      (∀ m σ : ℝ, 0 < σ →
        let p' := jkoStep lam τ η (m, σ)
        (1 + η * lam + η * lam * σs / p'.2) * (p'.2 - σs) = σ - σs ∧
        gaussW2Sq p'.1 p'.2 0 σs ≤ gaussW2Sq m σ 0 σs / (1 + η * lam) ^ 2 ∧
        (σ ≠ σs → gaussW2Sq p'.1 p'.2 0 σs < gaussW2Sq m σ 0 σs / (1 + η * lam) ^ 2)) ∧
      (∀ (k : ℕ) (m σ : ℝ), 0 < σ →
        let pk := (jkoStep lam τ η)^[k] (m, σ)
        0 < pk.2 ∧
        gaussW2Sq pk.1 pk.2 0 σs ≤ gaussW2Sq m σ 0 σs / (1 + η * lam) ^ (2 * k))) := by
  exact ⟨m42_t2_p1, m42_t2_p2, m42_t2_p3, m42_t2_p4⟩

/-! ### 3. Gaussian & 2-Point Log-Sobolev Decay, Talagrand `T₂` & McKean–Vlasov Grönwall -/

/-- Exact KL divergence `KL(N(m, σ²) ‖ N(0, σ*²))`. -/
noncomputable def gaussKL (m σ σs : ℝ) : ℝ :=
  m ^ 2 / (2 * σs ^ 2) + (σ ^ 2 / σs ^ 2 - 1 - Real.log (σ ^ 2 / σs ^ 2)) / 2

/-- Exact relative Fisher information `I(N(m, σ²) ‖ N(0, σ*²))`. -/
noncomputable def gaussFisher (m σ σs : ℝ) : ℝ :=
  m ^ 2 / σs ^ 4 + σ ^ 2 * (1 / σs ^ 2 - 1 / σ ^ 2) ^ 2

/-- 1D OU Fokker–Planck Gaussian mean trajectory `m(t) = e^{-λt} m₀`. -/
noncomputable def ouMean (lam m₀ t : ℝ) : ℝ :=
  Real.exp (-lam * t) * m₀

/-- 1D OU Fokker–Planck Gaussian std trajectory `σ(t) = √(σ*² + e^{-2λt}(σ₀² - σ*²))`. -/
noncomputable def ouStd (lam σ₀ σs t : ℝ) : ℝ :=
  Real.sqrt (σs ^ 2 + Real.exp (-2 * lam * t) * (σ₀ ^ 2 - σs ^ 2))

/-- Symmetric 2-point binary KL divergence `KL(½(1+s, 1-s) ‖ (½, ½))`. -/
noncomputable def binKL (s : ℝ) : ℝ :=
  ((1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s)) / 2

/-- 2-point Glauber Dirichlet form / Fisher information `α s log((1+s)/(1-s))`. -/
noncomputable def binDirichlet (α s : ℝ) : ℝ :=
  α * s * Real.log ((1 + s) / (1 - s))

/-- Mean-square particle error `V(t) = (1/m) ∑_i ‖x_i(t) - y_i(t)‖²`. -/
noncomputable def particleMSE {E : Type*} [NormedAddCommGroup E] {m : ℕ}
    (x y : Fin m → E) : ℝ :=
  (∑ i : Fin m, ‖x i - y i‖ ^ 2) / (m : ℝ)

private lemma gronwall_exp_upper {V : ℝ → ℝ} {V' : ℝ → ℝ} {G T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ u ∈ Set.Icc 0 T, HasDerivAt V (V' u) u ∧ V' u ≤ G * V u) :
    V T ≤ Real.exp (G * T) * V 0 := by
  let F : ℝ → ℝ := fun u => Real.exp (-G * u) * V u
  have hF : ∀ u ∈ Set.Icc 0 T,
      HasDerivAt F (Real.exp (-G * u) * (V' u - G * V u)) u := by
    intro u hu
    have he : HasDerivAt (fun x => Real.exp (-G * x)) (Real.exp (-G * u) * (-G)) u := by
      have h := ((hasDerivAt_id u).const_mul (-G)).exp
      convert h using 1; simp only [id]; ring
    convert he.mul (hd u hu).1 using 1; ring
  have hanti : AntitoneOn F (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun u hu => (hF u hu).continuousAt.continuousWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (hF u (Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        rw [(hF u (Set.Ioo_subset_Icc_self hu)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (hd u (Set.Ioo_subset_Icc_self hu)).2))
  have hle : F T ≤ F 0 := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [F, mul_zero, Real.exp_zero, one_mul] at hle
  calc V T = Real.exp (G * T) * (Real.exp (-G * T) * V T) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (G * T) * V 0 :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

private lemma ouVar_pos {lam σ₀ σs t : ℝ} (hlam : 0 < lam) (hσ₀ : 0 < σ₀) (_ : 0 < σs)
    (ht : 0 ≤ t) :
    0 < σs ^ 2 + Real.exp (-2 * lam * t) * (σ₀ ^ 2 - σs ^ 2) := by
  have he_pos : 0 < Real.exp (-2 * lam * t) := Real.exp_pos _
  have he_le : Real.exp (-2 * lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hrew :
      σs ^ 2 + Real.exp (-2 * lam * t) * (σ₀ ^ 2 - σs ^ 2) =
      (1 - Real.exp (-2 * lam * t)) * σs ^ 2 + Real.exp (-2 * lam * t) * σ₀ ^ 2 := by ring
  rw [hrew]
  nlinarith [sq_pos_of_pos hσ₀, sq_nonneg σs]

/-- **Theorem 3 (`M42` / `M-8`)**: 1D Gaussian KL–Free-Energy identity, Log-Sobolev inequality,
Talagrand `T₂` inequality, abstract LSI decay, exact OU Fokker–Planck Gaussian flow decay,
exact 2-point symmetric LSI decay, and real inner-product-space McKean–Vlasov finite-particle
Grönwall stability & uniform-in-time confining contraction. -/
private lemma m42_t3_p1 :
    ∀ {lam τ m σ : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < σ),
      let σs := Real.sqrt (τ / lam)
      τ * gaussKL m σ σs = gaussFreeEnergy lam τ m σ - gaussFreeEnergy lam τ 0 σs ∧
      0 ≤ gaussKL m σ σs ∧
      (gaussKL m σ σs = 0 ↔ m = 0 ∧ σ = σs) ∧
      2 * (1 / σs ^ 2) * gaussKL m σ σs ≤ gaussFisher m σ σs ∧
      (2 * (1 / σs ^ 2) * gaussKL m σ σs = gaussFisher m σ σs ↔ σ = σs) ∧
      gaussW2Sq m σ 0 σs / 2 ≤ σs ^ 2 * gaussKL m σ σs ∧
      (gaussW2Sq m σ 0 σs / 2 = σs ^ 2 * gaussKL m σ σs ↔ σ = σs) := by
  intro lam τ m σ hlam hτ hσ
  dsimp only
  generalize hσs_def : Real.sqrt (τ / lam) = σs
  have hσs_pos : 0 < σs := hσs_def ▸ Real.sqrt_pos.mpr (div_pos hτ hlam)
  have hσs_sq : σs ^ 2 = τ / lam := hσs_def ▸ Real.sq_sqrt (div_nonneg hτ.le hlam.le)
  have hτ_eq : τ = lam * σs ^ 2 := by field_simp [hlam.ne'] at hσs_sq; linarith
  have hratio_pos : 0 < σ ^ 2 / σs ^ 2 := div_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hσs_pos)
  have hlog_sq : Real.log (σ ^ 2 / σs ^ 2) = 2 * (Real.log σ - Real.log σs) := by
    rw [show σ ^ 2 / σs ^ 2 = (σ / σs) ^ 2 by ring, Real.log_pow,
      Real.log_div hσ.ne' hσs_pos.ne']
    norm_num
  have hkl_fe : τ * gaussKL m σ σs = gaussFreeEnergy lam τ m σ - gaussFreeEnergy lam τ 0 σs := by
    unfold gaussKL gaussFreeEnergy
    rw [hlog_sq, hτ_eq]
    field_simp [hσs_pos.ne']; ring
  have hkl_nn_term : 0 ≤ σ ^ 2 / σs ^ 2 - 1 - Real.log (σ ^ 2 / σs ^ 2) := by
    linarith [Real.log_le_sub_one_of_pos hratio_pos]
  have hkl_nn : 0 ≤ gaussKL m σ σs := by
    unfold gaussKL
    have hm_nn : 0 ≤ m ^ 2 / (2 * σs ^ 2) := by positivity
    linarith
  have hkl_iff : gaussKL m σ σs = 0 ↔ m = 0 ∧ σ = σs := by
    constructor
    · intro h
      unfold gaussKL at h
      have hm_nn : 0 ≤ m ^ 2 / (2 * σs ^ 2) := by positivity
      have hm0_div : m ^ 2 / (2 * σs ^ 2) = 0 := by linarith
      have hm0 : m = 0 :=
        sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hm0_div).resolve_right (by positivity))
      have hterm0 : σ ^ 2 / σs ^ 2 - 1 - Real.log (σ ^ 2 / σs ^ 2) = 0 := by linarith
      have hr1 : σ ^ 2 / σs ^ 2 = 1 := by
        by_contra hne
        linarith [Real.log_lt_sub_one_of_pos hratio_pos hne]
      have hsq : σ ^ 2 = σs ^ 2 := (div_eq_one_iff_eq (sq_pos_of_pos hσs_pos).ne').mp hr1
      exact ⟨hm0, by nlinarith [hσ, hσs_pos]⟩
    · rintro ⟨rfl, rfl⟩
      unfold gaussKL; simp [hσs_pos.ne']
  have hinv_pos : 0 < σs ^ 2 / σ ^ 2 := div_pos (sq_pos_of_pos hσs_pos) (sq_pos_of_pos hσ)
  have hlsi_gap :
      gaussFisher m σ σs - 2 * (1 / σs ^ 2) * gaussKL m σ σs =
      (1 / σs ^ 2) * (σs ^ 2 / σ ^ 2 - 1 - Real.log (σs ^ 2 / σ ^ 2)) := by
    unfold gaussFisher gaussKL
    rw [Real.log_div (sq_pos_of_pos hσ).ne' (sq_pos_of_pos hσs_pos).ne',
      Real.log_div (sq_pos_of_pos hσs_pos).ne' (sq_pos_of_pos hσ).ne']
    field_simp [hσs_pos.ne', hσ.ne']; ring
  have hlsi_nn : 0 ≤ σs ^ 2 / σ ^ 2 - 1 - Real.log (σs ^ 2 / σ ^ 2) := by
    linarith [Real.log_le_sub_one_of_pos hinv_pos]
  have hlsi : 2 * (1 / σs ^ 2) * gaussKL m σ σs ≤ gaussFisher m σ σs := by
    linarith [hlsi_gap, mul_nonneg (show 0 ≤ 1 / σs ^ 2 by positivity) hlsi_nn]
  have hlsi_iff : 2 * (1 / σs ^ 2) * gaussKL m σ σs = gaussFisher m σ σs ↔ σ = σs := by
    constructor
    · intro h
      have hmul0 : (1 / σs ^ 2) * (σs ^ 2 / σ ^ 2 - 1 - Real.log (σs ^ 2 / σ ^ 2)) = 0 := by
        linarith [hlsi_gap, h]
      have hz : σs ^ 2 / σ ^ 2 - 1 - Real.log (σs ^ 2 / σ ^ 2) = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left (show 0 < 1 / σs ^ 2 by positivity).ne'
      have hr1 : σs ^ 2 / σ ^ 2 = 1 := by
        by_contra hne
        linarith [Real.log_lt_sub_one_of_pos hinv_pos hne]
      have hsq : σs ^ 2 = σ ^ 2 := (div_eq_one_iff_eq (sq_pos_of_pos hσ).ne').mp hr1
      nlinarith [hσ, hσs_pos]
    · rintro rfl; unfold gaussFisher gaussKL; simp [hσs_pos.ne']; field_simp [hσs_pos.ne']
  have htal_gap :
      σs ^ 2 * gaussKL m σ σs - gaussW2Sq m σ 0 σs / 2 =
      σs ^ 2 * (σ / σs - 1 - Real.log (σ / σs)) := by
    unfold gaussKL gaussW2Sq
    rw [hlog_sq, Real.log_div hσ.ne' hσs_pos.ne']
    field_simp [hσs_pos.ne']; ring
  have htal_log : 0 ≤ σ / σs - 1 - Real.log (σ / σs) := by
    linarith [Real.log_le_sub_one_of_pos (div_pos hσ hσs_pos)]
  have htal : gaussW2Sq m σ 0 σs / 2 ≤ σs ^ 2 * gaussKL m σ σs := by
    linarith [htal_gap, mul_nonneg (sq_nonneg σs) htal_log]
  have htal_iff : gaussW2Sq m σ 0 σs / 2 = σs ^ 2 * gaussKL m σ σs ↔ σ = σs := by
    constructor
    · intro h
      have hmul0 : σs ^ 2 * (σ / σs - 1 - Real.log (σ / σs)) = 0 := by linarith [htal_gap, h]
      have hz : σ / σs - 1 - Real.log (σ / σs) = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left (sq_pos_of_pos hσs_pos).ne'
      have hr1 : σ / σs = 1 := by
        by_contra hne
        linarith [Real.log_lt_sub_one_of_pos (div_pos hσ hσs_pos) hne]
      exact (div_eq_one_iff_eq hσs_pos.ne').mp hr1
    · rintro rfl; unfold gaussKL gaussW2Sq; simp [hσs_pos.ne']; field_simp [hσs_pos.ne']
  exact ⟨hkl_fe, hkl_nn, hkl_iff, hlsi, hlsi_iff, htal, htal_iff⟩

private lemma m42_t3_p2 :
    ∀ (kl fish : ℝ → ℝ) {α T : ℝ} (_ : 0 ≤ T)
        (_ : ∀ u ∈ Set.Icc 0 T, HasDerivAt kl (-fish u) u ∧ 2 * α * kl u ≤ fish u),
      kl T ≤ Real.exp (-2 * α * T) * kl 0 := by
  intro kl fish α T hT hd
  exact gronwall_exp_upper hT fun u hu => ⟨(hd u hu).1, by linarith [(hd u hu).2]⟩

private lemma m42_t3_p3 :
    ∀ {lam τ m₀ σ₀ T : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < σ₀) (_ : 0 ≤ T),
      let σs := Real.sqrt (τ / lam)
      0 < ouStd lam σ₀ σs T ∧
      HasDerivAt (fun u => gaussKL (ouMean lam m₀ u) (ouStd lam σ₀ σs u) σs)
        (-τ * gaussFisher (ouMean lam m₀ T) (ouStd lam σ₀ σs T) σs) T ∧
      gaussKL (ouMean lam m₀ T) (ouStd lam σ₀ σs T) σs ≤
        Real.exp (-2 * lam * T) * gaussKL m₀ σ₀ σs ∧
      gaussW2Sq (ouMean lam m₀ T) (ouStd lam σ₀ σs T) 0 σs / 2 ≤
        σs ^ 2 * Real.exp (-2 * lam * T) * gaussKL m₀ σ₀ σs := by
  intro lam τ m₀ σ₀ T hlam hτ hσ₀ hT
  dsimp only
  generalize hσs_def : Real.sqrt (τ / lam) = σs
  have hσs_pos : 0 < σs := hσs_def ▸ Real.sqrt_pos.mpr (div_pos hτ hlam)
  have hσs_sq : σs ^ 2 = τ / lam := hσs_def ▸ Real.sq_sqrt (div_nonneg hτ.le hlam.le)
  have hτ_eq : τ = lam * σs ^ 2 := by field_simp [hlam.ne'] at hσs_sq; linarith
  let v : ℝ → ℝ := fun u => σs ^ 2 + Real.exp (-2 * lam * u) * (σ₀ ^ 2 - σs ^ 2)
  have hvar_pos : ∀ u, 0 ≤ u → 0 < v u := fun u hu => ouVar_pos hlam hσ₀ hσs_pos hu
  have hv_eq : ∀ u, 0 ≤ u → (ouStd lam σ₀ σs u) ^ 2 = v u :=
    fun u hu => Real.sq_sqrt (hvar_pos u hu).le
  have hderiv_at : ∀ u, 0 ≤ u →
      HasDerivAt (fun x => gaussKL (ouMean lam m₀ x) (ouStd lam σ₀ σs x) σs)
        (-τ * gaussFisher (ouMean lam m₀ u) (ouStd lam σ₀ σs u) σs) u := by
    intro u hu
    have hvu_pos : 0 < v u := hvar_pos u hu
    have hfun_eq : (fun x => gaussKL (ouMean lam m₀ x) (ouStd lam σ₀ σs x) σs) =ᶠ[nhds u]
        (fun x => (ouMean lam m₀ x) ^ 2 / (2 * σs ^ 2) +
          (v x / σs ^ 2 - 1 - Real.log (v x / σs ^ 2)) / 2) := by
      filter_upwards [(continuous_const.add ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).continuousAt.eventually
            (Ioi_mem_nhds hvu_pos)] with x hx
      have hvx : 0 ≤ v x := le_of_lt hx
      unfold gaussKL ouStd
      rw [Real.sq_sqrt hvx]
    have hm_d : HasDerivAt (ouMean lam m₀) (-lam * ouMean lam m₀ u) u := by
      unfold ouMean
      have h := (((hasDerivAt_id u).const_mul (-lam)).exp).mul_const m₀
      convert h using 1; simp only [id]; ring
    have hv_d : HasDerivAt v (-2 * lam * (v u - σs ^ 2)) u := by
      have h := (hasDerivAt_const u (σs ^ 2)).add
        ((((hasDerivAt_id u).const_mul (-2 * lam)).exp).mul_const (σ₀ ^ 2 - σs ^ 2))
      convert h using 1; simp only [v, id]; ring
    have h1 := (hm_d.pow 2).div_const (2 * σs ^ 2)
    have h2 := (((hv_d.div_const (σs ^ 2)).sub (hasDerivAt_const u (1 : ℝ))).sub
      ((hv_d.div_const (σs ^ 2)).log (div_pos hvu_pos (sq_pos_of_pos hσs_pos)).ne')).div_const 2
    have hd_rhs := h1.add h2
    refine (hd_rhs.congr_of_eventuallyEq hfun_eq).congr_deriv ?_
    unfold gaussFisher
    rw [hv_eq u hu, hτ_eq]
    field_simp [hσs_pos.ne', hvu_pos.ne']; ring
  have hstd_T : 0 < ouStd lam σ₀ σs T := Real.sqrt_pos.mpr (hvar_pos T hT)
  have hdecay :
      gaussKL (ouMean lam m₀ T) (ouStd lam σ₀ σs T) σs ≤
        Real.exp (-2 * lam * T) * gaussKL m₀ σ₀ σs := by
    have hkl_dec := gronwall_exp_upper (G := -2 * lam) hT fun u hu => by
      have hσu : 0 < ouStd lam σ₀ σs u := Real.sqrt_pos.mpr (hvar_pos u hu.1)
      have hinv_pos : 0 < σs ^ 2 / (ouStd lam σ₀ σs u) ^ 2 :=
        div_pos (sq_pos_of_pos hσs_pos) (sq_pos_of_pos hσu)
      have hlsi_gap :
          gaussFisher (ouMean lam m₀ u) (ouStd lam σ₀ σs u) σs -
            2 * (1 / σs ^ 2) * gaussKL (ouMean lam m₀ u) (ouStd lam σ₀ σs u) σs =
          (1 / σs ^ 2) * (σs ^ 2 / (ouStd lam σ₀ σs u) ^ 2 - 1 -
            Real.log (σs ^ 2 / (ouStd lam σ₀ σs u) ^ 2)) := by
        unfold gaussFisher gaussKL
        rw [Real.log_div (sq_pos_of_pos hσu).ne' (sq_pos_of_pos hσs_pos).ne',
          Real.log_div (sq_pos_of_pos hσs_pos).ne' (sq_pos_of_pos hσu).ne']
        field_simp [hσs_pos.ne', hσu.ne']; ring
      have hlsi : 2 * (1 / σs ^ 2) * gaussKL (ouMean lam m₀ u) (ouStd lam σ₀ σs u) σs ≤
          gaussFisher (ouMean lam m₀ u) (ouStd lam σ₀ σs u) σs := by
        have hnn : 0 ≤ σs ^ 2 / (ouStd lam σ₀ σs u) ^ 2 - 1 -
            Real.log (σs ^ 2 / (ouStd lam σ₀ σs u) ^ 2) := by
          linarith [Real.log_le_sub_one_of_pos hinv_pos]
        linarith [hlsi_gap, mul_nonneg (show 0 ≤ 1 / σs ^ 2 by positivity) hnn]
      refine ⟨hderiv_at u hu.1, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hlsi (sq_nonneg σs)
      have hsimp : σs ^ 2 * (2 * (1 / σs ^ 2) *
          gaussKL (ouMean lam m₀ u) (ouStd lam σ₀ σs u) σs) =
          2 * gaussKL (ouMean lam m₀ u) (ouStd lam σ₀ σs u) σs := by
        field_simp [hσs_pos.ne']
      rw [hsimp] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul hlam.le
      rw [hτ_eq]; linarith
    have h0_eq : gaussKL (ouMean lam m₀ 0) (ouStd lam σ₀ σs 0) σs = gaussKL m₀ σ₀ σs := by
      simp [ouMean, ouStd, Real.sqrt_sq hσ₀.le]
    rwa [h0_eq] at hkl_dec
  have hw2_dec :
      gaussW2Sq (ouMean lam m₀ T) (ouStd lam σ₀ σs T) 0 σs / 2 ≤
        σs ^ 2 * Real.exp (-2 * lam * T) * gaussKL m₀ σ₀ σs := by
    have hlog_sq : Real.log ((ouStd lam σ₀ σs T) ^ 2 / σs ^ 2) =
        2 * Real.log (ouStd lam σ₀ σs T / σs) := by
      rw [show (ouStd lam σ₀ σs T) ^ 2 / σs ^ 2 = (ouStd lam σ₀ σs T / σs) ^ 2 by ring,
        Real.log_pow]; norm_num
    have htal_gap :
        σs ^ 2 * gaussKL (ouMean lam m₀ T) (ouStd lam σ₀ σs T) σs -
          gaussW2Sq (ouMean lam m₀ T) (ouStd lam σ₀ σs T) 0 σs / 2 =
        σs ^ 2 * (ouStd lam σ₀ σs T / σs - 1 - Real.log (ouStd lam σ₀ σs T / σs)) := by
      unfold gaussKL gaussW2Sq
      rw [hlog_sq]
      field_simp [hσs_pos.ne']; ring
    have htal : gaussW2Sq (ouMean lam m₀ T) (ouStd lam σ₀ σs T) 0 σs / 2 ≤
        σs ^ 2 * gaussKL (ouMean lam m₀ T) (ouStd lam σ₀ σs T) σs := by
      have hnn : 0 ≤ ouStd lam σ₀ σs T / σs - 1 - Real.log (ouStd lam σ₀ σs T / σs) := by
        linarith [Real.log_le_sub_one_of_pos (div_pos hstd_T hσs_pos)]
      linarith [htal_gap, mul_nonneg (sq_nonneg σs) hnn]
    have hmul := mul_le_mul_of_nonneg_left hdecay (sq_nonneg σs)
    linarith
  exact ⟨hstd_T, hderiv_at T hT, hdecay, hw2_dec⟩

private lemma m42_t3_p4 :
    ∀ {α s : ℝ} (_ : 0 < α) (_ : |s| < 1),
      0 ≤ binKL s ∧
      (binKL s = 0 ↔ s = 0) ∧
      binDirichlet α s - 2 * α * binKL s = -α * Real.log (1 - s ^ 2) ∧
      2 * α * binKL s ≤ binDirichlet α s ∧
      (∀ {T : ℝ}, 0 ≤ T →
        binKL (s * Real.exp (-2 * α * T)) ≤ Real.exp (-2 * α * T) * binKL s) := by
  intro α s hα hs
  have hbin : ∀ x : ℝ, |x| < 1 →
      0 ≤ binKL x ∧ (binKL x = 0 ↔ x = 0) ∧
      binDirichlet α x - 2 * α * binKL x = -α * Real.log (1 - x ^ 2) ∧
      2 * α * binKL x ≤ binDirichlet α x := by
    intro x hx
    have hp : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
    have hm : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
    have h1s : 0 < 1 - x ^ 2 := by nlinarith [hp, hm]
    have h1s_le : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have hlog_np : Real.log (1 - x ^ 2) ≤ 0 := Real.log_nonpos h1s.le h1s_le
    have hgap : binDirichlet α x - 2 * α * binKL x = -α * Real.log (1 - x ^ 2) := by
      unfold binDirichlet binKL
      rw [Real.log_div hp.ne' hm.ne', show 1 - x ^ 2 = (1 + x) * (1 - x) by ring,
        Real.log_mul hp.ne' hm.ne']
      ring
    have hkl_nn : 0 ≤ binKL x := by
      have hprob : M38.IsProb (![(1 + x) / 2, (1 - x) / 2] : Fin 2 → ℝ) := by
        refine ⟨fun i => by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_two]; ring⟩
      have hqpos : ∀ i : Fin 2, 0 < (![(1 / 2 : ℝ), 1 / 2] i) := fun i => by fin_cases i <;> norm_num
      have hqsum : ∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] i) = 1 := by norm_num [Fin.sum_univ_two]
      have h := (M38.klDiv_nonneg_and_eq_zero_iff hprob hqpos hqsum).1
      have heq : M38.klDiv (![(1 + x) / 2, (1 - x) / 2]) (![(1 / 2 : ℝ), 1 / 2]) = binKL x := by
        simp [M38.klDiv, Fin.sum_univ_two, binKL]; ring
      rwa [heq] at h
    have hkl_iff : binKL x = 0 ↔ x = 0 := by
      constructor
      · intro h
        have hprob : M38.IsProb (![(1 + x) / 2, (1 - x) / 2] : Fin 2 → ℝ) := by
          refine ⟨fun i => by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_two]; ring⟩
        have hqpos : ∀ i : Fin 2, 0 < (![(1 / 2 : ℝ), 1 / 2] i) := fun i => by fin_cases i <;> norm_num
        have hqsum : ∑ i : Fin 2, (![(1 / 2 : ℝ), 1 / 2] i) = 1 := by norm_num [Fin.sum_univ_two]
        have heq : M38.klDiv (![(1 + x) / 2, (1 - x) / 2]) (![(1 / 2 : ℝ), 1 / 2]) = binKL x := by
          simp [M38.klDiv, Fin.sum_univ_two, binKL]; ring
        have hf := (M38.klDiv_nonneg_and_eq_zero_iff hprob hqpos hqsum).2.mp (heq.trans h)
        have h0 := congrFun hf 0
        simp at h0; linarith
      · rintro rfl; simp [binKL]
    exact ⟨hkl_nn, hkl_iff, hgap, by nlinarith [hgap, hlog_np, hα]⟩
  have hb := hbin s hs
  refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, fun {T} hT => ?_⟩
  have hdec := gronwall_exp_upper (V := fun u => binKL (s * Real.exp (-2 * α * u)))
    (V' := fun u => -binDirichlet α (s * Real.exp (-2 * α * u))) (G := -2 * α) hT fun u hu => by
    have he_le : Real.exp (-2 * α * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1, hα])
    have hsu : |s * Real.exp (-2 * α * u)| < 1 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [abs_nonneg s, hs, he_le, Real.exp_pos (-2 * α * u)]
    have hp : 0 < 1 + s * Real.exp (-2 * α * u) := by linarith [(abs_lt.mp hsu).1]
    have hm : 0 < 1 - s * Real.exp (-2 * α * u) := by linarith [(abs_lt.mp hsu).2]
    have hs_d : HasDerivAt (fun x => s * Real.exp (-2 * α * x))
        (-2 * α * (s * Real.exp (-2 * α * u))) u := by
      have h := (((hasDerivAt_id u).const_mul (-2 * α)).exp).const_mul s
      convert h using 1; simp only [id]; ring
    have hp_d : HasDerivAt (fun x => 1 + s * Real.exp (-2 * α * x))
        (-2 * α * (s * Real.exp (-2 * α * u))) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).add hs_d
      convert h using 1; ring
    have hm_d : HasDerivAt (fun x => 1 - s * Real.exp (-2 * α * x))
        (2 * α * (s * Real.exp (-2 * α * u))) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).sub hs_d
      convert h using 1; ring
    have hkl_d : HasDerivAt (fun x => binKL (s * Real.exp (-2 * α * x)))
        (-binDirichlet α (s * Real.exp (-2 * α * u))) u := by
      unfold binKL binDirichlet
      have h := ((hp_d.mul (hp_d.log hp.ne')).add (hm_d.mul (hm_d.log hm.ne'))).div_const 2
      convert h using 1
      generalize hw_def : s * Real.exp (-2 * α * u) = w
      have hpw : 1 + w ≠ 0 := hw_def ▸ hp.ne'
      have hmw : 1 - w ≠ 0 := hw_def ▸ hm.ne'
      rw [Real.log_div hpw hmw]
      field_simp [hpw, hmw]; ring
    exact ⟨hkl_d, by linarith [(hbin _ hsu).2.2.2]⟩
  simpa using hdec

private lemma m42_t3_p5 :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (_ : 0 < m)
        (b : E → E) (K : E → E → E) {κb L₁ L₂ δ T : ℝ}
        (_ : 0 ≤ L₁) (_ : 0 ≤ L₂) (_ : 0 ≤ δ) (_ : 0 ≤ T)
        (_ : ∀ u v : E, inner ℝ (u - v) (b u - b v) ≤ κb * ‖u - v‖ ^ 2)
        (_ : ∀ u₁ u₂ v₁ v₂ : E, ‖K u₁ u₂ - K v₁ v₂‖ ≤ L₁ * ‖u₁ - v₁‖ + L₂ * ‖u₂ - v₂‖)
        (x y r : ℝ → Fin m → E)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
          HasDerivAt (fun u => x u i)
            (b (x t i) + ((m : ℝ)⁻¹ • ∑ j : Fin m, K (x t i) (x t j)) + r t i) t)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
          HasDerivAt (fun u => y u i)
            (b (y t i) + (m : ℝ)⁻¹ • ∑ j : Fin m, K (y t i) (y t j)) t)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m, ‖r t i‖ ≤ δ),
      let G₀ := 2 * (κb + L₁ + L₂)
      (δ = 0 → particleMSE (x T) (y T) ≤ Real.exp (G₀ * T) * particleMSE (x 0) (y 0)) ∧
      (∀ μ : ℝ, 0 < μ → G₀ + μ ≠ 0 →
        particleMSE (x T) (y T) ≤
          Real.exp ((G₀ + μ) * T) * particleMSE (x 0) (y 0) +
            (δ ^ 2 / (μ * (G₀ + μ))) * (Real.exp ((G₀ + μ) * T) - 1)) ∧
      (∀ c μ : ℝ, 0 < c → 0 < μ → G₀ + μ = -2 * c →
        particleMSE (x T) (y T) ≤
          Real.exp (-2 * c * T) * particleMSE (x 0) (y 0) + δ ^ 2 / (2 * c * μ)) := by
  intro E _ _ m hm b K κb L₁ L₂ δ T hL₁ hL₂ hδ hT hb hK x y r hx hy hr
  dsimp only
  set G₀ := 2 * (κb + L₁ + L₂)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hV_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun u => particleMSE (x u) (y u))
        ((2 / (m : ℝ)) * ∑ i : Fin m,
          inner ℝ (x t i - y t i) ((b (x t i) - b (y t i)) +
            ((m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j))) +
            r t i)) t := by
    intro t ht
    unfold particleMSE
    have hi_d : ∀ i : Fin m,
        HasDerivAt (fun u => ‖x u i - y u i‖ ^ 2)
          (2 * inner ℝ (x t i - y t i) ((b (x t i) - b (y t i)) +
            ((m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j))) +
            r t i)) t := by
      intro i
      have hd_sub := (hx t ht i).sub (hy t ht i)
      have hd_norm : HasDerivAt (fun u => ‖x u i - y u i‖ ^ 2) _ t :=
        (hd_sub.inner ℝ hd_sub).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (real_inner_self_eq_norm_sq (x u i - y u i)).symm)
      convert hd_norm using 1
      have heq_rhs :
          (b (x t i) + (m : ℝ)⁻¹ • ∑ j : Fin m, K (x t i) (x t j) + r t i) -
            (b (y t i) + (m : ℝ)⁻¹ • ∑ j : Fin m, K (y t i) (y t j)) =
          (b (x t i) - b (y t i)) +
            (m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j)) + r t i := by
        rw [Finset.sum_sub_distrib, smul_sub]; abel
      rw [heq_rhs]; simp only [Pi.sub_apply]; rw [real_inner_comm (x t i - y t i)]; ring
    have hsum := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hi_d i).div_const (m : ℝ)
    convert hsum using 1
    rw [← Finset.mul_sum]; ring
  have hV_core : ∀ t ∈ Set.Icc 0 T,
      (2 / (m : ℝ)) * ∑ i : Fin m,
        inner ℝ (x t i - y t i) ((b (x t i) - b (y t i)) +
          ((m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j)))) ≤
      G₀ * particleMSE (x t) (y t) := by
    intro t _
    let d : Fin m → E := fun i => x t i - y t i
    have hterm : ∀ i : Fin m,
        inner ℝ (d i) ((b (x t i) - b (y t i)) +
          ((m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j)))) ≤
        (κb + L₁) * ‖d i‖ ^ 2 + L₂ * ‖d i‖ * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖d j‖) := by
      intro i
      rw [inner_add_right]
      have h1 := hb (x t i) (y t i)
      have h2 : inner ℝ (d i) ((m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j))) ≤
          ‖d i‖ * ‖(m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j))‖ :=
        real_inner_le_norm _ _
      have h3 : ‖(m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j))‖ ≤
          L₁ * ‖d i‖ + L₂ * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖d j‖) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
        calc (m : ℝ)⁻¹ * ‖∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j))‖
            ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ‖K (x t i) (x t j) - K (y t i) (y t j)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
          _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, (L₁ * ‖d i‖ + L₂ * ‖d j‖) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ => hK (x t i) (x t j) (y t i) (y t j))
                (inv_nonneg.mpr hm_pos.le)
          _ = L₁ * ‖d i‖ + L₂ * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖d j‖) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.mul_sum]
              field_simp [hm_pos.ne']
      nlinarith [norm_nonneg (d i)]
    have hcs : (∑ i : Fin m, ‖d i‖) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ‖d i‖ ^ 2 := by
      have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (‖d i‖ - ‖d j‖) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ i : Fin m, ∑ j : Fin m, (‖d i‖ - ‖d j‖) ^ 2 =
          2 * ((m : ℝ) * ∑ i : Fin m, ‖d i‖ ^ 2 - (∑ i : Fin m, ‖d i‖) ^ 2) := by
        have h1 : ∀ i j : Fin m,
            (‖d i‖ - ‖d j‖) ^ 2 = ‖d i‖ ^ 2 - 2 * (‖d i‖ * ‖d j‖) + ‖d j‖ ^ 2 :=
          fun i j => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show ∑ i : Fin m, ‖d i‖ * ∑ j : Fin m, ‖d j‖ = (∑ i : Fin m, ‖d i‖) ^ 2 by
          rw [← Finset.sum_mul, sq], ← Finset.mul_sum]
        ring
      linarith
    have hsum_le :
        ∑ i : Fin m, inner ℝ (d i) ((b (x t i) - b (y t i)) +
          ((m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j)))) ≤
        (κb + L₁ + L₂) * ∑ i : Fin m, ‖d i‖ ^ 2 := by
      calc _ ≤ ∑ i : Fin m, ((κb + L₁) * ‖d i‖ ^ 2 +
                L₂ * ‖d i‖ * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖d j‖)) :=
              Finset.sum_le_sum fun i _ => hterm i
        _ = (κb + L₁) * ∑ i : Fin m, ‖d i‖ ^ 2 +
              L₂ * ((m : ℝ)⁻¹ * (∑ i : Fin m, ‖d i‖) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
                show ∑ i : Fin m, L₂ * ‖d i‖ = L₂ * ∑ i : Fin m, ‖d i‖ by
                  rw [Finset.mul_sum]]
              ring
        _ ≤ (κb + L₁) * ∑ i : Fin m, ‖d i‖ ^ 2 + L₂ * ∑ i : Fin m, ‖d i‖ ^ 2 := by
              have : (m : ℝ)⁻¹ * (∑ i : Fin m, ‖d i‖) ^ 2 ≤ ∑ i : Fin m, ‖d i‖ ^ 2 := by
                have h := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hm_pos.le)
                rwa [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul] at h
              nlinarith [hL₂, this]
        _ = (κb + L₁ + L₂) * ∑ i : Fin m, ‖d i‖ ^ 2 := by ring
    have h := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 / (m : ℝ) by positivity)
    unfold particleMSE
    have heq : G₀ * ((∑ i : Fin m, ‖x t i - y t i‖ ^ 2) / (m : ℝ)) =
        2 / (m : ℝ) * ((κb + L₁ + L₂) * ∑ i : Fin m, ‖d i‖ ^ 2) := by
      simp only [G₀, d]; ring
    rw [heq]; exact h
  refine ⟨?_, ?_, ?_⟩
  -- (5a) Exact `δ = 0` stability
  · intro hδ0
    have hr0 : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m, r t i = 0 := fun t ht i =>
      norm_eq_zero.mp (le_antisymm (by simpa [hδ0] using hr t ht i) (norm_nonneg _))
    exact gronwall_exp_upper hT fun t ht =>
      ⟨hV_deriv t ht, by
        simpa [hr0 t ht] using hV_core t ht⟩
  -- (5b) General defect `δ ≥ 0`, any `μ > 0`, `G₀ + μ ≠ 0`
  · intro μ hμ hGne
    let G := G₀ + μ
    let W : ℝ → ℝ := fun u => particleMSE (x u) (y u) + δ ^ 2 / (μ * G)
    have hW_le : W T ≤ Real.exp (G * T) * W 0 := by
      let W' : ℝ → ℝ := fun t =>
        (2 / (m : ℝ)) * ∑ i : Fin m,
          inner ℝ (x t i - y t i)
            ((b (x t i) - b (y t i)) +
            ((m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j))) +
            r t i)
      refine gronwall_exp_upper (V := W) (V' := W') (G := G) hT fun t ht => ?_
      have hd_W : HasDerivAt W _ t := (hV_deriv t ht).add_const (δ ^ 2 / (μ * G))
      refine ⟨hd_W, ?_⟩
      have hr_bd :
          (2 / (m : ℝ)) * ∑ i : Fin m, inner ℝ (x t i - y t i) (r t i) ≤
          μ * particleMSE (x t) (y t) + δ ^ 2 / μ := by
        have hi : ∀ i : Fin m, 2 * inner ℝ (x t i - y t i) (r t i) ≤
            μ * ‖x t i - y t i‖ ^ 2 + δ ^ 2 / μ := by
          intro i
          have h1 := real_inner_le_norm (x t i - y t i) (r t i)
          have h2 := hr t ht i
          have hsq : 0 ≤ (μ * ‖x t i - y t i‖ - δ) ^ 2 := sq_nonneg _
          have hdiv : 2 * ‖x t i - y t i‖ * δ ≤ μ * ‖x t i - y t i‖ ^ 2 + δ ^ 2 / μ := by
            rw [show μ * ‖x t i - y t i‖ ^ 2 + δ ^ 2 / μ =
              (μ ^ 2 * ‖x t i - y t i‖ ^ 2 + δ ^ 2) / μ by field_simp [hμ.ne']]
            rw [le_div_iff₀ hμ]; nlinarith [hsq]
          nlinarith [norm_nonneg (x t i - y t i), h1, h2, hdiv]
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
        unfold particleMSE
        field_simp [hm_pos.ne'] at this ⊢
        linarith
      have hsplit :
          (2 / (m : ℝ)) * ∑ i : Fin m,
            inner ℝ (x t i - y t i) ((b (x t i) - b (y t i)) +
              ((m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j))) +
              r t i) =
          (2 / (m : ℝ)) * ∑ i : Fin m,
            inner ℝ (x t i - y t i) ((b (x t i) - b (y t i)) +
              ((m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j)))) +
          (2 / (m : ℝ)) * ∑ i : Fin m, inner ℝ (x t i - y t i) (r t i) := by
        simp_rw [inner_add_right, Finset.sum_add_distrib]; ring
      have hcancel : G * (δ ^ 2 / (μ * G)) = δ ^ 2 / μ := by
        have hGne' : G ≠ 0 := hGne
        field_simp [hμ.ne', hGne']
      dsimp only [W', W]
      rw [hsplit]
      dsimp only [G] at hcancel ⊢
      linarith [hV_core t ht, hr_bd, hcancel]
    dsimp only [W] at hW_le
    have hring :
        Real.exp (G * T) * (particleMSE (x 0) (y 0) + δ ^ 2 / (μ * G)) - δ ^ 2 / (μ * G) =
        Real.exp (G * T) * particleMSE (x 0) (y 0) +
          (δ ^ 2 / (μ * G)) * (Real.exp (G * T) - 1) := by ring
    linarith
  -- (5c) Uniform-in-time confining contraction (`G₀ + μ = -2c < 0`)
  · intro c μ hc hμ hGeq
    have hGne : G₀ + μ ≠ 0 := by linarith
    have hW_le :
        particleMSE (x T) (y T) + δ ^ 2 / (μ * (G₀ + μ)) ≤
        Real.exp ((G₀ + μ) * T) * (particleMSE (x 0) (y 0) + δ ^ 2 / (μ * (G₀ + μ))) := by
      let G := G₀ + μ
      let W : ℝ → ℝ := fun u => particleMSE (x u) (y u) + δ ^ 2 / (μ * G)
      let W' : ℝ → ℝ := fun t =>
        (2 / (m : ℝ)) * ∑ i : Fin m,
          inner ℝ (x t i - y t i)
            ((b (x t i) - b (y t i)) +
            ((m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j))) +
            r t i)
      refine gronwall_exp_upper (V := W) (V' := W') (G := G) hT fun t ht => ?_
      refine ⟨(hV_deriv t ht).add_const _, ?_⟩
      have hr_bd :
          (2 / (m : ℝ)) * ∑ i : Fin m, inner ℝ (x t i - y t i) (r t i) ≤
          μ * particleMSE (x t) (y t) + δ ^ 2 / μ := by
        have hi : ∀ i : Fin m, 2 * inner ℝ (x t i - y t i) (r t i) ≤
            μ * ‖x t i - y t i‖ ^ 2 + δ ^ 2 / μ := by
          intro i
          have h1 := real_inner_le_norm (x t i - y t i) (r t i)
          have h2 := hr t ht i
          have hsq : 0 ≤ (μ * ‖x t i - y t i‖ - δ) ^ 2 := sq_nonneg _
          have hdiv : 2 * ‖x t i - y t i‖ * δ ≤ μ * ‖x t i - y t i‖ ^ 2 + δ ^ 2 / μ := by
            rw [show μ * ‖x t i - y t i‖ ^ 2 + δ ^ 2 / μ =
              (μ ^ 2 * ‖x t i - y t i‖ ^ 2 + δ ^ 2) / μ by field_simp [hμ.ne']]
            rw [le_div_iff₀ hμ]; nlinarith [hsq]
          nlinarith [norm_nonneg (x t i - y t i), h1, h2, hdiv]
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
        unfold particleMSE
        field_simp [hm_pos.ne'] at this ⊢
        linarith
      have hsplit :
          (2 / (m : ℝ)) * ∑ i : Fin m,
            inner ℝ (x t i - y t i) ((b (x t i) - b (y t i)) +
              ((m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j))) +
              r t i) =
          (2 / (m : ℝ)) * ∑ i : Fin m,
            inner ℝ (x t i - y t i) ((b (x t i) - b (y t i)) +
              ((m : ℝ)⁻¹ • ∑ j : Fin m, (K (x t i) (x t j) - K (y t i) (y t j)))) +
          (2 / (m : ℝ)) * ∑ i : Fin m, inner ℝ (x t i - y t i) (r t i) := by
        simp_rw [inner_add_right, Finset.sum_add_distrib]; ring
      have hcancel : G * (δ ^ 2 / (μ * G)) = δ ^ 2 / μ := by
        have hGne' : G ≠ 0 := hGne
        field_simp [hμ.ne', hGne']
      dsimp only [W', W]
      rw [hsplit]
      dsimp only [G] at hcancel ⊢
      linarith [hV_core t ht, hr_bd, hcancel]
    rw [hGeq] at hW_le
    have he_nn : 0 ≤ Real.exp (-2 * c * T) := (Real.exp_pos _).le
    have hterm_eq : δ ^ 2 / (μ * (-2 * c)) = -(δ ^ 2 / (2 * c * μ)) := by ring
    rw [hterm_eq] at hW_le
    have hbd_nn : 0 ≤ δ ^ 2 / (2 * c * μ) := by positivity
    nlinarith


theorem lsi_kl_decay_and_mckean_vlasov_gronwall :
    -- (1) 1D Gaussian KL = (F - F*)/τ, Gaussian LSI (`α = 1/σ*²`), & Talagrand `T₂`
    (∀ {lam τ m σ : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < σ),
      let σs := Real.sqrt (τ / lam)
      τ * gaussKL m σ σs = gaussFreeEnergy lam τ m σ - gaussFreeEnergy lam τ 0 σs ∧
      0 ≤ gaussKL m σ σs ∧
      (gaussKL m σ σs = 0 ↔ m = 0 ∧ σ = σs) ∧
      2 * (1 / σs ^ 2) * gaussKL m σ σs ≤ gaussFisher m σ σs ∧
      (2 * (1 / σs ^ 2) * gaussKL m σ σs = gaussFisher m σ σs ↔ σ = σs) ∧
      gaussW2Sq m σ 0 σs / 2 ≤ σs ^ 2 * gaussKL m σ σs ∧
      (gaussW2Sq m σ 0 σs / 2 = σs ^ 2 * gaussKL m σ σs ↔ σ = σs)) ∧
    -- (2) Abstract LSI exponential KL decay
    (∀ (kl fish : ℝ → ℝ) {α T : ℝ} (_ : 0 ≤ T)
        (_ : ∀ u ∈ Set.Icc 0 T, HasDerivAt kl (-fish u) u ∧ 2 * α * kl u ≤ fish u),
      kl T ≤ Real.exp (-2 * α * T) * kl 0) ∧
    -- (3) Exact 1D OU Fokker–Planck Gaussian flow KL & `W₂` exponential decay
    (∀ {lam τ m₀ σ₀ T : ℝ} (_ : 0 < lam) (_ : 0 < τ) (_ : 0 < σ₀) (_ : 0 ≤ T),
      let σs := Real.sqrt (τ / lam)
      0 < ouStd lam σ₀ σs T ∧
      HasDerivAt (fun u => gaussKL (ouMean lam m₀ u) (ouStd lam σ₀ σs u) σs)
        (-τ * gaussFisher (ouMean lam m₀ T) (ouStd lam σ₀ σs T) σs) T ∧
      gaussKL (ouMean lam m₀ T) (ouStd lam σ₀ σs T) σs ≤
        Real.exp (-2 * lam * T) * gaussKL m₀ σ₀ σs ∧
      gaussW2Sq (ouMean lam m₀ T) (ouStd lam σ₀ σs T) 0 σs / 2 ≤
        σs ^ 2 * Real.exp (-2 * lam * T) * gaussKL m₀ σ₀ σs) ∧
    -- (4) Exact 2-point symmetric LSI (`α > 0, |s| < 1`) & exponential KL decay
    (∀ {α s : ℝ} (_ : 0 < α) (_ : |s| < 1),
      0 ≤ binKL s ∧
      (binKL s = 0 ↔ s = 0) ∧
      binDirichlet α s - 2 * α * binKL s = -α * Real.log (1 - s ^ 2) ∧
      2 * α * binKL s ≤ binDirichlet α s ∧
      (∀ {T : ℝ}, 0 ≤ T →
        binKL (s * Real.exp (-2 * α * T)) ≤ Real.exp (-2 * α * T) * binKL s)) ∧
    -- (5) General inner-product-space interacting-particle McKean–Vlasov Grönwall stability
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (_ : 0 < m)
        (b : E → E) (K : E → E → E) {κb L₁ L₂ δ T : ℝ}
        (_ : 0 ≤ L₁) (_ : 0 ≤ L₂) (_ : 0 ≤ δ) (_ : 0 ≤ T)
        (_ : ∀ u v : E, inner ℝ (u - v) (b u - b v) ≤ κb * ‖u - v‖ ^ 2)
        (_ : ∀ u₁ u₂ v₁ v₂ : E, ‖K u₁ u₂ - K v₁ v₂‖ ≤ L₁ * ‖u₁ - v₁‖ + L₂ * ‖u₂ - v₂‖)
        (x y r : ℝ → Fin m → E)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
          HasDerivAt (fun u => x u i)
            (b (x t i) + ((m : ℝ)⁻¹ • ∑ j : Fin m, K (x t i) (x t j)) + r t i) t)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
          HasDerivAt (fun u => y u i)
            (b (y t i) + (m : ℝ)⁻¹ • ∑ j : Fin m, K (y t i) (y t j)) t)
        (_ : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m, ‖r t i‖ ≤ δ),
      let G₀ := 2 * (κb + L₁ + L₂)
      (δ = 0 → particleMSE (x T) (y T) ≤ Real.exp (G₀ * T) * particleMSE (x 0) (y 0)) ∧
      (∀ μ : ℝ, 0 < μ → G₀ + μ ≠ 0 →
        particleMSE (x T) (y T) ≤
          Real.exp ((G₀ + μ) * T) * particleMSE (x 0) (y 0) +
            (δ ^ 2 / (μ * (G₀ + μ))) * (Real.exp ((G₀ + μ) * T) - 1)) ∧
      (∀ c μ : ℝ, 0 < c → 0 < μ → G₀ + μ = -2 * c →
        particleMSE (x T) (y T) ≤
          Real.exp (-2 * c * T) * particleMSE (x 0) (y 0) + δ ^ 2 / (2 * c * μ))) := by
  exact ⟨m42_t3_p1, m42_t3_p2, m42_t3_p3, m42_t3_p4, m42_t3_p5⟩

/-! ### 4. Concrete Witnesses (`ot_jko_lsi_m42_witness`) -/

/-- Concrete `2×2` Sinkhorn scaling step & strict dual ascent witness, 1D Gaussian JKO step
toward `σ* = 1`, OU & 2-point LSI exponential decay witnesses, and 2-particle confining
McKean–Vlasov contraction witness. -/
theorem ot_jko_lsi_m42_witness :
    -- 1. Concrete `2×2` Sinkhorn row step: exact marginal `(1/2, 1/2)` & strict dual ascent
    (let μ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let C : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
     let f : Fin 2 → ℝ := ![1, 0]
     let g : Fin 2 → ℝ := ![0, 0]
     let f' := sinkhornRow μ C 1 g
     (∀ i, ∑ j : Fin 2, gibbsKernel C 1 f' g i j = μ i) ∧
     otDual μ ν C 1 f g < otDual μ ν C 1 f' g) ∧
    -- 2. 1D Gaussian JKO step (`λ=τ=η=1, σ*=1, m=2, σ=2`): `m'=1`, `σ' ∈ (1, 2)`, strict `W₂` drop
    (let p' := jkoStep 1 1 1 (2, 2)
     p'.1 = 1 ∧ 1 < p'.2 ∧ p'.2 < 2 ∧ gaussW2Sq p'.1 p'.2 0 1 < gaussW2Sq 2 2 0 1 / 4) ∧
    -- 3. OU Gaussian & 2-point LSI exponential decay at `t = 1`
    (0 < gaussKL 1 2 1 ∧
     gaussKL (ouMean 1 1 1) (ouStd 1 2 1 1) 1 ≤ Real.exp (-2) * gaussKL 1 2 1 ∧
     0 < binKL (1 / 2) ∧
     binKL ((1 / 2) * Real.exp (-2)) ≤ Real.exp (-2) * binKL (1 / 2)) ∧
    -- 4. 2-particle confining McKean–Vlasov uniform contraction (`b(x)=-2x, K(x,y)=(y-x)/2`)
    (let x : ℝ → Fin 2 → ℝ := fun t i =>
       if i = 0 then Real.exp (-(5 / 2 : ℝ) * t) else -Real.exp (-(5 / 2 : ℝ) * t)
     let y : ℝ → Fin 2 → ℝ := fun _ _ => 0
     particleMSE (x 1) (y 1) ≤ Real.exp (-2) * particleMSE (x 0) (y 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. `2×2` Sinkhorn row step
  · dsimp only
    have hμ : IsPosProb (![(1 / 2 : ℝ), 1 / 2]) :=
      ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
    have hres := (entropic_ot_sinkhorn_duality_and_limits (by norm_num : 0 < 2)
      (by norm_num : 0 < 2) hμ hμ ![![0, 1], ![1, 0]]).2.2.2.1 (by norm_num : (0 : ℝ) < 1)
      ![1, 0] ![0, 0]
    refine ⟨hres.1, lt_of_le_of_ne (by linarith [hres.2.2.1, hres.2.2.2.1]) fun heq => ?_⟩
    have hr := hres.2.2.2.2.1.mp heq.symm 1
    simp [gibbsKernel, Fin.sum_univ_two] at hr
    have he_inv_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    linarith
  -- 2. 1D Gaussian JKO step
  · dsimp only [jkoStep]
    have hm' : jkoMean 1 1 2 = 1 := by unfold jkoMean; norm_num
    have hsq3_hi : Real.sqrt 12 < 6 := by
      exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hσ'_eq : jkoStd 1 1 1 2 = (2 + Real.sqrt 12) / 4 := by
      unfold jkoStd; norm_num
    have hstep := ((gaussian_w2_displacement_convexity_and_jko.2.2.2
      (lam := 1) (τ := 1) (η := 1) (by norm_num) (by norm_num) (by norm_num)).2.2.2.1
      2 2 (by norm_num)).2.2 (by norm_num)
    have hσs : Real.sqrt ((1 : ℝ) / 1) = 1 := by norm_num
    rw [hσs] at hstep
    refine ⟨hm', ?_, ?_, ?_⟩
    · rw [hσ'_eq]
      linarith [(Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num : (2 : ℝ) ^ 2 < 12)]
    · rw [hσ'_eq]; linarith
    · rw [show (1 + (1 : ℝ) * 1) ^ 2 = 4 by norm_num] at hstep; exact hstep
  -- 3. OU Gaussian & 2-point LSI witnesses
  · have hlsi := lsi_kl_decay_and_mckean_vlasov_gronwall.{0}
    have h1 := hlsi.1 (lam := 1) (τ := 1) (m := 1) (σ := 2) (by norm_num) (by norm_num) (by norm_num)
    have h3 := hlsi.2.2.1 (lam := 1) (τ := 1) (m₀ := 1) (σ₀ := 2) (T := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h4 := hlsi.2.2.2.1 (α := 1) (s := 1 / 2) (by norm_num) (by norm_num)
    have hσs : Real.sqrt ((1 : ℝ) / 1) = 1 := by norm_num
    rw [hσs] at h1 h3
    refine ⟨lt_of_le_of_ne h1.2.1 fun h => by have := (h1.2.2.1.mp h.symm).1; norm_num at this,
      by simpa using h3.2.2.1,
      lt_of_le_of_ne h4.1 fun h => by have := h4.2.1.mp h.symm; norm_num at this,
      by simpa using h4.2.2.2.2 (T := 1) (by norm_num)⟩
  -- 4. 2-particle confining McKean–Vlasov contraction
  · dsimp only
    let x : ℝ → Fin 2 → ℝ := fun t i =>
      if i = 0 then Real.exp (-(5 / 2 : ℝ) * t) else -Real.exp (-(5 / 2 : ℝ) * t)
    let y : ℝ → Fin 2 → ℝ := fun _ _ => 0
    have hres := (lsi_kl_decay_and_mckean_vlasov_gronwall.2.2.2.2 (E := ℝ) (m := 2)
      (by norm_num) (fun u => -2 * u) (fun u v => (v - u) / 2)
      (κb := -2) (L₁ := 1 / 2) (L₂ := 1 / 2) (δ := 0) (T := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun u v => by rw [RCLike.inner_apply, conj_trivial]; simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (u - v)])
      (fun u₁ u₂ v₁ v₂ => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        have h : (u₂ - u₁) / 2 - (v₂ - v₁) / 2 = ((u₂ - v₂) - (u₁ - v₁)) / 2 := by ring
        rw [h, abs_div, show |(2 : ℝ)| = 2 by norm_num]
        linarith [abs_sub (u₂ - v₂) (u₁ - v₁)])
      x y (fun _ _ => 0)
      (fun t _ i => by
        fin_cases i
        · have hd : HasDerivAt (fun u => Real.exp (-(5 / 2 : ℝ) * u))
              (-(5 / 2 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t)) t := by
            convert ((hasDerivAt_id t).const_mul (-(5 / 2 : ℝ))).exp using 1; simp only [id]; ring
          convert hd using 1
          simp [x, Fin.sum_univ_two]; ring
        · have hd : HasDerivAt (fun u => -Real.exp (-(5 / 2 : ℝ) * u))
              ((5 / 2 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t)) t := by
            convert (((hasDerivAt_id t).const_mul (-(5 / 2 : ℝ))).exp).neg using 1; simp only [id]; ring
          convert hd using 1
          simp [x, Fin.sum_univ_two]; ring)
      (fun t _ i => by simp [y, hasDerivAt_const])
      (fun _ _ _ => by simp)).1 rfl
    rw [show (2 : ℝ) * (-2 + 1 / 2 + 1 / 2) * 1 = -2 by norm_num] at hres
    exact hres

end TheoryLab.NNSubRiemannian.M42
